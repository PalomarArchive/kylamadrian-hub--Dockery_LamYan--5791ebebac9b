#!/usr/bin/env python3
"""Exact rational re-check of Appendix D (Lemma 4.6.1) of the joint paper.

Recomputes, in exact rational arithmetic (fractions.Fraction):
  * the sums of Table D.1 (sum |c_jl|, sum 2 j^2 |c_jl|);
  * the four polynomials of Appendix D and their degrees in (u, v);
  * the Bernstein coefficients (D.2) and the subdivision check (alternate halving,
    depth limit 14, failure if a corner coefficient is at or below the threshold);
  * the number of accepted rectangles and the smallest coefficient on them;
  * the same check at q = 19.955 and q = 20.

Usage: python3 verify_bernstein.py [first_axis]   (first_axis = u (default) or v)
"""
import sys
from fractions import Fraction as F
from math import comb

C = {  # Table D.1: C[j] = (c_j0, c_j1, c_j2)
    0: (195462, 12085, 39672), 1: (143623, 139065, 123258), 2: (70212, 57817, 42160),
    3: (20838, 24682, 48073), 4: (13705, 17624, 17616), 5: (6233, 11185, 8000),
    6: (3437, 4625, 4849), 7: (5922, 2316, -1895), 8: (1140, 412, 1424),
    9: (2321, 709, -1740), 10: (417, -616, 703), 11: (490, 19, -351),
    12: (-3, -136, 175),
}

# ---- bivariate polynomials: dict (i, j) -> Fraction, i = degree in u, j = degree in v
def padd(a, b):
    r = dict(a)
    for k, c in b.items():
        r[k] = r.get(k, 0) + c
    return {k: c for k, c in r.items() if c != 0}

def pscale(a, s):
    return {k: c * s for k, c in a.items() if c * s != 0}

def pmul(a, b):
    r = {}
    for (i, j), c in a.items():
        for (k, l), d in b.items():
            r[(i + k, j + l)] = r.get((i + k, j + l), 0) + c * d
    return {k: c for k, c in r.items() if c != 0}

def const(c):
    return {(0, 0): F(c)} if c != 0 else {}

U = {(1, 0): F(1)}
V = {(0, 1): F(1)}

def cheb(n, x):
    """T_n(x) for a polynomial x."""
    t0, t1 = const(1), x
    if n == 0:
        return t0
    for _ in range(n - 1):
        t0, t1 = t1, padd(pscale(pmul(x, t1), 2), pscale(t0, -1))
    return t1

def du(a):
    return {(i - 1, j): c * i for (i, j), c in a.items() if i > 0}

def degs(a):
    return max(i for i, _ in a), max(j for _, j in a)

def peval(a, u, v):
    return sum(c * u ** i * v ** j for (i, j), c in a.items())

def build(q):
    X = padd(pscale(U, 2), const(-1))
    Y = padd(pscale(V, 2), const(-1))
    TX = [cheb(j, X) for j in range(13)]
    TY = [cheb(l, Y) for l in range(3)]
    p = {}
    for j in range(13):
        for l in range(3):
            p = padd(p, pscale(pmul(TX[j], TY[l]), F(C[j][l], 10 ** 6)))
    dp = du(p)
    two_minus_v = padd(const(2), pscale(V, -1))
    D = padd(const(2), pscale(two_minus_v, q))
    Dchi = pscale(pmul(U, two_minus_v), q)                  # D chi = u q (2 - v)
    D1chi = padd(D, pscale(Dchi, -1))                       # D (1 - chi)
    Dkap = padd(D, pscale(pmul(V, D1chi), F(-1, 2)))        # D kappa = D - v/2 D(1-chi)
    Amax = pscale(pmul(two_minus_v, padd(const(1), pscale(U, -1))), q / 2)
    one_p = padd(const(1), p)
    inner = padd(pmul(padd(D, pscale(Dchi, -3)), p), pmul(pmul(U, D1chi), dp))
    br = padd(pmul(Dkap, inner),
              pscale(pmul(pmul(pmul(V, Dchi), D1chi), pmul(one_p, one_p)), F(-1, 2)))
    P1 = padd(pmul(Dkap, padd(Dkap, pscale(pmul(Dchi, p), -1))), pmul(Amax, br))
    P2 = padd(Dkap, pscale(pmul(Dchi, p), -1))
    P3 = padd(Dkap, pmul(pmul(D, p), Amax))
    P4 = padd(D, pmul(pmul(p, D1chi), Amax))
    return p, dp, [P1, P2, P3, P4]

def bernstein(a):
    m, n = degs(a)
    b = [[F(0)] * (n + 1) for _ in range(m + 1)]
    for i in range(m + 1):
        for j in range(n + 1):
            s = F(0)
            for (k, l), c in a.items():
                if k <= i and l <= j:
                    s += F(comb(i, k) * comb(j, l), comb(m, k) * comb(n, l)) * c
            b[i][j] = s
    return b

def split1(row):
    """de Casteljau at 1/2 of one Bernstein coefficient row: (left, right)."""
    pts = list(row)
    n = len(pts) - 1
    left, right = [pts[0]], [pts[-1]]
    for _ in range(n):
        pts = [(pts[i] + pts[i + 1]) / 2 for i in range(len(pts) - 1)]
        left.append(pts[0])
        right.append(pts[-1])
    return left, right[::-1]

def split(b, axis):
    if axis == 'u':
        cols = list(zip(*b))                       # cols[j] = row over i
        L, R = zip(*(split1(c) for c in cols))
        return [list(r) for r in zip(*L)], [list(r) for r in zip(*R)]
    L, R = zip(*(split1(r) for r in b))
    return list(L), list(R)

def check(b, thr, first='u', maxdepth=14):
    acc, mins = [], []
    def go(b, depth, axis):
        cmin = min(min(r) for r in b)
        if cmin > thr:
            acc.append(depth)
            mins.append(cmin)
            return True
        corners = [b[0][0], b[0][-1], b[-1][0], b[-1][-1]]
        if min(corners) <= thr or depth >= maxdepth:
            return False
        l, r = split(b, axis)
        nxt = 'v' if axis == 'u' else 'u'
        return go(l, depth + 1, nxt) and go(r, depth + 1, nxt)
    ok = go(b, 0, first)
    return ok, len(acc), (min(mins) if mins else None)

def grid_min(P, N=200):
    best = None
    for a in range(N + 1):
        for c in range(N + 1):
            val = peval(P, F(a, N), F(c, N))
            if best is None or val < best[0]:
                best = (val, F(a, N), F(c, N))
    return best

def main():
    first = sys.argv[1] if len(sys.argv) > 1 else 'u'
    s0 = sum(abs(x) for j in C for x in C[j])
    s2 = sum(2 * j * j * abs(x) for j in C for x in C[j])
    print('sum|c| =', s0, ' sum 2j^2|c| =', s2)
    names = ['D^2F*', 'D(k-chi p)', 'D(k+pAmax)', 'D(1+p(1-chi)Amax)']
    thr = [F(1, 10), F(1, 100), F(1, 100), F(1, 100)]
    for q in [F(199, 10), F(19955, 1000), F(20)]:
        p, dp, Ps = build(q)
        print('q =', q, float(q))
        for nm, P, t in zip(names, Ps, thr):
            b = bernstein(P)
            ok, nrect, cmin = check(b, t, first)
            gm = grid_min(P, 60)
            print(f'  {nm:20s} deg={degs(P)} ok={ok} rects={nrect} '
                  f'min={float(cmin if cmin is not None else -1):.6g} '
                  f'gridmin={float(gm[0]):.6g} at u={gm[1]}, v={gm[2]}')

if __name__ == '__main__':
    main()
