"""Exact rational polynomials of Appendix D ((D.1), the four left sides of (4.6.1)) and a mirror of the Bernstein checker.

Polynomials are dicts {(k, l): Fraction} for u^k v^l.  Used only for sanity checks and
performance tests of the Lean checker."""
from fractions import Fraction as F
from math import comb

C = {0: (195462, 12085, 39672), 1: (143623, 139065, 123258), 2: (70212, 57817, 42160),
     3: (20838, 24682, 48073), 4: (13705, 17624, 17616), 5: (6233, 11185, 8000),
     6: (3437, 4625, 4849), 7: (5922, 2316, -1895), 8: (1140, 412, 1424),
     9: (2321, 709, -1740), 10: (417, -616, 703), 11: (490, 19, -351), 12: (-3, -136, 175)}


def add(p, q):
    r = dict(p)
    for k, c in q.items():
        r[k] = r.get(k, 0) + c
    return {k: c for k, c in r.items() if c != 0}


def mul(p, q):
    r = {}
    for (a, b), c in p.items():
        for (d, e), f in q.items():
            r[(a + d, b + e)] = r.get((a + d, b + e), 0) + c * f
    return {k: c for k, c in r.items() if c != 0}


def sc(c, p):
    return {k: c * x for k, x in p.items() if c * x != 0}


def const(c):
    return {(0, 0): F(c)} if c != 0 else {}


U = {(1, 0): F(1)}
V = {(0, 1): F(1)}


def cheb(n, x):
    t0, t1 = const(1), x
    if n == 0:
        return t0
    for _ in range(n - 1):
        t0, t1 = t1, add(sc(2, mul(x, t1)), sc(-1, t0))
    return t1


def polys():
    q = F(199, 10)
    su = add(sc(2, U), const(-1))
    sv = add(sc(2, V), const(-1))
    p = {}
    for j in range(13):
        for l in range(3):
            p = add(p, sc(F(C[j][l], 10**6), mul(cheb(j, su), cheb(l, sv))))
    dup = {(k - 1, l): k * c for (k, l), c in p.items() if k > 0}
    twomv = add(const(2), sc(-1, V))
    D = add(const(2), sc(q, twomv))
    Dchi = sc(q, mul(U, twomv))
    D1chi = add(D, sc(-1, Dchi))
    Dkap = add(D, sc(F(-1, 2), mul(V, D1chi)))
    A = sc(q / 2, mul(twomv, add(const(1), sc(-1, U))))
    onep = add(const(1), p)
    inner = add(mul(Dkap, add(mul(add(D, sc(-3, Dchi)), p), mul(U, mul(D1chi, dup)))),
                sc(F(-1, 2), mul(V, mul(Dchi, mul(D1chi, mul(onep, onep))))))
    F1 = add(mul(Dkap, add(Dkap, sc(-1, mul(Dchi, p)))), mul(A, inner))
    F2 = add(Dkap, sc(-1, mul(Dchi, p)))
    F3 = add(Dkap, mul(D, mul(p, A)))
    F4 = add(D, mul(p, mul(D1chi, A)))
    return [(F1, F(1, 10)), (F2, F(1, 100)), (F3, F(1, 100)), (F4, F(1, 100))]


def degs(p):
    return max(k for k, _ in p), max(l for _, l in p)


def conv1(a):
    m = len(a) - 1
    return [sum(F(comb(i, k), comb(m, k)) * a[k] for k in range(i + 1)) for i in range(m + 1)]


def tobern(p):
    m, n = degs(p)
    A = [[p.get((k, l), F(0)) for l in range(n + 1)] for k in range(m + 1)]
    A = [conv1(r) for r in A]
    cols = [conv1([A[k][l] for k in range(m + 1)]) for l in range(n + 1)]
    return [[cols[l][i] for l in range(n + 1)] for i in range(m + 1)]


def halves(b):
    left, right, lev = [], [], list(b)
    while lev:
        left.append(lev[0])
        right.append(lev[-1])
        lev = [(lev[i] + lev[i + 1]) / 2 for i in range(len(lev) - 1)]
    return left, right[::-1]


def split_u(B):
    n = len(B[0])
    cols = [halves([r[l] for r in B]) for l in range(n)]
    L = [[cols[l][0][i] for l in range(n)] for i in range(len(B))]
    R = [[cols[l][1][i] for l in range(n)] for i in range(len(B))]
    return L, R


def split_v(B):
    hs = [halves(r) for r in B]
    return [h[0] for h in hs], [h[1] for h in hs]


def check(B, c, depth, dir_u=True, stats=None):
    flat = [x for r in B for x in r]
    if all(x > c for x in flat):
        stats['rects'] += 1
        stats['min'] = min(stats['min'], min(flat))
        return True
    corners = [B[0][0], B[0][-1], B[-1][0], B[-1][-1]]
    if depth == 0 or any(x <= c for x in corners):
        return False
    L, R = split_u(B) if dir_u else split_v(B)
    stats['nodes'] += 1
    return check(L, c, depth - 1, not dir_u, stats) and check(R, c, depth - 1, not dir_u, stats)


if __name__ == '__main__':
    for P, c in polys():
        st = {'rects': 0, 'min': F(10**9), 'nodes': 0}
        ok = check(tobern(P), c, 14, True, st)
        print(degs(P), c, ok, st['rects'], float(st['min']), 'internal', st['nodes'],
              'maxden bits', max(x.denominator.bit_length() for x in P.values()))
