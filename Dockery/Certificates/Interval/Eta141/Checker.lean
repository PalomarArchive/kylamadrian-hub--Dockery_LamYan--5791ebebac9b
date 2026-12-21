/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Certificates.Interval.Eta141.FixedPoint

/-!
# The kernel checker for the computer step at `η = 0.141`

Kernel-computable Boolean checks whose success implies the computer step at `η = 0.141`
(`Dockery.InputP9`), following the scheme of Appendix B.2 of the joint paper (lower Riemann sums for
`G`, a suffix maximum for `K`, an upper Riemann sum for the integral in `B_*`):

* `IvO.exp`, `IvO.gLog`, `IvO.jInt`: enclosures of `exp` on `[0, 1]`, of
  `g(u) = -log(1 - u)/u` on `[0, 1/2]`, and of `J_j(ω, x)` (truncated Taylor series with
  remainder bounds);
* `omegaData`: the quantities depending on `ω` only (`s, p, b, r, e^r, B₀, μ`) on an `ω`-cell;
* `lamCell`: the bounds on one `(ω, λ)`-cell that enter (3.3.13);
* `jCheck`: (3.3.13) for `L` in the `j`-th `λ`-cell; `omegaCheck`: everything on one `ω`-cell;
* `gridCheck`: the `ω`-cells cover `[0, 0.56]` and each passes.

The soundness theorem is in `Dockery.P9K.Soundness`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, Lemma 3.3.3 and
  Appendix B.
-/

@[expose] public section

namespace Dockery.Internal.P9K

namespace IvO

/-- Partial sums of the exponential series: `(∑_{k<n} x^k/k!, x^n/n!)`. -/
def expSeries (x : IvO) : ℕ → IvO × IvO
  | 0 => (some ⟨0, 0⟩, one)
  | n + 1 =>
    let st := expSeries x n
    (add st.1 st.2, divNat (mul st.2 x) (n + 1))

/-- Number of Taylor terms for `exp` and `J_j`. -/
def nExp : ℕ := 10

/-- Enclosure of `exp` on an interval inside `[0, 1]`. -/
def exp : IvO → IvO
  | some X =>
    if X.hi ≤ S then
      let h := expSeries (pt X.hi) nExp
      hull (expSeries (pt X.lo) nExp).1
        (add h.1 (divNat (mul h.2 (nat (nExp + 1))) nExp))
    else none
  | none => none

/-- Partial sums `(∑_{k<n} x^k/(k+1), x^n)`. -/
def logSeries (x : IvO) : ℕ → IvO × IvO
  | 0 => (some ⟨0, 0⟩, one)
  | n + 1 =>
    let st := logSeries x n
    (add st.1 (divNat st.2 (n + 1)), mul st.2 x)

/-- Number of terms for the logarithm. -/
def nLog : ℕ := 22

/-- Enclosure of `g(u) = -log(1-u)/u = ∑ u^n/(n+1)` on an interval inside `[0, 1/2]`. -/
def gLog : IvO → IvO
  | some X =>
    if 2 * X.hi ≤ S then
      let h := logSeries (pt X.hi) nLog
      hull (logSeries (pt X.lo) nLog).1 (add h.1 (div h.2 (sub one (pt X.hi))))
    else none
  | none => none

/-- `T = 13/20`. -/
def cT : IvO := frac 13 20

/-- `1 + T`. -/
def cT1 : IvO := frac 33 20

/-- `2η = 141/500`. -/
def cEta2 : IvO := frac 141 500

/-- Partial sums of the series of `J_j`: `(∑_{k<n} x^k/k! (T/a - ω/(a(a+1))), x^n/n!)`,
`a = k + j + 1`. -/
def jSeries (j : ℕ) (x om : IvO) : ℕ → IvO × IvO
  | 0 => (some ⟨0, 0⟩, one)
  | k + 1 =>
    let st := jSeries j x om k
    (add st.1 (mul st.2 (sub (divNat cT (k + j + 1)) (divNat om ((k + j + 1) * (k + j + 2))))),
      divNat (mul st.2 x) (k + 1))

/-- Enclosure of `J_j(ω, x)` for `x ∈ [0, 1]`. -/
def jInt (j : ℕ) (x om : IvO) : IvO :=
  match x with
  | some X =>
    if X.hi ≤ S then
      let st := jSeries j x om nExp
      add st.1 (zeroTo (divNat (mul (mul st.2 (nat (nExp + 1))) cT) nExp))
    else none
  | none => none

end IvO

open IvO

/-- Data depending on `ω` only. -/
structure OD where
  /-- `ω` -/
  om : IvO
  /-- `s` -/
  s : IvO
  /-- `1 + s` -/
  s1 : IvO
  /-- `p` -/
  p : IvO
  /-- `b` -/
  b : IvO
  /-- `r` -/
  r : IvO
  /-- `e^r` -/
  er : IvO
  /-- `B₀` -/
  B0 : IvO
  /-- `μ` -/
  mu : IvO

/-- The `ω`-data on the cell `[w0, w1]/S`. -/
def omegaData (w0 w1 : ℕ) : OD :=
  let om : IvO := some ⟨w0, w1⟩
  let s := sub cT om
  let s1 := add one s
  let b := sub one (div (gLog (div om cT1)) cT1)
  let r := mul om b
  let er := exp r
  let θ := div (exp om) cT1
  { om := om, s := s, s1 := s1, p := sub one (div one s1), b := b, r := r, er := er
    B0 := sub one (mul cEta2 θ)
    mu := imax (adiff one (div (sub (nat 2) (div one er)) s1)) (adiff one θ) }

/-- Data of one `λ`-cell. -/
structure CD where
  /-- lower bound of `f(1-c)²/2` -/
  a : ℕ
  /-- lower bound of `d₀` -/
  d : ℕ
  /-- upper bound of `fc²/2` -/
  b : ℕ
  /-- upper bound of `ωC̄²/(2A)` -/
  kk : ℕ
  /-- upper bound of `ωC̄²/(2A₁)` -/
  qq : ℕ
  /-- upper bound of `ℓ₀` -/
  l0 : ℕ
  /-- upper bound of `ℓ₁` -/
  l1 : ℕ

/-- `0.545` -/
def c545 : IvO := frac 109 200
/-- `0.4` -/
def c04 : IvO := frac 2 5
/-- `0.35` -/
def c035 : IvO := frac 7 20

/-- The cell computation on `ω`-data `d` and `λ ∈ lam`. -/
def lamCell (d : OD) (lam : IvO) : Option CD :=
  let lam1 := add one lam
  let x := mul lam d.om
  let J0 := jInt 0 x d.om
  let J1 := jInt 1 x d.om
  let B := add d.s1 (mul x J0)
  let e := exp (mul d.r lam)
  let es := div e d.s1
  let H := mul es B
  let Dbar := mul es (add (add (mul d.b B) J0) (mul x J1))
  let D := mul d.om Dbar
  let f := add (div H (sq lam1)) (div (mul lam D) lam1)
  let sig := div D f
  let z := add (sub c545 (mul c04 lam)) (mul c035 d.s)
  let c := mul d.p (adiff one sig)
  let Cbar := div (mul d.b e) d.s1
  let A := mul (sub one z) Dbar
  let wC2 := mul d.om (sq Cbar)
  let V := add d.p (div (mul (mul lam1 d.om) J0) (mul d.s1 B))
  let p2 := mul (nat 2) d.p
  let Hh := div H (mul (nat 2) lam1)
  match divNat (mul f (sq (sub one c))) 2, mul z sig, divNat (mul f (sq c)) 2,
    div wC2 (mul (nat 2) A), sub A (mul (mul cEta2 d.er) Cbar),
    mul Hh (sq (add p2 (mul lam V))), mul (mul Hh lam) (sq (add p2 V)) with
  | some a, some d0, some bb, some kk, some A1, some ell0, some ell1 =>
    match div wC2 (mul (nat 2) (some A1)) with
    | some qq => if 0 < A1.lo then some ⟨a.lo, d0.lo, bb.hi, kk.hi, qq.hi, ell0.hi, ell1.hi⟩
      else none
    | none => none
  | _, _, _, _, _, _, _ => none

/-- The `i`-th of `n` cells of `[0, 1]`, rounded outward. -/
def lamIv (n i : ℕ) : IvO := some ⟨i * S / n, cdiv ((i + 1) * S) n⟩

/-- All `λ`-cells, if every one passes its sign checks. -/
def allSome : List (Option CD) → Option (List CD)
  | [] => some []
  | none :: _ => none
  | some c :: l => (allSome l).map (c :: ·)

/-- Lower bound of `a·(d/(d+t))²` for one cell. -/
def gTerm (t : ℕ) (c : CD) : ℕ :=
  if 0 < c.d then
    let q := c.d * S / (c.d + t)
    c.a * q / S * q / S
  else 0

/-- `∑ gTerm` over a list of cells. -/
def gPos (t : ℕ) : List CD → ℕ
  | [] => 0
  | c :: l => gTerm t c + gPos t l

/-- `∑ b` over a list of cells. -/
def bSum : List CD → ℕ
  | [] => 0
  | c :: l => c.b + bSum l

/-- Maximum of `kk` over a list of cells (`0` for the empty list). -/
def kMax : List CD → ℕ
  | [] => 0
  | c :: l => max c.kk (kMax l)

/-- Sum of the `qq` of a list of cells. -/
def qSum : List CD → ℕ
  | [] => 0
  | c :: l => c.qq + qSum l

/-- The check of (3.3.13) for `L` in the `j`-th of `n` cells (`p` lower bound of `p`, `bst` upper
bound of `B_*`). -/
def jCheck (p bst n : ℕ) (cs : List CD) (j : ℕ) : Bool :=
  match cs.drop j with
  | [] => false
  | cj :: rest =>
    let t := cdiv ((n - j) * S) n
    decide (n * cdiv S 10000 + bSum (cs.take j) + cj.b +
        n * (max cj.kk (kMax rest) + max cj.l0 (cj.l1 + cdiv (2 * t * bst) S)) ≤
      gPos t (cs.take j) + n * p)

/-- The check on `ω`-data `d` with `n` uniform `λ`-cells. -/
def omegaCheckCore (d : OD) (n : ℕ) : Bool :=
  match allSome ((List.range n).map (fun i => lamCell d (lamIv n i))), d.p, d.B0 with
  | some cs, some p, some B0 =>
    match add (div (sq d.mu) (mul (nat 2) d.B0))
        (mul (sq (sub d.er one)) (some ⟨0, cdiv (qSum cs) n⟩)) with
    | some bst =>
      decide (0 < n) && decide (0 < B0.lo) && (List.range n).all (jCheck p.lo bst.hi n cs)
    | none => false
  | _, _, _ => false

/-- The check on the `ω`-cell `[w0, w1]/S` with `n` uniform `λ`-cells. -/
def omegaCheck (w0 w1 n : ℕ) : Bool := omegaCheckCore (omegaData w0 w1) n

/-- The cells `[w0, w1]` (with `w0 ≤ a` for the first) cover `[a, 0.56]`. -/
def chain (a : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => decide (56 * S ≤ 100 * a)
  | c :: l => decide (c.1 ≤ a) && chain c.2.1 l

/-- The full check: the cells cover `[0, 0.56]` and each passes. -/
def gridCheck (cells : List (ℕ × ℕ × ℕ)) : Bool :=
  chain 0 cells && cells.all (fun c => omegaCheck c.1 c.2.1 c.2.2)

end Dockery.Internal.P9K
