/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Certificates.Interval.Eta141.Checker

/-!
# The tightened kernel checker for Lemma 3.3.3 (`η = 0.282`)

Kernel-computable Boolean checks whose success implies `Dockery.InputP9_eta282` (the computer
step, Lemma 3.3.3 of the joint paper, with the reserve `η = 0.282`). This is the Lean form of the
reviewed checker `gt_rev.py` (variant "lin+g1+pc", with the fix that the gain of `G` uses an upper
bound of `d₀`). It reuses the interval arithmetic, the series enclosures and the `ω`-data of
`Dockery.P9K` (which do not depend on `η`); only `2η = 141/250` enters, in `A₁` (`lamCell2`) and in
`B₀` (`B0of`).

On the `j`-th of `n` cells (`L = j/n + δ`, `0 ≤ δ ≤ 1/n`) the check `jCheck2` bounds
`p + G(L) - K(λ) - max(ℓ₀(L), ℓ₁(L) + 2(1 - L)B_*)` from below by an expression that is affine
in `δ` and concave in `p`, and checks it at the four corners `δ ∈ {0, 1/n}`, `p ∈ {p⁻, p⁺}`
(`cornerOK`). All quantities are natural numbers (scale `2³⁰`); a possibly negative slope is
split into its positive and negative parts.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, Lemma 3.3.3 and
  Appendix B.
-/

@[expose] public section

namespace Dockery.Internal.P9K2

open Dockery.Internal.P9K Dockery.Internal.P9K.IvO

/-- `2η = 141/250` (`η = 0.282`). -/
def cEta2' : IvO := frac 141 250

/-- `B₀ = 1 - 2ηθ`, `θ = e^ω/(1 + T)`, on the `ω`-cell `[w0, w1]/S`. -/
def B0of (w0 w1 : ℕ) : IvO := sub one (mul cEta2' (div (IvO.exp (some ⟨w0, w1⟩)) cT1))

/-- Data of one `λ`-cell (all scaled by `S`). -/
structure CD2 where
  /-- lower bound of `f(1-c)²/2` -/
  a : ℕ
  /-- lower bound of `d₀` -/
  d : ℕ
  /-- upper bound of `d₀` -/
  dh : ℕ
  /-- upper bound of `ωC̄²/(2A)` -/
  kk : ℕ
  /-- upper bound of `ωC̄²/(2A₁)` -/
  qq : ℕ
  /-- upper bound of `f(1-σ)²/2` -/
  beta : ℕ
  /-- upper bound of `H/2` -/
  hh : ℕ
  /-- upper bound of `v = (1+λ)ωJ₀/((1+s)B)` -/
  v : ℕ

/-- The cell computation on `ω`-data `d` and `λ ∈ lam` (with `2η = 141/250`). -/
def lamCell2 (d : OD) (lam : IvO) : Option CD2 :=
  let lam1 := add one lam
  let x := mul lam d.om
  let J0 := jInt 0 x d.om
  let J1 := jInt 1 x d.om
  let B := add d.s1 (mul x J0)
  let e := IvO.exp (mul d.r lam)
  let es := div e d.s1
  let H := mul es B
  let Dbar := mul es (add (add (mul d.b B) J0) (mul x J1))
  let D := mul d.om Dbar
  let f := add (div H (sq lam1)) (div (mul lam D) lam1)
  let sig := div D f
  let z := add (sub c545 (mul c04 lam)) (mul c035 d.s)
  let osig := adiff one sig
  let c := mul d.p osig
  let Cbar := div (mul d.b e) d.s1
  let A := mul (sub one z) Dbar
  let wC2 := mul d.om (sq Cbar)
  match divNat (mul f (sq (sub one c))) 2, mul z sig, div wC2 (mul (nat 2) A),
    sub A (mul (mul cEta2' d.er) Cbar), divNat (mul f (sq osig)) 2, divNat H 2,
    div (mul (mul lam1 d.om) J0) (mul d.s1 B) with
  | some a, some d0, some kk, some A1, some be, some hh, some v =>
    match div wC2 (mul (nat 2) (some A1)) with
    | some qq => if 0 < A1.lo then
        some ⟨a.lo, d0.lo, d0.hi, kk.hi, qq.hi, be.hi, hh.hi, v.hi⟩
      else none
    | none => none
  | _, _, _, _, _, _, _ => none

/-- All `λ`-cells, if every one passes its sign checks. -/
def allSome2 : List (Option CD2) → Option (List CD2)
  | [] => some []
  | none :: _ => none
  | some c :: l => (allSome2 l).map (c :: ·)

/-- Lower bound of `a·(d/(d+t))²` for one cell. -/
def gTerm2 (t : ℕ) (c : CD2) : ℕ :=
  if 0 < c.d then
    let q := c.d * S / (c.d + t)
    c.a * q / S * q / S
  else 0

/-- `∑ gTerm2` over a list of cells. -/
def gPos2 (t : ℕ) : List CD2 → ℕ
  | [] => 0
  | c :: l => gTerm2 t c + gPos2 t l

/-- `∑ beta` over a list of cells. -/
def betaSum : List CD2 → ℕ
  | [] => 0
  | c :: l => c.beta + betaSum l

/-- Maximum of the upper bounds `dh` of `d₀` over a list of cells (`0` if empty). -/
def dMax : List CD2 → ℕ
  | [] => 0
  | c :: l => max c.dh (dMax l)

/-- Maximum of `kk` over a list of cells (`0` for the empty list). -/
def kMax2 : List CD2 → ℕ
  | [] => 0
  | c :: l => max c.kk (kMax2 l)

/-- Sum of the `qq` of a list of cells. -/
def qSum2 : List CD2 → ℕ
  | [] => 0
  | c :: l => c.qq + qSum2 l

/-- The target `10⁻⁴`, rounded up. -/
def tgt : ℕ := cdiv S 10000

/-- The four corner checks (`δ = 0, 1/n` for the branches `ℓ₀` and `ℓ₁ + 2(1-L)B_*`) at
`p = P/S`, on the `j`-th of `n` cells with data `cj`; `sbeta = ∑_{i<j} beta_i`, `gain` the
first-order gain of `G` at `δ = 1/n`, `gq = (∑_{i<j} gTerm2)/n`, `ks` the suffix maximum of
`kk`, `t0` an upper bound of `2(1 - j/n)B_*`, `bl` a lower bound of `B_*`. -/
def cornerOK (n j : ℕ) (cj : CD2) (sbeta gain gq ks t0 bl P : ℕ) : Bool :=
  let pp := cdiv (P * P) S
  let gneg := cdiv (pp * sbeta) (S * n)
  let bj := cdiv (pp * cj.beta) S
  let xx := 3 * P + cj.v
  let ya := (2 * n + j) * P + j * cj.v
  let yb := (2 * n + j + 1) * P + (j + 1) * cj.v
  let la := cdiv (cj.hh * cdiv (ya * ya) (S * n * (n + j))) S
  let lb := cdiv (cj.hh * cdiv (yb * yb) (S * n * (n + j + 1))) S
  let psi := cdiv (cj.hh * cdiv (xx * xx) S) S
  let l1 := cdiv (psi * j) (n + j)
  let sx := bj + cdiv (psi * n * n) ((n + j) * (n + j))
  let lhs := tgt + ks + gneg
  let rhs := P + gq
  decide (lhs + la ≤ rhs) && decide (lhs + lb + cdiv bj n ≤ rhs + gain) &&
    decide (lhs + l1 + t0 ≤ rhs) &&
    decide (lhs + l1 + t0 + cdiv (sx - 2 * bl) n ≤ rhs + gain + (2 * bl - sx) / n)

/-- The gain of `G` on the `j`-th cell at `δ = 1/n` (units `S`). -/
def gainOf (n t gpos : ℕ) (cj : CD2) (pre : List CD2) : ℕ :=
  gTerm2 t cj / n + 2 * gpos * S / (n * (dMax pre + t)) / n

/-- The check of (3.3.13) for `L` in the `j`-th of `n` cells (`p ∈ [p1, p2]/S`,
`B_* ∈ [bl, bh]/S`). -/
def jCheck2 (p1 p2 bl bh n : ℕ) (cs : List CD2) (j : ℕ) : Bool :=
  match cs.drop j with
  | [] => false
  | cj :: rest =>
    let t := cdiv ((n - j) * S) n
    let pre := cs.take j
    let gpos := gPos2 t pre
    let ks := max cj.kk (kMax2 rest)
    let t0 := cdiv (2 * (n - j) * bh) n
    let gain := gainOf n t gpos cj pre
    let sb := betaSum pre
    cornerOK n j cj sb gain (gpos / n) ks t0 bl p1 &&
      cornerOK n j cj sb gain (gpos / n) ks t0 bl p2

/-- The check on `ω`-data `d` and `B₀`-interval `B0` with `n` uniform `λ`-cells. -/
def stripCore (d : OD) (B0 : IvO) (n : ℕ) : Bool :=
  match allSome2 ((List.range n).map (fun i => lamCell2 d (lamIv n i))), d.p, B0 with
  | some cs, some p, some b0 =>
    match div (sq d.mu) (mul (nat 2) B0) with
    | some bst0 =>
      match add (some bst0) (mul (sq (sub d.er one)) (some ⟨0, cdiv (qSum2 cs) n⟩)) with
      | some bst =>
        decide (0 < n) && decide (0 < b0.lo) &&
          (List.range n).all (jCheck2 p.lo p.hi bst0.lo bst.hi n cs)
      | none => false
    | none => false
  | _, _, _ => false

/-- The check on the `ω`-cell `[w0, w1]/S` with `n` uniform `λ`-cells. -/
def strip (w0 w1 n : ℕ) : Bool := stripCore (omegaData w0 w1) (B0of w0 w1) n

end Dockery.Internal.P9K2
