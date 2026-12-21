/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reduction to two endpoints

The last step of the composition estimate: the coefficient of `δ_k |h|²` remaining after the
density reserve is at least `p + G(L) - K(L) - ℓ(L, M) - 2MB_*` (`L = λ_k`, `M = M_k`), and
this is `≥ 10⁻⁴` for every `M ∈ [0, 1 - L]` once the endpoint condition holds (the joint paper's
(3.3.13), in the form `Δ = p + G - K - max{ℓ₀, ℓ₁ + 2(1 - L)B_*}` of its Appendix B.1).

* `ell H d p L M = H/(2(1+L)) · (d + p(1 - 2M))²/(1 - M)`, the cost `ℓ = -Î₁` (joint paper,
  (3.3.8)) with `H = H(L)`, `d = d(L)`. `ell_zero`, `ell_one_sub`: with `d = p + LV` the
  endpoint values are `ℓ₀ = H(2p + LV)²/(2(1+L))` and `ℓ₁ = HL(2p + V)²/(2(1+L))`, also at
  `L = 0`.
* `sq_div_convex_two`: the two-point inequality behind the convexity of a square divided by a
  positive affine function (Sedrakyan's form, with the degenerate denominator allowed).
* `convexOn_ell_add`: `M ↦ ℓ(L, M) + 2MB_*` is convex on `[0, 1 - L]` (for `L ∈ [0, 1]`; at
  `L = 0` the endpoint `M = 1` is the value `0`, the limit, by `x / 0 = 0`).
* `ell_add_le_max`, `reduction_abstract`: the bound at every `M` from the two endpoint values.
* Concrete layer: the coefficient functions (joint paper, (B.1), (3.3.5), (3.3.9), (3.3.10);
  `T = .65`, here with the reserve `η = .141`); `lemma41` is the interval statement at
  `η = .141` (the author-accepted input P9, the same shape as `Dockery.InputP9`), and
  `reduction_of_lemma41` derives from it the bound `p + G(L) - K(L) - ℓ(L, M) - 2MB_* ≥ 10⁻⁴`
  for all `ω ∈ [0, .56]`, `L ∈ [0, 1]`, `M ∈ [0, 1 - L]` (with `ωC̄²/(2A)` at any
  `λ ∈ [L, 1]` in place of the supremum `K(L)`), where `d(L) = (1 + L)(1 - 1/B)`
  (`dRate_eq`: `= p + LV`, with `V` of (3.3.8)).

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §3.3.3–§3.3.5 ((3.3.8)–(3.3.13),
  Lemma 3.3.3 and the concavity argument after it), Remark 3.5.3, Appendix B.1 and B.4
  (the interval verification at `η = 0.141`).
-/

public section

namespace Dockery.Internal.ALG5

open Set

/-! ### The abstract reduction -/

/-- The cost `ℓ(L, M) = H(L)/(2(1 + L)) · [d(L) + p(1 - 2M)]²/(1 - M)` (`-Î₁` of (3.3.8)). -/
@[expose] noncomputable def ell (H d p L M : ℝ) : ℝ :=
  H / (2 * (1 + L)) * ((d + p * (1 - 2 * M)) ^ 2 / (1 - M))

/-- `ℓ(L, 0) = ℓ₀ = H(2p + LV)²/(2(1 + L))` when `d = p + LV`. -/
theorem ell_zero (H p V L : ℝ) :
    ell H (p + L * V) p L 0 = H * (2 * p + L * V) ^ 2 / (2 * (1 + L)) := by
  simp only [ell, mul_zero, sub_zero, mul_one, div_one]
  ring

/-- `ℓ(L, 1 - L) = ℓ₁ = HL(2p + V)²/(2(1 + L))` when `d = p + LV`; also at `L = 0`, where
both sides are `0`. -/
theorem ell_one_sub (H p V L : ℝ) :
    ell H (p + L * V) p L (1 - L) = H * L * (2 * p + V) ^ 2 / (2 * (1 + L)) := by
  simp only [ell]
  have e : (p + L * V + p * (1 - 2 * (1 - L))) ^ 2 / (1 - (1 - L)) = L * (2 * p + V) ^ 2 := by
    rcases eq_or_ne L 0 with h | h
    · subst h; simp
    · rw [show 1 - (1 - L) = L by ring]
      field_simp
      ring
  rw [e]
  ring

/-- Two-point form of the convexity of `N²/u` (Sedrakyan): for `a, b ≥ 0`, `u, v ≥ 0` with
`N₁ = 0` if `u = 0` and `N₂ = 0` if `v = 0`,
`(aN₁ + bN₂)²/(au + bv) ≤ aN₁²/u + bN₂²/v`. -/
theorem sq_div_convex_two {a b u v N₁ N₂ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u)
    (hv : 0 ≤ v) (hu0 : u = 0 → N₁ = 0) (hv0 : v = 0 → N₂ = 0) :
    (a * N₁ + b * N₂) ^ 2 / (a * u + b * v) ≤ a * (N₁ ^ 2 / u) + b * (N₂ ^ 2 / v) := by
  have hR : 0 ≤ a * (N₁ ^ 2 / u) + b * (N₂ ^ 2 / v) := by positivity
  -- one-term case: `(bN)²/(bv) ≤ b N²/v`
  have one : ∀ {b v N : ℝ}, 0 ≤ b → 0 ≤ v → (v = 0 → N = 0) →
      (b * N) ^ 2 / (b * v) ≤ b * (N ^ 2 / v) := by
    intro b v N hb hv hv0
    rcases eq_or_lt_of_le hb with h | h
    · subst h; simp
    rcases eq_or_lt_of_le hv with h' | h'
    · subst h'; simp [hv0 rfl]
    · refine le_of_eq ?_
      field_simp
  rcases eq_or_lt_of_le hu with h | h
  · subst h
    rw [hu0 rfl]
    simpa using one hb hv hv0
  rcases eq_or_lt_of_le hv with h' | h'
  · subst h'
    rw [hv0 rfl]
    simpa using one ha hu hu0
  rcases eq_or_lt_of_le (add_nonneg (mul_nonneg ha hu) (mul_nonneg hb hv)) with hs | hs
  · rw [← hs, div_zero]; exact hR
  rw [div_le_iff₀ hs]
  have key : (a * (N₁ ^ 2 / u) + b * (N₂ ^ 2 / v)) * (a * u + b * v) - (a * N₁ + b * N₂) ^ 2 =
      a * b * (N₁ * v - N₂ * u) ^ 2 / (u * v) := by
    field_simp
    ring
  have : 0 ≤ a * b * (N₁ * v - N₂ * u) ^ 2 / (u * v) := by positivity
  linarith

/-- `M ↦ ℓ(L, M) + 2MB_*` is convex on `[0, 1 - L]`, for `H ≥ 0`, `L ∈ [0, 1]` and
`d = p + LV` (a square divided by a positive affine function is convex). -/
theorem convexOn_ell_add {H p V L B : ℝ} (hH : 0 ≤ H) (hL0 : 0 ≤ L) :
    ConvexOn ℝ (Icc 0 (1 - L)) fun M => ell H (p + L * V) p L M + 2 * M * B := by
  refine ⟨convex_Icc 0 (1 - L), ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  have hnum : ∀ M ∈ Icc (0 : ℝ) (1 - L), 1 - M = 0 → p + L * V + p * (1 - 2 * M) = 0 := by
    intro M hM h0
    have hM1 : M = 1 := by linarith
    have hL : L = 0 := by linarith [hM.2]
    subst hM1 hL
    ring
  have hc := sq_div_convex_two ha hb (by linarith [hx.2] : 0 ≤ 1 - x)
    (by linarith [hy.2] : 0 ≤ 1 - y) (hnum x hx) (hnum y hy)
  have e1 : a * (p + L * V + p * (1 - 2 * x)) + b * (p + L * V + p * (1 - 2 * y)) =
      p + L * V + p * (1 - 2 * (a * x + b * y)) := by
    linear_combination (p + L * V + p) * hab
  have e2 : a * (1 - x) + b * (1 - y) = 1 - (a * x + b * y) := by
    linear_combination hab
  rw [e1, e2] at hc
  have hk : 0 ≤ H / (2 * (1 + L)) := by positivity
  have := mul_le_mul_of_nonneg_left hc hk
  simp only [ell]
  nlinarith

/-- The convex cost is at most the larger endpoint value on `[0, 1 - L]`. -/
theorem ell_add_le_max {H p V L B M : ℝ} (hH : 0 ≤ H) (hL0 : 0 ≤ L) (hL1 : L ≤ 1)
    (hM : M ∈ Icc 0 (1 - L)) :
    ell H (p + L * V) p L M + 2 * M * B ≤
      max (H * (2 * p + L * V) ^ 2 / (2 * (1 + L)))
        (H * L * (2 * p + V) ^ 2 / (2 * (1 + L)) + 2 * (1 - L) * B) := by
  have h0 : (0 : ℝ) ∈ Icc 0 (1 - L) := ⟨le_rfl, by linarith⟩
  have h1 : 1 - L ∈ Icc 0 (1 - L) := ⟨by linarith, le_rfl⟩
  have hseg : M ∈ segment ℝ 0 (1 - L) := by
    rw [segment_eq_Icc (by linarith)]
    exact hM
  have := (convexOn_ell_add (p := p) (V := V) (B := B) hH hL0).le_on_segment h0 h1 hseg
  simp only [mul_zero, zero_mul, add_zero] at this
  rwa [ell_zero, ell_one_sub] at this

/-- **Reduction to two endpoints (abstract form).** If the endpoint condition holds at `L`, i.e.
`p + G - K - max{ℓ₀, ℓ₁ + 2(1 - L)B_*} ≥ 10⁻⁴`, then `p + G - K - ℓ(L, M) - 2MB_* ≥ 10⁻⁴` for
every `M ∈ [0, 1 - L]` (`d(L) = p + LV(L)`, `H(L) ≥ 0`). -/
theorem reduction_abstract {H p V L B G K : ℝ} (hH : 0 ≤ H) (hL0 : 0 ≤ L) (hL1 : L ≤ 1)
    (h410 : 1 / 10000 ≤ p + G - K - max (H * (2 * p + L * V) ^ 2 / (2 * (1 + L)))
      (H * L * (2 * p + V) ^ 2 / (2 * (1 + L)) + 2 * (1 - L) * B)) {M : ℝ}
    (hM : M ∈ Icc 0 (1 - L)) :
    1 / 10000 ≤ p + G - K - ell H (p + L * V) p L M - 2 * M * B := by
  have := ell_add_le_max (p := p) (V := V) (B := B) hH hL0 hL1 hM
  linarith

/-! ### The concrete coefficient functions (joint paper, (B.1), (3.3.5), (3.3.9), (3.3.10)) -/

/-- `T = .65`. -/
@[expose] noncomputable def cT : ℝ := 0.65
/-- `η = .141`. -/
@[expose] noncomputable def cη : ℝ := 0.141
/-- `s = T - ω`. -/
@[expose] noncomputable def sω (ω : ℝ) : ℝ := cT - ω
/-- `r = ω - log((1 + T)/(1 + s))`. -/
@[expose] noncomputable def rω (ω : ℝ) : ℝ := ω - Real.log ((1 + cT) / (1 + sω ω))
/-- `p = s/(1 + s)`. -/
@[expose] noncomputable def pω (ω : ℝ) : ℝ := sω ω / (1 + sω ω)
/-- `b = r/ω`, read as `T/(1 + T)` at `ω = 0`. -/
@[expose] noncomputable def bω (ω : ℝ) : ℝ := if ω = 0 then cT / (1 + cT) else rω ω / ω
/-- `θ = e^ω/(1 + T)`. -/
@[expose] noncomputable def θω (ω : ℝ) : ℝ := Real.exp ω / (1 + cT)
/-- `J_j(x) = ∫₀¹ v^j (s + ωv) e^{xv} dv`. -/
@[expose] noncomputable def Jj (j : ℕ) (ω x : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..1, v ^ j * (sω ω + ω * v) * Real.exp (x * v)
/-- `B = 1 + s + x J₀(x)`, `x = λω`. -/
@[expose] noncomputable def Bf (ω l : ℝ) : ℝ := 1 + sω ω + l * ω * Jj 0 ω (l * ω)
/-- `H = e^{rλ} B/(1 + s)`. -/
@[expose] noncomputable def Hf (ω l : ℝ) : ℝ := Real.exp (rω ω * l) * Bf ω l / (1 + sω ω)
/-- `D̄ = e^{rλ}(bB + J₀ + xJ₁)/(1 + s)`. -/
@[expose] noncomputable def Dbarf (ω l : ℝ) : ℝ := Real.exp (rω ω * l) / (1 + sω ω) *
  (bω ω * Bf ω l + Jj 0 ω (l * ω) + l * ω * Jj 1 ω (l * ω))
/-- `D = ωD̄`. -/
@[expose] noncomputable def Df (ω l : ℝ) : ℝ := ω * Dbarf ω l
/-- `f = H/(1 + λ)² + λD/(1 + λ)`. -/
@[expose] noncomputable def ff (ω l : ℝ) : ℝ := Hf ω l / (1 + l) ^ 2 + l * Df ω l / (1 + l)
/-- `V = p + (1 + λ)ωJ₀/((1 + s)B)`. -/
@[expose] noncomputable def Vf (ω l : ℝ) : ℝ :=
  pω ω + (1 + l) * ω * Jj 0 ω (l * ω) / ((1 + sω ω) * Bf ω l)
/-- `d = (1 + λ)(1 - 1/B)`. -/
@[expose] noncomputable def dRate (ω l : ℝ) : ℝ := (1 + l) * (1 - 1 / Bf ω l)
/-- `C̄ = b e^{rλ}/(1 + s)`. -/
@[expose] noncomputable def Cbarf (ω l : ℝ) : ℝ := bω ω * Real.exp (rω ω * l) / (1 + sω ω)
/-- `z = .545 - .4λ + .35s`. -/
@[expose] noncomputable def zf (ω l : ℝ) : ℝ := 0.545 - 0.4 * l + 0.35 * sω ω
/-- `σ = D/f`. -/
@[expose] noncomputable def σf (ω l : ℝ) : ℝ := Df ω l / ff ω l
/-- `d₀ = zσ`. -/
@[expose] noncomputable def d₀f (ω l : ℝ) : ℝ := zf ω l * σf ω l
/-- `c = p|1 - σ|`. -/
@[expose] noncomputable def cf (ω l : ℝ) : ℝ := pω ω * |1 - σf ω l|
/-- `G(L) = Î₂(L, M)` (joint paper, (3.3.9)). -/
@[expose] noncomputable def Gf (ω L : ℝ) : ℝ := (1 / 2) * ∫ l in (0 : ℝ)..L,
  ff ω l * ((1 - cf ω l) ^ 2 * d₀f ω l ^ 2 / (d₀f ω l + 1 - L) ^ 2 - cf ω l ^ 2)
/-- `A = (1 - z)D̄`. -/
@[expose] noncomputable def Af (ω l : ℝ) : ℝ := (1 - zf ω l) * Dbarf ω l
/-- `A₁ = A - 2ηe^r C̄`. -/
@[expose] noncomputable def A₁f (ω l : ℝ) : ℝ := Af ω l - 2 * cη * Real.exp (rω ω) * Cbarf ω l
/-- `B₀ = 1 - 2ηθ`. -/
@[expose] noncomputable def B₀f (ω : ℝ) : ℝ := 1 - 2 * cη * θω ω
/-- `μ = max{|p - (1 - e^{-r})/(1 + s)|, |p - (e^r - 1)/(1 + s)|}`. -/
@[expose] noncomputable def μf (ω : ℝ) : ℝ := max |pω ω - (1 - Real.exp (-rω ω)) / (1 + sω ω)|
  |pω ω - (Real.exp (rω ω) - 1) / (1 + sω ω)|
/-- `B_*` (joint paper, (3.3.10)). -/
@[expose] noncomputable def Bstf (ω : ℝ) : ℝ := μf ω ^ 2 / (2 * B₀f ω) +
  (Real.exp (rω ω) - 1) ^ 2 * ∫ l in (0 : ℝ)..1, ω * Cbarf ω l ^ 2 / (2 * A₁f ω l)
/-- `ℓ₀ = H(L)(2p + LV(L))²/(2(1 + L))`. -/
@[expose] noncomputable def ℓ₀f (ω L : ℝ) : ℝ :=
  Hf ω L * (2 * pω ω + L * Vf ω L) ^ 2 / (2 * (1 + L))
/-- `ℓ₁ = H(L)L(2p + V(L))²/(2(1 + L))`. -/
@[expose] noncomputable def ℓ₁f (ω L : ℝ) : ℝ :=
  Hf ω L * L * (2 * pω ω + Vf ω L) ^ 2 / (2 * (1 + L))

/-- **The interval statement at `η = .141`** (the author-accepted input P9; the joint paper's
Lemma 3.3.3 is the same statement at `η = 0.282`): `A₁, B₀ > 0` on `[0, .56] × [0, 1]`,
and the endpoint condition for all `0 ≤ L ≤ 1`, with `K(L) = sup_{L ≤ λ ≤ 1} ωC̄²/(2A)`
replaced by the requirement at every `λ ∈ [L, 1]`. Same statement as `Dockery.InputP9`. -/
@[expose] def lemma41 : Prop :=
  (∀ ω ∈ Icc (0 : ℝ) 0.56, ∀ l ∈ Icc (0 : ℝ) 1, 0 < A₁f ω l ∧ 0 < B₀f ω) ∧
    ∀ ω ∈ Icc (0 : ℝ) 0.56, ∀ L ∈ Icc (0 : ℝ) 1, ∀ l ∈ Icc L 1,
      1 / 10000 ≤ pω ω + Gf ω L - ω * Cbarf ω l ^ 2 / (2 * Af ω l) -
        max (ℓ₀f ω L) (ℓ₁f ω L + 2 * (1 - L) * Bstf ω)

theorem sω_pos {ω : ℝ} (hω : ω ∈ Icc (0 : ℝ) 0.56) : 0 < sω ω := by
  simp only [sω, cT]; norm_num; linarith [hω.2]

theorem Jj_zero_nonneg {ω x : ℝ} (hω : ω ∈ Icc (0 : ℝ) 0.56) : 0 ≤ Jj 0 ω x := by
  refine intervalIntegral.integral_nonneg zero_le_one fun v hv => ?_
  have := sω_pos hω
  have : 0 ≤ sω ω + ω * v := add_nonneg this.le (mul_nonneg hω.1 hv.1)
  positivity

theorem Bf_pos {ω l : ℝ} (hω : ω ∈ Icc (0 : ℝ) 0.56) (hl : 0 ≤ l) : 0 < Bf ω l := by
  have := sω_pos hω
  have := mul_nonneg (mul_nonneg hl hω.1) (Jj_zero_nonneg (x := l * ω) hω)
  simp only [Bf]
  linarith

theorem Hf_nonneg {ω l : ℝ} (hω : ω ∈ Icc (0 : ℝ) 0.56) (hl : 0 ≤ l) : 0 ≤ Hf ω l := by
  have := sω_pos hω
  have := Bf_pos hω hl
  simp only [Hf]
  positivity

/-- `d = (1 + λ)(1 - 1/B) = p + λV` (`V` of the joint paper's (3.3.8)). -/
theorem dRate_eq {ω l : ℝ} (hω : ω ∈ Icc (0 : ℝ) 0.56) (hl : 0 ≤ l) :
    dRate ω l = pω ω + l * Vf ω l := by
  have hs := sω_pos hω
  have hB := Bf_pos hω hl
  have hB' : Bf ω l = 1 + sω ω + l * ω * Jj 0 ω (l * ω) := rfl
  simp only [dRate, Vf, pω]
  field_simp
  rw [hB']
  ring

/-- **Reduction to two endpoints**, from `lemma41`: for `ω ∈ [0, .56]`,
`L ∈ [0, 1]`, `M ∈ [0, 1 - L]` and `λ ∈ [L, 1]`,
`p + G(L) - ωC̄(λ)²/(2A(λ)) - ℓ(L, M) - 2MB_* ≥ 10⁻⁴`, with `ℓ = -Î₁` and `d = p + λV`. -/
theorem reduction_of_lemma41 (h : lemma41) {ω L M l : ℝ} (hω : ω ∈ Icc (0 : ℝ) 0.56)
    (hL : L ∈ Icc (0 : ℝ) 1) (hM : M ∈ Icc 0 (1 - L)) (hl : l ∈ Icc L 1) :
    1 / 10000 ≤ pω ω + Gf ω L - ω * Cbarf ω l ^ 2 / (2 * Af ω l) -
      ell (Hf ω L) (dRate ω L) (pω ω) L M - 2 * M * Bstf ω := by
  rw [dRate_eq hω hL.1]
  exact reduction_abstract (Hf_nonneg hω hL.1) hL.1 hL.2 (h.2 ω hω L hL l hl) hM

end Dockery.Internal.ALG5
