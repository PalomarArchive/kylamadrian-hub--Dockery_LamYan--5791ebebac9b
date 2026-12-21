/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recovering the density term

Pointwise facts behind the density reserve and the weight terms of the composition estimate
(joint paper, §3.3.4, proof of Lemma 3.3.2, Claim 4).

* `exp_neg_mul_le_chord`, `tbar_bounds`: for `t̄ = ∑ w_i e^{-rτ_i}` (weights `w_i ≥ 0` summing to
  one, `τ_i ∈ [0, 1]`, `P = ∑ w_i τ_i`), the chord bound `t̄ ≤ 1 - (1 - e^{-r})P` and Jensen's
  inequality `t̄ ≥ e^{-rP}`.
* `kappa_bounds`: `(1 - e^{-r})P ≤ κ ≤ e^{rP} - 1 ≤ (e^r - 1)P` for `κ = 1/t̄ - 1`, `r ≥ 0`.
* `theta_mul_t_zero`: `θ t(0) = 1/(1 + s)`; `abs_sub_le_max_mul`, `abs_sub_le_mu`:
  `|pP - θ t(0) κ| ≤ μP` with `μ = max{|p - (1 - e^{-r})/(1+s)|, |p - (e^r - 1)/(1+s)|}`
  (`mu`).
* `reserve_density`: the density reserve `ηθ|W°|² ≤ ηθ|W_N|² + η e^r ∑ θγ_i|W_i|²` (Jensen for
  `SW = ∑ γ_i U_i W_i`, written for finitely many weights; `t(0) ≤ t̄` and `1/t̄ ≤ e^r`).
* `cost_WN`, `cost_Wl`: the two completed squares, with costs `μ²P²/(2B₀)|h|²` and
  `(e^r - 1)² P² ωC̄²/(2A₁)|h|²` (using `X ≤ 1`); `bStar`, `cost_sum_eq`: their sum is
  `B_* P²` with `B_*` of the joint paper's (3.3.10).

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §3.3.2 ((3.3.5)), §3.3.3 ((3.3.10)) and §3.3.4
  (proof of Lemma 3.3.2, Claim 4).
-/

public section

namespace Dockery.Internal.ALG5

open Finset Real

/-! ### The chord and Jensen bounds -/

/-- The chord bound: `e^{-rτ} ≤ 1 - (1 - e^{-r})τ` for `τ ∈ [0, 1]`. -/
theorem exp_neg_mul_le_chord (r : ℝ) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    exp (-r * τ) ≤ 1 - (1 - exp (-r)) * τ := by
  have := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (-r)) (by linarith : (0 : ℝ) ≤ 1 - τ)
    h0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one] at this
  calc exp (-r * τ) = exp (τ * -r) := by ring_nf
    _ ≤ 1 - τ + τ * exp (-r) := this
    _ = 1 - (1 - exp (-r)) * τ := by ring

/-- `t̄ = ∑ w_i e^{-rτ_i}` (masses `w_i = m*_i/U_N`) satisfies the Jensen bound
`e^{-rP} ≤ t̄` and the chord bound `t̄ ≤ 1 - (1 - e^{-r})P`, `P = ∑ w_i τ_i`. -/
theorem tbar_bounds {ι : Type*} (S : Finset ι) (w τ : ι → ℝ) (r : ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hw1 : ∑ i ∈ S, w i = 1) (hτ : ∀ i ∈ S, 0 ≤ τ i ∧ τ i ≤ 1) :
    exp (-r * ∑ i ∈ S, w i * τ i) ≤ ∑ i ∈ S, w i * exp (-r * τ i) ∧
      ∑ i ∈ S, w i * exp (-r * τ i) ≤ 1 - (1 - exp (-r)) * ∑ i ∈ S, w i * τ i := by
  constructor
  · have := convexOn_exp.map_sum_le (t := S) (w := w) (p := fun i => -r * τ i) hw hw1
      (fun i _ => Set.mem_univ _)
    simp only [smul_eq_mul] at this
    calc exp (-r * ∑ i ∈ S, w i * τ i) = exp (∑ i ∈ S, w i * (-r * τ i)) := by
          rw [mul_sum]; congr 1; exact sum_congr rfl fun i _ => by ring
      _ ≤ _ := this
  · calc ∑ i ∈ S, w i * exp (-r * τ i) ≤ ∑ i ∈ S, w i * (1 - (1 - exp (-r)) * τ i) :=
          sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
            (exp_neg_mul_le_chord r (hτ i hi).1 (hτ i hi).2) (hw i hi)
      _ = ∑ i ∈ S, w i - (1 - exp (-r)) * ∑ i ∈ S, w i * τ i := by
          rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
      _ = _ := by rw [hw1]

/-- `(1 - e^{-r})P ≤ κ ≤ e^{rP} - 1 ≤ (e^r - 1)P` for `κ = 1/t̄ - 1`, from the two
bounds on `t̄`, `r ≥ 0` and `P ∈ [0, 1]`. -/
theorem kappa_bounds {r P tb : ℝ} (hr : 0 ≤ r) (hP0 : 0 ≤ P) (hP1 : P ≤ 1)
    (hlow : exp (-r * P) ≤ tb) (hup : tb ≤ 1 - (1 - exp (-r)) * P) :
    (1 - exp (-r)) * P ≤ 1 / tb - 1 ∧ 1 / tb - 1 ≤ exp (r * P) - 1 ∧
      exp (r * P) - 1 ≤ (exp r - 1) * P := by
  have htb : 0 < tb := (exp_pos _).trans_le hlow
  have he : exp (-r) ≤ 1 := exp_le_one_iff.2 (by linarith)
  have hu0 : 0 ≤ (1 - exp (-r)) * P := mul_nonneg (by linarith) hP0
  refine ⟨?_, ?_, ?_⟩
  · rw [le_sub_iff_add_le, le_div_iff₀ htb]
    have : tb * (1 + (1 - exp (-r)) * P) ≤ (1 - (1 - exp (-r)) * P) * (1 + (1 - exp (-r)) * P) :=
      mul_le_mul_of_nonneg_right hup (by linarith)
    nlinarith
  · have h2 : 1 / tb ≤ exp (r * P) := by
      rw [div_le_iff₀ htb]
      calc (1 : ℝ) = exp (r * P) * exp (-r * P) := by
            rw [← exp_add, show r * P + -r * P = 0 by ring, exp_zero]
        _ ≤ exp (r * P) * tb := mul_le_mul_of_nonneg_left hlow (exp_pos _).le
    linarith
  · have := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ r) (by linarith : (0 : ℝ) ≤ 1 - P)
      hP0 (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one] at this
    rw [mul_comm r P]
    linarith

/-! ### The coefficient `μ` -/

/-- `θ t(0) = 1/(1 + s)` for `θ = e^r/(1 + s)` and `t(λ) = e^{-r(1-λ)}`. -/
theorem theta_mul_t_zero (r s : ℝ) : exp r / (1 + s) * exp (-r * (1 - 0)) = 1 / (1 + s) := by
  rw [sub_zero, mul_one, div_mul_eq_mul_div, ← exp_add, add_neg_cancel, exp_zero]

/-- If `aP ≤ κ ≤ bP` with `P ≥ 0` and `1 + s > 0`, then
`|pP - κ/(1+s)| ≤ max{|p - a/(1+s)|, |p - b/(1+s)|} P`. -/
theorem abs_sub_le_max_mul {p P κ a b s : ℝ} (hs : 0 < 1 + s) (hP : 0 ≤ P) (ha : a * P ≤ κ)
    (hb : κ ≤ b * P) :
    |p * P - κ / (1 + s)| ≤ max |p - a / (1 + s)| |p - b / (1 + s)| * P := by
  have h1 : a * P / (1 + s) ≤ κ / (1 + s) := div_le_div_of_nonneg_right ha hs.le
  have h2 : κ / (1 + s) ≤ b * P / (1 + s) := div_le_div_of_nonneg_right hb hs.le
  have e1 : p * P - a * P / (1 + s) = (p - a / (1 + s)) * P := by ring
  have e2 : p * P - b * P / (1 + s) = (p - b / (1 + s)) * P := by ring
  have m1 : (p - a / (1 + s)) * P ≤ max |p - a / (1 + s)| |p - b / (1 + s)| * P :=
    mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_max_left _ _)) hP
  have m2 : -(max |p - a / (1 + s)| |p - b / (1 + s)| * P) ≤ (p - b / (1 + s)) * P := by
    rw [← neg_mul]
    exact mul_le_mul_of_nonneg_right
      (neg_le.1 ((neg_le_abs _).trans (le_max_right _ _))) hP
  rw [abs_le]
  constructor <;> linarith

/-- The coefficient `μ = max{|p - (1 - e^{-r})/(1+s)|, |p - (e^r - 1)/(1+s)|}` (cf. `μ₀`,
(3.3.10)). -/
@[expose] noncomputable def mu (p r s : ℝ) : ℝ :=
  max |p - (1 - exp (-r)) / (1 + s)| |p - (exp r - 1) / (1 + s)|

/-- **The weight coefficient.** `|pP - θ t(0) κ| ≤ μ P`, with `θ = e^r/(1+s)`, `t(0) = e^{-r}`,
given `(1 - e^{-r})P ≤ κ ≤ (e^r - 1)P`. -/
theorem abs_sub_le_mu {p P κ r s : ℝ} (hs : 0 < 1 + s) (hP : 0 ≤ P)
    (hlow : (1 - exp (-r)) * P ≤ κ) (hup : κ ≤ (exp r - 1) * P) :
    |p * P - exp r / (1 + s) * exp (-r * (1 - 0)) * κ| ≤ mu p r s * P := by
  rw [theta_mul_t_zero, one_div_mul_eq_div]
  exact abs_sub_le_max_mul hs hP hlow hup

/-! ### The density reserve and the two completed squares -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Jensen's inequality for the weighted mean `W°`, for finitely many weights: with
`t̄ = ∑ γ_i > 0` and `W° = t̄⁻¹ ∑ γ_i W_i`, `|W°|² ≤ t̄⁻¹ ∑ γ_i |W_i|²`. -/
theorem norm_sq_wmean_le {ι : Type*} (S : Finset ι) (γ : ι → ℝ) (W : ι → E)
    (hγ : ∀ i ∈ S, 0 ≤ γ i) (htb : 0 < ∑ i ∈ S, γ i) :
    ‖(∑ i ∈ S, γ i)⁻¹ • ∑ i ∈ S, γ i • W i‖ ^ 2 ≤
      (∑ i ∈ S, γ i)⁻¹ * ∑ i ∈ S, γ i * ‖W i‖ ^ 2 := by
  set tb := ∑ i ∈ S, γ i
  have hn : ‖∑ i ∈ S, γ i • W i‖ ≤ ∑ i ∈ S, γ i * ‖W i‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun i hi => ?_))
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hγ i hi)]
  have hcs : (∑ i ∈ S, γ i * ‖W i‖) ^ 2 ≤ tb * ∑ i ∈ S, γ i * ‖W i‖ ^ 2 :=
    sum_sq_le_sum_mul_sum_of_sq_le_mul S hγ
      (fun i hi => mul_nonneg (hγ i hi) (sq_nonneg _)) (fun i _ => le_of_eq (by ring))
  have hsq : ‖∑ i ∈ S, γ i • W i‖ ^ 2 ≤ tb * ∑ i ∈ S, γ i * ‖W i‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans hcs
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 htb), mul_pow]
  calc tb⁻¹ ^ 2 * ‖∑ i ∈ S, γ i • W i‖ ^ 2 ≤ tb⁻¹ ^ 2 * (tb * ∑ i ∈ S, γ i * ‖W i‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = tb⁻¹ * ∑ i ∈ S, γ i * ‖W i‖ ^ 2 := by field_simp

/-- **The density reserve.** For weights `γ_i ≥ 0` with `t̄ = ∑ γ_i`, a
distinguished index `N` (the term `t(0) W_N` of `W°`; `γ_N ≤ t̄` automatically) and
`1/t̄ ≤ e^r`: `ηθ|W°|² ≤ ηθ|W_N|² + η e^r θ ∑_{i ≠ N} γ_i |W_i|²` (`ηθ ≥ 0`). -/
theorem reserve_density {ι : Type*} [DecidableEq ι] (S : Finset ι) (γ : ι → ℝ) (W : ι → E)
    {N : ι} (hN : N ∈ S) {η θ r : ℝ} (hηθ : 0 ≤ η * θ) (hγ : ∀ i ∈ S, 0 ≤ γ i)
    (htb : 0 < ∑ i ∈ S, γ i) (hr : (∑ i ∈ S, γ i)⁻¹ ≤ exp r) :
    η * θ * ‖(∑ i ∈ S, γ i)⁻¹ • ∑ i ∈ S, γ i • W i‖ ^ 2 ≤
      η * θ * ‖W N‖ ^ 2 + η * exp r * θ * ∑ i ∈ S.erase N, γ i * ‖W i‖ ^ 2 := by
  set tb := ∑ i ∈ S, γ i
  have h1 := norm_sq_wmean_le S γ W hγ htb
  have hsplit : ∑ i ∈ S, γ i * ‖W i‖ ^ 2 =
      γ N * ‖W N‖ ^ 2 + ∑ i ∈ S.erase N, γ i * ‖W i‖ ^ 2 := (add_sum_erase S _ hN).symm
  rw [hsplit] at h1
  have hNle : γ N ≤ tb := single_le_sum hγ hN
  have hA : tb⁻¹ * (γ N * ‖W N‖ ^ 2) ≤ ‖W N‖ ^ 2 := by
    rw [← mul_assoc]
    have : tb⁻¹ * γ N ≤ 1 := by rw [inv_mul_le_iff₀ htb]; linarith
    nlinarith [sq_nonneg ‖W N‖]
  have hB : tb⁻¹ * ∑ i ∈ S.erase N, γ i * ‖W i‖ ^ 2 ≤
      exp r * ∑ i ∈ S.erase N, γ i * ‖W i‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hr
      (sum_nonneg fun i hi => mul_nonneg (hγ i (mem_of_mem_erase hi)) (sq_nonneg _))
  rw [mul_add] at h1
  calc η * θ * ‖tb⁻¹ • ∑ i ∈ S, γ i • W i‖ ^ 2
      ≤ η * θ * (‖W N‖ ^ 2 + exp r * ∑ i ∈ S.erase N, γ i * ‖W i‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hηθ
    _ = _ := by ring

/-- Completing a square: `a|W|² + b h·W ≥ -(b²/(4a))|h|²` for `a > 0`. -/
theorem sq_complete {a : ℝ} (ha : 0 < a) (b : ℝ) (h W : E) :
    -(b ^ 2 / (4 * a) * ‖h‖ ^ 2) ≤ a * ‖W‖ ^ 2 + b * inner ℝ h W := by
  have e : a * ‖W‖ ^ 2 + b * inner ℝ h W + b ^ 2 / (4 * a) * ‖h‖ ^ 2 =
      ‖a • W + (b / 2) • h‖ ^ 2 / a := by
    rw [@norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
      real_inner_comm W h, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs,
      sq_abs]
    simp only [starRingEnd_apply, star_trivial]
    field_simp
    ring
  have : 0 ≤ ‖a • W + (b / 2) • h‖ ^ 2 / a := by positivity
  linarith

/-- Completing the square at `W_N`: with `B₀ = 1 - 2ηθ > 0` and
`|β| ≤ μP` (`β = pP - θ t(0) κ`), `(1/2 - ηθ)|W|² + β h·W ≥ -(μ²P²/(2B₀))|h|²`. -/
theorem cost_WN {η θ β μ P : ℝ} (hB0 : 0 < 1 - 2 * η * θ) (hβ : |β| ≤ μ * P) (h W : E) :
    -(μ ^ 2 * P ^ 2 / (2 * (1 - 2 * η * θ)) * ‖h‖ ^ 2) ≤
      (1 / 2 - η * θ) * ‖W‖ ^ 2 + β * inner ℝ h W := by
  have ha : 0 < 1 / 2 - η * θ := by linarith
  have h1 := sq_complete ha β h W
  have hsq : β ^ 2 ≤ (μ * P) ^ 2 := by
    rw [← sq_abs β]
    exact pow_le_pow_left₀ (abs_nonneg _) hβ 2
  have e : 4 * (1 / 2 - η * θ) = 2 * (1 - 2 * η * θ) := by ring
  rw [e] at h1
  have : β ^ 2 / (2 * (1 - 2 * η * θ)) * ‖h‖ ^ 2 ≤
      μ ^ 2 * P ^ 2 / (2 * (1 - 2 * η * θ)) * ‖h‖ ^ 2 := by
    rw [← mul_pow]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsq (by positivity))
      (sq_nonneg _)
  linarith

/-- Completing the square at `W_λ`: with `C = ωC̄`, the coefficient
`ωAX/2 - η e^r C X` of `|W_λ|²` equals `ωXA₁/2`, `A₁ = A - 2η e^r C̄ > 0`; for `ω ≥ 0`,
`0 ≤ X ≤ 1` and `0 ≤ κ ≤ (e^r - 1)P` the cost of the linear term `-CXκ h·W_λ` is at most
`(e^r - 1)² P² ωC̄²/(2A₁) |h|²`. -/
theorem cost_Wl {ω A Cb X κ η r P : ℝ} (hω : 0 ≤ ω) (hA1 : 0 < A - 2 * η * exp r * Cb)
    (hX0 : 0 ≤ X) (hX1 : X ≤ 1) (hκ0 : 0 ≤ κ) (hκ : κ ≤ (exp r - 1) * P) (h W : E) :
    -((exp r - 1) ^ 2 * P ^ 2 * (ω * Cb ^ 2 / (2 * (A - 2 * η * exp r * Cb))) * ‖h‖ ^ 2) ≤
      (ω * A * X / 2 - η * exp r * (ω * Cb) * X) * ‖W‖ ^ 2 -
        ω * Cb * X * κ * inner ℝ h W := by
  have h1 := sq_complete (by linarith : 0 < (A - 2 * η * exp r * Cb) / 2) (-(Cb * κ)) h W
  have hk : 0 ≤ ω * X := mul_nonneg hω hX0
  have h2 := mul_le_mul_of_nonneg_left h1 hk
  have hk2 : X * κ ^ 2 ≤ ((exp r - 1) * P) ^ 2 := by
    have : κ ^ 2 ≤ ((exp r - 1) * P) ^ 2 := pow_le_pow_left₀ hκ0 hκ 2
    nlinarith [sq_nonneg κ]
  have hg : 0 ≤ ω * Cb ^ 2 / (2 * (A - 2 * η * exp r * Cb)) * ‖h‖ ^ 2 := by positivity
  have h3 := mul_le_mul_of_nonneg_right hk2 hg
  have e1 : ω * X * -((-(Cb * κ)) ^ 2 / (4 * ((A - 2 * η * exp r * Cb) / 2)) * ‖h‖ ^ 2) =
      -(X * κ ^ 2 * (ω * Cb ^ 2 / (2 * (A - 2 * η * exp r * Cb)) * ‖h‖ ^ 2)) := by ring
  have e2 : ω * X * ((A - 2 * η * exp r * Cb) / 2 * ‖W‖ ^ 2 + -(Cb * κ) * inner ℝ h W) =
      (ω * A * X / 2 - η * exp r * (ω * Cb) * X) * ‖W‖ ^ 2 -
        ω * Cb * X * κ * inner ℝ h W := by ring
  rw [e1, e2] at h2
  have e3 : ((exp r - 1) * P) ^ 2 * (ω * Cb ^ 2 / (2 * (A - 2 * η * exp r * Cb)) * ‖h‖ ^ 2) =
      (exp r - 1) ^ 2 * P ^ 2 * (ω * Cb ^ 2 / (2 * (A - 2 * η * exp r * Cb))) * ‖h‖ ^ 2 := by
    ring
  linarith

/-- `B_* = μ²/(2B₀) + (e^r - 1)² ∫₀¹ ωC̄²/(2A₁) dλ` (joint paper, (3.3.10)), with the integral `I`
given. -/
@[expose] noncomputable def bStar (μ B₀ r I : ℝ) : ℝ := μ ^ 2 / (2 * B₀) + (exp r - 1) ^ 2 * I

/-- The two costs add up to `B_* P² |h|²` once the `W_λ` cost density is integrated
(`∫₀¹ (e^r - 1)² P² g = (e^r - 1)² P² I`). -/
theorem cost_sum_eq (μ B₀ r I P a : ℝ) :
    μ ^ 2 * P ^ 2 / (2 * B₀) * a + (exp r - 1) ^ 2 * P ^ 2 * I * a =
      bStar μ B₀ r I * P ^ 2 * a := by
  simp only [bStar]
  ring

end Dockery.Internal.ALG5
