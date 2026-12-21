/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dividing the gradient estimate

Pointwise and finite-sum facts behind the gain from the diagonal and faster members and the
weight terms of the composition estimate (joint paper, §3.3.3–§3.3.4, proof of Lemma 3.3.2,
Claims 2 and 3; the joint paper writes `d̂`, `ĉ` for `d₀`, `c`).

* `phi c d₀ y = d₀ - (d₀ + c y)² / (d₀ + y)` (the function `Φ`), `phiDeriv c d₀ y =
  -c² + (1 - c)² d₀² / (d₀ + y)²` (its derivative `Φ'`). With Lean's `x / 0 = 0` the convention
  `Φ = 0` at `d₀ = 0` is automatic (`phi_zero_zero`), and so is the convention in `G` that
  the fraction is zero at `d₀ = 0` (`phiDeriv_zero_left`).
* `phi_eq`: `Φ(y) = -c² y + (1 - c)² d₀ y / (d₀ + y)`; `hasDerivAt_phi`; `phi_concaveOn`.
* `phi_mul_sq_le`, `half_mul_phi_le`: `(f/2)[y a² - 2c y a b + d₀ (a - b)²] ≥ (f/2) Φ(y) b²`;
  `three_terms_ge`: the three terms of the integral `I₂` of the joint paper's (3.3.7) (fraction `z`
  of the `D` square) bound this bracket from above, with `a = |q_λ|`, `b = |h|`, `W_λ = q_λ - h`.
* `phi_sub_ge`: the increment of `Φ` from `P_{k-1}` to `P_k ≤ 1 - λ_k` is at least
  `δ_k Φ'(1 - λ_k)`; `sum_le_phi`: the telescoped pointwise bound.
* `sum_delta_gIntegral_le`: integrating the telescoped bound gives `∑_k δ_k G(λ_k)` with `G = Î₂`
  of the joint paper's (3.3.9) (`gIntegral`).
* `sq_completion_omitted`: the square completion of the part proportional to the omitted mass.
* `one_sub_massRatio_eq`, `sum_cell_cumMass`: the two mass-fraction identities of Claim 3,
  `sum_cost_le`: the cost bound `∑_k δ_k K(λ_k)` (`K = -Î₃`, (3.3.10)), over cells.

Indices: species are indexed from `0` (Lean `i` = joint paper `i + 1`); the joint paper's `k ≥ 2` is
`k + 1` with `k ≥ 0`. The cells of the step functions are `(λ_{i+1}, λ_i]`, the last one with
`λ_{N+1} = 0`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §3.3.2 (step functions, (3.3.3), (3.3.7)), §3.3.3
  ((3.3.9), (3.3.10)), §3.3.4 (proof of Lemma 3.3.2, Claims 2 and 3).
-/

public section

namespace Dockery.Internal.ALG5

open Finset MeasureTheory Set

/-! ### The function `Φ` -/

/-- `Φ(y) = d₀ - (d₀ + c y)² / (d₀ + y)` (joint paper, Lemma 3.3.2, Claim 2). -/
@[expose] noncomputable def phi (c d₀ y : ℝ) : ℝ := d₀ - (d₀ + c * y) ^ 2 / (d₀ + y)

/-- `Φ'(y) = -c² + (1 - c)² d₀² / (d₀ + y)²` (the integrand of `G = Î₂`, (3.3.9), at `y = 1 - L`).
-/
@[expose] noncomputable def phiDeriv (c d₀ y : ℝ) : ℝ :=
  -c ^ 2 + (1 - c) ^ 2 * d₀ ^ 2 / (d₀ + y) ^ 2

/-- The convention `Φ = 0` at `d₀ = 0` is automatic. -/
theorem phi_zero_zero (c : ℝ) : phi c 0 0 = 0 := by simp [phi]

/-- At `d₀ = 0`, `Φ(y) = -c² y`. -/
theorem phi_zero_left (c y : ℝ) : phi c 0 y = -c ^ 2 * y := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp [phi]
  · simp only [phi, zero_add]
    field_simp
    ring

/-- At `d₀ = 0` the fraction in `G` is zero, so `Φ' = -c²`. -/
theorem phiDeriv_zero_left (c y : ℝ) : phiDeriv c 0 y = -c ^ 2 := by simp [phiDeriv]

/-- `Φ(0) = 0`. -/
theorem phi_at_zero (c d₀ : ℝ) : phi c d₀ 0 = 0 := by
  rcases eq_or_ne d₀ 0 with rfl | hd
  · exact phi_zero_zero c
  · simp only [phi, mul_zero, add_zero]
    field_simp
    ring

/-- The second form of `Φ`: `Φ(y) = -c² y + (1 - c)² d₀ y / (d₀ + y)` for `d₀, y ≥ 0`. -/
theorem phi_eq {c d₀ y : ℝ} (hd : 0 ≤ d₀) (hy : 0 ≤ y) :
    phi c d₀ y = -c ^ 2 * y + (1 - c) ^ 2 * d₀ * y / (d₀ + y) := by
  rcases eq_or_lt_of_le (add_nonneg hd hy) with h | h
  · have hd0 : d₀ = 0 := by linarith
    have hy0 : y = 0 := by linarith
    subst hd0 hy0
    simp [phi]
  · simp only [phi]
    field_simp
    ring

/-- Secant slopes of `Φ`: `Φ(x') - Φ(x) = (x' - x)(-c² + (1-c)² d₀²/((d₀+x)(d₀+x')))`. -/
theorem phi_sub_eq {c d₀ x x' : ℝ} (hx : 0 < d₀ + x) (hx' : 0 < d₀ + x') :
    phi c d₀ x' - phi c d₀ x =
      (x' - x) * (-c ^ 2 + (1 - c) ^ 2 * d₀ ^ 2 / ((d₀ + x) * (d₀ + x'))) := by
  simp only [phi]
  field_simp
  ring

/-- `Φ` has derivative `Φ'` where `d₀ + y ≠ 0`. -/
theorem hasDerivAt_phi {c d₀ y : ℝ} (hy : d₀ + y ≠ 0) :
    HasDerivAt (phi c d₀) (phiDeriv c d₀ y) y := by
  have h0 : HasDerivAt (fun y => d₀ + c * y) c y := by
    simpa using ((hasDerivAt_id y).const_mul c).const_add d₀
  have h1 := h0.pow 2
  have h2 : HasDerivAt (fun y => d₀ + y) 1 y := by
    simpa using (hasDerivAt_id y).const_add d₀
  have h := HasDerivAt.const_sub d₀ (HasDerivAt.div h1 h2 hy)
  refine HasDerivAt.congr_deriv h ?_
  simp only [phiDeriv, Pi.pow_apply]
  field_simp
  ring

/-- The increment bound for the concave `Φ`: for `0 ≤ x ≤ x' ≤ Y` and `d₀ ≥ 0`,
`Φ(x') - Φ(x) ≥ (x' - x) Φ'(Y)`. -/
theorem phi_sub_ge {c d₀ x x' Y : ℝ} (hd : 0 ≤ d₀) (hx : 0 ≤ x) (hxx : x ≤ x') (hY : x' ≤ Y) :
    (x' - x) * phiDeriv c d₀ Y ≤ phi c d₀ x' - phi c d₀ x := by
  rcases eq_or_lt_of_le hd with h | h
  · subst h
    rw [phi_zero_left, phi_zero_left, phiDeriv_zero_left]
    ring_nf
    rfl
  · rw [phi_sub_eq (by linarith) (by linarith), phiDeriv]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have hc : 0 ≤ (1 - c) ^ 2 * d₀ ^ 2 := by positivity
    have : (d₀ + x) * (d₀ + x') ≤ (d₀ + Y) ^ 2 := by
      rw [sq]
      exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    have := div_le_div_of_nonneg_left hc (mul_pos (by linarith) (by linarith)) this
    linarith

/-- `Φ` is concave on `[0, ∞)` for `d₀ ≥ 0`. -/
theorem phi_concaveOn {c d₀ : ℝ} (hd : 0 ≤ d₀) : ConcaveOn ℝ (Ici 0) (phi c d₀) := by
  refine ⟨convex_Ici 0, ?_⟩
  -- two-point inequality, reduced to the ordered case
  have key : ∀ x y : ℝ, 0 ≤ x → x ≤ y → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      a * phi c d₀ x + b * phi c d₀ y ≤ phi c d₀ (a * x + b * y) := by
    intro x y hx hxy a b ha hb hab
    set z := a * x + b * y with hz
    have hxz : x ≤ z := by nlinarith
    have hzy : z ≤ y := by nlinarith
    -- Φ(z) - Φ(x) ≥ (z - x) Φ'(z) and Φ(y) - Φ(z) ≤ (y - z) Φ'(z)
    have h1 := phi_sub_ge (c := c) hd hx hxz le_rfl
    have h2 : phi c d₀ y - phi c d₀ z ≤ (y - z) * phiDeriv c d₀ z := by
      rcases eq_or_lt_of_le hd with h | h
      · subst h
        rw [phi_zero_left, phi_zero_left, phiDeriv_zero_left]
        ring_nf
        rfl
      · rw [phi_sub_eq (by linarith) (by linarith), phiDeriv]
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        have hc : 0 ≤ (1 - c) ^ 2 * d₀ ^ 2 := by positivity
        have : (d₀ + z) ^ 2 ≤ (d₀ + z) * (d₀ + y) := by
          rw [sq]
          exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        have := div_le_div_of_nonneg_left hc (pow_pos (by linarith) 2) this
        linarith
    have e1 : z - x = b * (y - x) := by rw [hz]; linear_combination x * hab
    have e2 : y - z = a * (y - x) := by rw [hz]; linear_combination (-y) * hab
    rw [e1] at h1
    rw [e2] at h2
    have : a * (phi c d₀ z - phi c d₀ x) ≥ b * (phi c d₀ y - phi c d₀ z) := by
      calc b * (phi c d₀ y - phi c d₀ z) ≤ b * (a * (y - x) * phiDeriv c d₀ z) :=
            mul_le_mul_of_nonneg_left h2 hb
        _ = a * (b * (y - x) * phiDeriv c d₀ z) := by ring
        _ ≤ a * (phi c d₀ z - phi c d₀ x) := mul_le_mul_of_nonneg_left h1 ha
    have hz' : phi c d₀ z = (a + b) * phi c d₀ z := by rw [hab, one_mul]
    nlinarith
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  rcases le_total x y with h | h
  · exact key x y hx h a b ha hb hab
  · have := key y x hy h b a hb ha (by linarith)
    rw [add_comm (b * y)] at this
    linarith

/-- The completed square behind the lower bound by `Φ`:
`Φ(y) b² ≤ y a² - 2 c y a b + d₀ (a - b)²` for `y, d₀ ≥ 0`. -/
theorem phi_mul_sq_le {c d₀ y : ℝ} (hd : 0 ≤ d₀) (hy : 0 ≤ y) (a b : ℝ) :
    phi c d₀ y * b ^ 2 ≤ y * a ^ 2 - 2 * c * y * a * b + d₀ * (a - b) ^ 2 := by
  rcases eq_or_lt_of_le (add_nonneg hd hy) with h | h
  · have hd0 : d₀ = 0 := by linarith
    have hy0 : y = 0 := by linarith
    subst hd0 hy0
    simp [phi]
  · have e : y * a ^ 2 - 2 * c * y * a * b + d₀ * (a - b) ^ 2 - phi c d₀ y * b ^ 2 =
        ((d₀ + y) * a - (d₀ + c * y) * b) ^ 2 / (d₀ + y) := by
      simp only [phi]
      field_simp
      ring
    have : 0 ≤ ((d₀ + y) * a - (d₀ + c * y) * b) ^ 2 / (d₀ + y) := by positivity
    linarith

/-- `(f/2)[y|q|² - 2cy|q||h| + d₀(|q| - |h|)²] ≥ (f/2) Φ(y) |h|²` (`f ≥ 0`). -/
theorem half_mul_phi_le {f c d₀ y : ℝ} (hf : 0 ≤ f) (hd : 0 ≤ d₀) (hy : 0 ≤ y) (a b : ℝ) :
    f / 2 * phi c d₀ y * b ^ 2 ≤
      f / 2 * (y * a ^ 2 - 2 * c * y * a * b + d₀ * (a - b) ^ 2) := by
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (phi_mul_sq_le hd hy a b) (by positivity)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The three terms of the integral `I₂` (joint paper, (3.3.7); fraction `z` of the `D` square,
`W_λ = q_λ - h`, `y = P_λ`) bound the bracket above, with `σ = D/f`,
`d₀ = zσ`, `c = p|1 - σ|`. -/
theorem three_terms_ge {f D z p y : ℝ} (hf : 0 < f) (hD : 0 ≤ D) (hz : 0 ≤ z) (hp : 0 ≤ p)
    (hy : 0 ≤ y) (q h : E) :
    f / 2 * (y * ‖q‖ ^ 2 - 2 * (p * |1 - D / f|) * y * ‖q‖ * ‖h‖ +
        z * (D / f) * (‖q‖ - ‖h‖) ^ 2) ≤
      f / 2 * y * ‖q‖ ^ 2 + p * (D - f) * y * inner ℝ h q + z * D / 2 * ‖q - h‖ ^ 2 := by
  have hfc : f * |1 - D / f| = |D - f| := by
    have e : f * (1 - D / f) = f - D := by field_simp
    rw [abs_sub_comm D f, ← e, abs_mul, abs_of_pos hf]
  have hin : -(‖h‖ * ‖q‖) ≤ inner ℝ h q := by
    have := abs_real_inner_le_norm h q
    linarith [neg_abs_le (inner ℝ h q)]
  have hlin : -(p * |D - f| * y * (‖h‖ * ‖q‖)) ≤ p * (D - f) * y * inner ℝ h q := by
    have h1 : -(p * |D - f| * y) * |inner ℝ h q| ≤ p * (D - f) * y * inner ℝ h q := by
      have := neg_abs_le (p * (D - f) * y * inner ℝ h q)
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hp, abs_of_nonneg hy] at this
      linarith
    have h2 : p * |D - f| * y * |inner ℝ h q| ≤ p * |D - f| * y * (‖h‖ * ‖q‖) :=
      mul_le_mul_of_nonneg_left (abs_real_inner_le_norm h q) (by positivity)
    linarith
  have hsq : (‖q‖ - ‖h‖) ^ 2 ≤ ‖q - h‖ ^ 2 := by
    have := abs_norm_sub_norm_le q h
    rw [← sq_abs (‖q‖ - ‖h‖)]
    exact pow_le_pow_left₀ (abs_nonneg _) this 2
  have hzD : f / 2 * (z * (D / f)) = z * D / 2 := by field_simp
  have hzD' : z * D / 2 * (‖q‖ - ‖h‖) ^ 2 ≤ z * D / 2 * ‖q - h‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  have hcf : f / 2 * (2 * (p * |1 - D / f|) * y * ‖q‖ * ‖h‖) =
      p * |D - f| * y * (‖h‖ * ‖q‖) := by
    rw [← hfc]; ring
  have e : f / 2 * (y * ‖q‖ ^ 2 - 2 * (p * |1 - D / f|) * y * ‖q‖ * ‖h‖ +
        z * (D / f) * (‖q‖ - ‖h‖) ^ 2) =
      f / 2 * y * ‖q‖ ^ 2 - f / 2 * (2 * (p * |1 - D / f|) * y * ‖q‖ * ‖h‖) +
        f / 2 * (z * (D / f)) * (‖q‖ - ‖h‖) ^ 2 := by ring
  rw [e, hcf, hzD]
  linarith

/-! ### Telescoping over the increments -/

/-- The telescoped pointwise bound: with `P_0 = 0` (the joint paper's `P_1 = 0`), increments
`0 ≤ P_k ≤ P_{k+1} ≤ 1 - λ_{k+1}`, `Φ(P_i) ≥ ∑_{k < i} δ_{k+1} Φ'(1 - λ_{k+1})`,
`δ_{k+1} = P_{k+1} - P_k`. -/
theorem sum_le_phi {c d₀ : ℝ} (hd : 0 ≤ d₀) {P lam : ℕ → ℝ} (hP0 : P 0 = 0) {i : ℕ}
    (hmono : ∀ k < i, P k ≤ P (k + 1)) (hle : ∀ k < i, P (k + 1) ≤ 1 - lam (k + 1)) :
    ∑ k ∈ range i, (P (k + 1) - P k) * phiDeriv c d₀ (1 - lam (k + 1)) ≤ phi c d₀ (P i) := by
  induction i with
  | zero => simp [hP0, phi_at_zero]
  | succ n ih =>
    have hnn : ∀ j ≤ n, 0 ≤ P j := by
      intro j hj
      induction j with
      | zero => rw [hP0]
      | succ j ihj => exact (ihj (by omega)).trans (hmono j (by omega))
    rw [sum_range_succ]
    have h1 := ih (fun k hk => hmono k (by omega)) (fun k hk => hle k (by omega))
    have h2 := phi_sub_ge (c := c) hd (hnn n le_rfl) (hmono n (by omega)) (hle n (by omega))
    linarith

/-- The pointwise bound in indicator form: on the cell of `λ` (`λ ≤ λ_{k+1}` exactly for
`k < i`), the increments entering `P_λ = P_i` are those with `0 < λ ≤ λ_{k+1}`. -/
theorem sum_ite_le_phi {c d₀ : ℝ} (hd : 0 ≤ d₀) {P lam : ℕ → ℝ} (hP0 : P 0 = 0) {n i : ℕ}
    (hi : i ≤ n) (hmono : ∀ k < n, P k ≤ P (k + 1))
    (hle : ∀ k < n, P (k + 1) ≤ 1 - lam (k + 1)) {l : ℝ}
    (hcell : ∀ k < n, (l ≤ lam (k + 1) ↔ k < i)) :
    ∑ k ∈ range n, (if l ≤ lam (k + 1) then
      (P (k + 1) - P k) * phiDeriv c d₀ (1 - lam (k + 1)) else 0) ≤ phi c d₀ (P i) := by
  have e : ∑ k ∈ range n, (if l ≤ lam (k + 1) then
      (P (k + 1) - P k) * phiDeriv c d₀ (1 - lam (k + 1)) else 0) =
      ∑ k ∈ range i, (P (k + 1) - P k) * phiDeriv c d₀ (1 - lam (k + 1)) := by
    rw [← sum_range_add_sum_Ico _ hi]
    have h2 : ∑ k ∈ Ico i n, (if l ≤ lam (k + 1) then
        (P (k + 1) - P k) * phiDeriv c d₀ (1 - lam (k + 1)) else 0) = 0 := by
      refine sum_eq_zero fun k hk => ?_
      rw [Finset.mem_Ico] at hk
      have hn : ¬ l ≤ lam (k + 1) := by rw [hcell k hk.2]; omega
      simp only [hn, ↓reduceIte]
    rw [h2, add_zero]
    refine sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    simp only [(hcell k (by omega)).2 hk, ↓reduceIte]
  rw [e]
  exact sum_le_phi hd hP0 (fun k hk => hmono k (by omega)) (fun k hk => hle k (by omega))

/-- Integrating a sum of truncated integrands: if `φ(λ) ≥ ∑_k 1_{λ ≤ L_k} δ_k ψ_k(λ)` on
`(0, 1]` with `L_k ∈ [0, 1]`, then `∫₀¹ φ ≥ ∑_k δ_k ∫₀^{L_k} ψ_k`. -/
theorem sum_mul_integral_le {n : ℕ} {L δ : ℕ → ℝ} {φ : ℝ → ℝ} {ψ : ℕ → ℝ → ℝ}
    (hL : ∀ k < n, L k ∈ Icc (0 : ℝ) 1) (hφ : IntervalIntegrable φ volume 0 1)
    (hψ : ∀ k < n, IntervalIntegrable (ψ k) volume 0 (L k))
    (hpt : ∀ l ∈ Ioc (0 : ℝ) 1,
      ∑ k ∈ range n, (if l ≤ L k then δ k * ψ k l else 0) ≤ φ l) :
    ∑ k ∈ range n, δ k * ∫ l in (0 : ℝ)..L k, ψ k l ≤ ∫ l in (0 : ℝ)..1, φ l := by
  -- the truncated integrands as indicators
  set g : ℕ → ℝ → ℝ := fun k => (Iic (L k)).indicator (fun l => δ k * ψ k l) with hg
  have hgk : ∀ k l, g k l = if l ≤ L k then δ k * ψ k l else 0 := by
    intro k l
    simp [hg, indicator_apply]
  have hcap : ∀ k < n, Ioc (0 : ℝ) 1 ∩ Iic (L k) = Ioc 0 (L k) := by
    intro k hk
    ext x
    simp only [mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.trans (hL k hk).2⟩, h2⟩
  have hgint : ∀ k ∈ range n, Integrable (g k) (volume.restrict (Ioc 0 1)) := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [hg, integrable_indicator_iff measurableSet_Iic, IntegrableOn,
      Measure.restrict_restrict measurableSet_Iic, inter_comm, hcap k hk]
    have := ((intervalIntegrable_iff_integrableOn_Ioc_of_le (hL k hk).1).1 (hψ k hk))
    exact this.const_mul (δ k)
  have hgval : ∀ k < n, ∫ l in Ioc (0 : ℝ) 1, g k l = δ k * ∫ l in (0 : ℝ)..L k, ψ k l := by
    intro k hk
    rw [hg, setIntegral_indicator measurableSet_Iic, hcap k hk,
      intervalIntegral.integral_of_le (hL k hk).1, integral_const_mul]
  rw [intervalIntegral.integral_of_le zero_le_one]
  calc ∑ k ∈ range n, δ k * ∫ l in (0 : ℝ)..L k, ψ k l
      = ∑ k ∈ range n, ∫ l in Ioc (0 : ℝ) 1, g k l :=
        sum_congr rfl fun k hk => (hgval k (Finset.mem_range.1 hk)).symm
    _ = ∫ l in Ioc (0 : ℝ) 1, ∑ k ∈ range n, g k l := (integral_finsetSum _ hgint).symm
    _ ≤ ∫ l in Ioc (0 : ℝ) 1, φ l := by
        refine setIntegral_mono_on (integrable_finsetSum _ hgint)
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hφ)
          measurableSet_Ioc fun l hl => ?_
        simp only [hgk]
        exact hpt l hl

/-- `G(L) = ½ ∫₀^L f[(1 - c)² d₀²/(d₀ + 1 - L)² - c²] dλ` (`Î₂` of the joint paper's (3.3.9)), for
coefficient functions `f, c, d₀` of `λ` (the fraction is zero at `d₀ = 0`, by `x / 0 = 0`). -/
@[expose] noncomputable def gIntegral (f c d₀ : ℝ → ℝ) (L : ℝ) : ℝ :=
  1 / 2 * ∫ l in (0 : ℝ)..L, f l * ((1 - c l) ^ 2 * d₀ l ^ 2 / (d₀ l + 1 - L) ^ 2 - c l ^ 2)

/-- The integrand of `G` is `f Φ'(1 - L)`. -/
theorem integrand_eq_phiDeriv (f c d₀ L : ℝ) :
    f * ((1 - c) ^ 2 * d₀ ^ 2 / (d₀ + 1 - L) ^ 2 - c ^ 2) = f * phiDeriv c d₀ (1 - L) := by
  rw [phiDeriv, add_sub_assoc]
  ring

/-- **The gain `G`.** Integrating the telescoped bound over `λ ∈ (0, 1]`:
`∫₀¹ (f/2) Φ_λ(P_λ) dλ ≥ ∑_{k} δ_k G(λ_k)`. Here `Pl` is the step function `P_λ`, given on each
`λ ∈ (0, 1]` by an index `i ≤ n` with `P_λ = P_i` and `λ ≤ λ_{k+1} ↔ k < i` (that is,
`i = max{j : λ_j ≥ λ}`), and `δ_{k+1} = P_{k+1} - P_k`. -/
theorem sum_delta_gIntegral_le {n : ℕ} {lam P : ℕ → ℝ} {f c d₀ Pl : ℝ → ℝ}
    (hf : ∀ l ∈ Ioc (0 : ℝ) 1, 0 ≤ f l) (hd : ∀ l ∈ Ioc (0 : ℝ) 1, 0 ≤ d₀ l)
    (hlam : ∀ k < n, lam (k + 1) ∈ Icc (0 : ℝ) 1) (hP0 : P 0 = 0)
    (hmono : ∀ k < n, P k ≤ P (k + 1)) (hle : ∀ k < n, P (k + 1) ≤ 1 - lam (k + 1))
    (hstep : ∀ l ∈ Ioc (0 : ℝ) 1, ∃ i ≤ n, Pl l = P i ∧ ∀ k < n, (l ≤ lam (k + 1) ↔ k < i))
    (hint : IntervalIntegrable (fun l => f l / 2 * phi (c l) (d₀ l) (Pl l)) volume 0 1)
    (hintk : ∀ k < n, IntervalIntegrable
      (fun l => f l * ((1 - c l) ^ 2 * d₀ l ^ 2 / (d₀ l + 1 - lam (k + 1)) ^ 2 - c l ^ 2))
      volume 0 (lam (k + 1))) :
    ∑ k ∈ range n, (P (k + 1) - P k) * gIntegral f c d₀ (lam (k + 1)) ≤
      ∫ l in (0 : ℝ)..1, f l / 2 * phi (c l) (d₀ l) (Pl l) := by
  have h := sum_mul_integral_le (n := n) (L := fun k => lam (k + 1))
    (δ := fun k => (P (k + 1) - P k) / 2)
    (ψ := fun k l => f l * ((1 - c l) ^ 2 * d₀ l ^ 2 / (d₀ l + 1 - lam (k + 1)) ^ 2 - c l ^ 2))
    hlam hint hintk ?_
  · calc ∑ k ∈ range n, (P (k + 1) - P k) * gIntegral f c d₀ (lam (k + 1))
        = _ := sum_congr rfl fun k _ => by rw [gIntegral]; ring
      _ ≤ _ := h
  · intro l hl
    obtain ⟨i, hi, hPl, hcell⟩ := hstep l hl
    have hb := sum_ite_le_phi (c := c l) (hd l hl) hP0 hi hmono hle hcell
    rw [hPl]
    have e : ∑ k ∈ range n, (if l ≤ lam (k + 1) then (P (k + 1) - P k) / 2 *
        (f l * ((1 - c l) ^ 2 * d₀ l ^ 2 / (d₀ l + 1 - lam (k + 1)) ^ 2 - c l ^ 2)) else 0) =
        f l / 2 * ∑ k ∈ range n, (if l ≤ lam (k + 1) then
          (P (k + 1) - P k) * phiDeriv (c l) (d₀ l) (1 - lam (k + 1)) else 0) := by
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      split_ifs
      · rw [integrand_eq_phiDeriv]; ring
      · ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hb (by linarith [hf l hl])

/-! ### The part proportional to the omitted mass -/

/-- Completing the square of `ωA(1 - X)|W_λ|²/2` with `C(1 - X) h·W_λ`,
`C = ωC̄`, costs at most `(1 - X) ω C̄²/(2A) |h|²` (zero at `ω = 0`). -/
theorem sq_completion_omitted {ω A Cb X : ℝ} (hω : 0 ≤ ω) (hA : 0 < A) (hX : X ≤ 1)
    (h W : E) :
    -((1 - X) * (ω * Cb ^ 2 / (2 * A)) * ‖h‖ ^ 2) ≤
      (1 - X) * (ω * A * ‖W‖ ^ 2 / 2 + ω * Cb * inner ℝ h W) := by
  have e : (1 - X) * (ω * A * ‖W‖ ^ 2 / 2 + ω * Cb * inner ℝ h W) +
      (1 - X) * (ω * Cb ^ 2 / (2 * A)) * ‖h‖ ^ 2 =
      (1 - X) * ω / (2 * A) * ‖A • W + Cb • h‖ ^ 2 := by
    rw [@norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
      real_inner_comm W h, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs,
      sq_abs]
    simp only [starRingEnd_apply, star_trivial]
    field_simp
  have : 0 ≤ (1 - X) * ω / (2 * A) * ‖A • W + Cb • h‖ ^ 2 := by
    have : 0 ≤ 1 - X := by linarith
    positivity
  linarith

/-- The partial sum `U_i = ∑_{j ≤ i} m_j` (joint paper, (3.1.3)). -/
@[expose] noncomputable def cumMass (m : ℕ → ℝ) (i : ℕ) : ℝ := ∑ j ∈ range (i + 1), m j

/-- `P_i = ∑_{j ≤ i} (1 - λ_j) m_j / U_i` (joint paper, (3.2.7)). -/
@[expose] noncomputable def meanTau (lam m : ℕ → ℝ) (i : ℕ) : ℝ :=
  (∑ j ∈ range (i + 1), (1 - lam j) * m j) / cumMass m i

theorem cumMass_pos {m : ℕ → ℝ} {i : ℕ} (hm : ∀ j ≤ i, 0 < m j) : 0 < cumMass m i :=
  sum_pos (fun j hj => hm j (by simp at hj; omega)) nonempty_range_add_one

/-- First mass-fraction identity (joint paper, Lemma 3.3.2, Claim 3): on the cell of index `i`,
`X = U_i/U_n` and `1 - X = ∑_{k : λ_k < λ} α_k U(λ)/U_{k-1}`, i.e.
`1 - U_i/U_n = ∑_{i ≤ k < n} α_{k+1} U_i/U_k` with `α_{k+1} = m_{k+1}/U_{k+1}`. -/
theorem one_sub_massRatio_eq {m : ℕ → ℝ} {n : ℕ} (hm : ∀ j ≤ n, 0 < m j) {i : ℕ}
    (hi : i ≤ n) :
    1 - cumMass m i / cumMass m n =
      ∑ k ∈ Ico i n, m (k + 1) / cumMass m (k + 1) * cumMass m i / cumMass m k := by
  induction n, hi using Nat.le_induction with
  | base => simp [div_self (cumMass_pos hm).ne']
  | succ n hin ih =>
    rw [sum_Ico_succ_top hin, ← ih (fun j hj => hm j (by omega))]
    have hU := cumMass_pos (m := m) (i := n) fun j hj => hm j (by omega)
    have hU1 := cumMass_pos hm
    have hs : cumMass m (n + 1) = cumMass m n + m (n + 1) := sum_range_succ m (n + 1)
    rw [hs] at hU1 ⊢
    field_simp
    ring

/-- Second mass-fraction identity (Claim 3), over cells: with `λ_0 = 1` this is
`∫_{λ_{k+1}}^1 U(λ)/U_k dλ = R_k - λ_{k+1}` (the joint paper's `1 - P_{k-1} - λ_k`),
`R_k = 1 - P_k`. -/
theorem sum_cell_cumMass {lam m : ℕ → ℝ} {k : ℕ} (hm : ∀ j ≤ k, 0 < m j) :
    ∑ i ∈ range (k + 1), (lam i - lam (i + 1)) * cumMass m i / cumMass m k =
      (1 - meanTau lam m k) - lam (k + 1) := by
  have hU := cumMass_pos hm
  have abel : ∀ k : ℕ, ∑ i ∈ range (k + 1), (lam i - lam (i + 1)) * cumMass m i =
      ∑ j ∈ range (k + 1), (lam j - lam (k + 1)) * m j := by
    intro k
    induction k with
    | zero => simp [cumMass]
    | succ k ih =>
      rw [sum_range_succ, ih, sum_range_succ (fun j => (lam j - lam (k + 1 + 1)) * m j),
        cumMass]
      have : ∑ j ∈ range (k + 1), (lam j - lam (k + 1 + 1)) * m j =
          ∑ j ∈ range (k + 1), (lam j - lam (k + 1)) * m j +
            (lam (k + 1) - lam (k + 1 + 1)) * ∑ j ∈ range (k + 1), m j := by
        rw [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun j _ => by ring
      rw [this, sum_range_succ m (k + 1)]
      ring
  have h1 : 1 - meanTau lam m k = (∑ j ∈ range (k + 1), lam j * m j) / cumMass m k := by
    rw [meanTau, eq_div_iff hU.ne', sub_mul, div_mul_cancel₀ _ hU.ne', one_mul, cumMass,
      ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  have h2 : ∑ j ∈ range (k + 1), (lam j - lam (k + 1)) * m j =
      ∑ j ∈ range (k + 1), lam j * m j - lam (k + 1) * cumMass m k := by
    rw [cumMass, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [← sum_div, abel k, h2, h1, sub_div, mul_div_assoc, div_self hU.ne', mul_one]

/-- `δ_{k+1} = P_{k+1} - P_k = α_{k+1}(R_k - λ_{k+1})` (joint paper, proof after (3.3.2)). -/
theorem meanTau_succ_sub {lam m : ℕ → ℝ} {k : ℕ} (hm : ∀ j ≤ k + 1, 0 < m j) :
    meanTau lam m (k + 1) - meanTau lam m k =
      m (k + 1) / cumMass m (k + 1) * ((1 - meanTau lam m k) - lam (k + 1)) := by
  have hU := cumMass_pos (m := m) (i := k) fun j hj => hm j (by omega)
  have hU1 := cumMass_pos hm
  have hs : cumMass m (k + 1) = cumMass m k + m (k + 1) := sum_range_succ m (k + 1)
  simp only [meanTau]
  rw [sum_range_succ, hs]
  rw [hs] at hU1
  field_simp
  ring

/-- **Cost of the omitted-mass square, over cells.** Let `I_i` be the integral of
the cost density `g = ωC̄²/(2A)` over the cell `(λ_{i+1}, λ_i]` (`i ≤ n`), on which
`1 - X = 1 - U_i/U_n`, and suppose `I_i ≤ K_{k+1}(λ_i - λ_{i+1})` for `i ≤ k < n`
(`g ≤ K(λ_{k+1})` on `[λ_{k+1}, 1]`). Then `∑_i (1 - U_i/U_n) I_i ≤ ∑_k δ_{k+1} K_{k+1}`. -/
theorem sum_cost_le {lam m I K : ℕ → ℝ} {n : ℕ} (hm : ∀ j ≤ n, 0 < m j)
    (hI : ∀ k < n, ∀ i ≤ k, I i ≤ K (k + 1) * (lam i - lam (i + 1))) :
    ∑ i ∈ range (n + 1), (1 - cumMass m i / cumMass m n) * I i ≤
      ∑ k ∈ range n, (meanTau lam m (k + 1) - meanTau lam m k) * K (k + 1) := by
  have hpos : ∀ k < n, 0 ≤ m (k + 1) / cumMass m (k + 1) / cumMass m k := fun k hk =>
    div_nonneg (div_nonneg (hm _ (by omega)).le
      (cumMass_pos fun j hj => hm j (by omega)).le)
      (cumMass_pos fun j hj => hm j (by omega)).le
  calc ∑ i ∈ range (n + 1), (1 - cumMass m i / cumMass m n) * I i
      = ∑ i ∈ range (n + 1), ∑ k ∈ Ico i n,
          m (k + 1) / cumMass m (k + 1) / cumMass m k * (cumMass m i * I i) := by
        refine sum_congr rfl fun i hi => ?_
        rw [one_sub_massRatio_eq hm (by simp at hi; omega), sum_mul]
        exact sum_congr rfl fun k _ => by ring
    _ = ∑ k ∈ range n, ∑ i ∈ range (k + 1),
          m (k + 1) / cumMass m (k + 1) / cumMass m k * (cumMass m i * I i) := by
        refine sum_comm' fun i k => ?_
        simp only [Finset.mem_range, Finset.mem_Ico]
        omega
    _ ≤ ∑ k ∈ range n, ∑ i ∈ range (k + 1),
          m (k + 1) / cumMass m (k + 1) / cumMass m k *
            (cumMass m i * (K (k + 1) * (lam i - lam (i + 1)))) := by
        refine sum_le_sum fun k hk => sum_le_sum fun i hi => ?_
        rw [Finset.mem_range] at hk hi
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hI k hk i (by omega))
          (cumMass_pos fun j hj => hm j (by omega)).le) (hpos k hk)
    _ = ∑ k ∈ range n, (meanTau lam m (k + 1) - meanTau lam m k) * K (k + 1) := by
        refine sum_congr rfl fun k hk => ?_
        rw [Finset.mem_range] at hk
        rw [meanTau_succ_sub (fun j hj => hm j (by omega)),
          ← sum_cell_cumMass (lam := lam) (fun j hj => hm j (by omega)), mul_sum, sum_mul]
        refine sum_congr rfl fun i _ => by ring

end Dockery.Internal.ALG5
