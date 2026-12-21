/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Moments of an exponentially tilted finite distribution

Finite distribution facts for the exponential mixture of rates (joint paper, §4.1, and the
proof of Lemma 4.5.2). For a finite family of nonnegative weights `v_i` and rates `k_i` (the rate
excesses `k_i = d_i/d₁ - 1 ∈ [0, q]`, written `ρ_i` in the joint paper) put
`U(s) = ∑_i e^{-s k_i} v_i`. The mean `M` and variance `V` of `k` under the probabilities
`e^{-s k_i} v_i / U` satisfy `M = -∂_s log U`, `V = -∂_s M`, `∂_s V = -E[(k - M)³]`, and the
size-biased mean `K = M + V/M = E k² / E k` is nonincreasing in `s`.

* `wMean_mem`, `wVar_nonneg`, `wVar_le`: for nonnegative weights `w` with positive total and
  `0 ≤ k_i ≤ q`: `0 ≤ M ≤ q`, `0 ≤ V ≤ M (q - M)` (from `k_i² ≤ q k_i`; joint paper, (4.5.3)).
* `tiltZ S k v n s = ∑_i e^{-s k_i} v_i k_i^n`, `tiltU = tiltZ · · · 0`, `tiltMean = Z₁/U`,
  `tiltVar`, `tiltCentral3`, `tiltK = Z₂/Z₁`.
* `hasDerivAt_log_tiltU`, `hasDerivAt_tiltMean`, `hasDerivAt_tiltVar`: the three derivative
  identities; `hasDerivAt_tiltK`, `tiltK_deriv_nonpos`: `K_s ≤ 0`; `tiltK_eq`: `K = M + V/M`;
  `tiltMean_le_tiltK`, `tiltK_le`: `M ≤ K ≤ q`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §4.1 (Definition 4.1.1, Lemma 4.1.1), (4.5.3) and
  the proof of Lemma 4.5.2.
-/

public section

namespace Dockery.Internal.ALG2

open Finset Real

variable {ι : Type*}

/-! ### Weighted mean and variance -/

/-- For nonnegative weights with positive total and `0 ≤ k_i ≤ q`, the mean
`M = ∑ w k / ∑ w` lies in `[0, q]`. -/
theorem wMean_mem {S : Finset ι} {w k : ι → ℝ} {q : ℝ} (hw : ∀ i ∈ S, 0 ≤ w i)
    (hW : 0 < ∑ i ∈ S, w i) (hk0 : ∀ i ∈ S, 0 ≤ k i) (hkq : ∀ i ∈ S, k i ≤ q) :
    0 ≤ (∑ i ∈ S, w i * k i) / ∑ i ∈ S, w i ∧ (∑ i ∈ S, w i * k i) / ∑ i ∈ S, w i ≤ q := by
  refine ⟨div_nonneg (sum_nonneg fun i hi => mul_nonneg (hw i hi) (hk0 i hi)) hW.le, ?_⟩
  rw [div_le_iff₀ hW, mul_sum]
  exact sum_le_sum fun i hi => by
    rw [mul_comm q]; exact mul_le_mul_of_nonneg_left (hkq i hi) (hw i hi)

/-- The variance numerator: `∑ w (k - M)² = ∑ w k² - M² ∑ w` for `M = ∑ w k / ∑ w`. -/
theorem sum_mul_sub_wMean_sq {S : Finset ι} {w k : ι → ℝ} (hW : ∑ i ∈ S, w i ≠ 0) :
    ∑ i ∈ S, w i * (k i - (∑ j ∈ S, w j * k j) / ∑ j ∈ S, w j) ^ 2 =
      ∑ i ∈ S, w i * k i ^ 2 -
        ((∑ j ∈ S, w j * k j) / ∑ j ∈ S, w j) ^ 2 * ∑ i ∈ S, w i := by
  set M := (∑ j ∈ S, w j * k j) / ∑ j ∈ S, w j with hM
  have h1 : ∑ i ∈ S, w i * k i = M * ∑ i ∈ S, w i := by rw [hM, div_mul_cancel₀ _ hW]
  have hexp : ∑ i ∈ S, w i * (k i - M) ^ 2 =
      ∑ i ∈ S, w i * k i ^ 2 - 2 * M * ∑ i ∈ S, w i * k i + M ^ 2 * ∑ i ∈ S, w i := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [hexp, h1]
  ring

/-- The variance is nonnegative. -/
theorem wVar_nonneg {S : Finset ι} {w : ι → ℝ} (k : ι → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i)
    (hW : 0 < ∑ i ∈ S, w i) :
    0 ≤ (∑ i ∈ S, w i * (k i - (∑ j ∈ S, w j * k j) / ∑ j ∈ S, w j) ^ 2) / ∑ i ∈ S, w i :=
  div_nonneg (sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)) hW.le

/-- `V ≤ M (q - M)`, by `k_i² ≤ q k_i`. -/
theorem wVar_le {S : Finset ι} {w k : ι → ℝ} {q : ℝ} (hw : ∀ i ∈ S, 0 ≤ w i)
    (hW : 0 < ∑ i ∈ S, w i) (hk0 : ∀ i ∈ S, 0 ≤ k i) (hkq : ∀ i ∈ S, k i ≤ q) :
    (∑ i ∈ S, w i * (k i - (∑ j ∈ S, w j * k j) / ∑ j ∈ S, w j) ^ 2) / ∑ i ∈ S, w i ≤
      ((∑ j ∈ S, w j * k j) / ∑ j ∈ S, w j) * (q - (∑ j ∈ S, w j * k j) / ∑ j ∈ S, w j) := by
  rw [sum_mul_sub_wMean_sq hW.ne']
  set M := (∑ j ∈ S, w j * k j) / ∑ j ∈ S, w j with hM
  have h1 : ∑ i ∈ S, w i * k i = M * ∑ i ∈ S, w i := by rw [hM, div_mul_cancel₀ _ hW.ne']
  have h2 : ∑ i ∈ S, w i * k i ^ 2 ≤ q * ∑ i ∈ S, w i * k i := by
    rw [mul_sum]
    exact sum_le_sum fun i hi => by
      have := mul_le_mul_of_nonneg_left (hkq i hi) (mul_nonneg (hw i hi) (hk0 i hi))
      nlinarith
  rw [div_le_iff₀ hW]
  rw [h1] at h2
  have h3 : M * (q - M) * ∑ i ∈ S, w i = q * (M * ∑ i ∈ S, w i) - M ^ 2 * ∑ i ∈ S, w i := by
    ring
  linarith

/-! ### The exponentially tilted family -/

/-- `Z_n(s) = ∑_i e^{-s k_i} v_i k_i^n`. -/
@[expose] noncomputable def tiltZ (S : Finset ι) (k v : ι → ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  ∑ i ∈ S, exp (-s * k i) * v i * k i ^ n

/-- `U(s) = ∑_i e^{-s k_i} v_i`. -/
@[expose] noncomputable def tiltU (S : Finset ι) (k v : ι → ℝ) (s : ℝ) : ℝ :=
  ∑ i ∈ S, exp (-s * k i) * v i

/-- The mean `M(s)` of `k` under the probabilities `e^{-s k_i} v_i / U`. -/
@[expose] noncomputable def tiltMean (S : Finset ι) (k v : ι → ℝ) (s : ℝ) : ℝ :=
  tiltZ S k v 1 s / tiltU S k v s

/-- The variance `V(s)` of `k` under the probabilities `e^{-s k_i} v_i / U`. -/
@[expose] noncomputable def tiltVar (S : Finset ι) (k v : ι → ℝ) (s : ℝ) : ℝ :=
  (∑ i ∈ S, exp (-s * k i) * v i * (k i - tiltMean S k v s) ^ 2) / tiltU S k v s

/-- The third central moment `E[(k - M)³]`. -/
@[expose] noncomputable def tiltCentral3 (S : Finset ι) (k v : ι → ℝ) (s : ℝ) : ℝ :=
  (∑ i ∈ S, exp (-s * k i) * v i * (k i - tiltMean S k v s) ^ 3) / tiltU S k v s

/-- The size-biased mean `K = E k² / E k = Z₂ / Z₁`. -/
@[expose] noncomputable def tiltK (S : Finset ι) (k v : ι → ℝ) (s : ℝ) : ℝ :=
  tiltZ S k v 2 s / tiltZ S k v 1 s

theorem tiltZ_zero (S : Finset ι) (k v : ι → ℝ) (s : ℝ) : tiltZ S k v 0 s = tiltU S k v s := by
  simp [tiltZ, tiltU]

/-- `∂_s Z_n = -Z_{n+1}`. -/
theorem hasDerivAt_tiltZ (S : Finset ι) (k v : ι → ℝ) (n : ℕ) (s : ℝ) :
    HasDerivAt (fun s => tiltZ S k v n s) (-tiltZ S k v (n + 1) s) s := by
  have h : ∀ i ∈ S, HasDerivAt (fun s => exp (-s * k i) * v i * k i ^ n)
      (exp (-s * k i) * (-k i) * v i * k i ^ n) s := by
    intro i _
    have h1 : HasDerivAt (fun s => -s * k i) (-k i) s := by
      simpa using (hasDerivAt_neg s).mul_const (k i)
    exact (h1.exp.mul_const (v i)).mul_const (k i ^ n)
  have h2 := HasDerivAt.fun_sum h
  simp only [tiltZ]
  convert h2 using 1
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun i _ => by ring

/-- `∂_s U = -Z₁`. -/
theorem hasDerivAt_tiltU (S : Finset ι) (k v : ι → ℝ) (s : ℝ) :
    HasDerivAt (fun s => tiltU S k v s) (-tiltZ S k v 1 s) s := by
  have := hasDerivAt_tiltZ S k v 0 s
  simp only [tiltZ_zero] at this
  exact this

/-- `M = -∂_s log U` (joint paper, (4.1.3)). -/
theorem hasDerivAt_log_tiltU (S : Finset ι) (k v : ι → ℝ) {s : ℝ} (hU : tiltU S k v s ≠ 0) :
    HasDerivAt (fun s => log (tiltU S k v s)) (-tiltMean S k v s) s := by
  have := (hasDerivAt_tiltU S k v s).log hU
  rw [tiltMean, ← neg_div]
  exact this

/-- `V = Z₂/U - M²` (valid without hypotheses, both sides vanish when `U = 0`). -/
theorem tiltVar_eq (S : Finset ι) (k v : ι → ℝ) (s : ℝ) :
    tiltVar S k v s = tiltZ S k v 2 s / tiltU S k v s - tiltMean S k v s ^ 2 := by
  have hexp : ∑ i ∈ S, exp (-s * k i) * v i * (k i - tiltMean S k v s) ^ 2 =
      tiltZ S k v 2 s - 2 * tiltMean S k v s * tiltZ S k v 1 s +
        tiltMean S k v s ^ 2 * tiltU S k v s := by
    simp only [tiltZ, tiltU, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [tiltVar, hexp]
  by_cases hU : tiltU S k v s = 0
  · simp [tiltMean, hU]
  · rw [tiltMean]; field_simp; ring

/-- `E[(k - M)³] = Z₃/U - 3 M Z₂/U + 2 M³` (valid without hypotheses). -/
theorem tiltCentral3_eq (S : Finset ι) (k v : ι → ℝ) (s : ℝ) :
    tiltCentral3 S k v s = tiltZ S k v 3 s / tiltU S k v s -
      3 * tiltMean S k v s * (tiltZ S k v 2 s / tiltU S k v s) + 2 * tiltMean S k v s ^ 3 := by
  have hexp : ∑ i ∈ S, exp (-s * k i) * v i * (k i - tiltMean S k v s) ^ 3 =
      tiltZ S k v 3 s - 3 * tiltMean S k v s * tiltZ S k v 2 s +
        3 * tiltMean S k v s ^ 2 * tiltZ S k v 1 s - tiltMean S k v s ^ 3 * tiltU S k v s := by
    simp only [tiltZ, tiltU, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [tiltCentral3, hexp]
  by_cases hU : tiltU S k v s = 0
  · simp [tiltMean, hU]
  · rw [tiltMean]; field_simp; ring

/-- `V = -∂_s M` (joint paper, (4.1.3)). -/
theorem hasDerivAt_tiltMean (S : Finset ι) (k v : ι → ℝ) {s : ℝ} (hU : tiltU S k v s ≠ 0) :
    HasDerivAt (fun s => tiltMean S k v s) (-tiltVar S k v s) s := by
  have h := (hasDerivAt_tiltZ S k v 1 s).div (hasDerivAt_tiltU S k v s) hU
  refine HasDerivAt.congr_deriv (f := fun s => tiltMean S k v s) h ?_
  rw [tiltVar_eq, tiltMean]
  field_simp
  ring

/-- `∂_s V = -E[(k - M)³]`. -/
theorem hasDerivAt_tiltVar (S : Finset ι) (k v : ι → ℝ) {s : ℝ} (hU : tiltU S k v s ≠ 0) :
    HasDerivAt (fun s => tiltVar S k v s) (-tiltCentral3 S k v s) s := by
  have hfun : (fun s => tiltVar S k v s) =
      fun s => tiltZ S k v 2 s / tiltU S k v s - tiltMean S k v s ^ 2 :=
    funext fun s => tiltVar_eq S k v s
  have h := ((hasDerivAt_tiltZ S k v 2 s).div (hasDerivAt_tiltU S k v s) hU).sub
    ((hasDerivAt_tiltMean S k v hU).pow 2)
  rw [hfun]
  refine HasDerivAt.congr_deriv h ?_
  rw [tiltCentral3_eq, tiltVar_eq, tiltMean]
  norm_num
  field_simp
  ring

/-- `K = M + V/M`. -/
theorem tiltK_eq (S : Finset ι) (k v : ι → ℝ) {s : ℝ} (hU : tiltU S k v s ≠ 0)
    (hM : tiltMean S k v s ≠ 0) :
    tiltK S k v s = tiltMean S k v s + tiltVar S k v s / tiltMean S k v s := by
  have hZ1 : tiltZ S k v 1 s ≠ 0 := by
    intro h; apply hM; rw [tiltMean, h, zero_div]
  rw [tiltVar_eq, tiltK, tiltMean]
  field_simp
  ring

/-- `K_s = -((E k³)(E k) - (E k²)²)/(E k)²`, with `E k^n = Z_n/U`. -/
theorem hasDerivAt_tiltK (S : Finset ι) (k v : ι → ℝ) {s : ℝ} (hU : tiltU S k v s ≠ 0)
    (hZ1 : tiltZ S k v 1 s ≠ 0) :
    HasDerivAt (fun s => tiltK S k v s)
      (-((tiltZ S k v 3 s / tiltU S k v s) * (tiltZ S k v 1 s / tiltU S k v s) -
          (tiltZ S k v 2 s / tiltU S k v s) ^ 2) / (tiltZ S k v 1 s / tiltU S k v s) ^ 2) s := by
  have h := (hasDerivAt_tiltZ S k v 2 s).div (hasDerivAt_tiltZ S k v 1 s) hZ1
  refine HasDerivAt.congr_deriv (f := fun s => tiltK S k v s) h ?_
  field_simp
  ring

/-- `Z₂² ≤ Z₁ Z₃` for nonnegative weights and rates (Cauchy–Schwarz). -/
theorem tiltZ_two_sq_le (S : Finset ι) {k v : ι → ℝ} (hv : ∀ i ∈ S, 0 ≤ v i)
    (hk : ∀ i ∈ S, 0 ≤ k i) (s : ℝ) :
    tiltZ S k v 2 s ^ 2 ≤ tiltZ S k v 1 s * tiltZ S k v 3 s := by
  have hw : ∀ i ∈ S, 0 ≤ exp (-s * k i) * v i := fun i hi => mul_nonneg (exp_pos _).le (hv i hi)
  exact sum_sq_le_sum_mul_sum_of_sq_le_mul S
    (fun i hi => mul_nonneg (hw i hi) (pow_nonneg (hk i hi) _))
    (fun i hi => mul_nonneg (hw i hi) (pow_nonneg (hk i hi) _)) fun i _ => le_of_eq (by ring)

/-- `K_s ≤ 0`: the derivative of `K` is minus the variance of `k` under
the `k`-biased distribution. -/
theorem tiltK_deriv_nonpos (S : Finset ι) {k v : ι → ℝ} (hv : ∀ i ∈ S, 0 ≤ v i)
    (hk : ∀ i ∈ S, 0 ≤ k i) (s : ℝ) :
    -((tiltZ S k v 3 s / tiltU S k v s) * (tiltZ S k v 1 s / tiltU S k v s) -
        (tiltZ S k v 2 s / tiltU S k v s) ^ 2) / (tiltZ S k v 1 s / tiltU S k v s) ^ 2 ≤ 0 := by
  have h := tiltZ_two_sq_le S hv hk s
  have heq : (tiltZ S k v 3 s / tiltU S k v s) * (tiltZ S k v 1 s / tiltU S k v s) -
      (tiltZ S k v 2 s / tiltU S k v s) ^ 2 =
      (tiltZ S k v 1 s * tiltZ S k v 3 s - tiltZ S k v 2 s ^ 2) / tiltU S k v s ^ 2 := by
    ring
  rw [heq, neg_div]
  exact neg_nonpos.mpr (div_nonneg (div_nonneg (by linarith) (sq_nonneg _)) (sq_nonneg _))

/-- The tilted weights as a weighted family: `tiltMean = ∑ w k / ∑ w`, `w_i = e^{-s k_i} v_i`. -/
theorem tiltMean_eq_wMean (S : Finset ι) (k v : ι → ℝ) (s : ℝ) :
    tiltMean S k v s = (∑ i ∈ S, exp (-s * k i) * v i * k i) / ∑ i ∈ S, exp (-s * k i) * v i := by
  simp [tiltMean, tiltZ, tiltU]

/-- `0 ≤ M ≤ q` and `0 ≤ V ≤ M (q - M)` for the tilted distribution, when
`v_i ≥ 0`, `U(s) > 0` and `0 ≤ k_i ≤ q`. -/
theorem tiltMean_tiltVar_bounds (S : Finset ι) {k v : ι → ℝ} {q s : ℝ}
    (hv : ∀ i ∈ S, 0 ≤ v i) (hU : 0 < tiltU S k v s) (hk0 : ∀ i ∈ S, 0 ≤ k i)
    (hkq : ∀ i ∈ S, k i ≤ q) :
    (0 ≤ tiltMean S k v s ∧ tiltMean S k v s ≤ q) ∧
      (0 ≤ tiltVar S k v s ∧ tiltVar S k v s ≤ tiltMean S k v s * (q - tiltMean S k v s)) := by
  have hw : ∀ i ∈ S, 0 ≤ exp (-s * k i) * v i := fun i hi => mul_nonneg (exp_pos _).le (hv i hi)
  have hU' : 0 < ∑ i ∈ S, exp (-s * k i) * v i := hU
  have hV : tiltVar S k v s = (∑ i ∈ S, exp (-s * k i) * v i *
      (k i - (∑ j ∈ S, exp (-s * k j) * v j * k j) / ∑ j ∈ S, exp (-s * k j) * v j) ^ 2) /
        ∑ i ∈ S, exp (-s * k i) * v i := by
    rw [tiltVar, tiltMean_eq_wMean]; rfl
  rw [hV, tiltMean_eq_wMean]
  exact ⟨wMean_mem hw hU' hk0 hkq, wVar_nonneg k hw hU', wVar_le hw hU' hk0 hkq⟩

/-- `M ≤ K` when `M > 0` (from `K = M + V/M`, `V ≥ 0`). -/
theorem tiltMean_le_tiltK (S : Finset ι) {k v : ι → ℝ} {s : ℝ} (hv : ∀ i ∈ S, 0 ≤ v i)
    (hU : 0 < tiltU S k v s) (hM : 0 < tiltMean S k v s) :
    tiltMean S k v s ≤ tiltK S k v s := by
  rw [tiltK_eq S k v hU.ne' hM.ne']
  have hV : 0 ≤ tiltVar S k v s :=
    div_nonneg (sum_nonneg fun i hi => mul_nonneg (mul_nonneg (exp_pos _).le (hv i hi))
      (sq_nonneg _)) hU.le
  have := div_nonneg hV hM.le
  linarith

/-- `K ≤ q` when `Z₁ > 0` and `0 ≤ k_i ≤ q` (from `k_i² ≤ q k_i`). -/
theorem tiltK_le (S : Finset ι) {k v : ι → ℝ} {q s : ℝ} (hv : ∀ i ∈ S, 0 ≤ v i)
    (hZ1 : 0 < tiltZ S k v 1 s) (hk0 : ∀ i ∈ S, 0 ≤ k i) (hkq : ∀ i ∈ S, k i ≤ q) :
    tiltK S k v s ≤ q := by
  rw [tiltK, div_le_iff₀ hZ1, tiltZ, tiltZ, mul_sum]
  exact sum_le_sum fun i hi => by
    have hw : 0 ≤ exp (-s * k i) * v i * k i :=
      mul_nonneg (mul_nonneg (exp_pos _).le (hv i hi)) (hk0 i hi)
    have := mul_le_mul_of_nonneg_left (hkq i hi) hw
    calc exp (-s * k i) * v i * k i ^ 2 = exp (-s * k i) * v i * k i * k i := by ring
      _ ≤ exp (-s * k i) * v i * k i * q := this
      _ = q * (exp (-s * k i) * v i * k i ^ 1) := by ring

end Dockery.Internal.ALG2
