/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.NestedGroups.Weights.Calculus
public import Dockery.NestedGroups.Entropy.Coefficients
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Glue: the nested-group coefficient functions satisfy the positivity hypotheses

The positivity statements `Dockery.Internal.ALG2.coeff_f_pos` and
`Dockery.Internal.ALG2.coeff_D_nonneg` take the monotonicity and positivity of the coefficient
functions `F(λ)`, `H(λ)` on `[0, 1]` and `2θ > H(1)` as hypotheses. Here they are proved for the
concrete functions `Dockery.Internal.ALG1.bigF ω`, `Dockery.Internal.ALG1.bigH ω` (joint §3.1.3)
on the paper's range `0 ≤ ω ≤ 0.56`, and the two positivity statements are composed.

* `strictMonoOn_bigF`, `bigF_one_lt` (`F(1) < θ`), `monotoneOn_bigH`, `bigH_nonneg`,
  `bigH_one_lt` (`H(1) < 2θ`).
* `continuous_dBar`, `continuousOn_smallF`: continuity in `λ` (integrability inputs of (3.3.4)).
* `coeff_f_pos_weights`, `coeff_D_nonneg_weights`: `f_i > 0`, `D_i ≥ 0` for the weights of
  joint §3.1 (ALG2's convention: `N` is the number of species, `F N = 0`).

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §3.1.3 and
  (3.2.3) (`D_i ≥ 0`).
-/

public section

namespace Dockery.Internal.Glue

open Set Dockery.Internal.ALG1

lemma lt_one_add_tConst {ω : ℝ} (h1 : ω ≤ 14 / 25) : ω < 1 + tConst := by
  unfold tConst; linarith

/-- `F = bigF ω` is strictly increasing on `[0, 1]` (`F' = f > 0`). -/
theorem strictMonoOn_bigF {ω : ℝ} (h0 : 0 ≤ ω) (h1 : ω ≤ 14 / 25) :
    StrictMonoOn (fun l => bigF ω l) (Icc 0 1) := by
  have hd : ∀ l ∈ Icc (0 : ℝ) 1, HasDerivAt (fun l => bigF ω l) (smallF ω l) l :=
    fun l hl => hasDerivAt_bigF ω (by linarith [hl.1])
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    (fun l hl => (hd l hl).continuousAt.continuousWithinAt) fun l hl => ?_
  rw [interior_Icc] at hl
  rw [(hd l (Ioo_subset_Icc_self hl)).deriv]
  exact smallF_pos h0 h1 hl.1.le

/-- `H = bigH ω` is monotone on `[0, 1]` (`H' = ωD̄ ≥ 0`). -/
theorem monotoneOn_bigH {ω : ℝ} (h0 : 0 ≤ ω) (h1 : ω ≤ 14 / 25) :
    MonotoneOn (fun l => bigH ω l) (Icc 0 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    (fun l _ => (hasDerivAt_bigH ω l).continuousAt.continuousWithinAt)
    (fun l _ => (hasDerivAt_bigH ω l).differentiableAt.differentiableWithinAt) fun l hl => ?_
  rw [interior_Icc] at hl
  rw [(hasDerivAt_bigH ω l).deriv]
  exact mul_nonneg h0 (dBar_pos h0 h1 hl.1.le).le

theorem bigH_nonneg {ω : ℝ} (h0 : 0 ≤ ω) (h1 : ω ≤ 14 / 25) :
    ∀ l ∈ Icc (0 : ℝ) 1, 0 ≤ bigH ω l :=
  fun _ hl => (bigH_pos h0 h1 hl.1).le

/-- `H(1) < 2θ` (`2θ − H(1) = θ(1 − T)e^ω > 0`). -/
theorem bigH_one_lt {ω : ℝ} (h1 : ω ≤ 14 / 25) : bigH ω 1 < 2 * thetaOf ω := by
  linarith [two_theta_sub_bigH_one_pos (lt_one_add_tConst h1)]

/-- `F(1) = H(1)/2 < θ`. -/
theorem bigF_one_lt {ω : ℝ} (h1 : ω ≤ 14 / 25) : bigF ω 1 < thetaOf ω := by
  have := bigH_one_lt h1
  have e : bigF ω 1 = bigH ω 1 / 2 := by unfold bigF; norm_num
  rw [e]; linarith

/-- `D̄` is continuous in `λ`. -/
theorem continuous_dBar (ω : ℝ) : Continuous (fun l => dBar ω l) := by
  have hx : Continuous (fun l : ℝ => l * ω) := continuous_id.mul continuous_const
  have h0 := (continuous_jInt 0 ω).comp hx
  have h1 := (continuous_jInt 1 ω).comp hx
  unfold dBar
  exact ((continuous_const.mul continuous_id).rexp.div_const _).mul
    ((continuous_const.mul (continuous_bigB ω)).add h0 |>.add (hx.mul h1))

/-- `f` is continuous in `λ` on `λ ≥ 0`. -/
theorem continuousOn_smallF (ω : ℝ) : ContinuousOn (fun l => smallF ω l) (Ici 0) := by
  have hH : Continuous (fun l => bigH ω l) := by
    have := fun l => (hasDerivAt_bigH ω l).continuousAt
    exact continuous_iff_continuousAt.2 this
  unfold smallF
  refine ContinuousOn.add ?_ ?_
  · exact hH.continuousOn.div (by fun_prop) fun l hl => by
      have : (0 : ℝ) ≤ l := hl; positivity
  · exact ((continuous_id.mul (continuous_const.mul (continuous_dBar ω))).continuousOn).div
      (by fun_prop) fun l hl => by have : (0 : ℝ) ≤ l := hl; positivity

/-- `f_i > 0` for the weights of joint §3.1 (`F_i = F(λ_i)`, `i ≥ 1`, `F_1 = θ`;
ALG2 indexing, `N` species, `F N = 0`). -/
theorem coeff_f_pos_weights {ω : ℝ} (h0 : 0 ≤ ω) (h1 : ω ≤ 14 / 25) {N : ℕ} {lam F : ℕ → ℝ}
    (hlam_pos : ∀ i < N, 0 < lam i) (hlam_le : ∀ i < N, lam i ≤ 1)
    (hlam_anti : ∀ i, i + 1 < N → lam (i + 1) < lam i) (hF0 : F 0 = thetaOf ω)
    (hF : ∀ i, 1 ≤ i → i < N → F i = bigF ω (lam i)) (hFN : F N = 0) :
    ∀ i < N, 0 < F i - F (i + 1) :=
  ALG2.coeff_f_pos (Fn := fun l => bigF ω l) hlam_pos hlam_le hlam_anti
    (strictMonoOn_bigF h0 h1) (bigF_zero ω) (bigF_one_lt h1) hF0 hF hFN

/-- `D_i ≥ 0` (joint paper (3.2.3)) for the weights of joint §3.1 (`a_i = 1/λ_i`, `F_i = F(λ_i)` for
`i ≥ 1`, `a_1 = 1`, `F_1 = θ`; ALG2 indexing, `N` species, `F N = 0`). -/
theorem coeff_D_nonneg_weights {ω : ℝ} (h0 : 0 ≤ ω) (h1 : ω ≤ 14 / 25) {N : ℕ}
    {lam a F : ℕ → ℝ} (hlam_pos : ∀ i < N, 0 < lam i) (hlam_le : ∀ i < N, lam i ≤ 1)
    (hlam_anti : ∀ i, i + 1 < N → lam (i + 1) ≤ lam i) (ha0 : a 0 = 1)
    (ha : ∀ i, 1 ≤ i → i < N → a i = (lam i)⁻¹) (hF0 : F 0 = thetaOf ω)
    (hF : ∀ i, 1 ≤ i → i < N → F i = bigF ω (lam i)) (hFN : F N = 0) :
    ∀ i < N, 0 ≤ (1 + a i) * F i - (1 + a (i + 1)) * F (i + 1) :=
  ALG2.coeff_D_nonneg (Hn := fun l => bigH ω l) hlam_pos hlam_le hlam_anti
    (monotoneOn_bigH h0 h1) (bigH_nonneg h0 h1) (bigH_one_lt h1) ha0 hF0
    (fun i hi1 hiN => by
      rw [ha i hi1 hiN, hF i hi1 hiN]
      exact ALG2.one_add_inv_mul_coeffF (hlam_pos i hiN)) hFN

end Dockery.Internal.Glue
