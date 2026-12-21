/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Mixture.Entropy.HessianBridge
public import Dockery.Mixture.Tilt.Decay
public import Dockery.Mixture.Dissipation.SIntegrated
public import Dockery.Frozen.Inputs.InputE1
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Derivatives of `Ψ` from Input E1

Input E1 (cf. joint paper, Lemma 4.1.2) says that `Ψ(β, v) = ∫₀^∞ φ(β, M_v(s)) ds` is `C²` on
`(0, ∞) × (0, ∞)^N` and that its first and second derivatives are the `s`-integrals of those of
the integrand. Combined with `HessianBridge` this gives, at `q = (β, v)`:

* `∂_wΨ = ∫₀^∞ φ'(M) δ_wM ds`;
* `D²Ψ[(b, z), (0, w)] = ∫₀^∞ [(φ''δ_zM - bM²φ'')δ_wM + φ' ∑_j w_j ∑_i z_i ∂_j∂_iM] ds`;
* the identities (C.2) of the joint paper for the `Ψ`-part: `∑ vᵢ Ψᵢ = 0` and
  `∑ kᵢvᵢ Ψᵢ = φ(β, n)`, `n = M(0)` (`M` is homogeneous of degree zero, and its variation in
  the direction `δvᵢ = kᵢvᵢ` is `V`; `M(∞) = 0`).

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §4.1,
  Lemma 4.1.2; Appendix C, (C.2).
-/

public section

namespace Dockery.Proof

open Finset Real Filter Topology MeasureTheory Dockery.Internal.ALG2 Dockery.Internal.ALG7

variable {N : ℕ}

/-- `Ψ` as a function on `ℝ × ℝ^N`. -/
@[expose] noncomputable def psiFun (k : Fin N → ℝ) (q : ℝ × (Fin N → ℝ)) : ℝ :=
  Dockery.sEntropy k q.1 q.2

section E1

variable {k : Fin N → ℝ} {i₀ : Fin N}

theorem nonneg_of_rates (hk0 : k i₀ = 0) (hkpos : ∀ i, i ≠ i₀ → 0 < k i) : ∀ i, 0 ≤ k i :=
  fun i ↦ by
    rcases eq_or_ne i i₀ with h | h
    · rw [h, hk0]
    · exact (hkpos i h).le

/-- E1, `j = 1`, applied to `(0, w)`. -/
theorem fderiv_psiFun_apply (hE1 : Dockery.InputE1) (hk0 : k i₀ = 0)
    (hkpos : ∀ i, i ≠ i₀ → 0 < k i) {q : ℝ × (Fin N → ℝ)} (hq : q ∈ posDom N)
    (w : Fin N → ℝ) :
    fderiv ℝ (psiFun k) q ((0 : ℝ), w) =
      ∫ s in Set.Ioi 0, phi1 q.1 (Internal.ALG2.tiltMean univ k q.2 s) *
        varMean univ k q.2 s w := by
  obtain ⟨-, hE⟩ := hE1 k i₀ hk0 hkpos
  obtain ⟨hint, heq⟩ := hE q hq 1 (by norm_num)
  have hN : Nonempty (Fin N) := ⟨i₀⟩
  have hk := nonneg_of_rates hk0 hkpos
  have h := congrArg (fun L ↦ L ![((0 : ℝ), w)]) heq
  simp only [iteratedFDeriv_one_apply, Matrix.cons_val_zero] at h
  rw [ContinuousMultilinearMap.integral_apply hint] at h
  simp only [iteratedFDeriv_one_apply, Matrix.cons_val_zero, fS_eq_frozen] at h
  unfold psiFun
  rw [h]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  exact fderiv_fS_apply hk hN s hq w

/-- E1, `j = 2`, applied to `((b, z), (0, w))`. -/
theorem iteratedFDeriv_two_psiFun_apply (hE1 : Dockery.InputE1) (hk0 : k i₀ = 0)
    (hkpos : ∀ i, i ≠ i₀ → 0 < k i) {q : ℝ × (Fin N → ℝ)} (hq : q ∈ posDom N) (b : ℝ)
    (z w : Fin N → ℝ) :
    iteratedFDeriv ℝ 2 (psiFun k) q ![(b, z), ((0 : ℝ), w)] =
      ∫ s in Set.Ioi 0, ((phi2 q.1 (Internal.ALG2.tiltMean univ k q.2 s) *
          varMean univ k q.2 s z - b * (Internal.ALG2.tiltMean univ k q.2 s ^ 2 *
            phi2 q.1 (Internal.ALG2.tiltMean univ k q.2 s))) * varMean univ k q.2 s w +
        phi1 q.1 (Internal.ALG2.tiltMean univ k q.2 s) *
          ∑ j, w j * ∑ i, z i * d2Mean univ k q.2 s j i) := by
  obtain ⟨-, hE⟩ := hE1 k i₀ hk0 hkpos
  obtain ⟨hint, heq⟩ := hE q hq 2 le_rfl
  have hN : Nonempty (Fin N) := ⟨i₀⟩
  have hk := nonneg_of_rates hk0 hkpos
  have h := congrArg (fun L ↦ L ![(b, z), ((0 : ℝ), w)]) heq
  rw [ContinuousMultilinearMap.integral_apply hint] at h
  simp only [fS_eq_frozen] at h
  unfold psiFun
  rw [h]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  exact iteratedFDeriv_two_fS_apply hk hN s hq b z w

/-- `|φ(β, m)| ≤ m/β` for `β > 0`, `m ≥ 0`. -/
theorem abs_phi_le_div {β m : ℝ} (hβ : 0 < β) (hm : 0 ≤ m) : |phi β m| ≤ m / β := by
  have hx : 0 ≤ β * m := by positivity
  have hlog0 : 0 ≤ Real.log (1 + β * m) := Real.log_nonneg (by linarith)
  have hlog1 : Real.log (1 + β * m) ≤ β * m := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + β * m); linarith
  have hb2 : 0 < β ^ 2 := by positivity
  rw [phi, abs_div, abs_of_pos hb2, abs_of_nonneg (by linarith), div_le_div_iff₀ hb2 hβ]
  nlinarith

/-- Scale invariance: `∂_vΨ(β, v)[v] = 0`, i.e. `∑ vᵢ Ψᵢ = 0`. -/
theorem fderiv_psiFun_apply_self (hE1 : Dockery.InputE1) (hk0 : k i₀ = 0)
    (hkpos : ∀ i, i ≠ i₀ → 0 < k i) {q : ℝ × (Fin N → ℝ)} (hq : q ∈ posDom N) :
    fderiv ℝ (psiFun k) q ((0 : ℝ), q.2) = 0 := by
  rw [fderiv_psiFun_apply hE1 hk0 hkpos hq]
  have hU : ∀ s, tiltU univ k q.2 s ≠ 0 := fun s ↦ (tiltU_pos_of_pos hq.2 ⟨i₀⟩ s).ne'
  refine (setIntegral_congr_fun (g := fun _ ↦ (0 : ℝ)) measurableSet_Ioi fun s _ ↦ ?_).trans
    (integral_zero _ _)
  simp only [sum_v_dMean univ k q.2 (hU s), mul_zero]

/-- `∂_vΨ(β, v)[kv] = φ(β, n)`, `n = M(0)`, i.e. `∑ kᵢvᵢ Ψᵢ = φ(β, n)` (`δM = V` for
`δvᵢ = kᵢvᵢ`, `∂_s[-φ(M)] = φ'(M)V`, `M(∞) = 0`). -/
theorem fderiv_psiFun_apply_kv (hE1 : Dockery.InputE1) (hk0 : k i₀ = 0)
    (hkpos : ∀ i, i ≠ i₀ → 0 < k i) {q : ℝ × (Fin N → ℝ)} (hq : q ∈ posDom N) {qmax κ : ℝ}
    (hT : TiltData univ k q.2 qmax κ i₀) :
    fderiv ℝ (psiFun k) q ((0 : ℝ), fun i ↦ k i * q.2 i) =
      phi q.1 (Internal.ALG2.tiltMean univ k q.2 0) := by
  rw [fderiv_psiFun_apply hE1 hk0 hkpos hq]
  have hβ : 0 < q.1 := hq.1
  rw [setIntegral_congr_fun measurableSet_Ioi (g := fun s ↦
    phi1 q.1 (Internal.ALG2.tiltMean univ k q.2 s) * tiltVar univ k q.2 s)
    fun s _ ↦ by simp only [sum_kv_dMean univ k q.2 (hT.tiltU_ne s)]]
  have hM0 := fun s ↦ (hT.bounds s).1.1
  have hl : ∀ s, 1 + q.1 * Internal.ALG2.tiltMean univ k q.2 s ≠ 0 := fun s ↦ by
    have := hM0 s; positivity
  have hd : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt
      (fun s ↦ -phi q.1 (Internal.ALG2.tiltMean univ k q.2 s))
      (phi1 q.1 (Internal.ALG2.tiltMean univ k q.2 s) * tiltVar univ k q.2 s) s :=
    fun s _ ↦ hasDerivAt_neg_phi_comp hβ.ne' (hl s)
      (hasDerivAt_tiltMean univ k q.2 (hT.tiltU_ne s))
  have hMc := hT.continuous_tiltMean
  have hc : Continuous fun s ↦ phi1 q.1 (Internal.ALG2.tiltMean univ k q.2 s) *
      tiltVar univ k q.2 s :=
    (hMc.div (continuous_const.add (continuous_const.mul hMc)) hl).mul hT.continuous_tiltVar
  have hφ1B : EventuallyBdd fun s ↦ phi1 q.1 (Internal.ALG2.tiltMean univ k q.2 s) :=
    TiltData.isBigO_one_of_le (C := qmax) fun s ↦ by
      rw [Real.norm_eq_abs]
      exact (abs_phi1_le hβ (hM0 s)).trans (hT.bounds s).1.2
  have hint := (EventuallyBdd.mul_dec hφ1B hT.isBigO_tiltVar).integrableOn hT.kappa_pos
    hc.continuousOn
  have hlim : Tendsto (fun s ↦ -phi q.1 (Internal.ALG2.tiltMean univ k q.2 s)) atTop (𝓝 0) := by
    have hD : ExpDecayAt κ fun s ↦ -phi q.1 (Internal.ALG2.tiltMean univ k q.2 s) := by
      refine Asymptotics.IsBigO.trans (Asymptotics.IsBigO.of_bound q.1⁻¹
        (Eventually.of_forall fun s ↦ ?_)) hT.isBigO_tiltMean
      rw [norm_neg, Real.norm_eq_abs, Real.norm_of_nonneg (hM0 s), ← div_eq_inv_mul]
      exact abs_phi_le_div hβ (hM0 s)
    exact hD.tendsto_zero hT.kappa_pos
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hint hlim]
  ring

end E1

end Dockery.Proof
