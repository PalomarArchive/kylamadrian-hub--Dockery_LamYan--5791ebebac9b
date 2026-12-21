/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Mixture.Entropy.PsiCalculus
public import Dockery.Mixture.Dissipation.PointwiseAlgebra
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Spatial gradients of `Ψᵢ = ∂_{vᵢ}Ψ` and the `Ψ`-part of `Q + h·J`

For `x ↦ q(x) = (β(x), v(x))` differentiable with values in `(0, ∞) × (0, ∞)^N`, the function
`x ↦ Ψᵢ(q(x)) = DΨ(q(x))[(0, eᵢ)]` has derivative `ξ ↦ D²Ψ(q(x))[Dq(x)ξ, (0, eᵢ)]` (Input E1:
`Ψ` is `C²`). Contracting with `aᵢ∇vᵢ` and using `∇β = βh` gives
`∑ᵢ aᵢ ∇Ψᵢ·∇vᵢ = ∫₀^∞ (qInt + h·jInt) ds` (the `Ψ`-part of `Q + h·J`; joint paper, (C.3)–(C.4)).

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, Appendix C,
  (C.3)–(C.4).
-/

public section

namespace Dockery.Proof

open Finset Real Filter Topology MeasureTheory Dockery.Internal.ALG2 Dockery.Internal.ALG7
open scoped RealInnerProductSpace

variable {N : ℕ} {k : Fin N → ℝ} {i₀ : Fin N}

theorem contDiffAt_psiFun (hE1 : Dockery.InputE1) (hk0 : k i₀ = 0)
    (hkpos : ∀ i, i ≠ i₀ → 0 < k i) {q : ℝ × (Fin N → ℝ)} (hq : q ∈ posDom N) :
    ContDiffAt ℝ 2 (psiFun k) q :=
  ((hE1 k i₀ hk0 hkpos).1.contDiffAt (isOpen_posDom.mem_nhds hq))

/-- `x ↦ DΨ(q(x))[(0, w)]` has derivative `ξ ↦ D²Ψ(q(x))[q'ξ, (0, w)]`. -/
theorem hasFDerivAt_fderiv_psiFun_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE1 : Dockery.InputE1) (hk0 : k i₀ = 0) (hkpos : ∀ i, i ≠ i₀ → 0 < k i)
    {q : E → ℝ × (Fin N → ℝ)} {q' : E →L[ℝ] ℝ × (Fin N → ℝ)} {x : E}
    (hq : HasFDerivAt q q' x) (hqx : q x ∈ posDom N) (w : Fin N → ℝ) :
    HasFDerivAt (fun y ↦ fderiv ℝ (psiFun k) (q y) ((0 : ℝ), w))
      ((fderiv ℝ (fderiv ℝ (psiFun k)) (q x)).comp q' |>.flip ((0 : ℝ), w)) x := by
  have hC := contDiffAt_psiFun hE1 hk0 hkpos hqx
  have hdf : DifferentiableAt ℝ (fderiv ℝ (psiFun k)) (q x) :=
    (hC.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h := (hdf.hasFDerivAt.comp x hq).clm_apply (hasFDerivAt_const ((0 : ℝ), w) x)
  refine h.congr_fderiv ?_
  ext ξ
  simp

theorem fderiv_fderiv_psiFun_apply_eq (q : ℝ × (Fin N → ℝ)) (a b : ℝ × (Fin N → ℝ)) :
    fderiv ℝ (fderiv ℝ (psiFun k)) q a b = iteratedFDeriv ℝ 2 (psiFun k) q ![a, b] := by
  rw [iteratedFDeriv_two_apply]
  rfl

/-- The `s`-integrand of `D²Ψ(q)[(b, z), (0, w)]` is integrable (Input E1). -/
theorem integrableOn_hess_integrand (hE1 : Dockery.InputE1) (hk0 : k i₀ = 0)
    (hkpos : ∀ i, i ≠ i₀ → 0 < k i) {q : ℝ × (Fin N → ℝ)} (hq : q ∈ posDom N) (b : ℝ)
    (z w : Fin N → ℝ) :
    IntegrableOn (fun s ↦ (phi2 q.1 (Internal.ALG2.tiltMean univ k q.2 s) *
          varMean univ k q.2 s z - b * (Internal.ALG2.tiltMean univ k q.2 s ^ 2 *
            phi2 q.1 (Internal.ALG2.tiltMean univ k q.2 s))) * varMean univ k q.2 s w +
        phi1 q.1 (Internal.ALG2.tiltMean univ k q.2 s) *
          ∑ j, w j * ∑ i, z i * d2Mean univ k q.2 s j i) (Set.Ioi 0) := by
  obtain ⟨-, hE⟩ := hE1 k i₀ hk0 hkpos
  obtain ⟨hint, -⟩ := hE q hq 2 le_rfl
  have hN : Nonempty (Fin N) := ⟨i₀⟩
  have hk := nonneg_of_rates hk0 hkpos
  have h := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ ℝ × (Fin N → ℝ)) ℝ
    ![(b, z), ((0 : ℝ), w)]).integrable_comp hint
  refine h.congr (ae_of_all _ fun s ↦ ?_)
  simp only [ContinuousMultilinearMap.apply_apply, fS_eq_frozen]
  exact iteratedFDeriv_two_fS_apply hk hN s hq b z w

/-- **The `Ψ`-part of `Q + h·J`**: with `∇β = βh`,
`∑ᵢ aᵢ D²Ψ(β, v)[(β h·∇vᵢ, (∇vₗ·∇vᵢ)ₗ), (0, eᵢ)] = ∫₀^∞ (qInt + h·jInt) ds`. -/
theorem sum_hess_psiFun_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hE1 : Dockery.InputE1) (hk0 : k i₀ = 0) (hkpos : ∀ i, i ≠ i₀ → 0 < k i) {β : ℝ}
    {v : Fin N → ℝ} (hq : (β, v) ∈ posDom N) (g : Fin N → E) (h : E) :
    ∑ i, (1 + k i) * iteratedFDeriv ℝ 2 (psiFun k) (β, v)
        ![(β * ⟪h, g i⟫, fun l ↦ ⟪g l, g i⟫), ((0 : ℝ), Pi.single i 1)] =
      ∫ s in Set.Ioi 0, (qInt β (Internal.ALG2.tiltMean univ k v s) (tiltVar univ k v s)
          (tiltVec univ k v g s) (-varVec univ k v s g) (-varVecS univ k v s g) +
        ⟪h, jInt β (Internal.ALG2.tiltMean univ k v s) (tiltVar univ k v s)
          (tiltVec univ k v g s) (-varVec univ k v s g) (-varVecS univ k v s g)⟫) := by
  have hU : ∀ s, tiltU univ k v s ≠ 0 := fun s ↦ (tiltU_pos_of_pos hq.2 ⟨i₀⟩ s).ne'
  rw [sum_congr rfl fun i _ ↦ by rw [iteratedFDeriv_two_psiFun_apply hE1 hk0 hkpos hq]]
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ fun i _ ↦
    (integrableOn_hess_integrand hE1 hk0 hkpos hq _ _ _).const_mul _]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  exact hessSum_eq_qInt_add k v g h hU (hasDerivAt_varVec univ k v g (hU s)).neg

end Dockery.Proof
