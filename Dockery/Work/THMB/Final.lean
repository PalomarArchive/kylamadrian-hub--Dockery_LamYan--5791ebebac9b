/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.NestedGroups.Assembly.TheoremB
public import Dockery.DensityEstimate.Integrated

/-!
# Theorem B of the joint paper

"Assume (H). […] If `Θ ≤ 0.56` and `(M − 1)Θ < 1.128` (1.3), then (S) holds. `m` may change
sign." Proof of the paper: "Under (1.3), Corollary 3.6.2 with `η = 0.282` gives the hypothesis
of Proposition 3.4.1, so (S) holds." Here `1.128 = 4 · 0.282`.

## Main statements

* `Dockery.Internal.THMB.densityHyp_holds`: the hypothesis `DensityHyp` of
  `Dockery.Internal.THMB.thmB_of_density`, from Corollary 3.6.2 at `η = 0.282`.
* `Dockery.Proof.thmB_final`: Theorem B, with exactly the binders of its statement.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §1.1 Theorem B, §3.6 Corollary 3.6.2 and the proof
  of Theorem B.
-/

public section

namespace Dockery.Internal.THMB

open Set MeasureTheory TauCeti.PDE
open scoped NNReal

/-- **Corollary 3.6.2 at `η = 0.282` gives `DensityHyp`**: the constant
`c₁ = cor362Const 0.282 ((M − 1)Θ) > 0`, and the term `d θ |W|² ≥ 0` is dropped. -/
theorem densityHyp_holds : DensityHyp := by
  intro n hn α hα₀ hα₁ Ω hΩ _ m hm d hd θ hθ M Θ hM hΘ _ hMΘ
  obtain ⟨K, hK⟩ := hm
  have hmc : ContinuousOn m (closure Ω) := hK.continuousOn hα₀
  have hη : (0 : ℝ) < 0.282 := by norm_num
  refine ⟨Dockery.Internal.L361.cor362Const 0.282 ((M - 1) * Θ),
    Dockery.Internal.L361.cor362Const_pos hη hMΘ, fun S hS hSc hSpos hDS ↦ ?_⟩
  obtain ⟨hI1, hI2, hineq⟩ :=
    Dockery.Internal.L361.cor362_integrated hn hα₀ hα₁ hΩ hmc hd hθ hM hΘ hη hMΘ hS hSc hSpos hDS
  refine ⟨hI1, le_trans ?_ hineq⟩
  have hΩo : IsOpen Ω := hΩ.isOpen
  have hθpos : ∀ x ∈ closure Ω, 0 < θ x := hθ.2
  have hθc : ContinuousOn θ (closure Ω) := hθ.1.2.1
  have hc := (Dockery.Internal.L361.cor362Const_pos hη hMΘ).le
  have hle : ∀ x ∈ Ω, (S x - θ x) ^ 2 ≤ (S x - θ x) ^ 2 +
      d * θ x * ‖(S x)⁻¹ • gradient S x - (θ x)⁻¹ • gradient θ x‖ ^ 2 := fun x hx ↦
    le_add_of_nonneg_right (mul_nonneg (mul_nonneg hd.le (hθpos x (subset_closure hx)).le)
      (sq_nonneg _))
  have hsqI : IntegrableOn (fun x ↦ (S x - θ x) ^ 2) Ω := by
    refine hI2.mono' ?_ ?_
    · exact (((hSc.mono subset_closure).sub (hθc.mono subset_closure)).pow 2).aestronglyMeasurable
        hΩo.measurableSet
    · refine (ae_restrict_iff' hΩo.measurableSet).2 (Filter.Eventually.of_forall fun x hx ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hle x hx
  exact mul_le_mul_of_nonneg_left (setIntegral_mono_on hsqI hI2 hΩo.measurableSet hle) hc

end Dockery.Internal.THMB

namespace Dockery.Proof

open TauCeti.PDE
open scoped NNReal

/-- **Theorem B** (joint paper, §1.1; sign-changing `m`), input-free: exactly the binders of
the statement of Theorem B. -/
theorem thmB_final {n : ℕ} (hn : 0 < n) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2AlphaDomain hn Ω α)
    (hΩc : IsConnected Ω) {m : EuclideanSpace ℝ (Fin n) → ℝ}
    (hm : ∃ K : ℝ≥0, HolderOnWith K α m (closure Ω)) (hm_nc : ∃ x ∈ Ω, ∃ y ∈ Ω, m x ≠ m y)
    {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ} (hd_pos : ∀ i, 0 < d i) (hd_mono : StrictMono d)
    {u₀ : Fin N → EuclideanSpace ℝ (Fin n) → ℝ} (hu₀_cont : ∀ i, ContinuousOn (u₀ i) (closure Ω))
    (hu₀_nonneg : ∀ i, ∀ x ∈ closure Ω, 0 ≤ u₀ i x) (hu₀_ne : ∀ i, ∃ x ∈ closure Ω, u₀ i x ≠ 0)
    {u : Fin N → ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : Dockery.IsClassicalSolution Ω m d u₀ u)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hθ : Dockery.IsPositiveSteadyState Ω m (d ⟨0, by omega⟩) θ)
    {M Θ : ℝ} (hM : ∀ x ∈ closure Ω, m x ≤ M * θ x)
    (hΘ : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, θ x ≤ Real.exp Θ * θ y)
    (h13a : Θ ≤ 0.56) (h13b : (M - 1) * Θ < 1.128) :
    Dockery.ExclusionLimit Ω ⟨0, by omega⟩ u θ :=
  Internal.THMB.thmB_of_density Internal.THMB.densityHyp_holds hn hα₀ hα₁ hΩ hΩc hm hm_nc hN
    hd_pos hd_mono hu₀_cont hu₀_nonneg hu₀_ne hu hθ hM hΘ h13a h13b

end Dockery.Proof
