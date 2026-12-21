/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import PaperLib.Analysis.PDE.SchauderLayerFoundation.CkHolderGreen
public import PaperLib.Analysis.PDE.SchauderLayerFoundation.ParabolicDomainBridge
public import PaperLib.Analysis.Calculus.FullSpaceDivergence
public import ReactionDiffusionLib.ObliqueProblem.Internal.DomainBridge.Main
public import ReactionDiffusionLib.ObliqueProblem.Internal.DomainBridge.Normal

/-!
# Divergence theorem and Green's formula with zero Neumann flux on a `C^{2,α}` domain

For a `C^{2,α}` domain `Ω ⊆ ℝⁿ` (`n ≥ 2`, `0 < α < 1`) and a vector field `F`, continuous on `Ω̄`,
`C¹` in `Ω`, with bounded divergence and `F · ν = 0` on `∂Ω`, the divergence integrates to zero.
Consequently, if `u ∈ C²(Ω)` has a gradient extension `Du` continuous on `Ω̄` with `Du ν = 0` on
`∂Ω`, and `g ∈ C¹(Ω) ∩ C(Ω̄)` with bounded gradient, then
`∫_Ω g Δu = -∫_Ω ⟪∇g, ∇u⟫` (integration by parts with the Neumann condition).

The case `n = 1` (an interval) is not covered by the PaperLib divergence theorem; it is
treated in `Dockery.WellPosedness.Neumann.DivergenceAllDims`.

## Main statements

* `Dockery.Proof.integral_fderivDivergence_eq_zero_of_flux`.
* `Dockery.Proof.integral_mul_laplacian_eq_neg_inner`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, Appendix A and
  proof of Lemma 3.6.1.
-/

public section

namespace Dockery.Proof

open Set MeasureTheory TauCeti.PDE InnerProductSpace
open scoped NNReal RealInnerProductSpace Laplacian Gradient

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Divergence theorem with zero normal flux.** On a `C^{2,α}` domain (`n ≥ 2`), a field `F`
continuous on `Ω̄`, `C¹` on `Ω`, with bounded divergence on `Ω` and `⟪F, ν⟫ = 0` on `∂Ω` has
integrable divergence with `∫_Ω div F = 0`. -/
theorem integral_fderivDivergence_eq_zero_of_flux {hn : 0 < n} (hn2 : 2 ≤ n) {α : ℝ≥0}
    (hα₀ : 0 < α) (hα₁ : α < 1) {Ω : Set E} (hΩ : IsC2AlphaDomain hn Ω α) {F : E → E}
    (hF_cont : ContinuousOn F (closure Ω)) (hF_cd : ContDiffOn ℝ 1 F Ω) {B : ℝ}
    (hdiv : ∀ x ∈ Ω, |fderivDivergence F x| ≤ B)
    (hflux : ∀ x ∈ frontier Ω, ⟪F x, inwardUnitNormal Ω x⟫_ℝ = 0) :
    IntegrableOn (fderivDivergence F) Ω ∧ ∫ x in Ω, fderivDivergence F x = 0 := by
  have hΩ2 := ReactionDiffusionLib.ObliqueProblem.isBoundedCkHolderDomain_of_isC2AlphaDomain
    hn2 hα₀ hα₁ hΩ
  have hΩ1 : IsBoundedCkHolderDomain 1 (α : ℝ) Ω :=
    PaperLib.Analysis.PDE.SchauderLayerFoundation.isBoundedCkHolderDomain_one_of_two hΩ2
  obtain ⟨h1, -, h3⟩ :=
    PaperLib.Analysis.PDE.SchauderLayerFoundation.gaussGreen_ckHolder hΩ1 hF_cont hF_cd hdiv
  refine ⟨h1, h3.trans ?_⟩
  rw [euclideanSurfaceMeasure_def]
  refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
  rw [ReactionDiffusionLib.ObliqueProblem.c1OutwardNormal_eq_neg_inwardUnitNormal hΩ x,
    inner_neg_right, hflux x hx, neg_zero]

/-- **Green's formula with the Neumann condition** (integration by parts in joint paper,
Appendix A). Let `Ω` be a `C^{2,α}` domain (`n ≥ 2`),
`u ∈ C²(Ω)` with `Δu` bounded on `Ω`, whose derivative extends to `Du` continuous on `Ω̄` with
`Du(x) ν(x) = 0` on `∂Ω` (`ν = -inwardUnitNormal`), and `g ∈ C¹(Ω)`, continuous on `Ω̄`, with
bounded derivative on `Ω`. Then `g Δu` and `⟪∇g, ∇u⟫` are integrable on `Ω` and
`∫_Ω g Δu = -∫_Ω ⟪∇g, ∇u⟫`. -/
theorem integral_mul_laplacian_eq_neg_inner {hn : 0 < n} (hn2 : 2 ≤ n) {α : ℝ≥0}
    (hα₀ : 0 < α) (hα₁ : α < 1) {Ω : Set E} (hΩ : IsC2AlphaDomain hn Ω α) {u g : E → ℝ}
    (hu : ContDiffOn ℝ 2 u Ω) {Du : E → E →L[ℝ] ℝ} (hDu_cont : ContinuousOn Du (closure Ω))
    (hDu_eq : EqOn Du (fderiv ℝ u) Ω) (hDu_bdry : ∀ x ∈ frontier Ω, Du x (inwardUnitNormal Ω x) = 0)
    {B₁ : ℝ} (hΔu : ∀ x ∈ Ω, |Δ u x| ≤ B₁)
    (hg : ContDiffOn ℝ 1 g Ω) (hg_cont : ContinuousOn g (closure Ω)) {B₂ : ℝ}
    (hDg : ∀ x ∈ Ω, ‖fderiv ℝ g x‖ ≤ B₂) :
    IntegrableOn (fun x ↦ g x * Δ u x) Ω ∧ IntegrableOn (fun x ↦ ⟪∇ g x, ∇ u x⟫_ℝ) Ω ∧
      ∫ x in Ω, g x * Δ u x = -∫ x in Ω, ⟪∇ g x, ∇ u x⟫_ℝ := by
  have hΩo : IsOpen Ω := hΩ.isOpen
  have hcpt : IsCompact (closure Ω) := hΩ.isBounded.isCompact_closure
  have hfin : volume Ω < ⊤ := hΩ.isBounded.measure_lt_top
  -- the field `F = g • ∇u`, written with the extension of the gradient
  set G : E → E := fun x ↦ (toDual ℝ E).symm (Du x) with hG
  set F : E → E := fun x ↦ g x • G x with hF
  have hG_cont : ContinuousOn G (closure Ω) :=
    (toDual ℝ E).symm.continuous.comp_continuousOn hDu_cont
  have hG_eq : EqOn G (∇ u) Ω := fun x hx ↦ by
    simp only [hG, gradient, hDu_eq hx]
  have hgrad_cd : ContDiffOn ℝ 1 (∇ u) Ω := by
    have h1 : ContDiffOn ℝ 1 (fderiv ℝ u) Ω := hu.fderiv_of_isOpen hΩo (by norm_num)
    exact (toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn h1
  have hG_cd : ContDiffOn ℝ 1 G Ω := hgrad_cd.congr fun x hx ↦ hG_eq hx
  have hF_cd : ContDiffOn ℝ 1 F Ω := hg.smul hG_cd
  have hF_cont : ContinuousOn F (closure Ω) := hg_cont.smul hG_cont
  -- pointwise divergence
  have hdivF : ∀ x ∈ Ω, fderivDivergence F x = ⟪∇ g x, ∇ u x⟫_ℝ + g x * Δ u x := by
    intro x hx
    have hnhds : Ω ∈ nhds x := hΩo.mem_nhds hx
    have hFeq : F =ᶠ[nhds x] fun y ↦ g y • ∇ u y := by
      filter_upwards [hnhds] with y hy
      simp only [hF, hG_eq hy]
    have hgd : DifferentiableAt ℝ g x := (hg.contDiffAt hnhds).differentiableAt one_ne_zero
    have hud : DifferentiableAt ℝ (∇ u) x :=
      (hgrad_cd.contDiffAt hnhds).differentiableAt one_ne_zero
    have hcongr : fderivDivergence F x = fderivDivergence (fun y ↦ g y • ∇ u y) x := by
      simp only [fderivDivergence_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : (fun y ↦ F y j) =ᶠ[nhds x] fun y ↦ (g y • ∇ u y) j :=
        hFeq.mono fun y hy ↦ by simp only at hy ⊢; rw [hy]
      rw [hj.fderiv_eq]
    rw [hcongr, fderivDivergence_smul hgd hud,
      ← laplacian_eq_fderivDivergence_gradient (hu.contDiffAt hnhds)]
  -- bounds
  obtain ⟨Cg, hCg⟩ := hcpt.exists_bound_of_continuousOn hg_cont
  obtain ⟨CG, hCG⟩ := hcpt.exists_bound_of_continuousOn hG_cont
  have hgradg_norm : ∀ x ∈ Ω, ‖∇ g x‖ ≤ B₂ := fun x hx ↦ by
    rw [gradient, (toDual ℝ E).symm.norm_map]
    exact hDg x hx
  have hgradu_norm : ∀ x ∈ Ω, ‖∇ u x‖ ≤ CG := fun x hx ↦ by
    rw [← hG_eq hx]
    exact hCG x (subset_closure hx)
  have hinner_bd : ∀ x ∈ Ω, |⟪∇ g x, ∇ u x⟫_ℝ| ≤ B₂ * CG := fun x hx ↦
    (abs_real_inner_le_norm _ _).trans (mul_le_mul (hgradg_norm x hx) (hgradu_norm x hx)
      (norm_nonneg _) ((norm_nonneg _).trans (hgradg_norm x hx)))
  have hdiv_bd : ∀ x ∈ Ω, |fderivDivergence F x| ≤ B₂ * CG + Cg * B₁ := fun x hx ↦ by
    rw [hdivF x hx]
    refine (abs_add_le _ _).trans (add_le_add (hinner_bd x hx) ?_)
    rw [abs_mul]
    have hgx : |g x| ≤ Cg := by simpa using hCg x (subset_closure hx)
    exact mul_le_mul hgx (hΔu x hx) (abs_nonneg _) ((abs_nonneg _).trans hgx)
  have hflux : ∀ x ∈ frontier Ω, ⟪F x, inwardUnitNormal Ω x⟫_ℝ = 0 := fun x hx ↦ by
    simp only [hF, hG, real_inner_smul_left, toDual_symm_apply, hDu_bdry x hx, mul_zero]
  obtain ⟨hdivI, hdiv0⟩ :=
    integral_fderivDivergence_eq_zero_of_flux hn2 hα₀ hα₁ hΩ hF_cont hF_cd hdiv_bd hflux
  -- integrability of the inner product term
  have hgradg_cont : ContinuousOn (∇ g) Ω :=
    (toDual ℝ E).symm.continuous.comp_continuousOn
      (hg.continuousOn_fderiv_of_isOpen hΩo le_rfl)
  have hgradu_cont : ContinuousOn (∇ u) Ω := hgrad_cd.continuousOn
  have hinnerI : IntegrableOn (fun x ↦ ⟪∇ g x, ∇ u x⟫_ℝ) Ω := by
    refine IntegrableOn.of_bound hfin
      ((hgradg_cont.inner hgradu_cont).aestronglyMeasurable hΩo.measurableSet) (B₂ * CG) ?_
    rw [ae_restrict_iff' hΩo.measurableSet]
    exact Filter.Eventually.of_forall fun x hx ↦ by
      rw [Real.norm_eq_abs]; exact hinner_bd x hx
  have hEq : EqOn (fun x ↦ fderivDivergence F x - ⟪∇ g x, ∇ u x⟫_ℝ) (fun x ↦ g x * Δ u x) Ω :=
    fun x hx ↦ by simp only [hdivF x hx]; ring
  have hgΔI : IntegrableOn (fun x ↦ g x * Δ u x) Ω :=
    (hdivI.sub hinnerI).congr_fun hEq hΩo.measurableSet
  refine ⟨hgΔI, hinnerI, ?_⟩
  rw [← setIntegral_congr_fun hΩo.measurableSet hEq, integral_sub hdivI hinnerI, hdiv0, zero_sub]

end Dockery.Proof
