/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.WellPosedness.OneDimension.Annulus.Geometry
public import Dockery.WellPosedness.Neumann.PointwiseClass
import Dockery.WellPosedness.OneDimension.Identification
import TauCeti.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Calculus of the annulus lift

For `g : ℝ¹ → ℝ` and the radial projection `ρ(y) = (‖y‖ - s) e₀`, the lift `U = g ∘ ρ` is the
radial function `y ↦ F(‖y‖)` with profile `F(r) = g((r - s) e₀)`, so
`ΔU(y) = F''(‖y‖) + F'(‖y‖)/‖y‖` (TauCeti `ContDiffAt.laplacian_comp_norm`, dimension two), while
`Δg(ρ y) = F''(‖y‖)`. With the drift `β(y) = -y/‖y‖²`, `DU(y) β(y) = -F'(‖y‖)/‖y‖`, hence

  `ΔU(y) + DU(y) β(y) = Δg(ρ y)`   (`laplacian_lift_add_drift`).

The Neumann class lifts: if `z ∈ IsNeumannSlab a b Ω` then `z(t, ρ ·) ∈ IsNeumannSlab a b A` on the
annulus `A` (`isNeumannSlab_lift`); the Neumann condition on `∂A` holds because in dimension one
`Dz(e) = 0` at every boundary point (`Dockery.Internal.N1D.eq_zero_of_apply_inwardUnitNormal_one`).

The drift `-β(y) = y/‖y‖²` is replaced off `{‖y‖ ≥ 1}` by a globally smooth field
(`smoothDrift`), as needed for PaperLib's Hölder coefficient class.

## Main statements

* `Dockery.Internal.ANN.hasFDerivAt_radialProj`.
* `Dockery.Internal.ANN.laplacian_lift_add_drift`.
* `Dockery.Internal.ANN.isNeumannSlab_lift`.
* `Dockery.Internal.ANN.smoothDrift`, `Dockery.Internal.ANN.contDiff_smoothDrift`,
  `Dockery.Internal.ANN.smoothDrift_eq`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §1, (1.1) (case `n = 1`).
-/

public section

noncomputable section

namespace Dockery.Internal.ANN

open Set Filter Topology TauCeti.PDE Dockery.Internal.Bridge
open ReactionDiffusionLib.ObliqueProblem.BaseProblemOneDim
open scoped NNReal ContDiff Laplacian InnerProductSpace

/-- `E₁` is `ℝ¹`. -/
local notation "E₁" => EuclideanSpace ℝ (Fin 1)
/-- `E₂` is `ℝ²`. -/
local notation "E₂" => EuclideanSpace ℝ (Fin 2)

variable {Ω : Set E₁} {s : ℝ}

/-- The drift of the annulus lift, `β(y) = -y/‖y‖²`. -/
@[expose] def liftDrift (y : E₂) : E₂ := -(‖y‖ ^ 2)⁻¹ • y

theorem norm_liftDrift {y : E₂} (hy : y ≠ 0) : ‖liftDrift y‖ = ‖y‖⁻¹ := by
  have h : 0 < ‖y‖ := norm_pos_iff.2 hy
  rw [liftDrift, norm_smul, norm_neg, norm_inv, norm_pow, norm_norm]
  field_simp

theorem norm_liftDrift_le {y : E₂} (hy : 1 ≤ ‖y‖) : ‖liftDrift y‖ ≤ 1 := by
  have hy0 : y ≠ 0 := by
    intro h
    rw [h, norm_zero] at hy
    linarith
  rw [norm_liftDrift hy0]
  exact inv_le_one_of_one_le₀ hy

/-- The derivative of the radial projection. -/
@[expose] def radialProjDeriv (y : E₂) : E₂ →L[ℝ] E₁ :=
  (lineIso.toContinuousLinearEquiv : ℝ →L[ℝ] E₁).comp (‖y‖⁻¹ • innerSL ℝ y)

theorem hasFDerivAt_radialProj (s : ℝ) {y : E₂} (hy : y ≠ 0) :
    HasFDerivAt (radialProj s) (radialProjDeriv y) y :=
  lineIso.toContinuousLinearEquiv.hasFDerivAt.comp y
    ((TauCeti.hasFDerivAt_norm_of_ne hy).sub_const s)

theorem continuousOn_radialProjDeriv : ContinuousOn radialProjDeriv {y : E₂ | y ≠ 0} := by
  have h1 : ContinuousOn (fun y : E₂ ↦ ‖y‖⁻¹ • innerSL ℝ y) {y : E₂ | y ≠ 0} :=
    (continuous_norm.continuousOn.inv₀ fun y hy ↦ norm_ne_zero_iff.2 hy).smul
      (innerSL ℝ).continuous.continuousOn
  exact (ContinuousLinearMap.compL ℝ E₂ ℝ E₁
    (lineIso.toContinuousLinearEquiv : ℝ →L[ℝ] E₁)).continuous.comp_continuousOn h1

theorem contDiffAt_radialProj (s : ℝ) {y : E₂} (hy : y ≠ 0) {k : WithTop ℕ∞} :
    ContDiffAt ℝ k (radialProj s) y :=
  lineIso.toContinuousLinearEquiv.contDiff.contDiffAt.comp y
    ((contDiffAt_norm ℝ hy).sub contDiffAt_const)

/-- **The lifted Laplacian plus the drift is the one-dimensional Laplacian.** -/
theorem laplacian_lift_add_drift (hΩ : IsOpen Ω) {g : E₁ → ℝ} (hg : ContDiffOn ℝ 2 g Ω)
    {y : E₂} (hy0 : y ≠ 0) (hy : radialProj s y ∈ Ω) :
    Δ (fun y ↦ g (radialProj s y)) y + fderiv ℝ (fun y ↦ g (radialProj s y)) y (liftDrift y) =
      Δ g (radialProj s y) := by
  set F : ℝ → ℝ := fun r ↦ g (lineIso (r + -s)) with hFdef
  have hgF : (fun y : E₂ ↦ g (radialProj s y)) = fun y ↦ F ‖y‖ := by
    funext y
    simp [F, radialProj, sub_eq_add_neg]
  have hnorm : 0 < ‖y‖ := norm_pos_iff.2 hy0
  have hgat : ContDiffAt ℝ 2 g (lineIso (‖y‖ + -s)) := by
    refine hg.contDiffAt (hΩ.mem_nhds ?_)
    simpa [radialProj, sub_eq_add_neg] using hy
  have hin : ContDiffAt ℝ 2 (fun r : ℝ ↦ lineIso (r + -s)) ‖y‖ :=
    (lineIso.toContinuousLinearEquiv.contDiff.comp (contDiff_id.add contDiff_const)).contDiffAt
  have hFat : ContDiffAt ℝ 2 F ‖y‖ := hgat.comp ‖y‖ hin
  -- the two-dimensional Laplacian
  have hΔ2 := hFat.laplacian_comp_norm hy0
  simp only [finrank_euclideanSpace_fin] at hΔ2
  -- the drift term
  have hfd : HasFDerivAt (fun y : E₂ ↦ F ‖y‖) (deriv F ‖y‖ • (‖y‖⁻¹ • innerSL ℝ y)) y :=
    (hFat.differentiableAt (by norm_num)).hasDerivAt.comp_hasFDerivAt y
      (TauCeti.hasFDerivAt_norm_of_ne hy0)
  have hdrift : fderiv ℝ (fun y : E₂ ↦ F ‖y‖) y (liftDrift y) = -(deriv F ‖y‖ / ‖y‖) := by
    rw [hfd.fderiv, liftDrift]
    simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul,
      inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  -- the one-dimensional Laplacian
  have hΔ1 : Δ g (radialProj s y) = deriv (deriv F) ‖y‖ := by
    have h1 := congrFun (TauCeti.laplacian_comp_add_right (g ∘ lineIso) (-s)) ‖y‖
    have h2 := congrFun (TauCeti.laplacian_comp_linearIsometryEquiv_right lineIso g) (‖y‖ + -s)
    have h3 : Δ F ‖y‖ = deriv (deriv F) ‖y‖ := by
      rw [InnerProductSpace.laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ,
        iteratedDeriv_one]
    simp only [Function.comp_apply] at h1 h2
    rw [radialProj, sub_eq_add_neg, ← h2, ← h1]
    exact h3
  rw [hgF, hΔ2, hdrift, hΔ1]
  push_cast
  ring

/-- **The Neumann class lifts to the annulus.** -/
theorem isNeumannSlab_lift {hn : 0 < 1} {α : ℝ≥0} (hΩ : IsC2AlphaDomain hn Ω α)
    (hs : ∀ x ∈ closure Ω, 1 ≤ x 0 + s) {a b : ℝ} {z : ℝ → E₁ → ℝ}
    (hz : IsNeumannSlab a b Ω z) :
    IsNeumannSlab a b (annulus Ω s) (fun t y ↦ z t (radialProj s y)) := by
  have hΩo : IsOpen Ω := hΩ.isOpen
  have hA : IsOpen (annulus Ω s) := isOpen_annulus hΩo
  have hne : ∀ y ∈ closure (annulus Ω s), y ≠ 0 := fun y hy ↦ ne_zero_of_mem_closure hs hy
  refine ⟨?_, fun t ht y hy ↦ hz.2.1 t ht _ hy, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hmap : MapsTo (fun q : ℝ × E₂ ↦ (q.1, radialProj s q.2))
        (Icc a b ×ˢ closure (annulus Ω s)) (Icc a b ×ˢ closure Ω) :=
      fun q hq ↦ ⟨hq.1, closure_annulus_subset hq.2⟩
    exact hz.1.comp (continuous_fst.prodMk
      ((continuous_radialProj s).comp continuous_snd)).continuousOn hmap
  · intro y hy
    exact ((hz.2.2.1 t ht).contDiffAt (hΩo.mem_nhds hy)).comp y
      (contDiffAt_radialProj s (hne y (subset_closure hy))) |>.contDiffWithinAt
  · obtain ⟨Dz, hDzc, hDzeq, hDzν⟩ := hz.2.2.2 t ht
    refine ⟨fun y ↦ (Dz (radialProj s y)).comp (radialProjDeriv y), ?_, fun y hy ↦ ?_,
      fun y hy ↦ ?_⟩
    · exact (hDzc.comp (continuous_radialProj s).continuousOn
        fun y hy ↦ closure_annulus_subset hy).clm_comp
        (continuousOn_radialProjDeriv.mono fun y hy ↦ hne y hy)
    · have hzd : DifferentiableAt ℝ (z t) (radialProj s y) :=
        ((hz.2.2.1 t ht).contDiffAt (hΩo.mem_nhds hy)).differentiableAt (by norm_num)
      have hcomp := hzd.hasFDerivAt.comp y
        (hasFDerivAt_radialProj s (hne y (subset_closure hy)))
      rw [← hDzeq hy] at hcomp
      exact hcomp.fderiv.symm
    · have he : radialProj s y ∈ frontier Ω := frontier_annulus_subset hΩo hy
      have h0 : Dz (radialProj s y) = 0 :=
        Dockery.Internal.N1D.eq_zero_of_apply_inwardUnitNormal_one hΩ he (hDzν _ he)
      simp [h0]

/-- The denominator of `smoothDrift`. -/
@[expose] def driftDenom (y : E₂) : ℝ := ‖y‖ ^ 2 + Real.smoothTransition (1 - ‖y‖ ^ 2)

theorem driftDenom_pos (y : E₂) : 0 < driftDenom y := by
  rw [driftDenom]
  rcases lt_or_ge (‖y‖ ^ 2) 1 with h | h
  · have := Real.smoothTransition.pos_of_pos (x := 1 - ‖y‖ ^ 2) (by linarith)
    positivity
  · have := Real.smoothTransition.nonneg (1 - ‖y‖ ^ 2)
    linarith

/-- A globally smooth field equal to `y/‖y‖² = -β(y)` on `{‖y‖ ≥ 1}`. -/
@[expose] def smoothDrift (y : E₂) : E₂ := (driftDenom y)⁻¹ • y

theorem contDiff_smoothDrift {k : ℕ} : ContDiff ℝ k smoothDrift := by
  have hd : ContDiff ℝ k driftDenom :=
    (contDiff_norm_sq ℝ).add (Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_norm_sq ℝ)))
  exact (hd.inv fun y ↦ (driftDenom_pos y).ne').smul contDiff_id

theorem smoothDrift_eq {y : E₂} (hy : 1 ≤ ‖y‖) : smoothDrift y = -liftDrift y := by
  have h : Real.smoothTransition (1 - ‖y‖ ^ 2) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by nlinarith)
  rw [smoothDrift, driftDenom, h, add_zero, liftDrift, neg_smul, neg_neg]

end Dockery.Internal.ANN
