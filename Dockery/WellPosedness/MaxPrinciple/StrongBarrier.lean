/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# A Gaussian barrier for the strong parabolic maximum principle

The function `Ψ(τ, x) = η (exp (−μτ − ‖x − y‖² / (4δ(τ + τ₀))) − κ)` on `ℝ × ℝⁿ`: its spatial
Laplacian (`laplacian_gaussBarrier`), its time derivative (`hasDerivAt_gaussBarrier`), its
spatial smoothness and its joint continuity away from `τ = −τ₀`. With
`q = 4δ(τ + τ₀)` and `D = ‖x − y‖²`,
`Δ_xΨ = η e^{…} (4D/q² − 2n/q)` and `∂_τΨ = η e^{…} (−μ + 4δD/q²)`, so
`∂_τΨ − δΔΨ = η e^{…} (2nδ/q − μ)`: `Ψ` is a subsolution of `∂_τ − δΔ + C` for `τ ≥ 0` once
`μ ≥ C + n/(2τ₀)`. Used in `Dockery.WellPosedness.MaxPrinciple.StrongStep`.

## References

* G. M. Lieberman, *Second Order Parabolic Differential Equations*, World Scientific, 1996,
  Chapter II, Lemma 2.6 (barrier lemma for the strong maximum principle; the barrier used here
  is a Gaussian one).
-/

public section

namespace Dockery.Internal.SMP

open Set Real
open scoped Laplacian

variable {n : ℕ}

/-- Derivative of the radial profile `r ↦ η (exp (b − r / q) − κ)`. -/
theorem deriv_gaussProfile (η b q κ : ℝ) :
    deriv (fun r : ℝ ↦ η * (Real.exp (b - r / q) - κ)) =
      fun r ↦ -(η / q) * Real.exp (b - r / q) := by
  funext r
  have h : HasDerivAt (fun r : ℝ ↦ η * (Real.exp (b - r / q) - κ))
      (η * (Real.exp (b - r / q) * (-(1 / q)))) r := by
    have h1 : HasDerivAt (fun r : ℝ ↦ b - r / q) (-(1 / q)) r := by
      simpa using ((hasDerivAt_id r).div_const q).const_sub b
    exact ((h1.exp).sub_const κ).const_mul η
  rw [h.deriv]
  ring

/-- Second derivative of the radial profile `r ↦ η (exp (b − r / q) − κ)`. -/
theorem deriv_deriv_gaussProfile (η b q κ : ℝ) :
    deriv (deriv (fun r : ℝ ↦ η * (Real.exp (b - r / q) - κ))) =
      fun r ↦ (η / q ^ 2) * Real.exp (b - r / q) := by
  rw [deriv_gaussProfile]
  funext r
  have h1 : HasDerivAt (fun r : ℝ ↦ b - r / q) (-(1 / q)) r := by
    simpa using ((hasDerivAt_id r).div_const q).const_sub b
  rw [(h1.exp.const_mul (-(η / q))).deriv]
  ring

/-- The radial profile is `C²`. -/
theorem contDiff_gaussProfile (η b q κ : ℝ) :
    ContDiff ℝ 2 (fun r : ℝ ↦ η * (Real.exp (b - r / q) - κ)) := by
  fun_prop

/-- Laplacian of the translated Gaussian `x ↦ η (exp (b − ‖x − y‖² / q) − κ)`. -/
theorem laplacian_gauss (η b q κ : ℝ) (y x : EuclideanSpace ℝ (Fin n)) :
    Δ (fun x : EuclideanSpace ℝ (Fin n) ↦ η * (Real.exp (b - ‖x - y‖ ^ 2 / q) - κ)) x =
      η * Real.exp (b - ‖x - y‖ ^ 2 / q) * (4 * ‖x - y‖ ^ 2 / q ^ 2 - 2 * n / q) := by
  set ρ : ℝ → ℝ := fun r ↦ η * (Real.exp (b - r / q) - κ) with hρ
  have hfun : (fun x : EuclideanSpace ℝ (Fin n) ↦ η * (Real.exp (b - ‖x - y‖ ^ 2 / q) - κ)) =
      fun x ↦ (fun w : EuclideanSpace ℝ (Fin n) ↦ ρ (‖w‖ ^ 2)) (x + -y) := by
    funext x
    simp [hρ, sub_eq_add_neg]
  rw [hfun, TauCeti.laplacian_comp_add_right (fun w ↦ ρ (‖w‖ ^ 2)) (-y)]
  simp only
  rw [(contDiff_gaussProfile η b q κ).laplacian_comp_norm_sq, deriv_deriv_gaussProfile,
    deriv_gaussProfile, finrank_euclideanSpace_fin, ← sub_eq_add_neg]
  ring

/-- The Gaussian barrier `Ψ(τ, x) = η (exp (−μτ − ‖x − y‖² / (4δ(τ + τ₀))) − κ)`, a subsolution
of `∂_τΨ ≤ δΔΨ − CΨ` for `τ ≥ 0` when `μ ≥ C + n / (2τ₀)`. -/
@[expose] noncomputable def gaussBarrier (η μ δ τ₀ κ : ℝ) (y : EuclideanSpace ℝ (Fin n)) (τ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  η * (Real.exp (-μ * τ - ‖x - y‖ ^ 2 / (4 * δ * (τ + τ₀))) - κ)

/-- Spatial Laplacian of the Gaussian barrier. -/
theorem laplacian_gaussBarrier (η μ δ τ₀ κ τ : ℝ) (y x : EuclideanSpace ℝ (Fin n)) :
    Δ (gaussBarrier η μ δ τ₀ κ y τ) x =
      η * Real.exp (-μ * τ - ‖x - y‖ ^ 2 / (4 * δ * (τ + τ₀))) *
        (4 * ‖x - y‖ ^ 2 / (4 * δ * (τ + τ₀)) ^ 2 - 2 * n / (4 * δ * (τ + τ₀))) :=
  laplacian_gauss η (-μ * τ) (4 * δ * (τ + τ₀)) κ y x

/-- The Gaussian barrier is `C²` in space. -/
theorem contDiff_gaussBarrier (η μ δ τ₀ κ τ : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ 2 (gaussBarrier η μ δ τ₀ κ y τ) := by
  have h2 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x - y‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  unfold gaussBarrier
  fun_prop

/-- Time derivative of the Gaussian barrier. -/
theorem hasDerivAt_gaussBarrier (η μ δ τ₀ κ τ : ℝ) (y x : EuclideanSpace ℝ (Fin n))
    (hq : 4 * δ * (τ + τ₀) ≠ 0) :
    HasDerivAt (fun σ ↦ gaussBarrier η μ δ τ₀ κ y σ x)
      (η * Real.exp (-μ * τ - ‖x - y‖ ^ 2 / (4 * δ * (τ + τ₀))) *
        (-μ + ‖x - y‖ ^ 2 * (4 * δ) / (4 * δ * (τ + τ₀)) ^ 2)) τ := by
  have hlin : HasDerivAt (fun σ : ℝ ↦ 4 * δ * (σ + τ₀)) (4 * δ) τ := by
    simpa using ((hasDerivAt_id τ).add_const τ₀).const_mul (4 * δ)
  have hinv : HasDerivAt (fun σ : ℝ ↦ ‖x - y‖ ^ 2 / (4 * δ * (σ + τ₀)))
      (-(‖x - y‖ ^ 2 * (4 * δ)) / (4 * δ * (τ + τ₀)) ^ 2) τ := by
    simpa using HasDerivAt.fun_div (hasDerivAt_const τ (‖x - y‖ ^ 2)) hlin hq
  have hexp : HasDerivAt (fun σ : ℝ ↦ -μ * σ - ‖x - y‖ ^ 2 / (4 * δ * (σ + τ₀)))
      (-μ - -(‖x - y‖ ^ 2 * (4 * δ)) / (4 * δ * (τ + τ₀)) ^ 2) τ := by
    simpa using ((hasDerivAt_id τ).const_mul (-μ)).fun_sub hinv
  have h := (hexp.exp.sub_const κ).const_mul η
  unfold gaussBarrier
  convert h using 1
  ring

/-- Joint continuity of the Gaussian barrier where `4δ(τ + τ₀) ≠ 0`. -/
theorem continuousOn_gaussBarrier (η μ δ τ₀ κ : ℝ) (y : EuclideanSpace ℝ (Fin n)) {S : Set ℝ}
    (hS : ∀ τ ∈ S, 4 * δ * (τ + τ₀) ≠ 0) :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ gaussBarrier η μ δ τ₀ κ y p.1 p.2)
      (S ×ˢ univ) := by
  unfold gaussBarrier
  have hden : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ 4 * δ * (p.1 + τ₀))
      (S ×ˢ univ) := by fun_prop
  have hdiv := (show Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ ‖p.2 - y‖ ^ 2) by
    fun_prop).continuousOn.div hden (fun p hp ↦ hS p.1 hp.1)
  exact continuousOn_const.mul
    ((((continuous_const.mul continuous_fst).continuousOn).sub hdiv).rexp.sub continuousOn_const)

end Dockery.Internal.SMP
