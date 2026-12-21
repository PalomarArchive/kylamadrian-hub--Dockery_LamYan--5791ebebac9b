/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import PaperLib.Analysis.ParabolicEllipticSchauder.NeumannSpaces
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Algebra.Monoid

/-!
# Continuity of the Hessian from continuity of the second partial derivatives

On `ℝⁿ`, the norm of the difference of two Hessians `D²f(x) − D²g(y)` (as continuous bilinear
maps, `iteratedFDeriv ℝ 2`) is bounded by the sum of the differences of the second partials
`∂ᵢ∂ⱼ` (`norm_iteratedFDeriv_two_sub_le`). Hence a family of `C²` functions whose second
partials are jointly continuous has a jointly continuous Hessian
(`continuousOn_iteratedFDeriv_two`). `fderiv_fderiv_apply_eq_spatialSecondPartial` identifies
PaperLib's `spatialSecondPartial` with `D²v(eᵢ, eⱼ)`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §1, (H) (global classical solutions of (1.1)).
-/

public section

namespace Dockery.Internal.A2

open Set Filter Topology
open scoped Gradient

variable {n : ℕ}

/-- `𝔼` is `EuclideanSpace ℝ (Fin n)` for the ambient `n`. -/
local macro "𝔼" : term => `(EuclideanSpace ℝ (Fin $(Lean.mkIdent `n)))

/-- The standard basis vector `eᵢ`. -/
local notation "e" i => EuclideanSpace.single i (1 : ℝ)

/-- Coordinate expansion of a bilinear map on `ℝⁿ`. -/
theorem clm_apply_eq_sum (B : 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ) (v w : 𝔼) :
    B v w = ∑ i, ∑ j, v i * w j * B (e i) (e j) := by
  have hv : ∑ i, v i • (e i) = v := by
    simpa [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v
  have hw : ∑ j, w j • (e j) = w := by
    simpa [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr w
  conv_lhs => rw [← hv, ← hw]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- **Hessian difference bounded by the partials.** -/
theorem norm_iteratedFDeriv_two_sub_le (f g : 𝔼 → ℝ) (x y : 𝔼) :
    ‖iteratedFDeriv ℝ 2 f x - iteratedFDeriv ℝ 2 g y‖ ≤
      ∑ i, ∑ j, |fderiv ℝ (fderiv ℝ f) x (e i) (e j) - fderiv ℝ (fderiv ℝ g) y (e i) (e j)| := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m ↦ ?_
  rw [sub_apply, iteratedFDeriv_two_apply, iteratedFDeriv_two_apply,
    clm_apply_eq_sum, clm_apply_eq_sum, ← Finset.sum_sub_distrib, Fin.prod_univ_two,
    Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  have h0 : |m 0 i| ≤ ‖m 0‖ := by
    have := PiLp.norm_apply_le (m 0) i; rwa [Real.norm_eq_abs] at this
  have h1 : |m 1 j| ≤ ‖m 1‖ := by
    have := PiLp.norm_apply_le (m 1) j; rwa [Real.norm_eq_abs] at this
  rw [show m 0 i * m 1 j * fderiv ℝ (fderiv ℝ f) x (e i) (e j) -
      m 0 i * m 1 j * fderiv ℝ (fderiv ℝ g) y (e i) (e j) =
      m 0 i * m 1 j * (fderiv ℝ (fderiv ℝ f) x (e i) (e j) -
        fderiv ℝ (fderiv ℝ g) y (e i) (e j)) by ring, abs_mul, abs_mul]
  have : |m 0 i| * |m 1 j| ≤ ‖m 0‖ * ‖m 1‖ :=
    mul_le_mul h0 h1 (abs_nonneg _) (norm_nonneg _)
  nlinarith [abs_nonneg (fderiv ℝ (fderiv ℝ f) x (e i) (e j) -
    fderiv ℝ (fderiv ℝ g) y (e i) (e j))]

/-- **Joint continuity of the Hessian from joint continuity of the second partials.** -/
theorem continuousOn_iteratedFDeriv_two {X : Type*} {tX : TopologicalSpace X} {w : X → 𝔼 → ℝ}
    {φ : X → 𝔼} {S : Set X}
    (h : ∀ i j : Fin n,
      ContinuousOn (fun p ↦ fderiv ℝ (fderiv ℝ (w p)) (φ p) (e i) (e j)) S) :
    ContinuousOn (fun p ↦ iteratedFDeriv ℝ 2 (w p) (φ p)) S := by
  intro p hp
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun q ↦ ∑ i, ∑ j, |fderiv ℝ (fderiv ℝ (w q)) (φ q) (e i) (e j) -
      fderiv ℝ (fderiv ℝ (w p)) (φ p) (e i) (e j)|) (𝓝[S] p) (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ : Finset (Fin n)) fun i _ ↦
      tendsto_finsetSum (Finset.univ : Finset (Fin n)) fun j _ ↦
        (((h i j p hp).sub (continuousWithinAt_const
          (b := fderiv ℝ (fderiv ℝ (w p)) (φ p) (e i) (e j)))).abs).tendsto
    simpa using this
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun q ↦ norm_iteratedFDeriv_two_sub_le (w q) (w p) (φ q) (φ p)) hlim

/-- PaperLib's `spatialSecondPartial i j v x` is `D²v(x)(eᵢ, eⱼ)`. -/
theorem fderiv_fderiv_apply_eq_spatialSecondPartial {v : 𝔼 → ℝ} (hv : ContDiff ℝ 2 v)
    (x : 𝔼) (i j : Fin n) :
    fderiv ℝ (fderiv ℝ v) x (e i) (e j) = TauCeti.PDE.spatialSecondPartial i j v x := by
  rw [TauCeti.PDE.spatialSecondPartial_apply]
  have hfun : (fun y ↦ gradient v y j) = fun y ↦ fderiv ℝ v y (e j) := by
    funext y; exact TauCeti.PDE.gradient_apply_eq_fderiv v y j
  have hd : DifferentiableAt ℝ (fderiv ℝ v) x :=
    (hv.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x
  have hD : HasFDerivAt (fun y ↦ fderiv ℝ v y (e j))
      ((fderiv ℝ v x).comp (0 : 𝔼 →L[ℝ] 𝔼) + (fderiv ℝ (fderiv ℝ v) x).flip (e j)) x :=
    hd.hasFDerivAt.clm_apply (hasFDerivAt_const (e j) x)
  rw [hfun, hD.fderiv]
  simp

end Dockery.Internal.A2
