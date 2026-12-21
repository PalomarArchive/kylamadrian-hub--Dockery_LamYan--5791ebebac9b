/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.WellPosedness.Neumann.Comparison
public import TauCeti.Analysis.PDE.Parabolic.SpaceTime.Basic
import Dockery.WellPosedness.OneDimension.Barrier
import ReactionDiffusionLib.ObliqueProblem.Internal.MaximumPrinciple.InteriorBall

/-!
# Identification of a Neumann solution with a symmetric whole-line solution (`n = 1`)

In dimension one the Neumann condition at a boundary point `e` of a `C^{2,α}` domain says that the
whole derivative vanishes, `Dz(e) = 0`, because the inward normal `ν(e)` spans `ℝ¹`
(`eq_zero_of_apply_inwardUnitNormal_one`). Consequences:

* the Neumann class `IsNeumannSlab` passes from `Ω` to every subset `Ω' ⊆ Ω` whose boundary
  points are boundary points of `Ω` (e.g. a union of components;
  `IsNeumannSlab.restrict_one`);
* a function `U(t, ·) ∈ C²(ℝ¹)` that is symmetric about every boundary point of `Ω`,
  `U(t, 2e - x) = U(t, x)`, satisfies the Neumann condition (`fderiv_eq_zero_of_symm`) and lies in
  `IsNeumannSlab` (`isNeumannSlab_of_symm`);
* if such a `U` solves `∂ₜU = ΔU - c U + f` in `(0, T) × Ω` and `U(0) = z(0)` on `Ω̄`, then
  `U = z` on `[0, T] × Ω̄` for every `z ∈ IsNeumannSlab 0 T Ω` solving the same equation
  (`eqOn_of_symm_solution`), by the Bridge uniqueness with the one-dimensional barrier.

This is the identification step of the reflection route: the solution of the whole-line problem
with the even, periodic extension of the data is symmetric about the end points of a component,
hence is the given Neumann solution there. No `C²` matching of the reflected Neumann solution
across the end points is needed (it is not available in the pointwise class, which only controls
`Dz` up to the boundary).

## Main statements

* `Dockery.Internal.N1D.eq_zero_of_apply_inwardUnitNormal_one`.
* `Dockery.Internal.N1D.IsNeumannSlab.restrict_one`.
* `Dockery.Internal.N1D.fderiv_eq_zero_of_symm`.
* `Dockery.Internal.N1D.isNeumannSlab_of_symm`.
* `Dockery.Internal.N1D.eqOn_of_symm_solution`.

## References

* G. M. Lieberman, *Second Order Parabolic Differential Equations*, World Scientific, 1996,
  Ch. II, Theorem 2.9 (uniqueness with oblique boundary conditions).
* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, the system (1.1)
  for `n = 1`.
-/

public section

namespace Dockery.Internal.N1D

open Set TauCeti TauCeti.PDE TauCeti.ParabolicSpaceTime Dockery.Internal.Bridge
open scoped NNReal Laplacian

/-- `ℝ¹`. -/
local notation "E₁" => EuclideanSpace ℝ (Fin 1)

/-- The inward unit normal at a boundary point of a one-dimensional `C^{2,α}` domain has a
nonzero coordinate. -/
theorem inwardUnitNormal_apply_zero_ne_zero {hn : 0 < 1} {α : ℝ≥0} {Ω : Set E₁}
    (hΩ : IsC2AlphaDomain hn Ω α) {e : E₁} (he : e ∈ frontier Ω) :
    inwardUnitNormal Ω e 0 ≠ 0 := by
  have hν := (ReactionDiffusionLib.ObliqueProblem.exists_ball_subset_of_isC2AlphaDomain
    hΩ he).1
  intro h
  have : inwardUnitNormal Ω e = 0 := by
    ext j
    rw [Subsingleton.elim j 0, h]
    rfl
  rw [this, norm_zero] at hν
  exact zero_ne_one hν

/-- **Neumann condition in `ℝ¹`.** At a boundary point of a one-dimensional `C^{2,α}` domain,
a linear form vanishing on the inward normal vanishes. -/
theorem eq_zero_of_apply_inwardUnitNormal_one {hn : 0 < 1} {α : ℝ≥0} {Ω : Set E₁}
    (hΩ : IsC2AlphaDomain hn Ω α) {e : E₁} (he : e ∈ frontier Ω) {D : E₁ →L[ℝ] ℝ}
    (hD : D (inwardUnitNormal Ω e) = 0) : D = 0 := by
  have hν0 := inwardUnitNormal_apply_zero_ne_zero hΩ he
  ext1 v
  have hv : v = (v 0 / inwardUnitNormal Ω e 0) • inwardUnitNormal Ω e := by
    ext j
    rw [Subsingleton.elim j 0, PiLp.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hν0]
  rw [hv, map_smul, hD, smul_zero, zero_apply]

/-- **Restriction to a union of components.** If `Ω` is a one-dimensional `C^{2,α}` domain,
`Ω' ⊆ Ω` and every boundary point of `Ω'` is a boundary point of `Ω`, the Neumann class passes
from `Ω` to `Ω'` (in `ℝ¹` the Neumann condition is `Dz(e) = 0`, independent of the normal). -/
theorem IsNeumannSlab.restrict_one {hn : 0 < 1} {α : ℝ≥0} {Ω Ω' : Set E₁}
    (hΩ : IsC2AlphaDomain hn Ω α) (hsub : Ω' ⊆ Ω)
    (hfr : frontier Ω' ⊆ frontier Ω) {a b : ℝ} {z : ℝ → E₁ → ℝ}
    (hz : IsNeumannSlab a b Ω z) : IsNeumannSlab a b Ω' z := by
  obtain ⟨hc, hd, h2, hD⟩ := hz
  have hcl : closure Ω' ⊆ closure Ω := closure_mono hsub
  refine ⟨hc.mono (prod_mono subset_rfl hcl), fun t ht x hx ↦ hd t ht x (hsub hx),
    fun t ht ↦ (h2 t ht).mono hsub, fun t ht ↦ ?_⟩
  obtain ⟨Dz, hDc, hDeq, hDν⟩ := hD t ht
  refine ⟨Dz, hDc.mono hcl, hDeq.mono hsub, fun e he ↦ ?_⟩
  rw [eq_zero_of_apply_inwardUnitNormal_one hΩ (hfr he) (hDν e (hfr he)),
    zero_apply]

/-- A function on `ℝ¹` symmetric about `e` and differentiable at `e` has zero derivative
there. -/
theorem fderiv_eq_zero_of_symm {h : E₁ → ℝ} {e : E₁} (hsym : ∀ x, h ((2 : ℝ) • e - x) = h x)
    (hd : DifferentiableAt ℝ h e) : fderiv ℝ h e = 0 := by
  have hσe : (2 : ℝ) • e - e = e := by rw [two_smul, add_sub_cancel_right]
  have hσ : HasFDerivAt (fun x : E₁ ↦ (2 : ℝ) • e - x) (-ContinuousLinearMap.id ℝ E₁) e := by
    simpa using (hasFDerivAt_id e).const_sub ((2 : ℝ) • e)
  have hd' : DifferentiableAt ℝ h ((2 : ℝ) • e - e) := by rwa [hσe]
  have hcomp := hd'.hasFDerivAt.comp e hσ
  rw [hσe, show (h ∘ fun x ↦ (2 : ℝ) • e - x) = h from funext hsym] at hcomp
  have huniq := hcomp.unique hd.hasFDerivAt
  ext1 v
  have hv := congrArg (fun L : E₁ →L[ℝ] ℝ ↦ L v) huniq
  simp only [ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.id_apply, map_neg] at hv
  rw [zero_apply]
  linarith

/-- **Symmetric whole-line functions are Neumann.** If `U` is continuous on `[a, b] × Ω̄`,
differentiable in time and `C²` on `ℝ¹` in space for `t ∈ (a, b)`, and symmetric about every
boundary point of `Ω`, then `U ∈ IsNeumannSlab a b Ω`. -/
theorem isNeumannSlab_of_symm {Ω : Set E₁} {a b : ℝ} {U : ℝ → E₁ → ℝ}
    (hUc : ContinuousOn (fun q : ℝ × E₁ ↦ U q.1 q.2) (Icc a b ×ˢ closure Ω))
    (hUt : ∀ t ∈ Ioo a b, ∀ x ∈ Ω, DifferentiableAt ℝ (fun s ↦ U s x) t)
    (hU2 : ∀ t ∈ Ioo a b, ContDiff ℝ 2 (U t))
    (hsym : ∀ t ∈ Ioo a b, ∀ e ∈ frontier Ω, ∀ x, U t ((2 : ℝ) • e - x) = U t x) :
    IsNeumannSlab a b Ω U := by
  refine ⟨hUc, hUt, fun t ht ↦ (hU2 t ht).contDiffOn, fun t ht ↦ ?_⟩
  have h1 : ContDiff ℝ 1 (U t) := (hU2 t ht).of_le (by norm_num)
  refine ⟨fderiv ℝ (U t), (h1.continuous_fderiv one_ne_zero).continuousOn, fun _ _ ↦ rfl,
    fun e he ↦ ?_⟩
  rw [fderiv_eq_zero_of_symm (hsym t ht e he) ((hU2 t ht).differentiable (by norm_num) e),
    zero_apply]

/-- **Identification (`n = 1`).** Let `z ∈ IsNeumannSlab 0 T Ω` and `U` (continuous on
`[0, T] × Ω̄`, differentiable in time, `C²(ℝ¹)` in space, symmetric about every boundary point
of `Ω`) both solve `∂ₜw = Δw - c w + f` in `(0, T) × Ω`, with `-c ≤ K`, and `U(0) = z(0)` on
`Ω̄`. Then `z = U` on `[0, T] × Ω̄`. -/
theorem eqOn_of_symm_solution {hn : 0 < 1} {α : ℝ≥0} {Ω : Set E₁}
    (hΩ : IsC2AlphaDomain hn Ω α) {T K : ℝ} {c f : ParabolicSpaceTime E₁ → ℝ}
    (hc : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, -c (ofCoords x t) ≤ K) {z U : ℝ → E₁ → ℝ}
    (hz : IsNeumannSlab 0 T Ω z)
    (heq : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
      deriv (fun s ↦ z s x) t = Δ (z t) x - c (ofCoords x t) * z t x + f (ofCoords x t))
    (hUc : ContinuousOn (fun q : ℝ × E₁ ↦ U q.1 q.2) (Icc 0 T ×ˢ closure Ω))
    (hUt : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, DifferentiableAt ℝ (fun s ↦ U s x) t)
    (hU2 : ∀ t ∈ Ioo 0 T, ContDiff ℝ 2 (U t))
    (hsym : ∀ t ∈ Ioo 0 T, ∀ e ∈ frontier Ω, ∀ x, U t ((2 : ℝ) • e - x) = U t x)
    (hUeq : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
      deriv (fun s ↦ U s x) t = Δ (U t) x - c (ofCoords x t) * U t x + f (ofCoords x t))
    (h0 : ∀ x ∈ closure Ω, z 0 x = U 0 x) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω, z t x = U t x :=
  eqOn_of_neumann_linear hΩ (hasNeumannBarrier_one hΩ) zero_le_one
    (c := fun t x ↦ -c (ofCoords x t)) (f := fun t x ↦ f (ofCoords x t)) hz
    (isNeumannSlab_of_symm hUc hUt hU2 hsym) hc
    (fun t ht x hx ↦ by rw [heq t ht x hx]; ring)
    (fun t ht x hx ↦ by rw [hUeq t ht x hx]; ring) h0

end Dockery.Internal.N1D
