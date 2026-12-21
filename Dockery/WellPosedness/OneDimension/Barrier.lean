/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.WellPosedness.Neumann.MaxPrinciple
import Dockery.WellPosedness.Neumann.DivergenceAllDims
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import ReactionDiffusionLib.ObliqueProblem.Internal.MaximumPrinciple.InteriorBall

/-!
# The Neumann barrier in dimension one

The weak maximum principle, comparison and uniqueness of `Dockery.Internal.Bridge` hold in every
dimension once a Neumann barrier `HasNeumannBarrier Ω` is available; for `n ≥ 2` it comes from
PaperLib (`Dockery.Internal.Bridge.exists_neumann_barrier`). This file supplies it for `n = 1`.

One-dimensional construction. The boundary of a bounded `C^{2,α}` domain `Ω ⊆ ℝ¹` is finite
(`Dockery.Internal.N1.frontier_finite_one`) and the inward unit normal `ν(e)` at `e ∈ ∂Ω` has
norm one, so `ν(e)₀ ≠ 0`. Let `P` be the Lagrange polynomial with `P(e₀) = -1 / ν(e)₀` at the
finitely many nodes `e₀`, `g(x) = ∫₀ˣ P`, and `ψ(x) = g(x₀)`. Then `ψ ∈ C²(ℝ¹)` and
`Dψ(e) ν(e) = P(e₀) ν(e)₀ = -1` at every boundary point; boundedness of `ψ` and `Δψ` on `Ω̄`
follows from compactness. No information on which end point is a left or a right end is needed.

## Main statements

* `Dockery.Internal.N1D.hasNeumannBarrier_one` (`n = 1`).
* `Dockery.Internal.N1D.hasNeumannBarrier_all` (`n ≥ 1`, dispatching to the `n ≥ 2` barrier).

## References

* G. M. Lieberman, *Second Order Parabolic Differential Equations*, World Scientific, 1996,
  Ch. II, Theorem 2.9 (comparison with oblique boundary conditions; barrier argument).
* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, the system (1.1)
  for `n = 1`.
-/

public section

namespace Dockery.Internal.N1D

open Set Polynomial TauCeti.PDE
open scoped NNReal Laplacian

/-- A `C²` function on `ℝ` with prescribed derivatives at finitely many points: the
antiderivative of the Lagrange interpolation polynomial. -/
theorem exists_contDiff_hasDerivAt_eq (s : Finset ℝ) (v : ℝ → ℝ) :
    ∃ g : ℝ → ℝ, ContDiff ℝ 2 g ∧ ∀ t ∈ s, HasDerivAt g (v t) t := by
  set P : ℝ[X] := Lagrange.interpolate s id v
  have hPc : Continuous fun t ↦ P.eval t := P.continuous
  have hd : ∀ x, HasDerivAt (fun x ↦ ∫ t in (0 : ℝ)..x, P.eval t) (P.eval x) x :=
    fun x ↦ (hPc.integral_hasStrictDerivAt 0 x).hasDerivAt
  refine ⟨fun x ↦ ∫ t in (0 : ℝ)..x, P.eval t, ?_, fun t ht ↦ ?_⟩
  · have hderiv : deriv (fun x ↦ ∫ t in (0 : ℝ)..x, P.eval t) = fun x ↦ P.eval x :=
      funext fun x ↦ (hd x).deriv
    change ContDiff ℝ (1 + 1) _
    refine contDiff_succ_iff_deriv.2 ⟨fun x ↦ (hd x).differentiableAt, by simp, ?_⟩
    rw [hderiv]
    simpa [Polynomial.aeval_def] using contDiff_aeval (𝕜 := ℝ) P 1
  · have h := hd t
    have hnode : P.eval t = v t :=
      Lagrange.eval_interpolate_at_node v Function.injective_id.injOn ht
    rwa [hnode] at h

/-- **Neumann barrier, `n = 1`.** Every bounded `C^{2,α}` domain `Ω ⊆ ℝ¹` carries a Neumann
barrier: `ψ ∈ C²(ℝ¹)`, bounded on `Ω̄`, with bounded Laplacian on `Ω` and
`Dψ(e) ν_in(e) ≤ -1` at every boundary point `e`. -/
theorem hasNeumannBarrier_one {hn : 0 < 1} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin 1))}
    (hΩ : IsC2AlphaDomain hn Ω α) : Bridge.HasNeumannBarrier (n := 1) Ω := by
  have hfin := N1.frontier_finite_one hΩ
  set s : Finset ℝ := hfin.toFinset.image fun e ↦ e 0
  obtain ⟨g, hg2, hg⟩ := exists_contDiff_hasDerivAt_eq s
    (fun t ↦ -(inwardUnitNormal Ω (N1.lineEquiv t) 0)⁻¹)
  set π : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  set ψ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ g (x 0) with hψdef
  have hψeq : ψ = g ∘ π := rfl
  have hψ2 : ContDiff ℝ 2 ψ := hψeq ▸ hg2.comp π.contDiff
  have hK := hΩ.isCompact_closure
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn hψ2.continuous.continuousOn
  have hΔc : Continuous (Δ ψ) := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    exact continuous_finsetSum _ fun i _ ↦
      (continuous_eval_const _).comp (hψ2.continuous_iteratedFDeriv le_rfl)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hΔc.continuousOn
  refine ⟨ψ, hψ2, ⟨max A 0, le_max_right _ _, fun x hx ↦ ?_⟩,
    ⟨max B 0, le_max_right _ _, fun x hx ↦ ?_⟩, fun x hx ↦ ?_⟩
  · exact (Real.norm_eq_abs _ ▸ hA x hx).trans (le_max_left _ _)
  · exact (Real.norm_eq_abs _ ▸ hB x (subset_closure hx)).trans (le_max_left _ _)
  · have hxs : x 0 ∈ s := Finset.mem_image.2 ⟨x, hfin.mem_toFinset.2 hx, rfl⟩
    have hline : N1.lineEquiv (x 0) = x := by
      ext j
      rw [Subsingleton.elim j 0, N1.lineEquiv_apply]
    set ν := inwardUnitNormal Ω x with hνdef
    have hν := (ReactionDiffusionLib.ObliqueProblem.exists_ball_subset_of_isC2AlphaDomain
      hΩ hx).1
    have hν0 : ν 0 ≠ 0 := by
      intro h
      have : ν = 0 := by
        ext j
        rw [Subsingleton.elim j 0, h]
        rfl
      rw [← hνdef, this, norm_zero] at hν
      exact zero_ne_one hν
    have hgx := hg (x 0) hxs
    simp only [hline, ← hνdef] at hgx
    have hF : HasFDerivAt ψ ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (-(ν 0)⁻¹)).comp π) x := hgx.hasFDerivAt.comp x π.hasFDerivAt
    rw [hF.fderiv]
    have hπ : π ν = ν 0 := rfl
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, hπ,
      ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul]
    rw [mul_neg, mul_inv_cancel₀ hν0]

/-- **Neumann barrier, every `n ≥ 1`.** For `n = 1` it is `hasNeumannBarrier_one`; for `n ≥ 2`
PaperLib's barrier (`Dockery.Internal.Bridge.exists_neumann_barrier`). -/
theorem hasNeumannBarrier_all {n : ℕ} {hn : 0 < n} {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2AlphaDomain hn Ω α) :
    Bridge.HasNeumannBarrier Ω := by
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    exact hasNeumannBarrier_one hΩ
  · exact Bridge.exists_neumann_barrier h hα₀ hα₁ hΩ

end Dockery.Internal.N1D
