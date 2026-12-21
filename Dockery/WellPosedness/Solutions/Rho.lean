/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import PaperLib.Analysis.EllipticPDE.RegularDomains
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Dockery.WellPosedness.Solutions.Bounds

/-!
# A Neumann-compatible quadratic distance

For a point `x₀ ∈ Ω̄`, a `C²` function `ψ` and `B ≥ 0`, `rhoFun B ψ x₀ x = ‖x − x₀‖² e^{B ψ(x)}`.
It vanishes at `x₀`, is comparable to `‖x − x₀‖²` on `Ω̄` (`le_rhoFun`), has a Laplacian bounded
on `Ω̄` uniformly in `x₀ ∈ Ω̄` (`exists_abs_laplacian_rhoFun_le`), and when `ψ` is a Neumann
barrier (`Dψ · ν_in ≤ −1` on `∂Ω`) and `B ≥ 2C` (`C` from
`Dockery.Internal.A2.exists_inner_inwardUnitNormal_ge`) its inward normal derivative is `≤ 0` on
`∂Ω` (`fderiv_rhoFun_inward_nonpos`). It replaces `‖x − x₀‖²` in barrier arguments with
Neumann boundary conditions on non-convex domains.

## References

* G. M. Lieberman, *Second Order Parabolic Differential Equations*, World Scientific, 1996,
  Ch. IV (barrier arguments for Hölder estimates near the boundary).
* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §1, system (1.1) and the standing assumptions (H).
-/

public section

namespace Dockery.Internal.A2

open Set Metric Filter Topology TauCeti.PDE
open scoped NNReal InnerProductSpace Laplacian

variable {n : ℕ}

/-- `𝔼` is `EuclideanSpace ℝ (Fin n)` for the ambient `n`. -/
local macro "𝔼" : term => `(EuclideanSpace ℝ (Fin $(Lean.mkIdent `n)))

/-- `ρ_{x₀}(x) = ‖x − x₀‖² e^{B ψ(x)}`. -/
@[expose] noncomputable def rhoFun (B : ℝ) (ψ : 𝔼 → ℝ) (x₀ x : 𝔼) : ℝ :=
  ‖x - x₀‖ ^ 2 * Real.exp (B * ψ x)

variable {B : ℝ} {ψ : 𝔼 → ℝ}

theorem contDiff_rhoFun (hψ : ContDiff ℝ 2 ψ) (x₀ : 𝔼) : ContDiff ℝ 2 (rhoFun B ψ x₀) := by
  have h2 : ContDiff ℝ 2 (fun x : 𝔼 ↦ ‖x - x₀‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  unfold rhoFun
  fun_prop

@[simp] theorem rhoFun_self (x₀ : 𝔼) : rhoFun B ψ x₀ x₀ = 0 := by simp [rhoFun]

theorem rhoFun_nonneg (x₀ x : 𝔼) : 0 ≤ rhoFun B ψ x₀ x := by unfold rhoFun; positivity

/-- `ρ_{x₀} ≥ e^{−B A} ‖x − x₀‖²` where `|ψ| ≤ A`. -/
theorem le_rhoFun (hB : 0 ≤ B) {A : ℝ} {x₀ x : 𝔼} (hA : |ψ x| ≤ A) :
    Real.exp (-(B * A)) * ‖x - x₀‖ ^ 2 ≤ rhoFun B ψ x₀ x := by
  unfold rhoFun
  rw [mul_comm]
  gcongr
  nlinarith [neg_abs_le (ψ x)]

theorem hasFDerivAt_rhoFun {x : 𝔼} (hψ : DifferentiableAt ℝ ψ x) (x₀ : 𝔼) :
    HasFDerivAt (rhoFun B ψ x₀)
      (‖x - x₀‖ ^ 2 • (Real.exp (B * ψ x) • (B • fderiv ℝ ψ x)) +
        Real.exp (B * ψ x) • (2 • (innerSL ℝ (x - x₀)).comp (ContinuousLinearMap.id ℝ 𝔼))) x :=
  (((hasFDerivAt_id x).sub_const x₀).norm_sq).mul
    ((hψ.hasFDerivAt.const_mul B).exp)

/-- The inward normal derivative of `ρ_{x₀}` at a boundary point. -/
theorem fderiv_rhoFun_apply {x : 𝔼} (hψ : DifferentiableAt ℝ ψ x) (x₀ v : 𝔼) :
    fderiv ℝ (rhoFun B ψ x₀) x v =
      Real.exp (B * ψ x) * (‖x - x₀‖ ^ 2 * (B * fderiv ℝ ψ x v) + 2 * ⟪x - x₀, v⟫_ℝ) := by
  rw [(hasFDerivAt_rhoFun hψ x₀).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, smul_eq_mul]
  ring

/-- **Neumann sign of `ρ_{x₀}`.** If `⟪y − x, ν(x)⟫ ≥ −C ‖y − x‖²` (`x ∈ ∂Ω`, `y ∈ Ω̄`),
`Dψ · ν ≤ −1` on `∂Ω` and `B ≥ 2C`, then `Dρ_{x₀}(x) · ν(x) ≤ 0` on `∂Ω` for `x₀ ∈ Ω̄`. -/
theorem fderiv_rhoFun_inward_nonpos {Ω : Set 𝔼} {C : ℝ}
    (hC : ∀ x ∈ frontier Ω, ∀ y ∈ closure Ω,
      -(C * ‖y - x‖ ^ 2) ≤ ⟪y - x, inwardUnitNormal Ω x⟫_ℝ)
    (hψd : Differentiable ℝ ψ)
    (hψν : ∀ x ∈ frontier Ω, fderiv ℝ ψ x (inwardUnitNormal Ω x) ≤ -1) (hB : 2 * C ≤ B)
    (hB0 : 0 ≤ B)
    {x₀ : 𝔼} (hx₀ : x₀ ∈ closure Ω) {x : 𝔼} (hx : x ∈ frontier Ω) :
    fderiv ℝ (rhoFun B ψ x₀) x (inwardUnitNormal Ω x) ≤ 0 := by
  rw [fderiv_rhoFun_apply (hψd x)]
  have h1 := hC x hx x₀ hx₀
  have h2 := hψν x hx
  have hin : ⟪x - x₀, inwardUnitNormal Ω x⟫_ℝ = -⟪x₀ - x, inwardUnitNormal Ω x⟫_ℝ := by
    rw [← inner_neg_left, neg_sub]
  have hn : ‖x₀ - x‖ = ‖x - x₀‖ := norm_sub_rev _ _
  rw [hn] at h1
  have hr : 0 ≤ ‖x - x₀‖ ^ 2 := by positivity
  apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
  rw [hin]
  have := mul_le_mul_of_nonneg_left h2 (mul_nonneg hr hB0)
  nlinarith

/-- A `C²` function has its derivatives of order `≤ 2` bounded on a compact set. -/
theorem exists_norm_iteratedFDeriv_le {h : 𝔼 → ℝ} (hh : ContDiff ℝ 2 h) {K : Set 𝔼}
    (hK : IsCompact K) : ∃ M, 0 ≤ M ∧ ∀ i : Fin 3, ∀ w ∈ K, ‖iteratedFDeriv ℝ i h w‖ ≤ M := by
  obtain ⟨M, hM0, hM⟩ := exists_abs_le_of_continuousOn hK
    (g := fun (i : Fin 3) w ↦ ‖iteratedFDeriv ℝ i h w‖) fun i ↦
      ((hh.continuous_iteratedFDeriv (by
        have := i.2
        exact_mod_cast (show (i : ℕ) ≤ 2 by omega))).norm).continuousOn
  exact ⟨M, hM0, fun i w hw ↦ (le_abs_self _).trans (hM i w hw)⟩

/-- `|Δf(x)| ≤ dim · ‖D²f(x)‖`. -/
theorem abs_laplacian_le (f : 𝔼 → ℝ) (x : 𝔼) :
    |Δ f x| ≤ (Module.finrank ℝ 𝔼 : ℝ) * ‖iteratedFDeriv ℝ 2 f x‖ := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ i, |iteratedFDeriv ℝ 2 f x
      ![(stdOrthonormalBasis ℝ 𝔼) i, (stdOrthonormalBasis ℝ 𝔼) i]| ≤
        ‖iteratedFDeriv ℝ 2 f x‖ := fun i ↦ by
    have := (iteratedFDeriv ℝ 2 f x).le_opNorm
      ![(stdOrthonormalBasis ℝ 𝔼) i, (stdOrthonormalBasis ℝ 𝔼) i]
    simpa [Fin.prod_univ_two, OrthonormalBasis.norm_eq_one] using this
  refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans ?_
  simp

/-- **Uniform Laplacian bound** for `ρ_{x₀}` on `Ω̄`, `x₀ ∈ Ω̄`. -/
theorem exists_abs_laplacian_rhoFun_le {Ω : Set 𝔼} (hΩ : Bornology.IsBounded Ω)
    (hψ : ContDiff ℝ 2 ψ) (B : ℝ) :
    ∃ M, 0 ≤ M ∧ ∀ x₀ ∈ closure Ω, ∀ x ∈ closure Ω, |Δ (rhoFun B ψ x₀) x| ≤ M := by
  obtain ⟨R, hR⟩ := hΩ.closure.exists_norm_le
  set R' := max R 0
  have hg : ContDiff ℝ 2 (fun x ↦ Real.exp (B * ψ x)) := by fun_prop
  obtain ⟨M₁, hM₁0, hM₁⟩ :=
    exists_norm_iteratedFDeriv_le (h := fun w : 𝔼 ↦ ‖w‖ ^ 2) (contDiff_norm_sq ℝ)
    (isCompact_closedBall (0 : 𝔼) (2 * R'))
  obtain ⟨M₂, hM₂0, hM₂⟩ := exists_norm_iteratedFDeriv_le hg hΩ.isCompact_closure
  refine ⟨(Module.finrank ℝ 𝔼 : ℝ) * (4 * (M₁ * M₂)), by positivity, fun x₀ hx₀ x hx ↦ ?_⟩
  refine (abs_laplacian_le _ x).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hxx : x - x₀ ∈ closedBall (0 : 𝔼) (2 * R') := by
    rw [mem_closedBall, dist_zero_right]
    have := norm_sub_le x x₀
    have := hR x hx; have := hR x₀ hx₀
    have := le_max_left R 0
    linarith
  have hfun : rhoFun B ψ x₀ = fun y ↦ (fun w : 𝔼 ↦ ‖w‖ ^ 2) (y - x₀) * Real.exp (B * ψ y) :=
    rfl
  rw [hfun]
  refine (norm_iteratedFDeriv_mul_le (N := 2)
    ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)) hg x le_rfl).trans ?_
  have hb : ∀ i ∈ Finset.range 3, ((Nat.choose 2 i : ℕ) : ℝ) *
      ‖iteratedFDeriv ℝ i (fun y ↦ (fun w : 𝔼 ↦ ‖w‖ ^ 2) (y - x₀)) x‖ *
      ‖iteratedFDeriv ℝ (2 - i) (fun y ↦ Real.exp (B * ψ y)) x‖ ≤
        ((Nat.choose 2 i : ℕ) : ℝ) * (M₁ * M₂) := by
    intro i hi
    have hi3 : i < 3 := Finset.mem_range.mp hi
    have e : iteratedFDeriv ℝ i (fun y ↦ (fun w : 𝔼 ↦ ‖w‖ ^ 2) (y - x₀)) x =
        iteratedFDeriv ℝ i (fun w : 𝔼 ↦ ‖w‖ ^ 2) (x - x₀) :=
      iteratedFDeriv_comp_sub (f := fun w : 𝔼 ↦ ‖w‖ ^ 2) i x₀ x
    rw [e, mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul (hM₁ ⟨i, hi3⟩ _ hxx)
      (hM₂ ⟨2 - i, by omega⟩ x hx) (norm_nonneg _) hM₁0) (by positivity)
  refine (Finset.sum_le_sum hb).trans (le_of_eq ?_)
  simp [Finset.sum_range_succ]
  ring

end Dockery.Internal.A2
