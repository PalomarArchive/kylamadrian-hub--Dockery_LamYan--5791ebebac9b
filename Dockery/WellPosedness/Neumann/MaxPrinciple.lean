/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.WellPosedness.Neumann.PointwiseClass
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.OrderClosed
import PaperLib.Analysis.ParabolicEllipticSchauder.NeumannSchauderProof.MaximumPrinciple
import ReactionDiffusionLib.ObliqueProblem.Internal.DomainBridge.Main
import ReactionDiffusionLib.ObliqueProblem.Internal.DomainBridge.Normal
import ReactionDiffusionLib.ObliqueProblem.Internal.MaximumPrinciple.BoundaryDerivative
import ReactionDiffusionLib.ObliqueProblem.Internal.MaximumPrinciple.InteriorBall
import TauCeti.Analysis.InnerProductSpace.Laplacian.LocalExtr

/-!
# Weak maximum principle for the Neumann problem in the pointwise class

On a `C^{2,α}` domain `Ω ⊆ ℝⁿ` (`n ≥ 2`, `0 < α < 1`, PaperLib's Neumann barrier needs `n ≥ 2`),
for `z` in `IsNeumannSlab a b Ω` (which contains the frozen class of (1.1)):

* `nonpos_of_neumann_sub`: `∂ₜz ≤ δ Δz + c z` in `(a, b) × Ω` with `δ ≥ 0`, `c ≤ K`, and
  `z(a, ·) ≤ 0` on `Ω̄` imply `z ≤ 0` on `[a, b] × Ω̄` (only an upper bound on `c` is needed);
* `le_of_neumann_sub`: `∂ₜz ≤ δ Δz + c z + F`, `z(a) ≤ M` give
  `z(t) ≤ e^{K(t-a)} (M + (t - a) F)` (`K, M, F ≥ 0`);
* `abs_le_of_neumann_eq`: `∂ₜz = δ Δz + c z`, `|c| ≤ K`, `|z(a)| ≤ M` give `|z(t)| ≤ e^{K(t-a)} M`;
* `eqOn_of_neumann_linear`: uniqueness for `∂ₜz = δ Δz + c z + f` (`c ≤ K`) with Neumann data;
* `nonpos_of_neumann_elliptic`, `eqOn_of_neumann_elliptic`: the elliptic analogues
  (`δ Δw + c w ≥ 0`, `c ≤ -κ < 0`).

The proof is the barrier argument: `v = e^{-λt} z - εψ - εB'(t - a)` with PaperLib's Neumann
barrier `ψ` (`TauCeti.PDE.exists_smooth_neumann_barrier`, `∂_ν ψ ≥ 1` on `∂Ω`); a boundary
maximum is excluded by the one-sided derivative along the inward normal
(`ReactionDiffusionLib.ObliqueProblem.apply_nonpos_of_isMaxOn`, interior ball), which only uses
the continuous extension of `D_x z` to `Ω̄`.

## References

* G. M. Lieberman, *Second Order Parabolic Differential Equations*, World Scientific, 1996,
  Ch. II, Lemma 2.3, Theorem 2.4, Corollary 2.5 (weak maximum principle and comparison),
  Theorem 2.9 (comparison and uniqueness with oblique boundary conditions).
* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, (1.1)–(1.2).
-/

public section

namespace Dockery.Internal.Bridge

open Set Filter Topology TauCeti.PDE
open scoped NNReal Laplacian InnerProductSpace

variable {n : ℕ}

/-- `𝔼` is `EuclideanSpace ℝ (Fin n)` for the ambient `n`. -/
local macro "𝔼" : term => `(EuclideanSpace ℝ (Fin $(Lean.mkIdent `n)))

/-! ### Auxiliary calculus -/

/-- **Neumann barrier on `Ω`.** `ψ ∈ C²(ℝⁿ)`, bounded on `Ω̄`, with bounded Laplacian on `Ω`
and inward normal derivative `≤ -1` on `∂Ω`. This is the only place where the weak maximum
principle below depends on the dimension: for `n ≥ 2` it is `exists_neumann_barrier`. -/
abbrev HasNeumannBarrier (Ω : Set 𝔼) : Prop :=
  ∃ ψ : 𝔼 → ℝ, ContDiff ℝ 2 ψ ∧ (∃ A, 0 ≤ A ∧ ∀ x ∈ closure Ω, |ψ x| ≤ A) ∧
    (∃ B, 0 ≤ B ∧ ∀ x ∈ Ω, |Δ ψ x| ≤ B) ∧
    ∀ x ∈ frontier Ω, fderiv ℝ ψ x (inwardUnitNormal Ω x) ≤ -1

/-- A `C²` Neumann barrier on a `C^{2,α}` domain, `n ≥ 2` (PaperLib's
`exists_smooth_neumann_barrier`). -/
theorem exists_neumann_barrier {hn : 0 < n} (hn2 : 2 ≤ n) {α : ℝ≥0} (hα₀ : 0 < α)
    (hα₁ : α < 1) {Ω : Set 𝔼} (hΩ : IsC2AlphaDomain hn Ω α) : HasNeumannBarrier Ω := by
  obtain ⟨ψ, hψ2, -, hψν⟩ := exists_smooth_neumann_barrier
    (ReactionDiffusionLib.ObliqueProblem.isSmoothNeumannDomain_of_isC2AlphaDomain hn2 hα₀ hα₁ hΩ)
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
  · have h := hψν x (by
      rw [PaperLib.Analysis.PDE.SchauderLayerFoundation.ckHolderGaussGreenBundle_boundarySet]
      exact hx)
    simp only [PaperLib.Analysis.PDE.SchauderLayerFoundation.ckHolderGaussGreenBundle_outwardNormal]
      at h
    rw [ReactionDiffusionLib.ObliqueProblem.c1OutwardNormal_eq_neg_inwardUnitNormal hΩ,
      inner_neg_right, gradient, InnerProductSpace.toDual_symm_apply] at h
    linarith

/-- **Boundary maximum, Neumann form.** If `u ∈ C(Ω̄)` is differentiable in `Ω`, `Du` is a
continuous extension of `Du` to `Ω̄`, and `u` attains its maximum over `Ω̄` at `x₀ ∈ ∂Ω`, then
`Du(x₀) ν_in(x₀) ≤ 0`. -/
theorem apply_inwardUnitNormal_nonpos_of_isMaxOn {hn : 0 < n} {α : ℝ≥0} {Ω : Set 𝔼}
    (hΩ : IsC2AlphaDomain hn Ω α) {u : 𝔼 → ℝ} {Du : 𝔼 → 𝔼 →L[ℝ] ℝ}
    (hu : ContinuousOn u (closure Ω)) (hud : DifferentiableOn ℝ u Ω)
    (hDu : ContinuousOn Du (closure Ω)) (hDuEq : EqOn Du (fderiv ℝ u) Ω) {x₀ : 𝔼}
    (hx₀ : x₀ ∈ frontier Ω) (hmax : IsMaxOn u (closure Ω) x₀) :
    Du x₀ (inwardUnitNormal Ω x₀) ≤ 0 := by
  obtain ⟨hν1, R, hR, hball⟩ :=
    ReactionDiffusionLib.ObliqueProblem.exists_ball_subset_of_isC2AlphaDomain hΩ hx₀
  set ν := inwardUnitNormal Ω x₀
  have hnorm : ‖x₀ - (x₀ + R • ν)‖ = R := by
    rw [sub_add_cancel_left, norm_neg, norm_smul, hν1, mul_one, Real.norm_eq_abs, abs_of_pos hR]
  have hinner : 0 < ⟪ν, x₀ + R • ν - x₀⟫_ℝ := by
    rw [add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hν1]
    simpa using hR
  obtain ⟨ε, hε, hseg⟩ := ReactionDiffusionLib.ObliqueProblem.exists_add_smul_mem_ball hnorm hinner
  exact ReactionDiffusionLib.ObliqueProblem.apply_nonpos_of_isMaxOn hΩ.isOpen hu hud hDu hDuEq
    (frontier_subset_closure hx₀) hmax hε fun t ht ↦ hball (hseg t ht)

/-- Laplacian of `e f - ε ψ - C`. -/
theorem laplacian_comb {f ψ : 𝔼 → ℝ} {x : 𝔼} (hf : ContDiffAt ℝ 2 f x)
    (hψ : ContDiffAt ℝ 2 ψ x) (e ε C : ℝ) :
    Δ (fun y ↦ e * f y - ε * ψ y - C) x = e * Δ f x - ε * Δ ψ x := by
  have h : (fun y ↦ e * f y - ε * ψ y - C) = (e • f - ε • ψ) - fun _ ↦ C := by
    funext y; simp [smul_eq_mul]
  rw [h, ContDiffAt.laplacian_sub (f₁ := e • f - ε • ψ) (f₂ := fun _ ↦ C)
      ((hf.const_smul e).sub (hψ.const_smul ε)) contDiffAt_const,
    ContDiffAt.laplacian_sub (f₁ := e • f) (f₂ := ε • ψ) (hf.const_smul e) (hψ.const_smul ε),
    InnerProductSpace.laplacian_smul _ hf, InnerProductSpace.laplacian_smul _ hψ]
  simp

/-- Derivative of `e f - ε ψ - C`. -/
theorem hasFDerivAt_comb {f ψ : 𝔼 → ℝ} {x : 𝔼} (hf : DifferentiableAt ℝ f x)
    (hψ : DifferentiableAt ℝ ψ x) (e ε C : ℝ) :
    HasFDerivAt (fun y ↦ e * f y - ε * ψ y - C) (e • fderiv ℝ f x - ε • fderiv ℝ ψ x) x :=
  ((hf.hasFDerivAt.const_mul e).sub (hψ.hasFDerivAt.const_mul ε)).sub_const C

/-- At a maximum over `[a, t₀]` (`a < t₀`) the derivative is nonnegative. -/
theorem nonneg_of_hasDerivAt_of_left_max {f : ℝ → ℝ} {f' a t₀ : ℝ} (hat : a < t₀)
    (hf : HasDerivAt f f' t₀) (hmax : ∀ s ∈ Icc a t₀, f s ≤ f t₀) : 0 ≤ f' := by
  have h := hasDerivWithinAt_iff_tendsto_slope.mp (hf.hasDerivWithinAt (s := Iio t₀))
  rw [sdiff_singleton_eq_self (lt_irrefl t₀)] at h
  refine ge_of_tendsto h ?_
  filter_upwards [Ioo_mem_nhdsLT hat] with s hs
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (by linarith [hmax s ⟨hs.1.le, hs.2.le⟩]) (by linarith [hs.2])

/-- `X ≤ ε M` for all `ε > 0` (with `M ≥ 0`) gives `X ≤ 0`. -/
theorem nonpos_of_forall_le_mul {X M : ℝ} (hM : 0 ≤ M) (h : ∀ ε > 0, X ≤ ε * M) : X ≤ 0 := by
  by_contra hX
  push Not at hX
  have h1 := h (X / (M + 1)) (by positivity)
  have h2 : X / (M + 1) * M < X := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

/-! ### The parabolic weak maximum principle -/

/-- Main step: on `[a, t₁] × Ω̄` with `t₁ ∈ (a, b)`, the barrier function
`v = e^{-λt} z - εψ - εB'(t - a)` is at most `εA`. -/
theorem barrier_le {hn : 0 < n} {α : ℝ≥0} {Ω : Set 𝔼} (hΩ : IsC2AlphaDomain hn Ω α)
    {a b δ K : ℝ} (hδ : 0 ≤ δ) {c z : ℝ → 𝔼 → ℝ} (hz : IsNeumannSlab a b Ω z)
    (hc : ∀ t ∈ Ioo a b, ∀ x ∈ Ω, c t x ≤ K)
    (hsub : ∀ t ∈ Ioo a b, ∀ x ∈ Ω,
      deriv (fun s ↦ z s x) t ≤ δ * Δ (z t) x + c t x * z t x)
    (h0 : ∀ x ∈ closure Ω, z a x ≤ 0) {ψ : 𝔼 → ℝ} (hψ2 : ContDiff ℝ 2 ψ) {A B : ℝ}
    (hA : ∀ x ∈ closure Ω, |ψ x| ≤ A) (hB : ∀ x ∈ Ω, |Δ ψ x| ≤ B)
    (hψν : ∀ x ∈ frontier Ω, fderiv ℝ ψ x (inwardUnitNormal Ω x) ≤ -1) {ε : ℝ} (hε : 0 < ε)
    {t₁ : ℝ} (ht₁ : t₁ ∈ Ioo a b) :
    ∀ t ∈ Icc a t₁, ∀ x ∈ closure Ω, Real.exp (-(|K| + 1) * t) * z t x - ε * ψ x -
      ε * (δ * B + 1) * (t - a) ≤ ε * A := by
  set lam := |K| + 1 with hlam
  set B' := δ * B + 1 with hB'
  set S := Icc a t₁ ×ˢ closure Ω
  set v : ℝ × 𝔼 → ℝ := fun q ↦ Real.exp (-lam * q.1) * z q.1 q.2 - ε * ψ q.2 - ε * B' * (q.1 - a)
  have hSsub : Icc a t₁ ⊆ Icc a b := Icc_subset_Icc le_rfl ht₁.2.le
  have hvc : ContinuousOn v S := by
    have hzc : ContinuousOn (fun q : ℝ × 𝔼 ↦ z q.1 q.2) S :=
      hz.1.mono (prod_mono hSsub subset_rfl)
    refine ((((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).continuousOn).mul
      hzc).sub ((continuous_const.mul (hψ2.continuous.comp continuous_snd)).continuousOn)).sub
      ((continuous_const.mul (continuous_fst.sub continuous_const)).continuousOn)
  have hSc : IsCompact S := isCompact_Icc.prod hΩ.isCompact_closure
  obtain ⟨x', hx'⟩ := hΩ.nonempty
  have hSne : S.Nonempty := ⟨(a, x'), ⟨le_rfl, ht₁.1.le⟩, subset_closure hx'⟩
  obtain ⟨q₀, hq₀S, hq₀max⟩ := hSc.exists_isMaxOn hSne hvc
  suffices hq : v q₀ ≤ ε * A by
    intro t ht x hx
    exact (isMaxOn_iff.mp hq₀max (t, x) ⟨ht, hx⟩).trans hq
  obtain ⟨t₀, x₀⟩ := q₀
  obtain ⟨ht₀, hx₀⟩ := hq₀S
  simp only at ht₀ hx₀
  have hψx₀ : -ψ x₀ ≤ A := (neg_le_abs _).trans (hA x₀ hx₀)
  have he : 0 < Real.exp (-lam * t₀) := Real.exp_pos _
  rcases eq_or_lt_of_le ht₀.1 with hta | hta
  · -- bottom
    subst hta
    have := mul_nonpos_of_nonneg_of_nonpos he.le (h0 _ hx₀)
    simp only [v, sub_self, mul_zero, sub_zero]
    nlinarith
  have ht₀ab : t₀ ∈ Ioo a b := ⟨hta, ht₀.2.trans_lt ht₁.2⟩
  have hmaxsp : ∀ y ∈ closure Ω, v (t₀, y) ≤ v (t₀, x₀) := fun y hy ↦
    isMaxOn_iff.mp hq₀max (t₀, y) ⟨ht₀, hy⟩
  set e := Real.exp (-lam * t₀)
  set C := ε * B' * (t₀ - a)
  have hv_slice : ∀ y, v (t₀, y) = e * z t₀ y - ε * ψ y - C := fun y ↦ rfl
  by_cases hx₀Ω : x₀ ∈ Ω
  · -- interior point
    by_contra hgt
    push Not at hgt
    set Z := z t₀ x₀
    have hZ : 0 ≤ Z := by
      by_contra hZ
      push Not at hZ
      have : e * Z < 0 := mul_neg_of_pos_of_neg he hZ
      have hC : 0 ≤ C := by
        have : 0 ≤ B' := by
          have := (abs_nonneg _).trans (hB x' hx')
          positivity
        exact mul_nonneg (mul_nonneg hε.le this) (by linarith [ht₀.1])
      have : v (t₀, x₀) = e * Z - ε * ψ x₀ - C := rfl
      nlinarith
    -- time derivative at the maximum
    have hzt := (hz.2.1 t₀ ht₀ab x₀ hx₀Ω).hasDerivAt
    have hlin : HasDerivAt (fun s : ℝ ↦ -lam * s) (-lam) t₀ := by
      simpa using (hasDerivAt_id t₀).const_mul (-lam)
    have hf : HasDerivAt (fun s ↦ v (s, x₀))
        (e * (-lam) * Z + e * deriv (fun s ↦ z s x₀) t₀ - ε * B' * 1) t₀ := by
      have h1 := (hlin.exp.mul hzt).sub_const (ε * ψ x₀)
      have h2 := ((hasDerivAt_id t₀).sub_const a).const_mul (ε * B')
      convert h1.sub h2 using 1
      funext s
      simp [v]
    have htime := nonneg_of_hasDerivAt_of_left_max hta hf fun s hs ↦
      isMaxOn_iff.mp hq₀max (s, x₀) ⟨Icc_subset_Icc le_rfl ht₀.2 hs, hx₀⟩
    -- spatial Laplacian at the maximum
    have hzc2 : ContDiffAt ℝ 2 (z t₀) x₀ :=
      (hz.2.2.1 t₀ ht₀ab).contDiffAt (hΩ.isOpen.mem_nhds hx₀Ω)
    have hloc : IsLocalMax (fun y ↦ e * z t₀ y - ε * ψ y - C) x₀ := by
      filter_upwards [hΩ.isOpen.mem_nhds hx₀Ω] with y hy
      exact hmaxsp y (subset_closure hy)
    have hlap := TauCeti.laplacian_nonpos_of_isLocalMax
      (((contDiffAt_const.mul hzc2).sub (contDiffAt_const.mul hψ2.contDiffAt)).sub
        contDiffAt_const) hloc
    rw [laplacian_comb hzc2 hψ2.contDiffAt] at hlap
    have hsubx := hsub t₀ ht₀ab x₀ hx₀Ω
    have hcx := hc t₀ ht₀ab x₀ hx₀Ω
    have hPB := (le_abs_self _).trans (hB x₀ hx₀Ω)
    have hK : K < lam := by rw [hlam]; linarith [le_abs_self K]
    have k1 := mul_le_mul_of_nonneg_left hsubx he.le
    have k2 := mul_le_mul_of_nonneg_left hlap hδ
    have k3 := mul_le_mul_of_nonneg_left hPB (mul_nonneg hε.le hδ)
    have k4 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg he.le hZ)
      (by linarith : c t₀ x₀ - lam ≤ 0)
    nlinarith
  · -- boundary point: excluded by the barrier
    exfalso
    have hx₀fr : x₀ ∈ frontier Ω := by rw [hΩ.isOpen.frontier_eq]; exact ⟨hx₀, hx₀Ω⟩
    obtain ⟨Dz, hDzc, hDzeq, hDzν⟩ := hz.2.2.2 t₀ ht₀ab
    have hzd : ∀ y ∈ Ω, DifferentiableAt ℝ (z t₀) y := fun y hy ↦
      ((hz.2.2.1 t₀ ht₀ab).differentiableOn (by norm_num)).differentiableAt
        (hΩ.isOpen.mem_nhds hy)
    have hψd : ∀ y, DifferentiableAt ℝ ψ y := fun y ↦ hψ2.differentiable (by norm_num) y
    have hu : ContinuousOn (fun y ↦ e * z t₀ y - ε * ψ y - C) (closure Ω) := by
      have hmap : MapsTo (fun y : 𝔼 ↦ (t₀, y)) (closure Ω) (Icc a b ×ˢ closure Ω) :=
        fun y hy ↦ ⟨hSsub ht₀, hy⟩
      have hzs : ContinuousOn (z t₀) (closure Ω) :=
        hz.1.comp (continuousOn_const.prodMk continuousOn_id) hmap
      exact ((continuousOn_const.mul hzs).sub
        (continuous_const.mul hψ2.continuous).continuousOn).sub continuousOn_const
    have hDc : ContinuousOn (fun y ↦ e • Dz y - ε • fderiv ℝ ψ y) (closure Ω) :=
      (hDzc.const_smul e).sub
        ((hψ2.continuous_fderiv (by norm_num)).const_smul ε).continuousOn
    have hEq : EqOn (fun y ↦ e • Dz y - ε • fderiv ℝ ψ y)
        (fderiv ℝ (fun y ↦ e * z t₀ y - ε * ψ y - C)) Ω := by
      intro y hy
      rw [(hasFDerivAt_comb (hzd y hy) (hψd y) e ε C).fderiv]
      simp only [hDzeq hy]
    have hsign := apply_inwardUnitNormal_nonpos_of_isMaxOn hΩ hu
      (fun y hy ↦
        (hasFDerivAt_comb (hzd y hy) (hψd y) e ε C).differentiableAt.differentiableWithinAt)
      hDc hEq hx₀fr (fun y hy ↦ hmaxsp y hy)
    simp only [sub_apply, smul_apply, hDzν x₀ hx₀fr, smul_eq_mul] at hsign
    have := hψν x₀ hx₀fr
    nlinarith

/-- **Weak maximum principle (Neumann, pointwise class), any `n`, given a barrier.** If
`∂ₜz ≤ δ Δz + c z` in `(a, b) × Ω` with `δ ≥ 0` and `c ≤ K`, `∂_ν z = 0`, and `z(a, ·) ≤ 0`
on `Ω̄`, then `z ≤ 0` on `[a, b] × Ω̄`. -/
theorem nonpos_of_neumann_sub_of_barrier {hn : 0 < n} {α : ℝ≥0} {Ω : Set 𝔼}
    (hΩ : IsC2AlphaDomain hn Ω α) (hbar : HasNeumannBarrier Ω) {a b δ K : ℝ} (hδ : 0 ≤ δ)
    {c z : ℝ → 𝔼 → ℝ} (hz : IsNeumannSlab a b Ω z)
    (hc : ∀ t ∈ Ioo a b, ∀ x ∈ Ω, c t x ≤ K)
    (hsub : ∀ t ∈ Ioo a b, ∀ x ∈ Ω,
      deriv (fun s ↦ z s x) t ≤ δ * Δ (z t) x + c t x * z t x)
    (h0 : ∀ x ∈ closure Ω, z a x ≤ 0) :
    ∀ t ∈ Icc a b, ∀ x ∈ closure Ω, z t x ≤ 0 := by
  obtain ⟨ψ, hψ2, ⟨A, hA0, hA⟩, ⟨B, hB0, hB⟩, hψν⟩ := hbar
  have hin : ∀ t ∈ Ioo a b, ∀ x ∈ closure Ω, z t x ≤ 0 := by
    intro t ht x hx
    have hM : 0 ≤ 2 * A + (δ * B + 1) * (t - a) := by
      have := ht.1; have : 0 ≤ δ * B := mul_nonneg hδ hB0; nlinarith
    have hX : Real.exp (-(|K| + 1) * t) * z t x ≤ 0 := by
      refine nonpos_of_forall_le_mul hM fun ε hε ↦ ?_
      have h := barrier_le hΩ hδ hz hc hsub h0 hψ2 hA hB hψν hε ht t ⟨ht.1.le, le_rfl⟩ x hx
      have := (le_abs_self _).trans (hA x hx)
      nlinarith
    exact nonpos_of_mul_nonpos_right (by linarith) (Real.exp_pos _)
  intro t ht x hx
  rcases eq_or_lt_of_le ht.1 with hta | hta
  · exact hta ▸ h0 x hx
  rcases eq_or_lt_of_le ht.2 with htb | htb
  · have hab : a < b := htb ▸ hta
    have hmap : MapsTo (fun s : ℝ ↦ (s, x)) (Icc a b) (Icc a b ×ˢ closure Ω) :=
      fun s hs ↦ ⟨hs, hx⟩
    have hcw : ContinuousWithinAt (fun s ↦ z s x) (Ioo a b) b :=
      ((hz.1.comp (continuousOn_id.prodMk continuousOn_const) hmap) b
        ⟨hab.le, le_rfl⟩).mono Ioo_subset_Icc_self
    rw [htb]
    refine hcw.closure_le (g := fun _ ↦ (0 : ℝ)) ?_ continuousWithinAt_const
      fun s hs ↦ hin s hs x hx
    rw [closure_Ioo hab.ne]
    exact ⟨hab.le, le_rfl⟩
  · exact hin t ⟨hta, htb⟩ x hx

/-- **Weak maximum principle (Neumann, pointwise class), `n ≥ 2`.** If `∂ₜz ≤ δ Δz + c z` in
`(a, b) × Ω` with `δ ≥ 0` and `c ≤ K`, `∂_ν z = 0`, and `z(a, ·) ≤ 0` on `Ω̄`, then `z ≤ 0` on
`[a, b] × Ω̄`. -/
theorem nonpos_of_neumann_sub {hn : 0 < n} (hn2 : 2 ≤ n) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {Ω : Set 𝔼} (hΩ : IsC2AlphaDomain hn Ω α) {a b δ K : ℝ} (hδ : 0 ≤ δ)
    {c z : ℝ → 𝔼 → ℝ} (hz : IsNeumannSlab a b Ω z)
    (hc : ∀ t ∈ Ioo a b, ∀ x ∈ Ω, c t x ≤ K)
    (hsub : ∀ t ∈ Ioo a b, ∀ x ∈ Ω,
      deriv (fun s ↦ z s x) t ≤ δ * Δ (z t) x + c t x * z t x)
    (h0 : ∀ x ∈ closure Ω, z a x ≤ 0) :
    ∀ t ∈ Icc a b, ∀ x ∈ closure Ω, z t x ≤ 0 :=
  nonpos_of_neumann_sub_of_barrier hΩ (exists_neumann_barrier hn2 hα₀ hα₁ hΩ) hδ hz hc hsub h0

end Dockery.Internal.Bridge
