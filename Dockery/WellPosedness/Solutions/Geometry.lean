/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import PaperLib.Analysis.EllipticPDE.RegularDomains
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
import Mathlib.Analysis.Calculus.MeanValue
import ReactionDiffusionLib.ObliqueProblem.Internal.MaximumPrinciple.InteriorBall

/-!
# A uniform one-sided bound for the inward normal of a `C^{2,α}` domain

For a `C^{2,α}` domain `Ω` there is `C ≥ 0` with
`⟪y − x, ν(x)⟫ ≥ −C ‖y − x‖²` for all `x ∈ ∂Ω` and `y ∈ Ω̄`, `ν` the inward unit normal
(`exists_inner_inwardUnitNormal_ge`): `Ω̄` lies on the inner side of every tangent plane up to
a quadratic error (uniform exterior sphere condition).

Proof: in a boundary-flattening chart `Φ` at `x₀ ∈ ∂Ω`, `φ = Φ(·)₀` vanishes on `∂Ω`, is
nonnegative on `Ω̄`, has `∇φ ≠ 0` and `ν = ∇φ / ‖∇φ‖`
(`ReactionDiffusionLib.ObliqueProblem.inwardUnitNormal_eq_of_chart`), so the second-order Taylor
bound gives the estimate near `x₀`; far from `x`, `⟪y − x, ν⟫ ≥ −‖y − x‖` suffices. Compactness
of `∂Ω` (`IsCompact.induction_on`) makes the constant uniform.

## References

* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, Section 6.2 (boundary regularity of `C^{2,α}` domains).
* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §1, (H1) (`Ω` a bounded `C^{2+α}` domain).
-/

public section

namespace Dockery.Internal.A2

open Set Metric Filter Topology TauCeti.PDE
open scoped NNReal InnerProductSpace

variable {n : ℕ}

/-- `𝔼` is `EuclideanSpace ℝ (Fin n)` for the ambient `n`. -/
local macro "𝔼" : term => `(EuclideanSpace ℝ (Fin $(Lean.mkIdent `n)))

/-- **Local version** near a boundary point `x₀`. -/
theorem exists_local_inner_inwardUnitNormal_ge {hn : 0 < n} {α : ℝ≥0} {Ω : Set 𝔼}
    (hΩ : IsC2AlphaDomain hn Ω α) {x₀ : 𝔼} (hx₀ : x₀ ∈ frontier Ω) :
    ∃ r > 0, ∃ C, 0 ≤ C ∧ ∀ x ∈ frontier Ω, x ∈ ball x₀ r → ∀ y ∈ closure Ω,
      y ∈ ball x₀ (2 * r) → -(C * ‖y - x‖ ^ 2) ≤ ⟪y - x, inwardUnitNormal Ω x⟫_ℝ := by
  obtain ⟨hΩo, -, -, hch⟩ := (isC2AlphaDomain_iff hn Ω α).1 hΩ
  obtain ⟨U, V, Φ, Ψ, K, hU, hV, hx₀U, hΦUV, hΨVU, hL, hR, hΦ, hΨ, -, -, hmem⟩ := hch x₀ hx₀
  set i0 : Fin n := ⟨0, hn⟩
  let P : StrongDual ℝ 𝔼 := EuclideanSpace.proj i0
  set φ : 𝔼 → ℝ := fun y ↦ Φ y i0 with hφdef
  have hφ2 : ContDiffOn ℝ 2 φ U := P.contDiff.comp_contDiffOn hΦ
  have hDφ : ContDiffOn ℝ 1 (fderiv ℝ φ) U := hφ2.fderiv_of_isOpen hU (by norm_num)
  have hDc : ContinuousOn (fderiv ℝ φ) U := hDφ.continuousOn
  have hchart := fun x (hxU : x ∈ U) (hx : x ∈ frontier Ω) ↦
    ReactionDiffusionLib.ObliqueProblem.inwardUnitNormal_eq_of_chart hΩo hU hV hΦUV hΨVU hL hR
      hΦ hΨ hmem hxU hx
  -- `Dφ` is Lipschitz near `x₀`
  obtain ⟨Hn, t, ht, hlipt⟩ := (hDφ.contDiffAt (hU.mem_nhds hx₀U)).exists_lipschitzOnWith
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 (inter_mem (hU.mem_nhds hx₀U) ht)
  set r₂ := ε / 2 with hr₂
  have hr₂0 : 0 < r₂ := by positivity
  have hcb₂ : closedBall x₀ r₂ ⊆ U ∩ t := (closedBall_subset_ball (by linarith)).trans hεU
  set H : ℝ := (Hn : ℝ)
  have hH0 : 0 ≤ H := Hn.2
  have hlip : ∀ z ∈ ball x₀ r₂, ∀ w ∈ ball x₀ r₂,
      ‖fderiv ℝ φ w - fderiv ℝ φ z‖ ≤ H * ‖w - z‖ := fun z hz w hw ↦
    hlipt.norm_sub_le (hcb₂ (ball_subset_closedBall hw)).2 (hcb₂ (ball_subset_closedBall hz)).2
  replace hcb₂ : closedBall x₀ r₂ ⊆ U := fun z hz ↦ (hcb₂ hz).1
  -- the gradient at `x₀`
  obtain ⟨-, hg0, -⟩ := hchart x₀ hx₀U hx₀
  have hgn : 0 < ‖fderiv ℝ φ x₀‖ := by
    have : ‖gradient φ x₀‖ = ‖fderiv ℝ φ x₀‖ := by
      rw [gradient, LinearIsometryEquiv.norm_map]
    rw [← this]; exact norm_pos_iff.2 hg0
  set g := ‖fderiv ℝ φ x₀‖ / 2 with hgdef
  have hg : 0 < g := by positivity
  obtain ⟨r₃, hr₃, hr₃b⟩ := Metric.continuousAt_iff.1 (hDc.continuousAt (hU.mem_nhds hx₀U)) g hg
  refine ⟨min (r₂ / 2) r₃, lt_min (by positivity) hr₃, H / g, by positivity, ?_⟩
  intro x hx hxb y hy hyb
  have hxb₂ : x ∈ ball x₀ r₂ := ball_subset_ball (by linarith [min_le_left (r₂ / 2) r₃]) hxb
  have hyb₂ : y ∈ ball x₀ r₂ :=
    ball_subset_ball (by linarith [min_le_left (r₂ / 2) r₃]) hyb
  have hxU : x ∈ U := hcb₂ (ball_subset_closedBall hxb₂)
  have hyU : y ∈ U := hcb₂ (ball_subset_closedBall hyb₂)
  obtain ⟨hφx, -, hνx⟩ := hchart x hxU hx
  change φ x = 0 at hφx
  change inwardUnitNormal Ω x = ‖gradient φ x‖⁻¹ • gradient φ x at hνx
  -- `φ ≥ 0` on `Ω̄ ∩ U`
  have hφy : 0 ≤ φ y := by
    by_contra hneg
    push Not at hneg
    have hS : IsOpen (U ∩ φ ⁻¹' Iio 0) := hφ2.continuousOn.isOpen_inter_preimage hU isOpen_Iio
    obtain ⟨w, ⟨hwU, hwneg⟩, hwΩ⟩ := mem_closure_iff.1 hy _ hS ⟨hyU, hneg⟩
    have := (hmem w hwU).1 hwΩ
    simp only [mem_preimage, mem_Iio] at hwneg
    exact absurd hwneg (not_lt.2 this.le)
  -- Taylor
  have hseg : segment ℝ x y ⊆ ball x₀ r₂ := (convex_ball x₀ r₂).segment_subset hxb₂ hyb₂
  have htay := (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le'
    (f := φ) (φ := fderiv ℝ φ x) (C := H * ‖y - x‖)
    (fun v hv ↦ (hφ2.differentiableOn (by norm_num) v
      (hcb₂ (ball_subset_closedBall (hseg hv)))).differentiableAt
        (hU.mem_nhds (hcb₂ (ball_subset_closedBall (hseg hv)))))
    (fun v hv ↦ by
      have h1 := hlip x hxb₂ v (hseg hv)
      have h2 : ‖v - x‖ ≤ ‖y - x‖ := by
        have := segment_subset_closedBall_left x y hv
        rw [mem_closedBall, dist_eq_norm, dist_eq_norm, norm_sub_rev x y] at this
        exact this
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hH0))
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  have hD : -(H * ‖y - x‖ ^ 2) ≤ fderiv ℝ φ x (y - x) := by
    have := (abs_le.mp ((Real.norm_eq_abs _).symm ▸ htay)).2
    simp only [hφx, sub_zero] at this
    nlinarith [hφy]
  -- the normal
  have hgxn : g ≤ ‖fderiv ℝ φ x‖ := by
    have h := hr₃b (lt_of_lt_of_le (mem_ball.mp hxb) (min_le_right _ _))
    rw [dist_eq_norm] at h
    have := norm_sub_norm_le (fderiv ℝ φ x₀) (fderiv ℝ φ x)
    rw [norm_sub_rev] at this
    linarith
  have hgrad : ‖gradient φ x‖ = ‖fderiv ℝ φ x‖ := by
    rw [gradient, LinearIsometryEquiv.norm_map]
  rw [hνx, real_inner_smul_right, hgrad, real_inner_comm, gradient,
    InnerProductSpace.toDual_symm_apply]
  set Nx := ‖fderiv ℝ φ x‖
  have hNx : 0 < Nx := hg.trans_le hgxn
  have hinv : Nx⁻¹ ≤ g⁻¹ := inv_anti₀ hg hgxn
  have hr2 : 0 ≤ H * ‖y - x‖ ^ 2 := by positivity
  rcases le_or_gt 0 (fderiv ℝ φ x (y - x)) with hpos | hneg
  · have : 0 ≤ Nx⁻¹ * fderiv ℝ φ x (y - x) := mul_nonneg (inv_nonneg.2 hNx.le) hpos
    have : 0 ≤ H / g * ‖y - x‖ ^ 2 := by positivity
    linarith
  · have h1 : Nx⁻¹ * -(H * ‖y - x‖ ^ 2) ≤ Nx⁻¹ * fderiv ℝ φ x (y - x) :=
      mul_le_mul_of_nonneg_left hD (inv_nonneg.2 hNx.le)
    have h2 : g⁻¹ * -(H * ‖y - x‖ ^ 2) ≤ Nx⁻¹ * -(H * ‖y - x‖ ^ 2) :=
      mul_le_mul_of_nonpos_right hinv (by linarith)
    have : H / g * ‖y - x‖ ^ 2 = g⁻¹ * (H * ‖y - x‖ ^ 2) := by ring
    linarith

/-- **Uniform one-sided normal bound** (uniform exterior sphere condition) for a `C^{2,α}`
domain: `⟪y − x, ν(x)⟫ ≥ −C ‖y − x‖²` for `x ∈ ∂Ω`, `y ∈ Ω̄`. -/
theorem exists_inner_inwardUnitNormal_ge {hn : 0 < n} {α : ℝ≥0} {Ω : Set 𝔼}
    (hΩ : IsC2AlphaDomain hn Ω α) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ frontier Ω, ∀ y ∈ closure Ω,
      -(C * ‖y - x‖ ^ 2) ≤ ⟪y - x, inwardUnitNormal Ω x⟫_ℝ := by
  have hK : IsCompact (frontier Ω) :=
    hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have key := hK.induction_on (p := fun S ↦ ∃ C, 0 ≤ C ∧ ∀ x ∈ S, x ∈ frontier Ω →
      ∀ y ∈ closure Ω, -(C * ‖y - x‖ ^ 2) ≤ ⟪y - x, inwardUnitNormal Ω x⟫_ℝ)
    ⟨0, le_rfl, fun x hx ↦ absurd hx (notMem_empty x)⟩
    (fun S T hST ⟨C, hC, h⟩ ↦ ⟨C, hC, fun x hx ↦ h x (hST hx)⟩)
    (fun S T ⟨C₁, hC₁, h₁⟩ ⟨C₂, hC₂, h₂⟩ ↦ ⟨max C₁ C₂, le_max_of_le_left hC₁,
      fun x hx hxf y hy ↦ by
        have hr : 0 ≤ ‖y - x‖ ^ 2 := by positivity
        rcases hx with hx | hx
        · have := h₁ x hx hxf y hy
          nlinarith [le_max_left C₁ C₂]
        · have := h₂ x hx hxf y hy
          nlinarith [le_max_right C₁ C₂]⟩)
    (fun x₀ hx₀ ↦ by
      obtain ⟨r, hr, C, hC, h⟩ := exists_local_inner_inwardUnitNormal_ge hΩ hx₀
      refine ⟨ball x₀ r, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x₀ hr),
        max C r⁻¹, le_max_of_le_left hC, fun x hx hxf y hy ↦ ?_⟩
      by_cases hyb : y ∈ ball x₀ (2 * r)
      · have := h x hxf hx y hy hyb
        have hr2 : 0 ≤ ‖y - x‖ ^ 2 := by positivity
        nlinarith [le_max_left C r⁻¹]
      · have hν : ‖inwardUnitNormal Ω x‖ = 1 :=
          (ReactionDiffusionLib.ObliqueProblem.exists_ball_subset_of_isC2AlphaDomain hΩ hxf).1
        have hfar : r ≤ ‖y - x‖ := by
          rw [mem_ball, not_lt, dist_eq_norm] at hyb
          rw [mem_ball, dist_eq_norm] at hx
          have := norm_sub_le_norm_sub_add_norm_sub y x x₀
          linarith
        have hcs := real_inner_le_norm (y - x) (-inwardUnitNormal Ω x)
        rw [inner_neg_right, norm_neg, hν, mul_one] at hcs
        have h1 : ‖y - x‖ ≤ r⁻¹ * ‖y - x‖ ^ 2 := by
          rw [sq, ← mul_assoc, ← div_eq_inv_mul, le_mul_iff_one_le_left (hr.trans_le hfar),
            one_le_div hr]
          exact hfar
        have h2 : r⁻¹ * ‖y - x‖ ^ 2 ≤ max C r⁻¹ * ‖y - x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
        linarith)
  obtain ⟨C, hC, h⟩ := key
  exact ⟨C, hC, fun x hx y hy ↦ h x hx hx y hy⟩

end Dockery.Internal.A2
