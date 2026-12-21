/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.WellPosedness.Neumann.Comparison
public import PaperLib.Analysis.ParabolicEllipticSchauder.NeumannSchauder
public import ReactionDiffusionLib.ObliqueProblem.Internal.DomainBridge.Main
import ReactionDiffusionLib.ObliqueProblem.Internal.DomainBridge.Normal

/-!
# From PaperLib's classical Neumann solutions to the pointwise class, and back

For `n ≥ 2` a `C^{2,α}` domain carries PaperLib's smooth Neumann structure `neumannBundle`
(`ReactionDiffusionLib.ObliqueProblem.isSmoothNeumannDomain_of_isC2AlphaDomain`). PaperLib's
classical solutions (`IsClassicalParabolicNeumannSolution`, `C²` slices on all of `ℝⁿ`) lie in
`IsNeumannSlab`, so the uniqueness theorem `eqOn_of_neumann_linear` identifies a solution in our
(weaker) class with PaperLib's solution for the same data:

* `eq_paperLib_solution`: diffusion `1`, `∂ₜz = Δz − c z + f` (PaperLib's sign convention);
* `eq_paperLib_solution_rescaled`: diffusion `d > 0`, `z(t) = u(d t)`;
* `exists_paperLib_interior_regular`: with Hölder `c`, `f` and continuous initial data, `z` agrees
  on `[0, T] × Ω̄` with PaperLib's solution of `parabolic_neumann_interior_smoothing`, hence is
  `C^{2+δ,1+δ/2}(Ω̄ × [τ, T])` for every `τ ∈ (0, T)`, with PaperLib's estimate.

All results here need `n ≥ 2` (PaperLib's Neumann Schauder theory is stated for `n ≥ 2`).

## References

* G. M. Lieberman, *Second Order Parabolic Differential Equations*, World Scientific, 1996,
  Ch. II, Theorem 2.9 (uniqueness).
* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, the system (1.1).
-/

public section

namespace Dockery.Internal.Bridge

open Set Filter Topology TauCeti TauCeti.PDE TauCeti.ParabolicSpaceTime
open scoped NNReal Laplacian InnerProductSpace

variable {n : ℕ}

/-- `𝔼` is `EuclideanSpace ℝ (Fin n)` for the ambient `n`. -/
local macro "𝔼" : term => `(EuclideanSpace ℝ (Fin $(Lean.mkIdent `n)))

/-- PaperLib's Gauss–Green bundle of a `C^{2,α}` domain (`n ≥ 2`, `0 < α < 1`): interior `Ω`,
boundary `∂Ω`, outward normal `c1OutwardNormal = -inwardUnitNormal Ω`. -/
@[expose] noncomputable def neumannBundle {hn : 0 < n} (hn2 : 2 ≤ n) {α : ℝ≥0} (hα₀ : 0 < α)
    (hα₁ : α < 1) {Ω : Set 𝔼} (hΩ : IsC2AlphaDomain hn Ω α) : MeasureTheory.GaussGreenBundle n :=
  PaperLib.Analysis.PDE.SchauderLayerFoundation.ckHolderGaussGreenBundle
    (ReactionDiffusionLib.ObliqueProblem.isBoundedCkHolderDomain_of_isC2AlphaDomain hn2 hα₀ hα₁ hΩ)

section Bundle

variable {hn : 0 < n} (hn2 : 2 ≤ n) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1) {Ω : Set 𝔼}
  (hΩ : IsC2AlphaDomain hn Ω α)

@[simp] theorem neumannBundle_interiorSet : (neumannBundle hn2 hα₀ hα₁ hΩ).interiorSet = Ω :=
  PaperLib.Analysis.PDE.SchauderLayerFoundation.ckHolderGaussGreenBundle_interiorSet _

@[simp] theorem neumannBundle_boundarySet :
    (neumannBundle hn2 hα₀ hα₁ hΩ).boundarySet = frontier Ω :=
  PaperLib.Analysis.PDE.SchauderLayerFoundation.ckHolderGaussGreenBundle_boundarySet _

theorem neumannBundle_outwardNormal (x : 𝔼) :
    (neumannBundle hn2 hα₀ hα₁ hΩ).outwardNormal x = -inwardUnitNormal Ω x := by
  rw [neumannBundle,
    PaperLib.Analysis.PDE.SchauderLayerFoundation.ckHolderGaussGreenBundle_outwardNormal]
  exact ReactionDiffusionLib.ObliqueProblem.c1OutwardNormal_eq_neg_inwardUnitNormal hΩ x

theorem isSmoothNeumannDomain_neumannBundle :
    IsSmoothNeumannDomain (α : ℝ) (neumannBundle hn2 hα₀ hα₁ hΩ) :=
  ReactionDiffusionLib.ObliqueProblem.isSmoothNeumannDomain_of_isC2AlphaDomain hn2 hα₀ hα₁ hΩ

end Bundle

/-- PaperLib's classical Neumann solutions are in the pointwise class. -/
theorem IsNeumannSlab.of_paperLib {hn : 0 < n} (hn2 : 2 ≤ n) {α : ℝ≥0} (hα₀ : 0 < α)
    (hα₁ : α < 1) {Ω : Set 𝔼} (hΩ : IsC2AlphaDomain hn Ω α) {T : ℝ}
    {b : ParabolicSpaceTime 𝔼 → 𝔼} {c f : ParabolicSpaceTime 𝔼 → ℝ} {u₀ : 𝔼 → ℝ}
    {u : ParabolicSpaceTime 𝔼 → ℝ}
    (hu : IsClassicalParabolicNeumannSolution (neumannBundle hn2 hα₀ hα₁ hΩ) T b c f u₀ u) :
    IsNeumannSlab 0 T Ω (fun t x ↦ u (ofCoords x t)) := by
  obtain ⟨hT, hcont, hC2, hdiff, -, hbc, -⟩ := isClassicalParabolicNeumannSolution_iff.mp hu
  rw [neumannBundle_interiorSet] at hcont hdiff
  rw [neumannBundle_boundarySet] at hbc
  refine ⟨?_, fun t ht x hx ↦ hdiff x hx t ⟨ht.1, ht.2.le⟩,
    fun t ht ↦ (hC2 t ⟨ht.1, ht.2.le⟩).contDiffOn, fun t ht ↦ ?_⟩
  · have hmap : MapsTo (fun q : ℝ × 𝔼 ↦ ofCoords q.2 q.1) (Icc 0 T ×ˢ closure Ω)
        (closure (parabolicCylinder Ω T)) := fun q hq ↦ by
      rw [mem_closure_parabolicCylinder_iff hT, space_ofCoords, time_ofCoords]
      exact ⟨hq.2, hq.1⟩
    have hc : Continuous fun q : ℝ × 𝔼 ↦ ofCoords q.2 q.1 :=
      continuous_ofCoords.comp (continuous_snd.prodMk continuous_fst)
    exact hcont.comp hc.continuousOn hmap
  · have h2 := hC2 t ⟨ht.1, ht.2.le⟩
    refine ⟨fderiv ℝ (fun y ↦ u (ofCoords y t)),
      (h2.continuous_fderiv (by norm_num)).continuousOn, fun _ _ ↦ rfl, fun x hx ↦ ?_⟩
    have h := hbc x hx t ⟨ht.1, ht.2.le⟩
    rw [neumannBundle_outwardNormal, inner_neg_right, gradient,
      InnerProductSpace.toDual_symm_apply, neg_eq_zero] at h
    exact h

/-- The interior equation of a PaperLib solution with `b = 0`, in pointwise form. -/
theorem deriv_eq_of_paperLib {hn : 0 < n} (hn2 : 2 ≤ n) {α : ℝ≥0} (hα₀ : 0 < α)
    (hα₁ : α < 1) {Ω : Set 𝔼} (hΩ : IsC2AlphaDomain hn Ω α) {T : ℝ}
    {c f : ParabolicSpaceTime 𝔼 → ℝ} {u₀ : 𝔼 → ℝ} {u : ParabolicSpaceTime 𝔼 → ℝ}
    (hu : IsClassicalParabolicNeumannSolution (neumannBundle hn2 hα₀ hα₁ hΩ) T (fun _ ↦ 0) c f
      u₀ u) :
    ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, deriv (fun s ↦ u (ofCoords x s)) t =
      Δ (fun y ↦ u (ofCoords y t)) x - c (ofCoords x t) * u (ofCoords x t) + f (ofCoords x t) := by
  intro t ht x hx
  have h := (isClassicalParabolicNeumannSolution_iff.mp hu).2.2.2.2.1 x
    (by rw [neumannBundle_interiorSet]; exact hx) t ⟨ht.1, ht.2.le⟩
  simp only [parabolicNeumannOp_def, parabolicTimeDeriv_def, parabolicSpatialGrad_def,
    space_ofCoords, time_ofCoords, inner_zero_left, add_zero] at h
  linarith

/-- **Identification with PaperLib's solution (diffusion `1`), `n ≥ 2`.** If `z` is in
`IsNeumannSlab 0 T Ω` and solves `∂ₜz = Δz − c z + f` in `(0, T) × Ω` with `-c ≤ K`, and `u` is
PaperLib's classical Neumann solution with `b = 0` and the same `c`, `f`, `z(0) = u₀`, then
`z(t, x) = u(x, t)` on `[0, T] × Ω̄`. -/
theorem eq_paperLib_solution {hn : 0 < n} (hn2 : 2 ≤ n) {α : ℝ≥0} (hα₀ : 0 < α)
    (hα₁ : α < 1) {Ω : Set 𝔼} (hΩ : IsC2AlphaDomain hn Ω α) {T K : ℝ}
    {c f : ParabolicSpaceTime 𝔼 → ℝ} {u₀ : 𝔼 → ℝ} {u : ParabolicSpaceTime 𝔼 → ℝ}
    (hu : IsClassicalParabolicNeumannSolution (neumannBundle hn2 hα₀ hα₁ hΩ) T (fun _ ↦ 0) c f
      u₀ u)
    (hc : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, -c (ofCoords x t) ≤ K) {z : ℝ → 𝔼 → ℝ}
    (hz : IsNeumannSlab 0 T Ω z)
    (heq : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
      deriv (fun s ↦ z s x) t = Δ (z t) x - c (ofCoords x t) * z t x + f (ofCoords x t))
    (h0 : ∀ x ∈ closure Ω, z 0 x = u₀ x) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω, z t x = u (ofCoords x t) := by
  have hic := (isClassicalParabolicNeumannSolution_iff.mp hu).2.2.2.2.2.2
  rw [neumannBundle_interiorSet] at hic
  refine eqOn_of_neumann_linear (δ := 1) (c := fun t x ↦ -c (ofCoords x t))
    (f := fun t x ↦ f (ofCoords x t)) hΩ (exists_neumann_barrier hn2 hα₀ hα₁ hΩ) zero_le_one hz
    (IsNeumannSlab.of_paperLib hn2 hα₀ hα₁ hΩ hu) hc (fun t ht x hx ↦ ?_) (fun t ht x hx ↦ ?_)
    (fun x hx ↦ (h0 x hx).trans (hic x hx).symm)
  · rw [heq t ht x hx]; ring
  · rw [deriv_eq_of_paperLib hn2 hα₀ hα₁ hΩ hu t ht x hx]; ring

/-! ### Time rescaling `t ↦ t / d` -/

/-- Time derivative of `s ↦ z(s / d, x)`. -/
theorem hasDerivAt_rescale {z : ℝ → 𝔼 → ℝ} {d τ : ℝ} {x : 𝔼}
    (hz : DifferentiableAt ℝ (fun s ↦ z s x) (τ / d)) :
    HasDerivAt (fun s ↦ z (s / d) x) (deriv (fun s ↦ z s x) (τ / d) / d) τ := by
  have h : HasDerivAt ((fun s ↦ z s x) ∘ fun s ↦ s / d)
      (deriv (fun s ↦ z s x) (τ / d) * (1 / d)) τ :=
    hz.hasDerivAt.comp τ ((hasDerivAt_id' τ).div_const d)
  rw [mul_one_div] at h
  exact h

/-- Rescaling time by `d > 0` preserves the class: `τ ↦ z(τ / d)` is in
`IsNeumannSlab (d a) (d b) Ω`. -/
theorem IsNeumannSlab.rescale {a b d : ℝ} (hd : 0 < d) {Ω : Set 𝔼} {z : ℝ → 𝔼 → ℝ}
    (hz : IsNeumannSlab a b Ω z) : IsNeumannSlab (d * a) (d * b) Ω (fun τ x ↦ z (τ / d) x) := by
  have hIoo : ∀ τ ∈ Ioo (d * a) (d * b), τ / d ∈ Ioo a b := fun τ hτ ↦
    ⟨by rw [lt_div_iff₀ hd]; linarith [hτ.1], by rw [div_lt_iff₀ hd]; linarith [hτ.2]⟩
  refine ⟨?_, fun τ hτ x hx ↦ (hasDerivAt_rescale (hz.2.1 _ (hIoo τ hτ) x hx)).differentiableAt,
    fun τ hτ ↦ hz.2.2.1 _ (hIoo τ hτ), fun τ hτ ↦ hz.2.2.2 _ (hIoo τ hτ)⟩
  have hmap : MapsTo (fun q : ℝ × 𝔼 ↦ (q.1 / d, q.2)) (Icc (d * a) (d * b) ×ˢ closure Ω)
      (Icc a b ×ˢ closure Ω) := fun q hq ↦
    ⟨⟨by rw [le_div_iff₀ hd]; linarith [hq.1.1], by rw [div_le_iff₀ hd]; linarith [hq.1.2]⟩,
      hq.2⟩
  exact hz.1.comp ((continuous_fst.div_const d).prodMk continuous_snd).continuousOn hmap

/-- **Identification with PaperLib's solution (diffusion `d > 0`), `n ≥ 2`.** If `z` is in
`IsNeumannSlab 0 T Ω` and solves `∂ₜz = d (Δz − c(d t) z + f(d t))` in `(0, T) × Ω`
(`-c ≤ K` on `(0, d T) × Ω`), and `u` is PaperLib's solution on `[0, d T]` with `b = 0`, the same
`c`, `f` and `z(0) = u₀`, then `z(t, x) = u(x, d t)` on `[0, T] × Ω̄`. -/
theorem eq_paperLib_solution_rescaled {hn : 0 < n} (hn2 : 2 ≤ n) {α : ℝ≥0} (hα₀ : 0 < α)
    (hα₁ : α < 1) {Ω : Set 𝔼} (hΩ : IsC2AlphaDomain hn Ω α) {T K d : ℝ} (hd : 0 < d)
    {c f : ParabolicSpaceTime 𝔼 → ℝ} {u₀ : 𝔼 → ℝ} {u : ParabolicSpaceTime 𝔼 → ℝ}
    (hu : IsClassicalParabolicNeumannSolution (neumannBundle hn2 hα₀ hα₁ hΩ) (d * T) (fun _ ↦ 0)
      c f u₀ u)
    (hc : ∀ τ ∈ Ioo 0 (d * T), ∀ x ∈ Ω, -c (ofCoords x τ) ≤ K) {z : ℝ → 𝔼 → ℝ}
    (hz : IsNeumannSlab 0 T Ω z)
    (heq : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, deriv (fun s ↦ z s x) t =
      d * (Δ (z t) x - c (ofCoords x (d * t)) * z t x + f (ofCoords x (d * t))))
    (h0 : ∀ x ∈ closure Ω, z 0 x = u₀ x) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω, z t x = u (ofCoords x (d * t)) := by
  have hy : IsNeumannSlab 0 (d * T) Ω (fun τ x ↦ z (τ / d) x) := by
    simpa using hz.rescale hd
  have hmain := eq_paperLib_solution hn2 hα₀ hα₁ hΩ hu hc hy (fun τ hτ x hx ↦ ?_)
    (fun x hx ↦ by simpa using h0 x hx)
  · intro t ht x hx
    have := hmain (d * t) ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩ x hx
    simpa [mul_div_cancel_left₀ t hd.ne'] using this
  · have hτ' : τ / d ∈ Ioo 0 T :=
      ⟨div_pos hτ.1 hd, by rw [div_lt_iff₀ hd]; linarith [hτ.2]⟩
    rw [(hasDerivAt_rescale (hz.2.1 _ hτ' x hx)).deriv, heq _ hτ' x hx,
      mul_div_cancel₀ τ hd.ne']
    field_simp

/-! ### Inherited regularity -/

/-- **Regularity inherited from PaperLib (diffusion `1`), `n ≥ 2`.** If `z ∈ IsNeumannSlab 0 T Ω`
solves `∂ₜz = Δz − c z + f` with PaperLib-Hölder `c`, `f` (exponent `δ ≤ α`) and continuous
`z(0, ·)`, then `z` agrees on `[0, T] × Ω̄` with a PaperLib solution `u` which is
`C^{2+δ,1+δ/2}(Ω̄ × [τ, T])` for every `τ ∈ (0, T)`, with
`‖u(· + τ)‖ ≤ C_int(τ) (‖z(0)‖_{C⁰} + ‖f‖_{C^{δ,δ/2}})`, `C_int` depending only on
`Ω, α, δ, T, c`. -/
theorem exists_paperLib_interior_regular {hn : 0 < n} (hn2 : 2 ≤ n) {α : ℝ≥0} (hα₀ : 0 < α)
    (hα₁ : α < 1) {Ω : Set 𝔼} (hΩ : IsC2AlphaDomain hn Ω α) {T K δ : ℝ} (hT : 0 < T)
    (hδ0 : 0 < δ) (hδα : δ ≤ α) {c f : ParabolicSpaceTime 𝔼 → ℝ}
    (hcoef : IsHolderRegularParabolicCoeffs δ Ω T (fun _ ↦ 0) c)
    (hf : MemParabolicHolder δ Ω T f)
    (hc : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, -c (ofCoords x t) ≤ K) {z : ℝ → 𝔼 → ℝ}
    (hz : IsNeumannSlab 0 T Ω z)
    (heq : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
      deriv (fun s ↦ z s x) t = Δ (z t) x - c (ofCoords x t) * z t x + f (ofCoords x t))
    (hz0 : ContinuousOn (z 0) (closure Ω)) :
    ∃ C_int : ℝ → ℝ, (∀ τ ∈ Ioo 0 T, 0 ≤ C_int τ) ∧
      ∃ u : ParabolicSpaceTime 𝔼 → ℝ, MemParabolicInteriorC21Holder δ Ω T u ∧
        IsClassicalParabolicNeumannSolution (neumannBundle hn2 hα₀ hα₁ hΩ) T (fun _ ↦ 0) c f
          (z 0) u ∧
        (∀ τ ∈ Ioo 0 T, parabolicC21HolderNorm δ Ω (T - τ) (fun p ↦ u (timeShift τ p)) ≤
          C_int τ * (spatialC0Norm Ω (z 0) + parabolicHolderNorm δ Ω T f)) ∧
        ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω, z t x = u (ofCoords x t) := by
  have hmain := parabolic_neumann_interior_smoothing
    (isSmoothNeumannDomain_neumannBundle hn2 hα₀ hα₁ hΩ) hδ0 (by exact_mod_cast hδα) hT
    (by rw [neumannBundle_interiorSet]; exact hcoef)
  simp only [neumannBundle_interiorSet] at hmain
  obtain ⟨C_int, hC, hsol⟩ := hmain
  obtain ⟨u, hureg, husol, hest⟩ := hsol f (z 0) hf hz0
  exact ⟨C_int, hC, u, hureg, husol, hest,
    eq_paperLib_solution hn2 hα₀ hα₁ hΩ husol hc hz heq fun _ _ ↦ rfl⟩

end Dockery.Internal.Bridge
