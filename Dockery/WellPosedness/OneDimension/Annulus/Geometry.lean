/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ObliqueProblem.Internal.BaseProblemOneDim.Main
public import PaperLib.Analysis.FreeBoundary.SmoothDomain

/-!
# The annulus over a one-dimensional `C^{2,α}` domain

For a bounded open `Ω ⊆ ℝ¹` and a shift `s` with `x₀ + s ≥ 1` on `Ω̄`, the **annulus over `Ω`**
is `A = {y ∈ ℝ² | (‖y‖ - s) e₀ ∈ Ω}`, the preimage of `Ω` under the radial projection
`ρ(y) = (‖y‖ - s) e₀` (`radialProj`). The ray embedding `ι(x) = (x₀ + s, 0)` (`rayEmb`) is an
isometry with `ρ ∘ ι = id` on `Ω̄`; `ρ` is `1`-Lipschitz.

If `Ω` is a `C^{2,α}` domain, then `A` is a smooth bounded domain (near a boundary point
`y₀` it is `{±(‖y‖² - ‖y₀‖²) < 0}`, by the side condition of one-dimensional `C^{2,α}` domains),
hence a `C^{2,α}` domain of `ℝ²` (`isC2AlphaDomain_annulus`). A finite union of intervals thus
lifts to a finite union of concentric annuli, with no need to separate components.

## Main statements

* `Dockery.Internal.ANN.radialProj`, `Dockery.Internal.ANN.rayEmb`,
  `Dockery.Internal.ANN.annulus`.
* `Dockery.Internal.ANN.exists_shift`, `Dockery.Internal.ANN.isC2AlphaDomain_annulus`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §1, (1.1) (the case `n = 1` of the
  regularity inputs A2/A3).
-/

public section

noncomputable section

namespace Dockery.Internal.ANN

open Set Metric Filter Topology TauCeti.PDE
open ReactionDiffusionLib.ObliqueProblem.BaseProblemOneDim
open scoped NNReal ContDiff Gradient InnerProductSpace

/-- `E₁` is `ℝ¹`. -/
local notation "E₁" => EuclideanSpace ℝ (Fin 1)
/-- `E₂` is `ℝ²`. -/
local notation "E₂" => EuclideanSpace ℝ (Fin 2)

/-- The radial projection `y ↦ (‖y‖ - s) e₀` of `ℝ²` onto `ℝ¹`. -/
@[expose] def radialProj (s : ℝ) (y : E₂) : E₁ := lineIso (‖y‖ - s)

/-- The ray embedding `x ↦ (x₀ + s, 0)` of `ℝ¹` into `ℝ²`. -/
@[expose] def rayEmb (s : ℝ) (x : E₁) : E₂ := EuclideanSpace.single 0 (x 0 + s)

/-- The annulus over `Ω ⊆ ℝ¹` with shift `s`: `{y | (‖y‖ - s) e₀ ∈ Ω}`. -/
@[expose] def annulus (Ω : Set E₁) (s : ℝ) : Set E₂ := radialProj s ⁻¹' Ω

variable {Ω : Set E₁} {s : ℝ}

theorem radialProj_apply_zero (s : ℝ) (y : E₂) : radialProj s y 0 = ‖y‖ - s :=
  lineIso.symm_apply_apply (‖y‖ - s)

theorem norm_radialProj_sub (s : ℝ) (y y' : E₂) :
    ‖radialProj s y - radialProj s y'‖ = |‖y‖ - ‖y'‖| := by
  rw [radialProj, radialProj, ← map_sub, LinearIsometryEquiv.norm_map, Real.norm_eq_abs]
  congr 1
  ring

theorem dist_radialProj_le (s : ℝ) (y y' : E₂) :
    dist (radialProj s y) (radialProj s y') ≤ dist y y' := by
  rw [dist_eq_norm, dist_eq_norm, norm_radialProj_sub]
  exact abs_norm_sub_norm_le y y'

theorem continuous_radialProj (s : ℝ) : Continuous (radialProj s) :=
  lineIso.continuous.comp (continuous_norm.sub continuous_const)

theorem norm_rayEmb (s : ℝ) (x : E₁) : ‖rayEmb s x‖ = |x 0 + s| := by
  rw [rayEmb, PiLp.norm_single, Real.norm_eq_abs]

theorem norm_rayEmb_sub (s : ℝ) (x x' : E₁) : ‖rayEmb s x - rayEmb s x'‖ = ‖x - x'‖ := by
  rw [rayEmb, rayEmb, ← PiLp.single_sub, PiLp.norm_single,
    Real.norm_eq_abs, ← abs_lineIso_symm (x - x')]
  congr 1
  simp only [PiLp.sub_apply]
  ring

theorem isometry_rayEmb (s : ℝ) : Isometry (rayEmb s) :=
  Isometry.of_dist_eq fun x x' ↦ by rw [dist_eq_norm, dist_eq_norm, norm_rayEmb_sub]

theorem continuous_rayEmb (s : ℝ) : Continuous (rayEmb s) := (isometry_rayEmb s).continuous

theorem radialProj_rayEmb {x : E₁} (h : 0 ≤ x 0 + s) : radialProj s (rayEmb s x) = x := by
  rw [radialProj, norm_rayEmb, abs_of_nonneg h, add_sub_cancel_right,
    lineIso_apply_lineIso_symm]

/-- A shift `s` with `x₀ + s ≥ 1` on `Ω̄`. -/
theorem exists_shift (hΩ : Bornology.IsBounded Ω) : ∃ s : ℝ, ∀ x ∈ closure Ω, 1 ≤ x 0 + s := by
  obtain ⟨R, hR⟩ := hΩ.closure.exists_norm_le
  refine ⟨R + 1, fun x hx ↦ ?_⟩
  have h := hR x hx
  rw [← abs_lineIso_symm] at h
  linarith [neg_abs_le (x 0)]

theorem isOpen_annulus (hΩ : IsOpen Ω) : IsOpen (annulus Ω s) :=
  hΩ.preimage (continuous_radialProj s)

theorem closure_annulus_subset : closure (annulus Ω s) ⊆ radialProj s ⁻¹' closure Ω :=
  closure_minimal (preimage_mono subset_closure)
    (isClosed_closure.preimage (continuous_radialProj s))

theorem frontier_annulus_subset (hΩ : IsOpen Ω) :
    frontier (annulus Ω s) ⊆ radialProj s ⁻¹' frontier Ω := by
  intro y hy
  rw [(isOpen_annulus hΩ).frontier_eq] at hy
  rw [mem_preimage, hΩ.frontier_eq]
  exact ⟨closure_annulus_subset hy.1, hy.2⟩

theorem one_le_norm_of_mem_closure (hs : ∀ x ∈ closure Ω, 1 ≤ x 0 + s) {y : E₂}
    (hy : y ∈ closure (annulus Ω s)) : 1 ≤ ‖y‖ := by
  have h := hs _ (closure_annulus_subset hy)
  rwa [radialProj_apply_zero, sub_add_cancel] at h

theorem ne_zero_of_mem_closure (hs : ∀ x ∈ closure Ω, 1 ≤ x 0 + s) {y : E₂}
    (hy : y ∈ closure (annulus Ω s)) : y ≠ 0 := by
  intro h
  have := one_le_norm_of_mem_closure hs hy
  rw [h, norm_zero] at this
  linarith

theorem rayEmb_mem_annulus (hs : ∀ x ∈ closure Ω, 1 ≤ x 0 + s) {x : E₁} (hx : x ∈ Ω) :
    rayEmb s x ∈ annulus Ω s := by
  change radialProj s (rayEmb s x) ∈ Ω
  rw [radialProj_rayEmb (by linarith [hs x (subset_closure hx)])]
  exact hx

theorem rayEmb_mem_closure (hs : ∀ x ∈ closure Ω, 1 ≤ x 0 + s) {x : E₁}
    (hx : x ∈ closure Ω) : rayEmb s x ∈ closure (annulus Ω s) :=
  map_mem_closure (continuous_rayEmb s) hx fun _ hx ↦ rayEmb_mem_annulus hs hx

theorem radialProj_rayEmb_of_mem (hs : ∀ x ∈ closure Ω, 1 ≤ x 0 + s) {x : E₁}
    (hx : x ∈ closure Ω) : radialProj s (rayEmb s x) = x :=
  radialProj_rayEmb (by linarith [hs x hx])

theorem isBounded_annulus (hΩ : Bornology.IsBounded Ω) : Bornology.IsBounded (annulus Ω s) := by
  obtain ⟨R, hR⟩ := hΩ.exists_norm_le
  refine isBounded_iff_forall_norm_le.2 ⟨R + s, fun y hy ↦ ?_⟩
  have h := hR _ hy
  rw [← abs_lineIso_symm, radialProj_apply_zero] at h
  linarith [le_abs_self (‖y‖ - s)]

/-- A nonzero derivative at `y₀` in the direction `y₀` gives a nonzero gradient. -/
theorem gradient_ne_zero_of_hasFDerivAt {φ : E₂ → ℝ} {L : E₂ →L[ℝ] ℝ} {y₀ : E₂}
    (h : HasFDerivAt φ L y₀) (hL : L y₀ ≠ 0) : gradient φ y₀ ≠ 0 := by
  intro h0
  apply hL
  have hf : fderiv ℝ φ y₀ = 0 := by
    unfold gradient at h0
    rwa [LinearIsometryEquiv.map_eq_zero_iff] at h0
  rw [← h.fderiv, hf]
  rfl

/-- **The annulus over a one-dimensional `C^{2,α}` domain is a smooth bounded domain.** -/
theorem isSmoothBoundedDomain_annulus {hn : 0 < 1} {α : ℝ≥0} (hα1 : α ≤ 1)
    (hΩ : IsC2AlphaDomain hn Ω α) (hs : ∀ x ∈ closure Ω, 1 ≤ x 0 + s) :
    IsSmoothBoundedDomain (annulus Ω s) := by
  obtain ⟨hΩo, hΩb, -, -⟩ := (isC2AlphaDomain_iff hn Ω α).1 hΩ
  obtain ⟨δ, hδ, hside⟩ := sideCondition_of_isC2AlphaDomain hα1 hΩ
  refine isSmoothBoundedDomain_iff.2 ⟨isOpen_annulus hΩo, isBounded_annulus hΩb, fun y₀ hy₀ ↦ ?_⟩
  have he : radialProj s y₀ ∈ frontier Ω := frontier_annulus_subset hΩo hy₀
  set r₀ := ‖y₀‖ - s with hr₀def
  have hr₀ : r₀ ∈ frontier (lineIso ⁻¹' Ω) := by
    rw [← lineIso.coe_toHomeomorph, ← Homeomorph.preimage_frontier]
    exact he
  have hr₀O : r₀ ∉ lineIso ⁻¹' Ω := by
    have := hr₀
    rw [(hΩo.preimage lineIso.continuous).frontier_eq] at this
    exact this.2
  have hy₀1 : 1 ≤ ‖y₀‖ := one_le_norm_of_mem_closure hs (frontier_subset_closure hy₀)
  set V : Set E₂ := {y | |‖y‖ - s - r₀| < δ} with hVdef
  have hV : IsOpen V := isOpen_lt
    (continuous_abs.comp ((continuous_norm.sub continuous_const).sub continuous_const))
    continuous_const
  have hy₀V : y₀ ∈ V := by simp [V, r₀, hδ]
  have hsq : ∀ y : E₂, ‖y₀‖ ^ 2 < ‖y‖ ^ 2 ↔ ‖y₀‖ < ‖y‖ := fun y ↦
    pow_lt_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero
  have hsq' : ∀ y : E₂, ‖y‖ ^ 2 < ‖y₀‖ ^ 2 ↔ ‖y‖ < ‖y₀‖ := fun y ↦
    pow_lt_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero
  have hfd : HasFDerivAt (fun y : E₂ ↦ ‖y‖ ^ 2) (2 • innerSL ℝ y₀) y₀ :=
    (hasStrictFDerivAt_norm_sq y₀).hasFDerivAt
  have hval : (2 • innerSL ℝ y₀ : E₂ →L[ℝ] ℝ) y₀ ≠ 0 := by
    simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply,
      real_inner_self_eq_norm_sq]
    have : 0 < ‖y₀‖ := by linarith
    positivity
  rcases hside r₀ hr₀ with ⟨-, hR, hL⟩ | ⟨-, hL, hR⟩
  · -- `Ω` lies to the right of `r₀`: `A = {‖y₀‖² - ‖y‖² < 0}` near `y₀`
    refine ⟨V, fun y ↦ ‖y₀‖ ^ 2 - ‖y‖ ^ 2, hV, hy₀V, contDiff_const.sub (contDiff_norm_sq ℝ),
      by simp, gradient_ne_zero_of_hasFDerivAt ((hasFDerivAt_const _ y₀).sub hfd)
        (by simpa using hval), ?_⟩
    ext y
    simp only [mem_inter_iff, mem_ofPred_eq, sub_neg, hsq]
    refine and_congr_right fun hyV ↦ ?_
    have hyV' : |‖y‖ - s - r₀| < δ := hyV
    rw [abs_lt] at hyV'
    change ‖y‖ - s ∈ lineIso ⁻¹' Ω ↔ _
    rcases lt_trichotomy (‖y‖ - s) r₀ with h | h | h
    · refine iff_of_false (fun hm ↦ Set.disjoint_left.1 hL ⟨by linarith, h⟩ hm) ?_
      rw [hr₀def] at h
      linarith
    · rw [h]
      refine iff_of_false hr₀O ?_
      rw [hr₀def] at h
      linarith
    · refine iff_of_true (hR ⟨h, by linarith⟩) ?_
      rw [hr₀def] at h
      linarith
  · -- `Ω` lies to the left of `r₀`: `A = {‖y‖² - ‖y₀‖² < 0}` near `y₀`
    refine ⟨V, fun y ↦ ‖y‖ ^ 2 - ‖y₀‖ ^ 2, hV, hy₀V, (contDiff_norm_sq ℝ).sub contDiff_const,
      by simp, gradient_ne_zero_of_hasFDerivAt (hfd.sub_const _) hval, ?_⟩
    ext y
    simp only [mem_inter_iff, mem_ofPred_eq, sub_neg, hsq']
    refine and_congr_right fun hyV ↦ ?_
    have hyV' : |‖y‖ - s - r₀| < δ := hyV
    rw [abs_lt] at hyV'
    change ‖y‖ - s ∈ lineIso ⁻¹' Ω ↔ _
    rcases lt_trichotomy (‖y‖ - s) r₀ with h | h | h
    · refine iff_of_true (hL ⟨by linarith, h⟩) ?_
      rw [hr₀def] at h
      linarith
    · rw [h]
      refine iff_of_false hr₀O ?_
      rw [hr₀def] at h
      linarith
    · refine iff_of_false (fun hm ↦ Set.disjoint_left.1 hR ⟨h, by linarith⟩ hm) ?_
      rw [hr₀def] at h
      linarith

/-- **The annulus over a one-dimensional `C^{2,α}` domain is a `C^{2,α}` domain of `ℝ²`.** -/
theorem isC2AlphaDomain_annulus {hn : 0 < 1} {α : ℝ≥0} (hα1 : α ≤ 1)
    (hΩ : IsC2AlphaDomain hn Ω α) (hs : ∀ x ∈ closure Ω, 1 ≤ x 0 + s) :
    IsC2AlphaDomain (two_pos : 0 < 2) (annulus Ω s) α := by
  obtain ⟨-, -, ⟨x, hx⟩, -⟩ := (isC2AlphaDomain_iff hn Ω α).1 hΩ
  exact (isSmoothBoundedDomain_annulus hα1 hΩ hs).toIsC2AlphaDomain le_rfl
    ⟨_, rayEmb_mem_annulus hs hx⟩ hα1

end Dockery.Internal.ANN
