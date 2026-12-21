/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.WellPosedness.Neumann.Divergence
public import Dockery.Frozen.Defs.IsPositiveSteadyState

/-!
# Tools for the integrated density estimate

* `Dockery.Internal.KEY.BCOn`: continuous and bounded on a set; closure under the algebraic
  operations, and integrability on a bounded open set.
* `Dockery.Internal.KEY.mul_laplacian_eq_of_steadyState`: `d Δθ = θ(θ − m)` in `Ω` for a positive
  solution of (1.2).
* `Dockery.Internal.KEY.integral_green_steadyState`: for `G ∈ C¹(Ω) ∩ C(Ω̄)` with bounded
  derivative, `∫_Ω (G θ(θ − m) + d DG(∇θ)) = 0` (integration by parts with `∂_ν θ = 0`), `n ≥ 2`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, (1.2) and (2.1)–(2.2).
-/

public section

namespace Dockery.Internal.KEY

open Set MeasureTheory TauCeti.PDE InnerProductSpace ReactionDiffusionLib.LamLou
open scoped NNReal RealInnerProductSpace Laplacian Gradient

/-! ### Bounded continuous functions on a set -/

section BCOn

variable {X : Type*} [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F]

/-- `f` is continuous on `s` and bounded on `s`. -/
def BCOn (s : Set X) (f : X → F) : Prop :=
  ContinuousOn f s ∧ ∃ C, ∀ x ∈ s, ‖f x‖ ≤ C

theorem BCOn.of_bound {s : Set X} {f : X → F} (hf : ContinuousOn f s) (C : ℝ)
    (hC : ∀ x ∈ s, ‖f x‖ ≤ C) : BCOn s f :=
  ⟨hf, C, hC⟩

theorem BCOn.continuousOn {s : Set X} {f : X → F} (hf : BCOn s f) : ContinuousOn f s := hf.1

theorem BCOn.exists_nonneg {s : Set X} {f : X → F} (hf : BCOn s f) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ s, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hf.2
  exact ⟨max C 0, le_max_right _ _, fun x hx ↦ (hC x hx).trans (le_max_left _ _)⟩

theorem BCOn.const (s : Set X) (c : F) : BCOn s (fun _ ↦ c) :=
  ⟨continuousOn_const, ‖c‖, fun _ _ ↦ le_rfl⟩

theorem BCOn.add {s : Set X} {f g : X → F} (hf : BCOn s f) (hg : BCOn s g) :
    BCOn s (fun x ↦ f x + g x) := by
  obtain ⟨C, hC⟩ := hf.2
  obtain ⟨D, hD⟩ := hg.2
  exact ⟨hf.1.add hg.1, C + D, fun x hx ↦ (norm_add_le _ _).trans (add_le_add (hC x hx) (hD x hx))⟩

theorem BCOn.neg {s : Set X} {f : X → F} (hf : BCOn s f) : BCOn s (fun x ↦ -f x) :=
  ⟨hf.1.neg, hf.2.imp fun _ h x hx ↦ by rw [norm_neg]; exact h x hx⟩

theorem BCOn.sub {s : Set X} {f g : X → F} (hf : BCOn s f) (hg : BCOn s g) :
    BCOn s (fun x ↦ f x - g x) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem BCOn.norm {s : Set X} {f : X → F} (hf : BCOn s f) : BCOn s (fun x ↦ ‖f x‖) :=
  ⟨hf.1.norm, hf.2.imp fun _ h x hx ↦ by rw [norm_norm]; exact h x hx⟩

theorem BCOn.smul {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {s : Set X}
    {f : X → ℝ} {g : X → G} (hf : BCOn s f) (hg : BCOn s g) : BCOn s (fun x ↦ f x • g x) := by
  obtain ⟨C, hC0, hC⟩ := hf.exists_nonneg
  obtain ⟨D, -, hD⟩ := hg.exists_nonneg
  refine ⟨hf.1.smul hg.1, C * D, fun x hx ↦ ?_⟩
  rw [norm_smul]
  exact mul_le_mul (hC x hx) (hD x hx) (norm_nonneg _) hC0

theorem BCOn.mul {s : Set X} {f g : X → ℝ} (hf : BCOn s f) (hg : BCOn s g) :
    BCOn s (fun x ↦ f x * g x) :=
  hf.smul hg

theorem BCOn.pow {s : Set X} {f : X → ℝ} (hf : BCOn s f) (k : ℕ) :
    BCOn s (fun x ↦ f x ^ k) := by
  induction k with
  | zero => simpa using BCOn.const s (1 : ℝ)
  | succ k ih => simpa [pow_succ] using ih.mul hf

theorem BCOn.inner {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] {s : Set X}
    {f g : X → G} (hf : BCOn s f) (hg : BCOn s g) : BCOn s (fun x ↦ ⟪f x, g x⟫) := by
  obtain ⟨C, hC0, hC⟩ := hf.exists_nonneg
  obtain ⟨D, -, hD⟩ := hg.exists_nonneg
  refine ⟨hf.1.inner hg.1, C * D, fun x hx ↦ ?_⟩
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul (hC x hx) (hD x hx) (norm_nonneg _) hC0)

theorem BCOn.inv {s : Set X} {f : X → ℝ} (hf : ContinuousOn f s) {c : ℝ} (hc : 0 < c)
    (hlow : ∀ x ∈ s, c ≤ f x) : BCOn s (fun x ↦ (f x)⁻¹) := by
  refine ⟨hf.inv₀ fun x hx ↦ (hc.trans_le (hlow x hx)).ne', c⁻¹, fun x hx ↦ ?_⟩
  have hpos : 0 < f x := hc.trans_le (hlow x hx)
  rw [norm_inv, Real.norm_eq_abs, abs_of_pos hpos]
  exact inv_anti₀ hc (hlow x hx)

theorem BCOn.mono {s t : Set X} {f : X → F} (hf : BCOn s f) (hts : t ⊆ s) : BCOn t f :=
  ⟨hf.1.mono hts, hf.2.imp fun _ h x hx ↦ h x (hts hx)⟩

theorem BCOn.congr {s : Set X} {f g : X → F} (hf : BCOn s f) (hfg : EqOn g f s) : BCOn s g :=
  ⟨hf.1.congr hfg, hf.2.imp fun _ h x hx ↦ by rw [hfg hx]; exact h x hx⟩

theorem BCOn.of_compact {s : Set X} {f : X → F} (hs : IsCompact s) (hf : ContinuousOn f s) :
    BCOn s f := by
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuousOn hf
  exact ⟨hf, C, hC⟩

theorem BCOn.clm_apply {G H : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {s : Set X} {L : X → G →L[ℝ] H} {v : X → G}
    (hL : BCOn s L) (hv : BCOn s v) : BCOn s (fun x ↦ L x (v x)) := by
  obtain ⟨C, hC0, hC⟩ := hL.exists_nonneg
  obtain ⟨D, -, hD⟩ := hv.exists_nonneg
  refine ⟨hL.1.clm_apply hv.1, C * D, fun x hx ↦ ?_⟩
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul (hC x hx) (hD x hx) (norm_nonneg _) hC0)

end BCOn

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- A bounded continuous function on a bounded open set is integrable there. -/
theorem BCOn.integrableOn {Ω : Set E} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {f : E → ℝ} (hf : BCOn Ω f) : IntegrableOn f Ω := by
  obtain ⟨C, hC⟩ := hf.2
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  exact Integrable.of_bound (hf.1.aestronglyMeasurable hΩo.measurableSet) C
    (ae_restrict_of_forall_mem hΩo.measurableSet hC)

/-- The gradient of a function with bounded continuous derivative is bounded continuous. -/
theorem BCOn.gradient {Ω : Set E} {f : E → ℝ} (hf : BCOn Ω (fderiv ℝ f)) :
    BCOn Ω (fun x ↦ ∇ f x) := by
  refine ⟨(toDual ℝ E).symm.continuous.comp_continuousOn hf.1, hf.2.imp fun _ h x hx ↦ ?_⟩
  simp only [_root_.gradient, LinearIsometryEquiv.norm_map]
  exact h x hx

/-- `⟪∇f x, v⟫ = Df(x) v`. -/
theorem inner_gradient_left (f : E → ℝ) (x v : E) : ⟪∇ f x, v⟫ = fderiv ℝ f x v := by
  simp only [_root_.gradient, toDual_symm_apply]

/-- `d Δθ = θ(θ − m)` in `Ω` for a positive classical solution of (1.2). -/
theorem mul_laplacian_eq_of_steadyState {Ω : Set E} {m θ : E → ℝ} {d : ℝ}
    (hθ : Dockery.IsPositiveSteadyState Ω m d θ) {x : E} (hx : x ∈ Ω) :
    d * Δ θ x = θ x * (θ x - m x) := by
  obtain ⟨⟨-, -, -, -, -, heq, -⟩, -⟩ := hθ
  have h := heq x hx
  have h1 := nonDivergenceOp_one_zero_zero_eq_laplacian θ x
  rw [nonDivergenceOp_apply] at h h1
  simp only [Matrix.smul_apply, smul_eq_mul, map_zero, zero_mul, add_zero, Pi.zero_apply]
    at h h1
  have hs : ∑ i, ∑ j, d * (1 : Matrix (Fin n) (Fin n) ℝ) i j *
      fderiv ℝ (fderiv ℝ θ) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      d * ∑ i, ∑ j, (1 : Matrix (Fin n) (Fin n) ℝ) i j *
      fderiv ℝ (fderiv ℝ θ) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    simp only [Finset.mul_sum, mul_assoc]
  rw [hs, h1] at h
  linarith

/-- **Green's formula against `θ`** (`n ≥ 2`): for `G` that is `C¹` on `Ω`, continuous on `Ω̄`,
with bounded derivative, `∫_Ω (G θ(θ − m) + d DG(∇θ)) = 0`; the integrand is integrable. -/
theorem integral_green_steadyState {hn : 0 < n} (hn2 : 2 ≤ n) {α : ℝ≥0} (hα₀ : 0 < α)
    (hα₁ : α < 1) {Ω : Set E} (hΩ : IsC2AlphaDomain hn Ω α) {m θ : E → ℝ} {d : ℝ}
    (hd : 0 < d) (hθ : Dockery.IsPositiveSteadyState Ω m d θ)
    (hmc : ContinuousOn m (closure Ω)) {G : E → ℝ} (hG : ContDiffOn ℝ 1 G Ω)
    (hGc : ContinuousOn G (closure Ω)) {B : ℝ} (hDG : ∀ x ∈ Ω, ‖fderiv ℝ G x‖ ≤ B) :
    IntegrableOn (fun x ↦ G x * (θ x * (θ x - m x)) + d * fderiv ℝ G x (∇ θ x)) Ω ∧
      ∫ x in Ω, (G x * (θ x * (θ x - m x)) + d * fderiv ℝ G x (∇ θ x)) = 0 := by
  have hΩo : IsOpen Ω := hΩ.isOpen
  have hcpt : IsCompact (closure Ω) := hΩ.isBounded.isCompact_closure
  obtain ⟨⟨hC2, hθc, Dθ, hDθc, hDθeq, -, hbdry⟩, -⟩ := id hθ
  -- `Δθ` bounded on `Ω`
  obtain ⟨C, hC⟩ := hcpt.exists_bound_of_continuousOn (f := fun x ↦ θ x * (θ x - m x))
    (hθc.mul (hθc.sub hmc))
  have hΔ : ∀ x ∈ Ω, |Δ θ x| ≤ C / d := fun x hx ↦ by
    have h1 := mul_laplacian_eq_of_steadyState hθ hx
    have h2 := hC x (subset_closure hx)
    rw [Real.norm_eq_abs, ← h1, abs_mul, abs_of_pos hd] at h2
    rw [le_div_iff₀ hd]; linarith
  have hbd : ∀ x ∈ frontier Ω, Dθ x (inwardUnitNormal Ω x) = 0 := fun x hx ↦ by
    have := hbdry x hx
    simp only [zero_mul, add_zero, map_neg] at this
    simpa using this
  obtain ⟨hI1, hI2, hEq⟩ := Dockery.Proof.integral_mul_laplacian_eq_neg_inner hn2 hα₀ hα₁ hΩ
    hC2 hDθc hDθeq hbd hΔ hG hGc hDG
  have hpt : EqOn (fun x ↦ G x * (θ x * (θ x - m x)) + d * fderiv ℝ G x (∇ θ x))
      (fun x ↦ d * (G x * Δ θ x) + d * ⟪∇ G x, ∇ θ x⟫) Ω := fun x hx ↦ by
    simp only [inner_gradient_left, ← mul_laplacian_eq_of_steadyState hθ hx]
    ring
  have hJ1 := hI1.const_mul d
  have hJ2 := hI2.const_mul d
  refine ⟨IntegrableOn.congr_fun (Integrable.add hJ1 hJ2) hpt.symm hΩo.measurableSet, ?_⟩
  rw [setIntegral_congr_fun hΩo.measurableSet hpt, integral_add hJ1 hJ2, integral_const_mul,
    integral_const_mul, hEq]
  ring

end Dockery.Internal.KEY
