/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.NestedGroups.Reduction.Rescaling
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Reduction of the scalar-profile criterion to the normalized profile

The scalar-profile criterion: `log(max θ / min θ) ≤ 0.56` and `max (m/θ) < 2` imply the
convergence (S); it is the case `max (m/θ) < 2` of Theorem B of the joint paper. After rescaling
we may take `min θ = 1/(1 + T)` with `T = 0.65` (joint §3.1.1). Together with the bound on the
oscillation of `θ` this gives `1/(1+T) ≤ θ ≤ e^{0.56}/(1+T)` on `Ω̄`, i.e. `0 ≤ ω ≤ 0.56` for
`ω = log((1 + T)θ)`. `1/(1 + T) = 20/33`.

## Main statements

* `Dockery.Proof.Thm22NormalizedTwoLe`: the scalar-profile criterion for `n ≥ 2` under the
  normalization.
* `Dockery.Proof.thm2_2_of_two_le_of_normalized`: the normalized form implies the criterion for
  `n ≥ 2` (exact binders of `Thm22Statement` plus `2 ≤ n`).

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §3.1.1, (3.1.1).
-/

public section

namespace Dockery.Proof

open Set Filter Topology TauCeti.PDE ReactionDiffusionLib.LamLou
open scoped NNReal Laplacian

/-- The scalar-profile criterion for `n ≥ 2` with the normalization
`20/33 ≤ θ ≤ e^{0.56} · 20/33` on `Ω̄` (`min θ = 1/(1 + T)`, joint §3.1.1). -/
@[expose] def Thm22NormalizedTwoLe : Prop :=
  ∀ {n : ℕ} (hn : 0 < n), 2 ≤ n → ∀ {α : ℝ≥0}, 0 < α → α < 1 →
    ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))}, IsC2AlphaDomain hn Ω α → IsConnected Ω →
    ∀ {m : EuclideanSpace ℝ (Fin n) → ℝ}, (∃ K : ℝ≥0, HolderOnWith K α m (closure Ω)) →
    (∃ x ∈ Ω, ∃ y ∈ Ω, m x ≠ m y) →
    ∀ {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ}, (∀ i, 0 < d i) → StrictMono d →
    ∀ {u₀ : Fin N → EuclideanSpace ℝ (Fin n) → ℝ}, (∀ i, ContinuousOn (u₀ i) (closure Ω)) →
    (∀ i, ∀ x ∈ closure Ω, 0 ≤ u₀ i x) → (∀ i, ∃ x ∈ closure Ω, u₀ i x ≠ 0) →
    ∀ {u : Fin N → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}, Dockery.IsClassicalSolution Ω m d u₀ u →
    ∀ {θ : EuclideanSpace ℝ (Fin n) → ℝ},
    Dockery.IsPositiveSteadyState Ω m (d ⟨0, by omega⟩) θ →
    (∀ x ∈ closure Ω, ∀ y ∈ closure Ω, θ x ≤ Real.exp 0.56 * θ y) →
    (∀ x ∈ closure Ω, m x < 2 * θ x) →
    (∀ x ∈ closure Ω, 20 / 33 ≤ θ x ∧ θ x ≤ Real.exp 0.56 * (20 / 33)) →
    Dockery.ExclusionLimit Ω ⟨0, by omega⟩ u θ

/-- **Rescaling A4**: the normalized form of the scalar-profile criterion (`n ≥ 2`) implies the
criterion for `n ≥ 2`, with exactly the binders of `Thm22Statement` plus `hn2 : 2 ≤ n`. -/
theorem thm2_2_of_two_le_of_normalized (hnorm : Thm22NormalizedTwoLe)
    {n : ℕ} (hn : 0 < n) (hn2 : 2 ≤ n) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2AlphaDomain hn Ω α)
    (hΩc : IsConnected Ω) {m : EuclideanSpace ℝ (Fin n) → ℝ}
    (hm : ∃ K : ℝ≥0, HolderOnWith K α m (closure Ω)) (hm_nc : ∃ x ∈ Ω, ∃ y ∈ Ω, m x ≠ m y)
    {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ} (hd_pos : ∀ i, 0 < d i) (hd_mono : StrictMono d)
    {u₀ : Fin N → EuclideanSpace ℝ (Fin n) → ℝ} (hu₀_cont : ∀ i, ContinuousOn (u₀ i) (closure Ω))
    (hu₀_nonneg : ∀ i, ∀ x ∈ closure Ω, 0 ≤ u₀ i x) (hu₀_ne : ∀ i, ∃ x ∈ closure Ω, u₀ i x ≠ 0)
    {u : Fin N → ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : Dockery.IsClassicalSolution Ω m d u₀ u)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθ : Dockery.IsPositiveSteadyState Ω m (d ⟨0, by omega⟩) θ)
    (h24a : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, θ x ≤ Real.exp 0.56 * θ y)
    (h24b : ∀ x ∈ closure Ω, m x < 2 * θ x) :
    Dockery.ExclusionLimit Ω ⟨0, by omega⟩ u θ := by
  have hΩo : IsOpen Ω := hΩ.isOpen
  have hcpt : IsCompact (closure Ω) := hΩ.isBounded.isCompact_closure
  obtain ⟨x₁, hx₁, -⟩ := id hm_nc
  have hne : (closure Ω).Nonempty := ⟨x₁, subset_closure hx₁⟩
  obtain ⟨x₀, hx₀, hmin⟩ := hcpt.exists_isMinOn hne hθ.1.2.1
  have hθ₀ : 0 < θ x₀ := hθ.2 x₀ hx₀
  set κ : ℝ := θ x₀ * (33 / 20) with hκdef
  have hκ : 0 < κ := by positivity
  have hκi : 0 < κ⁻¹ := inv_pos.2 hκ
  have hκθ : κ⁻¹ * θ x₀ = 20 / 33 := by
    rw [hκdef]; field_simp
  obtain ⟨K, hK⟩ := hm
  refine exclusionLimit_of_rescale hκ (hnorm hn hn2 hα₀ hα₁ hΩ hΩc
    ⟨K * ‖κ⁻¹‖₊, holderOnWith_const_mul hK κ⁻¹⟩ ?_ hN (d := fun i ↦ κ⁻¹ * d i)
    (fun i ↦ mul_pos hκi (hd_pos i)) (fun a b hab ↦ mul_lt_mul_of_pos_left (hd_mono hab) hκi)
    (u₀ := fun i x ↦ κ⁻¹ * u₀ i x) (fun i ↦ continuousOn_const.mul (hu₀_cont i))
    (fun i x hx ↦ mul_nonneg hκi.le (hu₀_nonneg i x hx)) (fun i ↦ ?_)
    (isClassicalSolution_rescale hκ hΩo hu) (isPositiveSteadyState_rescale hκ hθ)
    (fun x hx y hy ↦ ?_) (fun x hx ↦ ?_) (fun x hx ↦ ?_))
  · obtain ⟨x, hx, y, hy, hxy⟩ := hm_nc
    exact ⟨x, hx, y, hy, fun h ↦ hxy (mul_left_cancel₀ hκi.ne' h)⟩
  · obtain ⟨x, hx, hx0⟩ := hu₀_ne i
    exact ⟨x, hx, mul_ne_zero hκi.ne' hx0⟩
  · have := mul_le_mul_of_nonneg_left (h24a x hx y hy) hκi.le
    linarith
  · have := mul_lt_mul_of_pos_left (h24b x hx) hκi
    linarith
  · have h1 : κ⁻¹ * θ x₀ ≤ κ⁻¹ * θ x := mul_le_mul_of_nonneg_left (hmin hx) hκi.le
    have h2 := mul_le_mul_of_nonneg_left (h24a x hx x₀ hx₀) hκi.le
    constructor
    · linarith
    · rw [← hκθ]; linarith

end Dockery.Proof
