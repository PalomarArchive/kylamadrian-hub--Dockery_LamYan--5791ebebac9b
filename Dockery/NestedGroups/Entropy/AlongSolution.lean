/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Frozen.Inputs.InputA2
public import Dockery.NestedGroups.Entropy.Derivative

/-!
# The entropy along a solution: consequences of input A2

From input A2 (global classical solution, positivity at positive times, `∂ₜu` continuous up to
`∂Ω`), the nested-group functional `E` (joint paper (3.1.11)) is differentiable at every
positive time, with the derivative given by differentiation under the integral sign (all `Uᵢ` are
strictly positive for `t > 0`).

## Main statements

* `Dockery.Proof.exists_timeDeriv_of_inputA2`
* `Dockery.Proof.hasDerivAt_cumEntropy_of_inputA2`

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §1 (H) and §3.1.4,
  (3.1.11).
-/

public section

namespace Dockery.Proof

open Set Filter Topology MeasureTheory TauCeti.PDE ReactionDiffusionLib.LamLou
open scoped NNReal Laplacian

/-- **Input A2, as used by the entropy argument.** A classical solution with nonzero initial
data is nonnegative and bounded, strictly positive at positive times, and its time derivative has
a jointly continuous extension `ut` to `(0, ∞) × Ω̄` with `∂ₜuᵢ = utᵢ` on `(0, ∞) × Ω`. -/
theorem exists_timeDeriv_of_inputA2 (hA2 : Dockery.InputA2)
    {n : ℕ} (hn : 0 < n) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2AlphaDomain hn Ω α)
    (hΩc : IsConnected Ω) {m : EuclideanSpace ℝ (Fin n) → ℝ}
    (hm : ∃ K : ℝ≥0, HolderOnWith K α m (closure Ω))
    {N : ℕ} {d : Fin N → ℝ} (hd_pos : ∀ i, 0 < d i)
    {u₀ : Fin N → EuclideanSpace ℝ (Fin n) → ℝ} (hu₀_cont : ∀ i, ContinuousOn (u₀ i) (closure Ω))
    (hu₀_nonneg : ∀ i, ∀ x ∈ closure Ω, 0 ≤ u₀ i x) (hu₀_ne : ∀ i, ∃ x ∈ closure Ω, u₀ i x ≠ 0)
    {u : Fin N → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : Dockery.IsClassicalSolution Ω m d u₀ u) :
    (∀ i, ∀ t ≥ (0 : ℝ), ∀ x ∈ closure Ω, 0 ≤ u i t x) ∧
      (∃ C : ℝ, ∀ i, ∀ t ≥ (0 : ℝ), ∀ x ∈ closure Ω, u i t x ≤ C) ∧
      (∀ i, ∀ t > (0 : ℝ), ∀ x ∈ closure Ω, 0 < u i t x) ∧
      ∃ ut : Fin N → ℝ → EuclideanSpace ℝ (Fin n) → ℝ,
        (∀ i, ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ ut i q.1 q.2)
          (Ioi 0 ×ˢ closure Ω)) ∧
        ∀ i, ∀ t > (0 : ℝ), ∀ x ∈ Ω, HasDerivAt (fun s ↦ u i s x) (ut i t x) t := by
  obtain ⟨-, hall⟩ := hA2 hn hα₀ hα₁ hΩ hΩc hm hd_pos hu₀_cont hu₀_nonneg
  obtain ⟨-, hnn, hbdd, hpos, hreg⟩ := hall u hu
  choose ut D2 hut _ hutEq using hreg
  refine ⟨hnn, hbdd, fun i ↦ hpos i (hu₀_ne i), ut, hut, fun i t ht x hx ↦ ?_⟩
  rw [(hutEq i t ht x hx).1]
  exact ((hu i).2.2.1.1 t ht x hx).hasDerivAt

/-- **The entropy is differentiable at positive times** (input A2). For weights `w > 0` and
coefficients `f` continuous on `Ω̄`, there is a jointly continuous extension `ut` of `∂ₜu` with
`ℰ'(t) = ∫_Ω (∑ⱼ utⱼ − ∑ᵢ fᵢ (∑_{j≤i} wⱼ utⱼ)/Uᵢ)` for every `t > 0`. -/
theorem hasDerivAt_cumEntropy_of_inputA2 (hA2 : Dockery.InputA2)
    {n : ℕ} (hn : 0 < n) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2AlphaDomain hn Ω α)
    (hΩc : IsConnected Ω) {m : EuclideanSpace ℝ (Fin n) → ℝ}
    (hm : ∃ K : ℝ≥0, HolderOnWith K α m (closure Ω))
    {N : ℕ} {d : Fin N → ℝ} (hd_pos : ∀ i, 0 < d i)
    {u₀ : Fin N → EuclideanSpace ℝ (Fin n) → ℝ} (hu₀_cont : ∀ i, ContinuousOn (u₀ i) (closure Ω))
    (hu₀_nonneg : ∀ i, ∀ x ∈ closure Ω, 0 ≤ u₀ i x) (hu₀_ne : ∀ i, ∃ x ∈ closure Ω, u₀ i x ≠ 0)
    {u : Fin N → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : Dockery.IsClassicalSolution Ω m d u₀ u)
    {w f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ} (hw : ∀ j, ContinuousOn (w j) (closure Ω))
    (hw_pos : ∀ j, ∀ x ∈ closure Ω, 0 < w j x) (hf : ∀ i, ContinuousOn (f i) (closure Ω)) :
    ∃ ut : Fin N → ℝ → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ i, ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ ut i q.1 q.2)
        (Ioi 0 ×ˢ closure Ω)) ∧
      (∀ i, ∀ t > (0 : ℝ), ∀ x ∈ Ω, HasDerivAt (fun s ↦ u i s x) (ut i t x) t) ∧
      ∀ t > (0 : ℝ), HasDerivAt (cumEntropy Ω w f u)
        (∫ x in Ω, entropyRate w f (fun j ↦ u j t) (fun j ↦ ut j t) x) t := by
  obtain ⟨-, -, hpos, ut, hut, hderiv⟩ := exists_timeDeriv_of_inputA2 hA2 hn hα₀ hα₁ hΩ hΩc hm
    hd_pos hu₀_cont hu₀_nonneg hu₀_ne hu
  have hucont : ∀ j, ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ u j q.1 q.2)
      (Ioi 0 ×ˢ closure Ω) := fun j ↦
    (hu j).1.mono (prod_mono Ioi_subset_Ici_self subset_rfl)
  exact ⟨ut, hut, hderiv, fun t ht ↦ hasDerivAt_cumEntropy hΩ.isOpen hΩ.isBounded hw hw_pos hf
    hucont hpos hut hderiv ht⟩

end Dockery.Proof
