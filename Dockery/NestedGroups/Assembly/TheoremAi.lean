/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Frozen.Defs.ExclusionLimit
public import Dockery.Frozen.Defs.IsClassicalSolution
public import Dockery.Frozen.Inputs.InputA1
import Dockery.DensityEstimate.TruncationConstants

/-!
# Theorem A(i) from the scalar-profile criterion and input A1

The scalar-profile criterion (`log(max θ / min θ) ≤ 0.56` and `max (m/θ) < 2` imply the
convergence (S); the case `max (m/θ) < 2` of Theorem B of the joint paper) as a proposition
(`Thm22Statement`), and the reduction of Theorem A(i) to it: for a positive resource with
`max m ≤ (7/4) min m`, the profile `θ` of input A1 satisfies both hypotheses, since
`min m ≤ θ ≤ max m` and `log (7/4) < 0.56`.

## Main statements

* `Dockery.Proof.Thm22Statement`: the scalar-profile criterion, as a `Prop`.
* `Dockery.Proof.thm2_1_i_of_thm2_2`: `Thm22Statement → InputA1 →` the statement of the frozen
  `Dockery.thm2_1_i`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §1.1, Theorem B and
  the proof of Theorem A(i).
-/

public section

namespace Dockery.Proof

open Set Filter Topology TauCeti.PDE ReactionDiffusionLib.LamLou
open scoped NNReal Laplacian

/-- The scalar-profile criterion as a `Prop`: under the standing assumptions, if
`θ x ≤ e^{0.56} θ y` and `m < 2θ` on `Ω̄`, then the convergence (S) holds. -/
def Thm22Statement : Prop :=
  ∀ {n : ℕ} (hn : 0 < n) {α : ℝ≥0}, 0 < α → α < 1 →
    ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))}, IsC2AlphaDomain hn Ω α → IsConnected Ω →
    ∀ {m : EuclideanSpace ℝ (Fin n) → ℝ}, (∃ K : ℝ≥0, HolderOnWith K α m (closure Ω)) →
    (∃ x ∈ Ω, ∃ y ∈ Ω, m x ≠ m y) →
    ∀ {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ}, (∀ i, 0 < d i) → StrictMono d →
    ∀ {u₀ : Fin N → EuclideanSpace ℝ (Fin n) → ℝ}, (∀ i, ContinuousOn (u₀ i) (closure Ω)) →
    (∀ i, ∀ x ∈ closure Ω, 0 ≤ u₀ i x) → (∀ i, ∃ x ∈ closure Ω, u₀ i x ≠ 0) →
    ∀ {u : Fin N → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}, IsClassicalSolution Ω m d u₀ u →
    ∀ {θ : EuclideanSpace ℝ (Fin n) → ℝ}, IsPositiveSteadyState Ω m (d ⟨0, by omega⟩) θ →
    (∀ x ∈ closure Ω, ∀ y ∈ closure Ω, θ x ≤ Real.exp 0.56 * θ y) →
    (∀ x ∈ closure Ω, m x < 2 * θ x) →
    ExclusionLimit Ω ⟨0, by omega⟩ u θ

/-- `7/4 < e^{0.56}` (from `log (7/4) < 14/25`). -/
theorem seven_fourths_lt_exp_056 : (7 / 4 : ℝ) < Real.exp 0.56 := by
  have h := Dockery.Internal.ALG6.log_seven_fourths_lt
  rw [Real.log_lt_iff_lt_exp (by norm_num)] at h
  convert h using 2
  norm_num

/-- **Theorem A(i) from the scalar-profile criterion** (joint paper, proof of Theorem A(i)).
Given `Thm22Statement` and input A1, the conclusion of the frozen `Dockery.thm2_1_i` holds. -/
theorem thm2_1_i_of_thm2_2 (h22 : Thm22Statement) (hA1 : InputA1)
    {n : ℕ} (hn : 0 < n) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2AlphaDomain hn Ω α)
    (hΩc : IsConnected Ω) {m : EuclideanSpace ℝ (Fin n) → ℝ}
    (hm : ∃ K : ℝ≥0, HolderOnWith K α m (closure Ω)) (hm_nc : ∃ x ∈ Ω, ∃ y ∈ Ω, m x ≠ m y)
    {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ} (hd_pos : ∀ i, 0 < d i) (hd_mono : StrictMono d)
    {u₀ : Fin N → EuclideanSpace ℝ (Fin n) → ℝ} (hu₀_cont : ∀ i, ContinuousOn (u₀ i) (closure Ω))
    (hu₀_nonneg : ∀ i, ∀ x ∈ closure Ω, 0 ≤ u₀ i x) (hu₀_ne : ∀ i, ∃ x ∈ closure Ω, u₀ i x ≠ 0)
    {u : Fin N → ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsClassicalSolution Ω m d u₀ u)
    (hm_pos : ∀ x ∈ closure Ω, 0 < m x)
    (hCm : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, 4 * m x ≤ 7 * m y) :
    ∃ θ : EuclideanSpace ℝ (Fin n) → ℝ, IsPositiveSteadyState Ω m (d ⟨0, by omega⟩) θ ∧
      ExclusionLimit Ω ⟨0, by omega⟩ u θ := by
  obtain ⟨θ, hθ, -, hbd⟩ := hA1 hn hα₀ hα₁ hΩ hΩc hm hm_pos (hd_pos ⟨0, by omega⟩)
  refine ⟨θ, hθ, h22 hn hα₀ hα₁ hΩ hΩc hm hm_nc hN hd_pos hd_mono hu₀_cont hu₀_nonneg hu₀_ne hu
    hθ ?_ ?_⟩
  · intro x hx y hy
    obtain ⟨-, y₂, hy₂, h₂⟩ := hbd x hx
    obtain ⟨⟨y₃, hy₃, h₃⟩, -⟩ := hbd y hy
    have h₄ := hCm y₂ hy₂ y₃ hy₃
    have hθy : 0 < θ y := hθ.2 y hy
    have h₅ := mul_le_mul_of_nonneg_right seven_fourths_lt_exp_056.le hθy.le
    linarith
  · intro x hx
    obtain ⟨⟨y₁, hy₁, h₁⟩, -⟩ := hbd x hx
    have h₄ := hCm x hx y₁ hy₁
    have hθx : 0 < θ x := hθ.2 x hx
    linarith

end Dockery.Proof
