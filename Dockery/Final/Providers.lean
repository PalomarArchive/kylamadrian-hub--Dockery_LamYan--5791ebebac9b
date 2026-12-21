/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Work.THMB.Final
import Dockery.WellPosedness.SteadyState.Main
import Dockery.DensityEstimate.TruncationConstants

/-!
# Theorem A(i): provider

The provider of Theorem A(i) (`max m ≤ (7/4) min m`), proved as in the paper:
for every `d > 0` the positive steady state `θ_d` satisfies `min m ≤ θ_d ≤ max m`, so
`Θ ≤ log (max m / min m) ≤ log (7/4) < 0.56` and `M ≤ max m / min m ≤ 7/4`, hence
`(M − 1)Θ < (3/4) · 0.56 < 1.128`, and Theorem B applies whatever the dispersal rates.
The statement is exactly that of the frozen `Dockery.thm2_1_i`; it depends on no cited input.

## Main statements

* `Dockery.Proof.thm2_1_i_final`

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §1.1 (proof of Theorem A(i)).
-/

public section

namespace Dockery.Proof

open TauCeti.PDE
open scoped NNReal

/-- **Theorem A(i)** (joint paper, §1.1, proof of Theorem A(i)), input-free: exactly the binders of
the frozen `Dockery.thm2_1_i`. Theorem B with `M = 7/4` and `Θ = log (7/4)`. -/
theorem thm2_1_i_final {n : ℕ} (hn : 0 < n) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2AlphaDomain hn Ω α)
    (hΩc : IsConnected Ω) {m : EuclideanSpace ℝ (Fin n) → ℝ}
    (hm : ∃ K : ℝ≥0, HolderOnWith K α m (closure Ω)) (hm_nc : ∃ x ∈ Ω, ∃ y ∈ Ω, m x ≠ m y)
    {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ} (hd_pos : ∀ i, 0 < d i) (hd_mono : StrictMono d)
    {u₀ : Fin N → EuclideanSpace ℝ (Fin n) → ℝ} (hu₀_cont : ∀ i, ContinuousOn (u₀ i) (closure Ω))
    (hu₀_nonneg : ∀ i, ∀ x ∈ closure Ω, 0 ≤ u₀ i x) (hu₀_ne : ∀ i, ∃ x ∈ closure Ω, u₀ i x ≠ 0)
    {u : Fin N → ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : Dockery.IsClassicalSolution Ω m d u₀ u)
    (hm_pos : ∀ x ∈ closure Ω, 0 < m x)
    (hCm : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, 4 * m x ≤ 7 * m y) :
    ∃ θ : EuclideanSpace ℝ (Fin n) → ℝ, Dockery.IsPositiveSteadyState Ω m (d ⟨0, by omega⟩) θ ∧
      Dockery.ExclusionLimit Ω ⟨0, by omega⟩ u θ := by
  obtain ⟨θ, hθ, -, hbd⟩ :=
    Internal.A1.inputA1_holds hn hα₀ hα₁ hΩ hΩc hm hm_pos (hd_pos ⟨0, by omega⟩)
  have hlog := Internal.ALG6.log_seven_fourths_lt
  refine ⟨θ, hθ, thmB_final hn hα₀ hα₁ hΩ hΩc hm hm_nc hN hd_pos hd_mono hu₀_cont hu₀_nonneg
    hu₀_ne hu hθ (M := 7 / 4) (Θ := Real.log (7 / 4)) ?_ ?_ ?_ ?_⟩
  · -- `m x ≤ max m ≤ (7/4) min m ≤ (7/4) θ x`
    intro x hx
    obtain ⟨⟨y₁, hy₁, h₁⟩, -⟩ := hbd x hx
    have h₄ := hCm x hx y₁ hy₁
    linarith
  · -- `θ x ≤ max m ≤ (7/4) min m ≤ (7/4) θ y`
    intro x hx y hy
    obtain ⟨-, y₂, hy₂, h₂⟩ := hbd x hx
    obtain ⟨⟨y₃, hy₃, h₃⟩, -⟩ := hbd y hy
    have h₄ := hCm y₂ hy₂ y₃ hy₃
    rw [Real.exp_log (by norm_num)]
    linarith
  · norm_num at hlog ⊢
    linarith
  · norm_num at hlog ⊢
    linarith

end Dockery.Proof
