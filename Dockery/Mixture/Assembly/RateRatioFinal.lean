/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Mixture.Assembly.RateRatio
public import Dockery.Mixture.Entropy.InputE3

/-!
# The rate-ratio criterion for `n ≥ 2`, relative to A1, A2, A3 only

The `s`-integral exchanges E1 and E3 are proved (`Dockery.Internal.EIN.inputE1_holds`,
`Dockery.Internal.EIN.inputE3_holds`), so the rate-ratio criterion (`m > 0`, `C_m ≤ 2`,
`d_N ≤ 19 d₁`; case `n ≥ 2`) depends only on the cited inputs A1, A2, A3.

## Main statements

* `Dockery.Proof.thm2_1_ii_of_two_le'`.

-/

public section

namespace Dockery.Proof

open Set TauCeti.PDE ReactionDiffusionLib.LamLou
open scoped NNReal

/-- **The rate-ratio criterion for `n ≥ 2`**, relative to inputs A1, A2, A3: the standing binders,
`C_m ≤ 2`, `d_N ≤ 19 d₁`, plus `hn2 : 2 ≤ n`. -/
theorem thm2_1_ii_of_two_le' (hA1 : Dockery.InputA1) (hA2 : Dockery.InputA2)
    (hA3 : Dockery.InputA3)
    {n : ℕ} (hn : 0 < n) (hn2 : 2 ≤ n) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2AlphaDomain hn Ω α)
    (hΩc : IsConnected Ω) {m : EuclideanSpace ℝ (Fin n) → ℝ}
    (hm : ∃ K : ℝ≥0, HolderOnWith K α m (closure Ω)) (hm_nc : ∃ x ∈ Ω, ∃ y ∈ Ω, m x ≠ m y)
    {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ} (hd_pos : ∀ i, 0 < d i) (hd_mono : StrictMono d)
    {u₀ : Fin N → EuclideanSpace ℝ (Fin n) → ℝ} (hu₀_cont : ∀ i, ContinuousOn (u₀ i) (closure Ω))
    (hu₀_nonneg : ∀ i, ∀ x ∈ closure Ω, 0 ≤ u₀ i x) (hu₀_ne : ∀ i, ∃ x ∈ closure Ω, u₀ i x ≠ 0)
    {u : Fin N → ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : Dockery.IsClassicalSolution Ω m d u₀ u)
    (hm_pos : ∀ x ∈ closure Ω, 0 < m x)
    (hCm : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, m x ≤ 2 * m y)
    (hd19 : d ⟨N - 1, by omega⟩ ≤ 19 * d ⟨0, by omega⟩) :
    ∃ θ : EuclideanSpace ℝ (Fin n) → ℝ, Dockery.IsPositiveSteadyState Ω m (d ⟨0, by omega⟩) θ ∧
      Dockery.ExclusionLimit Ω ⟨0, by omega⟩ u θ :=
  thm2_1_ii_of_two_le hA1 hA2 hA3 Internal.EIN.inputE1_holds Internal.EIN.inputE3_holds hn hn2
    hα₀ hα₁ hΩ hΩc hm hm_nc hN hd_pos hd_mono hu₀_cont hu₀_nonneg hu₀_ne hu hm_pos hCm hd19

end Dockery.Proof
