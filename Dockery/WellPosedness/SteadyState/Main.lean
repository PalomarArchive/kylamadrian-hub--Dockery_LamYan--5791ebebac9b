/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Frozen.Inputs.InputA1
import Dockery.WellPosedness.SteadyState.Existence
import Dockery.WellPosedness.SteadyState.Uniqueness

/-!
# Proof of the cited input A1 (all dimensions)

`Dockery.InputA1`: for `m ∈ C^α(Ω̄)` with `m > 0` on `Ω̄` and `d > 0`, problem (1.2) has a positive
classical solution `θ`, unique among positive classical solutions, with `min m ≤ θ ≤ max m`.
Existence: `Dockery.Internal.A1.exists_isPositiveSteadyState` (monotone iteration); uniqueness:
`Dockery.Internal.A1.eqOn_of_isPositiveSteadyState` (sliding argument). Both hold for every
`n ≥ 1`.

## Main statements

* `Dockery.Internal.A1.inputA1_holds`
* `Dockery.Internal.A1.inputA1_holds_of_two_le`

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §1, (H5) and the remark after (1.2) (the positive steady
  state is unique, and `min m ≤ θ ≤ max m` when `m > 0`).
-/

public section

namespace Dockery.Internal.A1

open Set TauCeti.PDE
open scoped NNReal

/-- **Input A1 holds** (all `n ≥ 1`). -/
theorem inputA1_holds : Dockery.InputA1 := by
  intro n hn α hα0 hα1 Ω hΩ hconn m hm hmpos d hd
  obtain ⟨K, hK⟩ := hm
  obtain ⟨θ, hθ, hbd⟩ :=
    exists_isPositiveSteadyState hn hα0 hα1 hΩ hconn.isPreconnected ⟨K, hK⟩ hmpos hd
  exact ⟨θ, hθ, fun θ' hθ' ↦
    eqOn_of_isPositiveSteadyState hΩ hconn.isPreconnected (hK.continuousOn hα0) hd hθ' hθ, hbd⟩

/-- **Input A1 for `n ≥ 2`** (the frozen body with `2 ≤ n` added; a corollary of
`inputA1_holds`). -/
theorem inputA1_holds_of_two_le :
    ∀ {n : ℕ} (hn : 0 < n), 2 ≤ n → ∀ {α : ℝ≥0}, 0 < α → α < 1 →
    ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))}, IsC2AlphaDomain hn Ω α → IsConnected Ω →
    ∀ {m : EuclideanSpace ℝ (Fin n) → ℝ}, (∃ K : ℝ≥0, HolderOnWith K α m (closure Ω)) →
    (∀ x ∈ closure Ω, 0 < m x) → ∀ {d : ℝ}, 0 < d →
    ∃ θ : EuclideanSpace ℝ (Fin n) → ℝ, IsPositiveSteadyState Ω m d θ ∧
      (∀ θ' : EuclideanSpace ℝ (Fin n) → ℝ, IsPositiveSteadyState Ω m d θ' →
        EqOn θ' θ (closure Ω)) ∧
      ∀ x ∈ closure Ω, (∃ y ∈ closure Ω, m y ≤ θ x) ∧ ∃ y ∈ closure Ω, θ x ≤ m y :=
  by
  intro n hn _ α hα0 hα1 Ω hΩ hconn m hm hmpos d hd
  exact inputA1_holds hn hα0 hα1 hΩ hconn hm hmpos hd

end Dockery.Internal.A1
