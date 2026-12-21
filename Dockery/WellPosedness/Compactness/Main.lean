/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.WellPosedness.Compactness.AbsorbAllDims
public import Dockery.WellPosedness.Compactness.Convert
public import Dockery.WellPosedness.Compactness.Assembly

/-!
# Input A3 for every `n ≥ 1`

`windowBounds_all`: every species of a classical solution has uniform window bounds, for every
`n ≥ 1` (absorption `Dockery.Internal.A3All.exists_uniform_rep_all` and conversion
`Dockery.Internal.A3.hasUniformWindowBounds_of_rep`, exponent `δ = min (α/2) (1/4)`; mirror of
`Dockery.Internal.A3.windowBounds_of_two_le` without `2 ≤ n`).
`inputA3_holds`: `Dockery.InputA3`, via `Dockery.Internal.A3.inputA3_of_windowBounds`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §2.1, proof of Proposition 2.1
  (compactness of time translates).
-/

public section

namespace Dockery.Internal.A3All

open Set Filter Topology TauCeti TauCeti.PDE TauCeti.ParabolicSpaceTime
open Dockery.Internal.A3
open scoped NNReal Laplacian

variable {n : ℕ}

/-- `𝔼` is `EuclideanSpace ℝ (Fin n)` for the ambient `n`. -/
local macro "𝔼" : term => `(EuclideanSpace ℝ (Fin $(Lean.mkIdent `n)))

/-- **Uniform window bounds** for every species of a classical solution (every `n ≥ 1`). -/
theorem windowBounds_all {hn : 0 < n} {α : ℝ≥0} (hα₀ : 0 < α)
    (hα₁ : α < 1) {Ω : Set 𝔼} (hΩ : IsC2AlphaDomain hn Ω α) {m : 𝔼 → ℝ}
    (hm : ∃ K : ℝ≥0, HolderOnWith K α m (closure Ω)) {N : ℕ} {d : Fin N → ℝ}
    (hd : ∀ i, 0 < d i) {u₀ : Fin N → 𝔼 → ℝ} (hu₀c : ∀ i, ContinuousOn (u₀ i) (closure Ω))
    (hu₀ : ∀ i, ∀ x ∈ closure Ω, 0 ≤ u₀ i x) {u : Fin N → ℝ → 𝔼 → ℝ}
    (hu : Dockery.IsClassicalSolution Ω m d u₀ u) :
    ∀ i, HasUniformWindowBounds Ω 1 (u i) := by
  set δ : ℝ := min ((α : ℝ) / 2) (1 / 4)
  have hα0 : (0 : ℝ) < α := by exact_mod_cast hα₀
  have hδ0 : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδα : δ ≤ α := (min_le_left _ _).trans (by linarith)
  have hδh : δ < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨Z, hZ⟩ := exists_uniform_rep_all hα₀ hα₁ hΩ hm hd hu₀c hu₀ hu hδ0 hδα hδh
  obtain ⟨R, hR⟩ := hΩ.isBounded.closure.exists_norm_le
  intro i
  exact hasUniformWindowBounds_of_rep hΩ.isOpen hR (hd i) hδ0 (by linarith)
    fun t ht ↦ hZ i t ht

/-- **Input A3**, proved for every `n ≥ 1`: precompactness of time translates of a
classical solution in `C¹` on compact time windows, with an entire classical limit. -/
theorem inputA3_holds : Dockery.InputA3 := by
  intro n hn α hα₀ hα₁ Ω hΩ _hΩc m hm N d hd u₀ hu₀c hu₀ u hu tk htk
  exact inputA3_of_windowBounds hα₀ hΩ hm hu
    (windowBounds_all hα₀ hα₁ hΩ hm hd hu₀c hu₀ hu) tk htk

end Dockery.Internal.A3All
