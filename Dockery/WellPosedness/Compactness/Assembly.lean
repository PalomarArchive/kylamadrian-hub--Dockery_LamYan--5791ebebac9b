/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.WellPosedness.Compactness.EntireLimit
public import Dockery.Frozen.Inputs.InputA3

/-!
# Input A3 relative to uniform window bounds

`inputA3_of_windowBounds`: the body of `Dockery.InputA3` (every `n ≥ 1`) holds for every
classical solution all of whose species satisfy uniform window bounds after time `1`
(`HasUniformWindowBounds Ω 1 (u i)`). `inputA3_of_windowBoundsInput`: hence `Dockery.InputA3`
follows from `WindowBoundsInput`, the statement that every classical solution (with the
hypotheses of `Dockery.InputA3`) has uniform window bounds — the parabolic smoothing estimate.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §2.1, proof of Proposition 2.1
  (compactness of time translates).
-/

public section

namespace Dockery.Internal.A3

open Set Filter Topology TauCeti.PDE ReactionDiffusionLib.LamLou
open scoped NNReal Laplacian

variable {n : ℕ}

/-- `𝔼` is `EuclideanSpace ℝ (Fin n)` for the ambient `n`. -/
local macro "𝔼" : term => `(EuclideanSpace ℝ (Fin $(Lean.mkIdent `n)))

/-- A Neumann trace on `I` restricts to `J ⊆ I`. -/
theorem hasNeumannTrace_mono {I J : Set ℝ} {Ω : Set 𝔼} {z : ℝ → 𝔼 → ℝ}
    (hz : Dockery.HasNeumannTrace I Ω z) (hJ : J ⊆ I) : Dockery.HasNeumannTrace J Ω z := by
  obtain ⟨Dz, hc, heq, hbd⟩ := hz
  exact ⟨Dz, hc.mono (prod_mono hJ subset_rfl), fun t ht ↦ heq t (hJ ht),
    fun t ht ↦ hbd t (hJ ht)⟩

/-- **Input A3 for one solution**, relative to uniform window bounds of its species. -/
theorem inputA3_of_windowBounds {hn : 0 < n} {α : ℝ≥0} (hα₀ : 0 < α) {Ω : Set 𝔼}
    (hΩ : IsC2AlphaDomain hn Ω α) {m : 𝔼 → ℝ} (hm : ∃ K : ℝ≥0, HolderOnWith K α m (closure Ω))
    {N : ℕ} {d : Fin N → ℝ} {u₀ : Fin N → 𝔼 → ℝ} {u : Fin N → ℝ → 𝔼 → ℝ}
    (hu : Dockery.IsClassicalSolution Ω m d u₀ u)
    (hB : ∀ i, HasUniformWindowBounds Ω 1 (u i)) (tk : ℕ → ℝ)
    (htk : Tendsto tk atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w : Fin N → ℝ → 𝔼 → ℝ,
      (∀ i, ContinuousOn (fun q : ℝ × 𝔼 ↦ w i q.1 q.2) (univ ×ˢ closure Ω) ∧
        Dockery.IsParabolicC21On univ Ω (w i) ∧ Dockery.HasNeumannTrace univ Ω (w i) ∧
        ∀ t : ℝ, ∀ x ∈ Ω,
          deriv (fun s ↦ w i s x) t = d i * Δ (w i t) x + (m x - ∑ j, w j t x) * w i t x) ∧
      ∀ a b : ℝ, ∀ ε > (0 : ℝ), ∀ᶠ k in atTop, ∀ i, ∀ s ∈ Icc a b,
        (∀ x ∈ closure Ω, |u i (tk (φ k) + s) x - w i s x| < ε) ∧
        ∀ x ∈ Ω, ‖fderiv ℝ (u i (tk (φ k) + s)) x - fderiv ℝ (w i s) x‖ < ε := by
  obtain ⟨K, hK⟩ := hm
  have hmc : ContinuousOn m Ω := (hK.continuousOn hα₀).mono subset_closure
  refine exists_entire_limit hΩ.isOpen hΩ.isCompact_closure hmc
    (fun i ↦ hasNeumannTrace_mono (hu i).2.2.2.1 (Ioi_subset_Ioi zero_le_one)) ?_ hB tk htk
  intro i t ht x hx
  have ht0 : (0 : ℝ) < t := zero_lt_one.trans ht
  have hd := ((hu i).2.2.1.1 t ht0 x hx).hasDerivAt
  rwa [(hu i).2.2.2.2 t ht0 x hx] at hd

/-- **The parabolic smoothing estimate** (internal statement): every species of a classical
solution of (1.1), under the hypotheses of `Dockery.InputA3`, has uniform window bounds after
time `1`. -/
def WindowBoundsInput : Prop :=
  ∀ {n : ℕ} (hn : 0 < n) {α : ℝ≥0}, 0 < α → α < 1 →
    ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))}, IsC2AlphaDomain hn Ω α → IsConnected Ω →
    ∀ {m : EuclideanSpace ℝ (Fin n) → ℝ}, (∃ K : ℝ≥0, HolderOnWith K α m (closure Ω)) →
    ∀ {N : ℕ} {d : Fin N → ℝ}, (∀ i, 0 < d i) →
    ∀ {u₀ : Fin N → EuclideanSpace ℝ (Fin n) → ℝ}, (∀ i, ContinuousOn (u₀ i) (closure Ω)) →
    (∀ i, ∀ x ∈ closure Ω, 0 ≤ u₀ i x) →
    ∀ u, Dockery.IsClassicalSolution Ω m d u₀ u → ∀ i, HasUniformWindowBounds Ω 1 (u i)

/-- **`Dockery.InputA3` from the smoothing estimate** (all `n ≥ 1`). -/
theorem inputA3_of_windowBoundsInput (hW : WindowBoundsInput) : Dockery.InputA3 := by
  intro n hn α hα₀ hα₁ Ω hΩ hΩc m hm N d hd u₀ hu₀c hu₀ u hu tk htk
  exact inputA3_of_windowBounds hα₀ hΩ hm hu
    (hW hn hα₀ hα₁ hΩ hΩc hm hd hu₀c hu₀ u hu) tk htk

end Dockery.Internal.A3
