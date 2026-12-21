/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.WellPosedness.Solutions.Regular
import Mathlib.Topology.ExtendFrom

/-!
# Input A2 for a given solution: the consumed parts (`n ≥ 2`)

For every classical solution `u` of (1.1) on a connected `C^{2,α}` domain (`n ≥ 2`) with
`m ∈ C^α(Ω̄)`, `dᵢ > 0` and continuous nonnegative `u₀`: `u ≥ 0` and `u` is bounded on
`[0, ∞) × Ω̄`, `uᵢ > 0` on `(0, ∞) × Ω̄` when `u₀ᵢ ≢ 0`, and `∂ₜuᵢ`, `D²_x uᵢ` extend
continuously to `(0, ∞) × Ω̄` (`inputA2_consumed_of_two_le`). These are exactly the clauses of
`Dockery.InputA2` after the existence and uniqueness clauses, for an arbitrary solution.

The local extensions of `Dockery.Internal.A2.exists_local_regular` are glued with
`extendFrom` (`exists_continuousOn_extension`).

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §1, system (1.1) and the standing assumptions (H)
  (input A2).
-/

public section

namespace Dockery.Internal.A2

open Set Filter Topology TauCeti.PDE
open scoped NNReal Laplacian

variable {n : ℕ}

/-- `𝔼` is `EuclideanSpace ℝ (Fin n)` for the ambient `n`. -/
local macro "𝔼" : term => `(EuclideanSpace ℝ (Fin $(Lean.mkIdent `n)))

/-- **Gluing local continuous extensions.** If near every time `t₁ > 0` a function `F` defined
on `(0, ∞) × Ω` agrees on `(t₁ − ε, t₁ + ε) × Ω` with a function continuous on
`(t₁ − ε, t₁ + ε) × Ω̄`, then `F` has a continuous extension to `(0, ∞) × Ω̄`. -/
theorem exists_continuousOn_extension {Y : Type*} [TopologicalSpace Y] [T3Space Y]
    {Ω : Set 𝔼} {F : ℝ × 𝔼 → Y}
    (hloc : ∀ t₁ > (0 : ℝ), ∃ ε > 0, ε < t₁ ∧ ∃ G : ℝ × 𝔼 → Y,
      ContinuousOn G (Ioo (t₁ - ε) (t₁ + ε) ×ˢ closure Ω) ∧
      ∀ q ∈ Ioo (t₁ - ε) (t₁ + ε) ×ˢ Ω, G q = F q) :
    ∃ E : ℝ × 𝔼 → Y, ContinuousOn E (Ioi 0 ×ˢ closure Ω) ∧ ∀ q ∈ Ioi 0 ×ˢ Ω, E q = F q := by
  set B : Set (ℝ × 𝔼) := Ioi 0 ×ˢ Ω
  have hlim : ∀ q ∈ Ioi (0 : ℝ) ×ˢ closure Ω, ∃ G : ℝ × 𝔼 → Y,
      Tendsto F (𝓝[B] q) (𝓝 (G q)) ∧ (q ∈ B → G q = F q) := by
    intro q hq
    obtain ⟨ε, hε, -, G, hGc, hGF⟩ := hloc q.1 hq.1
    set W := Ioo (q.1 - ε) (q.1 + ε)
    have hqW : q.1 ∈ W := ⟨by linarith, by linarith⟩
    have hWo : W ×ˢ (univ : Set 𝔼) ∈ 𝓝 q := (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hqW, trivial⟩
    have hle : 𝓝[B] q ≤ 𝓝[W ×ˢ closure Ω] q :=
      nhdsWithin_le_iff.2 (mem_nhdsWithin.2 ⟨W ×ˢ univ, isOpen_Ioo.prod isOpen_univ,
        ⟨hqW, trivial⟩, fun p hp ↦ ⟨hp.1.1, subset_closure hp.2.2⟩⟩)
    have heq : G =ᶠ[𝓝[B] q] F :=
      mem_nhdsWithin.2 ⟨W ×ˢ univ, isOpen_Ioo.prod isOpen_univ, ⟨hqW, trivial⟩,
        fun p hp ↦ hGF p ⟨hp.1.1, hp.2.2⟩⟩
    refine ⟨G, ((hGc q ⟨hqW, hq.2⟩).tendsto.mono_left hle).congr' heq,
      fun hqB ↦ hGF q ⟨hqW, hqB.2⟩⟩
  have hsub : Ioi (0 : ℝ) ×ˢ closure Ω ⊆ closure B := by
    rw [closure_prod_eq]
    exact prod_mono subset_closure subset_rfl
  refine ⟨extendFrom B F, continuousOn_extendFrom hsub fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · obtain ⟨G, hG, -⟩ := hlim q hq
    exact ⟨G q, hG⟩
  · obtain ⟨G, hG, hGF⟩ := hlim q ⟨hq.1, subset_closure hq.2⟩
    rw [extendFrom_eq (subset_closure hq) hG, hGF hq]

variable {hn : 0 < n} {α : ℝ≥0} {Ω : Set 𝔼} {N : ℕ} {m : 𝔼 → ℝ} {d : Fin N → ℝ}
  {u₀ : Fin N → 𝔼 → ℝ} {u : Fin N → ℝ → 𝔼 → ℝ}

/-- **Continuous extensions of `∂ₜuᵢ` and `D²_x uᵢ` to `(0, ∞) × Ω̄`** (`n ≥ 2`). -/
theorem exists_timeDeriv_hessian_ext (hn2 : 2 ≤ n) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hΩ : IsC2AlphaDomain hn Ω α) (hm : ∃ K : ℝ≥0, HolderOnWith K α m (closure Ω))
    (hd : ∀ i, 0 < d i) (hu₀c : ∀ i, ContinuousOn (u₀ i) (closure Ω))
    (hu₀ : ∀ i, ∀ x ∈ closure Ω, 0 ≤ u₀ i x) (hu : Dockery.IsClassicalSolution Ω m d u₀ u)
    (i : Fin N) :
    ∃ (ut : ℝ → 𝔼 → ℝ) (D2 : ℝ → 𝔼 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ 𝔼) ℝ),
      ContinuousOn (fun q : ℝ × 𝔼 ↦ ut q.1 q.2) (Ioi 0 ×ˢ closure Ω) ∧
      ContinuousOn (fun q : ℝ × 𝔼 ↦ D2 q.1 q.2) (Ioi 0 ×ˢ closure Ω) ∧
      ∀ t > (0 : ℝ), ∀ x ∈ Ω,
        ut t x = deriv (fun s ↦ u i s x) t ∧ D2 t x = iteratedFDeriv ℝ 2 (u i t) x := by
  have hloc := fun t₁ (ht₁ : t₁ > (0 : ℝ)) ↦
    exists_local_regular hn2 hα₀ hα₁ hΩ hm hd hu₀c hu₀ hu i ht₁
  obtain ⟨E₁, hE₁c, hE₁⟩ := exists_continuousOn_extension (Ω := Ω)
    (F := fun q : ℝ × 𝔼 ↦ deriv (fun s ↦ u i s q.2) q.1) fun t₁ ht₁ ↦ by
      obtain ⟨ε, hε, hεt, G, H, hG, -, hGH⟩ := hloc t₁ ht₁
      exact ⟨ε, hε, hεt, fun q ↦ G q.1 q.2, hG, fun q hq ↦ (hGH q.1 hq.1 q.2 hq.2).1⟩
  obtain ⟨E₂, hE₂c, hE₂⟩ := exists_continuousOn_extension (Ω := Ω)
    (F := fun q : ℝ × 𝔼 ↦ iteratedFDeriv ℝ 2 (u i q.1) q.2) fun t₁ ht₁ ↦ by
      obtain ⟨ε, hε, hεt, G, H, -, hH, hGH⟩ := hloc t₁ ht₁
      exact ⟨ε, hε, hεt, fun q ↦ H q.1 q.2, hH, fun q hq ↦ (hGH q.1 hq.1 q.2 hq.2).2⟩
  exact ⟨fun t x ↦ E₁ (t, x), fun t x ↦ E₂ (t, x), hE₁c, hE₂c,
    fun t ht x hx ↦ ⟨hE₁ (t, x) ⟨ht, hx⟩, hE₂ (t, x) ⟨ht, hx⟩⟩⟩

/-- **Input A2, consumed parts, for a given solution** (`n ≥ 2`). For every classical solution
`u` of (1.1) with the data of `Dockery.InputA2`: `u ≥ 0` and `u ≤ C` on `[0, ∞) × Ω̄`;
`uᵢ > 0` on `(0, ∞) × Ω̄` when `u₀ᵢ ≢ 0`; `∂ₜuᵢ` and `D²_x uᵢ` extend continuously to
`(0, ∞) × Ω̄`. -/
theorem inputA2_consumed_of_two_le (hn2 : 2 ≤ n) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hΩ : IsC2AlphaDomain hn Ω α) (hΩc : IsConnected Ω)
    (hm : ∃ K : ℝ≥0, HolderOnWith K α m (closure Ω)) (hd : ∀ i, 0 < d i)
    (hu₀c : ∀ i, ContinuousOn (u₀ i) (closure Ω)) (hu₀ : ∀ i, ∀ x ∈ closure Ω, 0 ≤ u₀ i x)
    (hu : Dockery.IsClassicalSolution Ω m d u₀ u) :
    (∀ i, ∀ t ≥ (0 : ℝ), ∀ x ∈ closure Ω, 0 ≤ u i t x) ∧
      (∃ C : ℝ, ∀ i, ∀ t ≥ (0 : ℝ), ∀ x ∈ closure Ω, u i t x ≤ C) ∧
      (∀ i, (∃ x ∈ closure Ω, u₀ i x ≠ 0) → ∀ t > (0 : ℝ), ∀ x ∈ closure Ω, 0 < u i t x) ∧
      ∀ i, ∃ (ut : ℝ → 𝔼 → ℝ) (D2 : ℝ → 𝔼 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ 𝔼) ℝ),
        ContinuousOn (fun q : ℝ × 𝔼 ↦ ut q.1 q.2) (Ioi 0 ×ˢ closure Ω) ∧
        ContinuousOn (fun q : ℝ × 𝔼 ↦ D2 q.1 q.2) (Ioi 0 ×ˢ closure Ω) ∧
        ∀ t > (0 : ℝ), ∀ x ∈ Ω,
          ut t x = deriv (fun s ↦ u i s x) t ∧ D2 t x = iteratedFDeriv ℝ 2 (u i t) x :=
  ⟨nonneg_of_isClassicalSolution hα₀ hα₁ hΩ hm hd hu₀ hu,
    exists_le_of_isClassicalSolution hα₀ hα₁ hΩ hm hd hu₀c hu₀ hu,
    fun i hne ↦ pos_of_isClassicalSolution hα₀ hα₁ hΩ hΩc hm hd hu₀c hu₀ hu i hne,
    fun i ↦ exists_timeDeriv_hessian_ext hn2 hα₀ hα₁ hΩ hm hd hu₀c hu₀ hu i⟩

end Dockery.Internal.A2
