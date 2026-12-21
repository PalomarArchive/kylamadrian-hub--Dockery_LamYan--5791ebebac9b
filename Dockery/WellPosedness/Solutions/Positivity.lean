/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.WellPosedness.Solutions.Bounds
public import Dockery.WellPosedness.MaxPrinciple.StrongHalfLine
public import Dockery.WellPosedness.Solutions.Hopf

/-!
# Strict positivity of the solution of (1.1) at positive times, up to the boundary

For a classical solution `u` of (1.1) on a connected `C^{2,α}` domain (any `n ≥ 1`) with continuous
nonnegative data and `u₀ᵢ ≢ 0` on `Ω̄`, `uᵢ > 0` on `(0, ∞) × Ω̄`
(`pos_of_isClassicalSolution`).

Proof. `uᵢ` solves the linear equation `∂ₜuᵢ = dᵢ Δuᵢ + c uᵢ`, `c = m − S`, with `c` bounded on
`(0, ∞) × Ω` (by `Dockery.Internal.A2.exists_le_of_isClassicalSolution` and
`nonneg_of_isClassicalSolution`). Since `u₀ᵢ(x₁) > 0` at some `x₁ ∈ Ω̄`, continuity gives
`y ∈ Ω` and arbitrarily small `s > 0` with `uᵢ(s, y) > 0`; interior positivity is the strong
maximum principle on `(0, ∞)` (`Dockery.Internal.A2.Local.pos_of_pos`), and positivity on `∂Ω` is
the boundary point lemma (`Dockery.Internal.A2.pos_on_frontier`).

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §1, (H) (the solution of (1.1) has `uᵢ > 0`
  for `t > 0`).
* G. M. Lieberman, *Second Order Parabolic Differential Equations*, World Scientific, 1996,
  Ch. II, Theorem 2.7 and Lemma 2.8.
-/

public section

namespace Dockery.Internal.A2

open Set Filter Topology TauCeti.PDE
open scoped NNReal Laplacian

variable {n : ℕ}

/-- `𝔼` is `EuclideanSpace ℝ (Fin n)` for the ambient `n`. -/
local macro "𝔼" : term => `(EuclideanSpace ℝ (Fin $(Lean.mkIdent `n)))

variable {hn : 0 < n} {α : ℝ≥0} {Ω : Set 𝔼} {N : ℕ} {m : 𝔼 → ℝ} {d : Fin N → ℝ}
  {u₀ : Fin N → 𝔼 → ℝ} {u : Fin N → ℝ → 𝔼 → ℝ}

/-- The reaction coefficient `m − S` is bounded on `(0, ∞) × Ω` (any `n ≥ 1`). -/
theorem exists_abs_coeff_le (hα₀ : 0 < α) (hα₁ : α < 1)
    (hΩ : IsC2AlphaDomain hn Ω α) (hm : ∃ K : ℝ≥0, HolderOnWith K α m (closure Ω))
    (hd : ∀ i, 0 < d i) (hu₀c : ∀ i, ContinuousOn (u₀ i) (closure Ω))
    (hu₀ : ∀ i, ∀ x ∈ closure Ω, 0 ≤ u₀ i x) (hu : Dockery.IsClassicalSolution Ω m d u₀ u) :
    ∃ K, 0 ≤ K ∧ ∀ t ≥ (0 : ℝ), ∀ x ∈ closure Ω, |m x - ∑ j, u j t x| ≤ K := by
  have hnn := nonneg_of_isClassicalSolution hα₀ hα₁ hΩ hm hd hu₀ hu
  obtain ⟨C, hC⟩ := exists_le_of_isClassicalSolution hα₀ hα₁ hΩ hm hd hu₀c hu₀ hu
  obtain ⟨Mm, hMm0, hMm⟩ := exists_abs_m_le hΩ hα₀ hm
  set C' := max C 0
  refine ⟨Mm + N * C', by positivity, fun t ht x hx ↦ ?_⟩
  have hS0 : 0 ≤ ∑ j, u j t x := Finset.sum_nonneg fun j _ ↦ hnn j t ht x hx
  have hS1 : ∑ j, u j t x ≤ N * C' := by
    have := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ (hC j t ht x hx).trans
      (le_max_left C 0)
    simpa using this
  have := abs_le.mp (hMm x hx)
  rw [abs_le]
  constructor <;> nlinarith [le_max_right C 0]

/-- **Strict positivity at positive times on `Ω̄`** (any `n ≥ 1`). -/
theorem pos_of_isClassicalSolution (hα₀ : 0 < α) (hα₁ : α < 1)
    (hΩ : IsC2AlphaDomain hn Ω α) (hΩc : IsConnected Ω)
    (hm : ∃ K : ℝ≥0, HolderOnWith K α m (closure Ω))
    (hd : ∀ i, 0 < d i) (hu₀c : ∀ i, ContinuousOn (u₀ i) (closure Ω))
    (hu₀ : ∀ i, ∀ x ∈ closure Ω, 0 ≤ u₀ i x) (hu : Dockery.IsClassicalSolution Ω m d u₀ u)
    (i : Fin N) (hne : ∃ x ∈ closure Ω, u₀ i x ≠ 0) :
    ∀ t > (0 : ℝ), ∀ x ∈ closure Ω, 0 < u i t x := by
  have hnn := nonneg_of_isClassicalSolution hα₀ hα₁ hΩ hm hd hu₀ hu
  obtain ⟨K, hK0, hK⟩ := exists_abs_coeff_le hα₀ hα₁ hΩ hm hd hu₀c hu₀ hu
  obtain ⟨hcont, hinit, hreg, hN, heq⟩ := hu i
  have H : Local.DataI Ω (d i) K (fun t x ↦ m x - ∑ j, u j t x) (u i) 0 :=
    ⟨hΩ.isOpen, hd i, hK0, fun t ht x hx ↦ hK t (le_of_lt ht) x (subset_closure hx), hreg,
      fun t ht x hx ↦ hnn i t (le_of_lt ht) x (subset_closure hx), heq⟩
  -- a point of `Ω` where `u₀ᵢ > 0`
  obtain ⟨x₁, hx₁, hne₁⟩ := hne
  have hpos₁ : 0 < u₀ i x₁ := lt_of_le_of_ne (hu₀ i x₁ hx₁) (Ne.symm hne₁)
  have hev : ∀ᶠ z in 𝓝[closure Ω] x₁, 0 < u₀ i z :=
    (hu₀c i x₁ hx₁).eventually (lt_mem_nhds hpos₁)
  have hNB : (𝓝[Ω] x₁).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx₁
  obtain ⟨y, hy, hyΩ⟩ :=
    ((hev.filter_mono (nhdsWithin_mono _ subset_closure)).and self_mem_nhdsWithin).exists
  -- interior positivity
  have hint : ∀ t > (0 : ℝ), ∀ x ∈ Ω, 0 < u i t x := by
    intro t ht x hx
    have hcy : ContinuousOn (fun s ↦ u i s y) (Ici 0) :=
      hcont.comp (continuousOn_id.prodMk continuousOn_const)
        fun s hs ↦ ⟨hs, subset_closure hyΩ⟩
    have hy0 : 0 < u i 0 y := by rw [hinit y (subset_closure hyΩ)]; exact hy
    have hev2 : ∀ᶠ s in 𝓝[Ici 0] (0 : ℝ), 0 < u i s y :=
      (hcy 0 self_mem_Ici).eventually (lt_mem_nhds hy0)
    obtain ⟨s, hs, hsI⟩ := ((hev2.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self)).and
      (Ioo_mem_nhdsGT ht)).exists
    exact Local.pos_of_pos H hΩc hyΩ hsI.1 hs t hsI.2 x hx
  have hfr := pos_on_frontier hΩ (hd i) hK0 (c := fun t x ↦ m x - ∑ j, u j t x) hcont hreg hN
    (fun t ht x hx ↦ hnn i t (le_of_lt ht) x hx) hint
    (fun t ht x hx ↦ (abs_le.mp (hK t (le_of_lt ht) x (subset_closure hx))).1) heq
  intro t ht x hx
  by_cases hxΩ : x ∈ Ω
  · exact hint t ht x hxΩ
  · exact hfr t ht x (by rw [hΩ.isOpen.frontier_eq]; exact ⟨hx, hxΩ⟩)

end Dockery.Internal.A2
