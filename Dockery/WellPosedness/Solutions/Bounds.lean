/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.WellPosedness.Neumann.Comparison
public import Dockery.WellPosedness.OneDimension.Barrier
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Nonnegativity and the a priori bound for (1.1)

For a classical solution `u` of (1.1) (`Dockery.IsClassicalSolution`) on a `C^{2,α}` domain,
any `n ≥ 1` (Neumann barrier `Dockery.Internal.N1D.hasNeumannBarrier_all`), with continuous
nonnegative data:

* `nonneg_of_isClassicalSolution`: `uᵢ ≥ 0` on `[0, ∞) × Ω̄`;
* `le_of_isClassicalSolution`: `uᵢ ≤ M₀` on `[0, ∞) × Ω̄`, where `M₀ ≥ 0` bounds `m` and every
  `u₀ⱼ` from above (comparison with the constant `M₀`);
* `exists_abs_le_window`: on every window `[0, T] × Ω̄` the solution is bounded.

Proofs: the weak maximum principle of `Dockery.WellPosedness.Neumann` applied to `-uᵢ` (with
`c = m − S`) and the comparison principle with the constant supersolution `M₀` (with
`c = m − S − M₀`, `f = M₀ uᵢ`).

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §1, system (1.1) and the standing assumptions (H).
* G. M. Lieberman, *Second Order Parabolic Differential Equations*, World Scientific, 1996,
  Ch. II, Theorem 2.9.
-/

public section

namespace Dockery.Internal.A2

open Set Filter Topology TauCeti.PDE Dockery.Internal.Bridge
open scoped NNReal Laplacian

variable {n : ℕ}

/-- `𝔼` is `EuclideanSpace ℝ (Fin n)` for the ambient `n`. -/
local macro "𝔼" : term => `(EuclideanSpace ℝ (Fin $(Lean.mkIdent `n)))

/-- A finite family of functions, each continuous on a compact set, is uniformly bounded. -/
theorem exists_abs_le_of_continuousOn {ι X : Type*} [Finite ι] [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) {g : ι → X → ℝ} (hg : ∀ i, ContinuousOn (g i) K) :
    ∃ M, 0 ≤ M ∧ ∀ i, ∀ x ∈ K, |g i x| ≤ M := by
  have := Fintype.ofFinite ι
  choose C hC using fun i ↦ hK.exists_bound_of_continuousOn (hg i)
  refine ⟨∑ i, |C i|, Finset.sum_nonneg fun i _ ↦ abs_nonneg _, fun i x hx ↦ ?_⟩
  calc |g i x| = ‖g i x‖ := (Real.norm_eq_abs _).symm
    _ ≤ C i := hC i x hx
    _ ≤ |C i| := le_abs_self _
    _ ≤ ∑ j, |C j| := Finset.single_le_sum (f := fun j ↦ |C j|) (fun j _ ↦ abs_nonneg _)
        (Finset.mem_univ i)

variable {hn : 0 < n} {α : ℝ≥0} {Ω : Set 𝔼} {N : ℕ} {m : 𝔼 → ℝ} {d : Fin N → ℝ}
  {u₀ : Fin N → 𝔼 → ℝ} {u : Fin N → ℝ → 𝔼 → ℝ}

/-- A classical solution is bounded on every window `[0, T] × Ω̄`. -/
theorem exists_abs_le_window (hΩ : IsC2AlphaDomain hn Ω α)
    (hu : Dockery.IsClassicalSolution Ω m d u₀ u) (T : ℝ) :
    ∃ M, 0 ≤ M ∧ ∀ i, ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω, |u i t x| ≤ M := by
  obtain ⟨M, hM0, hM⟩ := exists_abs_le_of_continuousOn
    (isCompact_Icc.prod hΩ.isCompact_closure)
    (g := fun i (q : ℝ × 𝔼) ↦ u i q.1 q.2)
    fun i ↦ (hu i).1.mono (prod_mono (fun t ht ↦ mem_Ici.2 ht.1) subset_rfl)
  exact ⟨M, hM0, fun i t ht x hx ↦ hM i (t, x) ⟨ht, hx⟩⟩

/-- `m` is bounded on `Ω̄`. -/
theorem exists_abs_m_le (hΩ : IsC2AlphaDomain hn Ω α) (hα₀ : 0 < α)
    (hm : ∃ K : ℝ≥0, HolderOnWith K α m (closure Ω)) :
    ∃ M, 0 ≤ M ∧ ∀ x ∈ closure Ω, |m x| ≤ M := by
  obtain ⟨K, hK⟩ := hm
  obtain ⟨M, hM0, hM⟩ := exists_abs_le_of_continuousOn (ι := Unit) hΩ.isCompact_closure
    (g := fun _ ↦ m) fun _ ↦ hK.continuousOn hα₀
  exact ⟨M, hM0, fun x hx ↦ hM () x hx⟩

/-- **Nonnegativity** (any `n ≥ 1`). -/
theorem nonneg_of_isClassicalSolution (hα₀ : 0 < α) (hα₁ : α < 1)
    (hΩ : IsC2AlphaDomain hn Ω α) (hm : ∃ K : ℝ≥0, HolderOnWith K α m (closure Ω))
    (hd : ∀ i, 0 < d i) (hu₀ : ∀ i, ∀ x ∈ closure Ω, 0 ≤ u₀ i x)
    (hu : Dockery.IsClassicalSolution Ω m d u₀ u) :
    ∀ i, ∀ t ≥ (0 : ℝ), ∀ x ∈ closure Ω, 0 ≤ u i t x := by
  intro i t ht x hx
  obtain ⟨Mm, -, hMm⟩ := exists_abs_m_le hΩ hα₀ hm
  obtain ⟨M, -, hM⟩ := exists_abs_le_window hΩ hu (t + 1)
  have hz : IsNeumannSlab 0 (t + 1) Ω (-(u i)) :=
    (IsNeumannSlab.of_isClassicalSolution hu i le_rfl).neg
  have key := nonpos_of_neumann_sub_of_barrier hΩ
    (Dockery.Internal.N1D.hasNeumannBarrier_all hα₀ hα₁ hΩ) (hd i).le
    (c := fun s y ↦ m y - ∑ j, u j s y) (K := Mm + N * M) hz
    (fun s hs y hy ↦ by
      have h1 : m y ≤ Mm := (le_abs_self _).trans (hMm y (subset_closure hy))
      have h2 : -(N * M) ≤ ∑ j, u j s y := by
        have : ∀ j ∈ Finset.univ, -M ≤ u j s y := fun j _ ↦
          (abs_le.mp (hM j s ⟨hs.1.le, hs.2.le⟩ y (subset_closure hy))).1
        have := Finset.sum_le_sum this
        simpa using this
      linarith)
    (fun s hs y hy ↦ by
      have h1 : deriv (fun r ↦ (-u i) r y) s = -deriv (fun r ↦ u i r y) s := deriv.neg
      have h2 : Δ ((-u i) s) y = -Δ (u i s) y := by
        rw [show (-u i) s = -(u i s) from rfl, InnerProductSpace.laplacian_neg, Pi.neg_apply]
      rw [h1, h2, (hu i).2.2.2.2 s hs.1 y hy]
      simp only [Pi.neg_apply]
      ring_nf
      exact le_rfl)
    (fun y hy ↦ by
      simp only [Pi.neg_apply, (hu i).2.1 y hy]
      linarith [hu₀ i y hy])
  have := key t ⟨ht, by linarith⟩ x hx
  simp only [Pi.neg_apply] at this
  linarith

/-- **Upper bound by comparison with a constant** (any `n ≥ 1`). If `M₀ ≥ 0` bounds `m` on `Ω̄`
and every `u₀ⱼ` from above, then `uᵢ ≤ M₀` on `[0, ∞) × Ω̄`. -/
theorem le_of_isClassicalSolution (hα₀ : 0 < α) (hα₁ : α < 1)
    (hΩ : IsC2AlphaDomain hn Ω α) (hm : ∃ K : ℝ≥0, HolderOnWith K α m (closure Ω))
    (hd : ∀ i, 0 < d i) (hu₀ : ∀ i, ∀ x ∈ closure Ω, 0 ≤ u₀ i x)
    (hu : Dockery.IsClassicalSolution Ω m d u₀ u) {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hmM : ∀ x ∈ closure Ω, m x ≤ M₀) (hu₀M : ∀ i, ∀ x ∈ closure Ω, u₀ i x ≤ M₀) :
    ∀ i, ∀ t ≥ (0 : ℝ), ∀ x ∈ closure Ω, u i t x ≤ M₀ := by
  intro i t ht x hx
  have hnn := nonneg_of_isClassicalSolution hα₀ hα₁ hΩ hm hd hu₀ hu
  have hz : IsNeumannSlab 0 (t + 1) Ω (u i) := IsNeumannSlab.of_isClassicalSolution hu i le_rfl
  have hw : IsNeumannSlab 0 (t + 1) Ω (fun _ (_ : 𝔼) ↦ M₀) :=
    IsNeumannSlab.of_time continuousOn_const fun _ _ ↦ differentiableAt_const _
  have hS : ∀ s ≥ (0 : ℝ), ∀ y ∈ closure Ω, u i s y ≤ ∑ j, u j s y := fun s hs y hy ↦
    Finset.single_le_sum (f := fun j ↦ u j s y) (fun j _ ↦ hnn j s hs y hy)
      (Finset.mem_univ i)
  have hS0 : ∀ s ≥ (0 : ℝ), ∀ y ∈ closure Ω, 0 ≤ ∑ j, u j s y := fun s hs y hy ↦
    Finset.sum_nonneg fun j _ ↦ hnn j s hs y hy
  have key := le_of_neumann_sub_super hΩ
    (Dockery.Internal.N1D.hasNeumannBarrier_all hα₀ hα₁ hΩ) (hd i).le
    (c := fun s y ↦ m y - ∑ j, u j s y - M₀) (f := fun s y ↦ M₀ * u i s y) (K := M₀) hz hw
    (fun s hs y hy ↦ by
      have := hmM y (subset_closure hy)
      have := hS0 s hs.1.le y (subset_closure hy)
      linarith)
    (fun s hs y hy ↦ by
      rw [(hu i).2.2.2.2 s hs.1 y hy]
      apply le_of_eq
      ring)
    (fun s hs y hy ↦ by
      simp only [InnerProductSpace.laplacian_const, Pi.zero_apply, mul_zero, zero_add,
        deriv_const]
      have h1 := hmM y (subset_closure hy)
      have h2 := hS s hs.1.le y (subset_closure hy)
      nlinarith)
    (fun y hy ↦ by rw [(hu i).2.1 y hy]; exact hu₀M i y hy)
  exact key t ⟨ht, by linarith⟩ x hx

/-- **Global bound** (any `n ≥ 1`): `∃ C, uᵢ ≤ C` on `[0, ∞) × Ω̄` for every `i`. -/
theorem exists_le_of_isClassicalSolution (hα₀ : 0 < α) (hα₁ : α < 1)
    (hΩ : IsC2AlphaDomain hn Ω α) (hm : ∃ K : ℝ≥0, HolderOnWith K α m (closure Ω))
    (hd : ∀ i, 0 < d i) (hu₀c : ∀ i, ContinuousOn (u₀ i) (closure Ω))
    (hu₀ : ∀ i, ∀ x ∈ closure Ω, 0 ≤ u₀ i x) (hu : Dockery.IsClassicalSolution Ω m d u₀ u) :
    ∃ C : ℝ, ∀ i, ∀ t ≥ (0 : ℝ), ∀ x ∈ closure Ω, u i t x ≤ C := by
  obtain ⟨Mm, hMm0, hMm⟩ := exists_abs_m_le hΩ hα₀ hm
  obtain ⟨M₁, hM₁0, hM₁⟩ := exists_abs_le_of_continuousOn hΩ.isCompact_closure hu₀c
  refine ⟨Mm + M₁, le_of_isClassicalSolution hα₀ hα₁ hΩ hm hd hu₀ hu (by positivity)
    (fun x hx ↦ ?_) (fun i x hx ↦ ?_)⟩
  · linarith [(le_abs_self _).trans (hMm x hx)]
  · linarith [(le_abs_self _).trans (hM₁ i x hx)]

end Dockery.Internal.A2
