/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.MetricSpace.Equicontinuity
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Arzelà–Ascoli with a diagonal argument

A sequence of functions `gₖ : X → F` (`F` a proper normed group, e.g. finite-dimensional)
which, on each compact set `K j` of a countable family, is eventually uniformly bounded with a
common modulus of continuity has a subsequence converging uniformly on every `K j` to one
function `G`.

## Main declarations

* `exists_subseq_tendstoUniformlyOn_of_modulus_single`: one compact set, bounds and a common
  modulus of continuity for every `k` (Arzelà–Ascoli, `BoundedContinuousFunction.arzela_ascoli`).
* `exists_diagonal_subseq`: an abstract diagonal argument.
* `exists_subseq_tendstoUniformlyOn_of_modulus`: the countable family, eventual bounds.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §2.1, proof of Proposition 2.1
  (time translates converge along a subsequence on compact time intervals).
-/

public section

namespace Dockery.Internal.A3

open Set Filter Topology
open scoped BoundedContinuousFunction

variable {X F : Type*} [MetricSpace X] [NormedAddCommGroup F] [ProperSpace F]

/-- The Hölder modulus `r ↦ C r^β` tends to `0` at `0` (`β > 0`). -/
theorem tendsto_holderModulus {C β : ℝ} (hβ : 0 < β) :
    Tendsto (fun r : ℝ ↦ C * r ^ β) (𝓝 0) (𝓝 0) := by
  have h : ContinuousAt (fun r : ℝ ↦ C * r ^ β) 0 :=
    continuousAt_const.mul (Real.continuousAt_rpow_const 0 β (Or.inr hβ.le))
  simpa [Real.zero_rpow hβ.ne'] using h.tendsto

omit [ProperSpace F] in
/-- A function with a modulus of continuity `b` on `K` is continuous on `K`. -/
theorem continuousOn_of_modulus {K : Set X} {f : X → F} {b : ℝ → ℝ}
    (hb : Tendsto b (𝓝 0) (𝓝 0)) (hf : ∀ p ∈ K, ∀ q ∈ K, ‖f p - f q‖ ≤ b (dist p q)) :
    ContinuousOn f K := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine (Metric.equicontinuous_of_continuity_modulus b hb
    (fun _ : Unit ↦ K.domRestrict f) ?_).continuous ()
  intro p q _
  rw [dist_eq_norm]
  exact hf p p.2 q q.2

/-- **Arzelà–Ascoli on one compact set.** Uniformly bounded functions on a compact set with a
common modulus of continuity `b` (`b(r) → 0` as `r → 0`) have a uniformly convergent
subsequence. -/
theorem exists_subseq_tendstoUniformlyOn_of_modulus_single {K : Set X} (hK : IsCompact K)
    (g : ℕ → X → F) {C : ℝ} {b : ℝ → ℝ} (hb : Tendsto b (𝓝 0) (𝓝 0))
    (hg : ∀ k, ∀ p ∈ K, ∀ q ∈ K, ‖g k p‖ ≤ C ∧ ‖g k p - g k q‖ ≤ b (dist p q)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ G : X → F,
      TendstoUniformlyOn (fun k ↦ g (φ k)) G atTop K := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hcont : ∀ k, Continuous fun p : K ↦ g k p := by
    intro k
    refine (Metric.equicontinuous_of_continuity_modulus b hb
      (fun _ : Unit ↦ fun p : K ↦ g k p) ?_).continuous ()
    intro p q _
    rw [dist_eq_norm]
    exact (hg k p p.2 q q.2).2
  let f : ℕ → (K →ᵇ F) := fun k ↦ BoundedContinuousFunction.mkOfCompact ⟨_, hcont k⟩
  have hA : IsCompact (closure (range f)) := by
    refine BoundedContinuousFunction.arzela_ascoli (Metric.closedBall 0 C)
      (isCompact_closedBall 0 C) (range f) ?_ ?_
    · rintro _ p ⟨k, rfl⟩
      simpa [f] using (hg k p p.2 p p.2).1
    · refine Metric.equicontinuous_of_continuity_modulus b hb _ ?_
      rintro p q ⟨_, k, rfl⟩
      simp only [f, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk,
        dist_eq_norm]
      exact (hg k p p.2 q q.2).2
  obtain ⟨L, -, φ, hφ, hL⟩ :=
    hA.tendsto_subseq (x := f) fun k ↦ subset_closure (mem_range_self k)
  refine ⟨φ, hφ, Function.extend (Subtype.val : K → X) L 0, ?_⟩
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
  have hGL : Function.extend (Subtype.val : K → X) L 0 ∘ Subtype.val = ⇑L :=
    funext fun p ↦ Subtype.val_injective.extend_apply _ _ p
  rw [hGL]
  exact (BoundedContinuousFunction.tendsto_iff_tendstoUniformly).1 hL

/-- **Abstract diagonal argument.** `P j ψ` is a property of a sequence of indices, stable
under passing to an eventual reindexing `ψ' = ψ ∘ σ` (`σ → ∞`). If every strictly monotone
`ψ` has a subsequence with `P j`, then one strictly monotone `D` has `P j` for every `j`. -/
theorem exists_diagonal_subseq {P : ℕ → (ℕ → ℕ) → Prop}
    (h1 : ∀ j ψ, StrictMono ψ → ∃ φ : ℕ → ℕ, StrictMono φ ∧ P j (ψ ∘ φ))
    (h2 : ∀ j ψ ψ' (σ : ℕ → ℕ), P j ψ → Tendsto σ atTop atTop →
      (∀ᶠ k in atTop, ψ' k = ψ (σ k)) → P j ψ') :
    ∃ D : ℕ → ℕ, StrictMono D ∧ ∀ j, P j D := by
  choose φ hφm hφP using h1
  -- `Ψ j` is strictly monotone and has `P j`
  let Ψ : ℕ → {ψ : ℕ → ℕ // StrictMono ψ} := fun j ↦ Nat.rec
    ⟨id ∘ φ 0 id strictMono_id, (hφm 0 id strictMono_id)⟩
    (fun j ψ ↦ ⟨ψ.1 ∘ φ (j + 1) ψ.1 ψ.2, ψ.2.comp (hφm _ _ _)⟩) j
  have hΨ0 : (Ψ 0).1 = id ∘ φ 0 id strictMono_id := rfl
  have hΨs : ∀ j, (Ψ (j + 1)).1 = (Ψ j).1 ∘ φ (j + 1) (Ψ j).1 (Ψ j).2 := fun j ↦ rfl
  have hP : ∀ j, P j (Ψ j).1 := by
    intro j
    cases j with
    | zero => rw [hΨ0]; exact hφP _ _ _
    | succ j => rw [hΨs]; exact hφP _ _ _
  -- later sequences are subsequences of earlier ones
  have hsub : ∀ j i m, ∃ m' ≥ m, (Ψ (j + i)).1 m = (Ψ j).1 m' := by
    intro j i
    induction i with
    | zero => exact fun m ↦ ⟨m, le_rfl, rfl⟩
    | succ i ih =>
      intro m
      obtain ⟨m', hm', he⟩ := ih (φ (j + i + 1) (Ψ (j + i)).1 (Ψ (j + i)).2 m)
      refine ⟨m', ((hφm _ _ _).id_le m).trans hm', ?_⟩
      rw [← add_assoc, hΨs]
      exact he
  let D : ℕ → ℕ := fun k ↦ (Ψ k).1 k
  refine ⟨D, strictMono_nat_of_lt_succ fun k ↦ ?_, fun j ↦ ?_⟩
  · change (Ψ k).1 k < (Ψ (k + 1)).1 (k + 1)
    rw [hΨs]
    exact (Ψ k).2.lt_iff_lt.2 (Nat.lt_succ_self k |>.trans_le ((hφm _ _ _).id_le _))
  · choose σ hσ hσe using fun k ↦ hsub j (k - j) k
    refine h2 j (Ψ j).1 D σ (hP j) (tendsto_atTop_mono hσ tendsto_id) ?_
    filter_upwards [eventually_ge_atTop j] with k hk
    change (Ψ k).1 k = _
    rw [← hσe k, Nat.add_sub_cancel' hk]

/-- **Arzelà–Ascoli on a countable family of compact sets.** If on each `K j` the functions
`gₖ` are eventually uniformly bounded with a common modulus of continuity, a subsequence
converges uniformly on every `K j` to a single function `G`. -/
theorem exists_subseq_tendstoUniformlyOn_of_modulus {K : ℕ → Set X}
    (hK : ∀ j, IsCompact (K j)) (g : ℕ → X → F)
    (hg : ∀ j, ∃ (C : ℝ) (b : ℝ → ℝ), Tendsto b (𝓝 0) (𝓝 0) ∧ ∀ᶠ k in atTop,
      ∀ p ∈ K j, ∀ q ∈ K j, ‖g k p‖ ≤ C ∧ ‖g k p - g k q‖ ≤ b (dist p q)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ G : X → F,
      ∀ j, TendstoUniformlyOn (fun k ↦ g (φ k)) G atTop (K j) := by
  let P : ℕ → (ℕ → ℕ) → Prop := fun j ψ ↦
    ∃ G : X → F, TendstoUniformlyOn (fun k ↦ g (ψ k)) G atTop (K j)
  have h1 : ∀ j ψ, StrictMono ψ → ∃ φ : ℕ → ℕ, StrictMono φ ∧ P j (ψ ∘ φ) := by
    intro j ψ hψ
    obtain ⟨C, b, hb, hev⟩ := hg j
    obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 hev
    obtain ⟨φ, hφ, G, hG⟩ := exists_subseq_tendstoUniformlyOn_of_modulus_single (hK j)
      (fun k ↦ g (ψ (k + k₀))) hb fun k ↦ hk₀ _ ((le_add_self).trans (hψ.id_le _))
    exact ⟨fun k ↦ φ k + k₀, hφ.add_const k₀, G, hG⟩
  have h2 : ∀ j ψ ψ' (σ : ℕ → ℕ), P j ψ → Tendsto σ atTop atTop →
      (∀ᶠ k in atTop, ψ' k = ψ (σ k)) → P j ψ' := by
    rintro j ψ ψ' σ ⟨G, hG⟩ hσ hψ'
    refine ⟨G, Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_⟩
    filter_upwards [hσ.eventually (Metric.tendstoUniformlyOn_iff.1 hG ε hε), hψ'] with k hk he
    rw [he]
    exact hk
  obtain ⟨D, hD, hDP⟩ := exists_diagonal_subseq h1 h2
  choose G hG using hDP
  refine ⟨D, hD, fun p ↦ limUnder atTop fun k ↦ g (D k) p, fun j ↦ (hG j).congr_right ?_⟩
  intro p hp
  exact (((hG j).tendsto_at hp).limUnder_eq).symm

end Dockery.Internal.A3
