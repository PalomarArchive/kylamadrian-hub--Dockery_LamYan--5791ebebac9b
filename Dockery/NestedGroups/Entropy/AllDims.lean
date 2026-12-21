/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.WellPosedness.Solutions.ConsumedAllDims
public import Dockery.NestedGroups.Assembly.ScalarProfile

/-!
# The entropy argument without input A2, every `n ≥ 1`

`exists_timeDeriv_all` has the conclusion of `Dockery.Proof.exists_timeDeriv_of_inputA2` without
`hA2 : Dockery.InputA2`: the clauses of input A2 used by the proofs (nonnegativity, a bound,
positivity at positive times, the continuous extension of `∂ₜu`) hold for the given solution by
`Dockery.Internal.A2All.inputA2_consumed_all`. `hasDerivAt_cumEntropy_all_noA2` and
`exclusionLimit_of_key_all_noA2` are verbatim copies of
`Dockery.Proof.hasDerivAt_cumEntropy_of_inputA2` and `Dockery.Proof.exclusionLimit_of_key` with
the same swap (the `n ≥ 2` versions with `2 ≤ n` deleted).

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §1 (H),
  (3.1.11) and Proposition 3.4.1.
-/

public section

namespace Dockery.Internal.Wire3

section Mirror_exists_timeDeriv_of_two_le

open Set Filter Topology MeasureTheory TauCeti.PDE ReactionDiffusionLib.LamLou
open scoped NNReal Laplacian
open Dockery.Proof
open Dockery.Internal.Wire3

/-- **The consumed clauses of input A2, for `n ≥ 1`, as used by the entropy argument** (no
`InputA2`): a classical solution with nonzero initial data is nonnegative and bounded, strictly
positive at positive times, and its time derivative has a jointly continuous extension `ut` to
`(0, ∞) × Ω̄` with `∂ₜuᵢ = utᵢ` on `(0, ∞) × Ω`. -/
theorem exists_timeDeriv_all
    {n : ℕ} (hn : 0 < n) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2AlphaDomain hn Ω α)
    (hΩc : IsConnected Ω) {m : EuclideanSpace ℝ (Fin n) → ℝ}
    (hm : ∃ K : ℝ≥0, HolderOnWith K α m (closure Ω))
    {N : ℕ} {d : Fin N → ℝ} (hd_pos : ∀ i, 0 < d i)
    {u₀ : Fin N → EuclideanSpace ℝ (Fin n) → ℝ} (hu₀_cont : ∀ i, ContinuousOn (u₀ i) (closure Ω))
    (hu₀_nonneg : ∀ i, ∀ x ∈ closure Ω, 0 ≤ u₀ i x) (hu₀_ne : ∀ i, ∃ x ∈ closure Ω, u₀ i x ≠ 0)
    {u : Fin N → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : Dockery.IsClassicalSolution Ω m d u₀ u) :
    (∀ i, ∀ t ≥ (0 : ℝ), ∀ x ∈ closure Ω, 0 ≤ u i t x) ∧
      (∃ C : ℝ, ∀ i, ∀ t ≥ (0 : ℝ), ∀ x ∈ closure Ω, u i t x ≤ C) ∧
      (∀ i, ∀ t > (0 : ℝ), ∀ x ∈ closure Ω, 0 < u i t x) ∧
      ∃ ut : Fin N → ℝ → EuclideanSpace ℝ (Fin n) → ℝ,
        (∀ i, ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ ut i q.1 q.2)
          (Ioi 0 ×ˢ closure Ω)) ∧
        ∀ i, ∀ t > (0 : ℝ), ∀ x ∈ Ω, HasDerivAt (fun s ↦ u i s x) (ut i t x) t := by
  obtain ⟨hnn, hbdd, hpos, hreg⟩ := Dockery.Internal.A2All.inputA2_consumed_all hα₀
    hα₁ hΩ hΩc hm hd_pos hu₀_cont hu₀_nonneg hu
  choose ut D2 hut _ hutEq using hreg
  refine ⟨hnn, hbdd, fun i ↦ hpos i (hu₀_ne i), ut, hut, fun i t ht x hx ↦ ?_⟩
  rw [(hutEq i t ht x hx).1]
  exact ((hu i).2.2.1.1 t ht x hx).hasDerivAt

end Mirror_exists_timeDeriv_of_two_le

section Mirror_hasDerivAt_cumEntropy_of_two_le

open Set Filter Topology MeasureTheory TauCeti.PDE ReactionDiffusionLib.LamLou
open scoped NNReal Laplacian
open Dockery.Proof
open Dockery.Internal.Wire3

/-- **The entropy is differentiable at positive times** (input A2). For weights `w > 0` and
coefficients `f` continuous on `Ω̄`, there is a jointly continuous extension `ut` of `∂ₜu` with
`ℰ'(t) = ∫_Ω (∑ⱼ utⱼ − ∑ᵢ fᵢ (∑_{j≤i} wⱼ utⱼ)/Uᵢ)` for every `t > 0`. -/
theorem hasDerivAt_cumEntropy_all_noA2
    {n : ℕ} (hn : 0 < n) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2AlphaDomain hn Ω α)
    (hΩc : IsConnected Ω) {m : EuclideanSpace ℝ (Fin n) → ℝ}
    (hm : ∃ K : ℝ≥0, HolderOnWith K α m (closure Ω))
    {N : ℕ} {d : Fin N → ℝ} (hd_pos : ∀ i, 0 < d i)
    {u₀ : Fin N → EuclideanSpace ℝ (Fin n) → ℝ} (hu₀_cont : ∀ i, ContinuousOn (u₀ i) (closure Ω))
    (hu₀_nonneg : ∀ i, ∀ x ∈ closure Ω, 0 ≤ u₀ i x) (hu₀_ne : ∀ i, ∃ x ∈ closure Ω, u₀ i x ≠ 0)
    {u : Fin N → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : Dockery.IsClassicalSolution Ω m d u₀ u)
    {w f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ} (hw : ∀ j, ContinuousOn (w j) (closure Ω))
    (hw_pos : ∀ j, ∀ x ∈ closure Ω, 0 < w j x) (hf : ∀ i, ContinuousOn (f i) (closure Ω)) :
    ∃ ut : Fin N → ℝ → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ i, ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ ut i q.1 q.2)
        (Ioi 0 ×ˢ closure Ω)) ∧
      (∀ i, ∀ t > (0 : ℝ), ∀ x ∈ Ω, HasDerivAt (fun s ↦ u i s x) (ut i t x) t) ∧
      ∀ t > (0 : ℝ), HasDerivAt (cumEntropy Ω w f u)
        (∫ x in Ω, entropyRate w f (fun j ↦ u j t) (fun j ↦ ut j t) x) t := by
  obtain ⟨-, -, hpos, ut, hut, hderiv⟩ := exists_timeDeriv_all hn hα₀ hα₁ hΩ hΩc hm
    hd_pos hu₀_cont hu₀_nonneg hu₀_ne hu
  have hucont : ∀ j, ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ u j q.1 q.2)
      (Ioi 0 ×ˢ closure Ω) := fun j ↦
    (hu j).1.mono (prod_mono Ioi_subset_Ici_self subset_rfl)
  exact ⟨ut, hut, hderiv, fun t ht ↦ hasDerivAt_cumEntropy hΩ.isOpen hΩ.isBounded hw hw_pos hf
    hucont hpos hut hderiv ht⟩

end Mirror_hasDerivAt_cumEntropy_of_two_le

section Mirror_exclusionLimit_of_key_of_two_le

open Set Filter Topology MeasureTheory TauCeti.PDE ReactionDiffusionLib.LamLou
open scoped NNReal Laplacian
open Dockery.Proof
open Dockery.Internal.Wire3

/-- **The scalar-profile criterion for the normalized profile, given the dissipation inequality**.
If, for the time-derivative extension `ut` of input A2, `−ℰ'(t)` dominates
`κ (∫_Ω (S − θ)² + ∑_{i ≠ 1} ∫_Ω uᵢ |∇θ|²)` for `t ≥ 1`, then the convergence (S) holds. -/
theorem exclusionLimit_of_key_all_noA2 (hA3 : Dockery.InputA3)
    (hSMP : Dockery.InputSMP)
    {n : ℕ} (hn : 0 < n) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2AlphaDomain hn Ω α)
    (hΩc : IsConnected Ω) {m : EuclideanSpace ℝ (Fin n) → ℝ}
    (hm : ∃ K : ℝ≥0, HolderOnWith K α m (closure Ω)) (hm_nc : ∃ x ∈ Ω, ∃ y ∈ Ω, m x ≠ m y)
    {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ} (hd_pos : ∀ i, 0 < d i) (hd_mono : StrictMono d)
    {u₀ : Fin N → EuclideanSpace ℝ (Fin n) → ℝ} (hu₀_cont : ∀ i, ContinuousOn (u₀ i) (closure Ω))
    (hu₀_nonneg : ∀ i, ∀ x ∈ closure Ω, 0 ≤ u₀ i x) (hu₀_ne : ∀ i, ∃ x ∈ closure Ω, u₀ i x ≠ 0)
    {u : Fin N → ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : Dockery.IsClassicalSolution Ω m d u₀ u)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθ : Dockery.IsPositiveSteadyState Ω m (d ⟨0, by omega⟩) θ)
    (hnorm : ∀ x ∈ closure Ω, 20 / 33 ≤ θ x ∧ θ x ≤ Real.exp 0.56 * (20 / 33))
    (hkey : ∀ ut : Fin N → ℝ → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ i, ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ ut i q.1 q.2)
        (Ioi 0 ×ˢ closure Ω)) →
      (∀ i, ∀ t > (0 : ℝ), ∀ x ∈ Ω, HasDerivAt (fun s ↦ u i s x) (ut i t x) t) →
      ∃ κ > 0, ∀ t ≥ (1 : ℝ),
        κ * ((∫ x in Ω, (∑ j, u j t x - θ x) ^ 2) +
          ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin N),
            ∫ x in Ω, u i t x * ‖fderiv ℝ θ x‖ ^ 2) ≤
        -∫ x in Ω, entropyRate (weightW (d ⟨0, by omega⟩) d θ) (coefF (d ⟨0, by omega⟩) d θ)
          (fun j ↦ u j t) (fun j ↦ ut j t) x) :
    Dockery.ExclusionLimit Ω ⟨0, by omega⟩ u θ := by
  have hN0 : 0 < N := by omega
  have hΩo : IsOpen Ω := hΩ.isOpen
  have hΩb : Bornology.IsBounded Ω := hΩ.isBounded
  have hcpt : IsCompact (closure Ω) := hΩb.isCompact_closure
  have hθc : ContinuousOn θ (closure Ω) := hθ.1.2.1
  have hθpos : ∀ x ∈ closure Ω, 0 < θ x := hθ.2
  have hω : ∀ x ∈ closure Ω, 0 ≤ omegaOf θ x ∧ omegaOf θ x ≤ 14 / 25 := fun x hx ↦
    omegaOf_mem (hnorm x hx)
  set w := weightW (d ⟨0, hN0⟩) d θ with hwdef
  set f := coefF (d ⟨0, hN0⟩) d θ with hfdef
  have hw : ∀ j, ContinuousOn (w j) (closure Ω) := fun j ↦
    continuousOn_weightW hθc hθpos hω _ d j
  have hw_pos : ∀ j, ∀ x ∈ closure Ω, 0 < w j x := fun j x _ ↦ weightW_pos _ d θ j x
  have hf : ∀ i, ContinuousOn (f i) (closure Ω) := fun i ↦
    continuousOn_coefF hθc hθpos hω hN0 hd_pos i
  obtain ⟨hnn, ⟨C, hC⟩, hpos, -⟩ := exists_timeDeriv_all hn hα₀ hα₁ hΩ hΩc hm hd_pos
    hu₀_cont hu₀_nonneg hu₀_ne hu
  obtain ⟨ut, hut, hderiv, hE⟩ := hasDerivAt_cumEntropy_all_noA2 hn hα₀ hα₁ hΩ hΩc hm
    hd_pos hu₀_cont hu₀_nonneg hu₀_ne hu hw hw_pos hf
  obtain ⟨κ, hκ, hdiss⟩ := hkey ut hut hderiv
  -- uniform bounds on the coefficients and weights
  obtain ⟨Fb, -, hFb⟩ := exists_bound_family hcpt hf
  obtain ⟨Wb, hWb0, hWb⟩ := exists_bound_family hcpt hw
  set C' := max C 0 with hC'
  set K : ℝ := N * (Wb * C') with hK
  have hlow : ∀ t ∈ Ici (1 : ℝ),
      -(N * Fb * |Real.log K| * volume.real Ω) ≤ cumEntropy Ω w f u t := by
    intro t ht
    have ht0 : (0 : ℝ) < t := lt_of_lt_of_le one_pos ht
    have hut0 : ∀ j, ContinuousOn (u j t) (closure Ω) := fun j ↦
      continuousOn_slice_of_continuousOn_prod (G := u j) (hu j).1 (mem_Ici.2 ht0.le)
    have hUpos : ∀ i, ∀ x ∈ closure Ω, 0 < cumMassFn w (fun j ↦ u j t) i x := fun i x hx ↦
      cumMassFn_pos (fun j ↦ hw_pos j x hx) (fun j ↦ hpos j t ht0 x hx) i
    have hint : IntegrableOn (entropyDensity w f (fun j ↦ u j t)) Ω := by
      refine integrableOn_of_continuousOn_closure hΩb ?_
      unfold entropyDensity
      refine (continuousOn_finsetSum _ fun j _ ↦ hut0 j).sub
        (continuousOn_finsetSum _ fun i _ ↦ (hf i).mul ?_)
      refine ContinuousOn.log ?_ fun x hx ↦ (hUpos i x hx).ne'
      unfold cumMassFn
      exact continuousOn_finsetSum _ fun j _ ↦ (hw j).mul (hut0 j)
    refine cumEntropy_ge hΩo hint hΩb.measure_lt_top
      (fun j x hx ↦ hnn j t ht0.le x (subset_closure hx))
      (fun i x hx ↦ ⟨(coefF_pos hN0 hd_pos hd_mono (hθpos x (subset_closure hx))
        (hω x (subset_closure hx)) i).le, hFb i x (subset_closure hx)⟩)
      (fun i x hx ↦ ⟨hUpos i x (subset_closure hx), ?_⟩)
    have hxc : x ∈ closure Ω := subset_closure hx
    unfold cumMassFn
    calc ∑ j ∈ Finset.Iic i, w j x * u j t x ≤ ∑ _j ∈ Finset.Iic i, Wb * C' :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul (hWb j x hxc)
            ((hC j t ht0.le x hxc).trans (le_max_left _ _)) (hnn j t ht0.le x hxc) hWb0
      _ ≤ ∑ _j : Fin N, Wb * C' :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun _ _ _ ↦ mul_nonneg hWb0 (le_max_right _ _)
      _ = K := by simp [hK]
  exact exclusionLimit_of_entropy hA3 hSMP hn hα₀ hα₁ hΩ hΩc hm hm_nc hN hd_pos hu₀_cont
    hu₀_nonneg hu hnn ⟨C, hC⟩ hθ one_pos hκ (fun t ht ↦ hE t (lt_of_lt_of_le one_pos ht))
    hlow fun t ht ↦ hdiss t ht

end Mirror_exclusionLimit_of_key_of_two_le

end Dockery.Internal.Wire3
