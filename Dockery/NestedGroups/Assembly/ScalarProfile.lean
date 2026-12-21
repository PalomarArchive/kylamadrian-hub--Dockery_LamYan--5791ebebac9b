/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.NestedGroups.Entropy.AlongSolution
public import Dockery.Convergence.EntropyToExclusion
public import Dockery.NestedGroups.Weights.Spatial

/-!
# The scalar-profile criterion (normalized, `n ≥ 2`) from the dissipation inequality

The nested-group functional `ℰ` (joint paper (3.1.11)) is bounded below and `−ℰ'` dominates
`κ (∫_Ω (S − θ)² + ∑_{i > 1} ∫_Ω uᵢ |∇θ|²)` (compare (3.4.1)); hence the convergence (S). Here the
dissipation inequality enters as a hypothesis `hkey` of an internal lemma (it is proved in
`Dockery.Internal.KEY.dissipation_key`); the entropy uses the weights `wᵢ` and coefficients `fᵢ`
of joint §3.1 along the normalized profile.

## Main statements

* `Dockery.Proof.exclusionLimit_of_key`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §3.1 and
  Proposition 3.4.1.
-/

public section

namespace Dockery.Proof

open Set Filter Topology MeasureTheory TauCeti.PDE ReactionDiffusionLib.LamLou
open scoped NNReal Laplacian

/-- A finite family of functions continuous on a compact set is uniformly bounded there. -/
theorem exists_bound_family {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    {N : ℕ} {g : Fin N → X → ℝ} (hg : ∀ i, ContinuousOn (g i) K) :
    ∃ C, 0 ≤ C ∧ ∀ i, ∀ x ∈ K, g i x ≤ C := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (continuousOn_finsetSum Finset.univ fun i _ ↦ (hg i).norm)
  refine ⟨max C 0, le_max_right _ _, fun i x hx ↦ ?_⟩
  have h1 : g i x ≤ ‖g i x‖ := Real.le_norm_self _
  have h2 : ‖g i x‖ ≤ ∑ j, ‖g j x‖ :=
    Finset.single_le_sum (f := fun j ↦ ‖g j x‖) (fun j _ ↦ norm_nonneg _) (Finset.mem_univ i)
  have h3 := hC x hx
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun j _ ↦ norm_nonneg _)] at h3
  exact h1.trans (h2.trans (h3.trans (le_max_left _ _)))

/-- **The scalar-profile criterion for the normalized profile, given the dissipation inequality**.
If, for the time-derivative extension `ut` of input A2, `−ℰ'(t)` dominates
`κ (∫_Ω (S − θ)² + ∑_{i ≠ 1} ∫_Ω uᵢ |∇θ|²)` for `t ≥ 1`, then the convergence (S) holds. -/
theorem exclusionLimit_of_key (hA2 : Dockery.InputA2) (hA3 : Dockery.InputA3)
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
  obtain ⟨hnn, ⟨C, hC⟩, hpos, -⟩ := exists_timeDeriv_of_inputA2 hA2 hn hα₀ hα₁ hΩ hΩc hm hd_pos
    hu₀_cont hu₀_nonneg hu₀_ne hu
  obtain ⟨ut, hut, hderiv, hE⟩ := hasDerivAt_cumEntropy_of_inputA2 hA2 hn hα₀ hα₁ hΩ hΩc hm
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

end Dockery.Proof
