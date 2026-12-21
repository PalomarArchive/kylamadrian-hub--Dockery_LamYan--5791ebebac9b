/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Convergence.LaSalleAssembly
public import Dockery.NestedGroups.Entropy.ParametricIntegral

/-!
# From the entropy inequality to competitive exclusion

An entropy `ℰ` bounded below whose time derivative dominates a positive multiple of
`∫_Ω (S − θ)² + ∑_{i ≠ 1} ∫_Ω uᵢ |Dθ|²` makes both integrals integrable in time (compare joint
paper (3.4.1)–(3.4.2)), and then the limit argument (`exclusionLimit_of_dissipation`) gives the
convergence (S).

## Main statements

* `Dockery.Proof.exclusionLimit_of_entropy`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, Proposition 3.4.1.
-/

public section

namespace Dockery.Proof

open Set Filter Topology MeasureTheory TauCeti.PDE ReactionDiffusionLib.LamLou
open scoped NNReal Laplacian

/-- **Entropy inequality ⟹ convergence (S).** Hypotheses of `exclusionLimit_of_dissipation`,
with the two time-integrability statements replaced by an entropy `ℰ` on `[c, ∞)` (`c > 0`),
bounded below, with derivative `ℰ'` and `κ (∫_Ω (S − θ)² + ∑_{i ≠ 1} ∫_Ω uᵢ |Dθ|²) ≤ −ℰ'`
(`κ > 0`). -/
theorem exclusionLimit_of_entropy (hA3 : Dockery.InputA3) (hSMP : Dockery.InputSMP)
    {n : ℕ} (hn : 0 < n) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2AlphaDomain hn Ω α)
    (hΩc : IsConnected Ω) {m : EuclideanSpace ℝ (Fin n) → ℝ}
    (hm : ∃ K : ℝ≥0, HolderOnWith K α m (closure Ω)) (hm_nc : ∃ x ∈ Ω, ∃ y ∈ Ω, m x ≠ m y)
    {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ} (hd_pos : ∀ i, 0 < d i)
    {u₀ : Fin N → EuclideanSpace ℝ (Fin n) → ℝ} (hu₀_cont : ∀ i, ContinuousOn (u₀ i) (closure Ω))
    (hu₀_nonneg : ∀ i, ∀ x ∈ closure Ω, 0 ≤ u₀ i x)
    {u : Fin N → ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : Dockery.IsClassicalSolution Ω m d u₀ u)
    (hu_nonneg : ∀ i, ∀ t ≥ (0 : ℝ), ∀ x ∈ closure Ω, 0 ≤ u i t x)
    (hu_bdd : ∃ C : ℝ, ∀ i, ∀ t ≥ (0 : ℝ), ∀ x ∈ closure Ω, u i t x ≤ C)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hθ : Dockery.IsPositiveSteadyState Ω m (d ⟨0, by omega⟩) θ) {c : ℝ} (hc : 0 < c)
    {ℰ ℰ' : ℝ → ℝ} {B κ : ℝ} (hκ : 0 < κ)
    (hderiv : ∀ t ∈ Ici c, HasDerivAt ℰ (ℰ' t) t) (hlow : ∀ t ∈ Ici c, B ≤ ℰ t)
    (hdiss : ∀ t ∈ Ici c, κ * ((∫ x in Ω, (∑ j, u j t x - θ x) ^ 2) +
      ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin N),
        ∫ x in Ω, u i t x * ‖fderiv ℝ θ x‖ ^ 2) ≤ -ℰ' t) :
    Dockery.ExclusionLimit Ω ⟨0, by omega⟩ u θ := by
  set i₀ : Fin N := ⟨0, by omega⟩ with hi₀
  have hΩo : IsOpen Ω := hΩ.isOpen
  have hΩb : Bornology.IsBounded Ω := hΩ.isBounded
  obtain ⟨⟨-, hθcont, Dθ, hDθc, hDθeq, -, -⟩, -⟩ := id hθ
  have hcI : Ici c ⊆ Ioi 0 := fun t ht ↦ lt_of_lt_of_le hc ht
  -- joint continuity of the densities on `(0, ∞) × Ω̄`
  have hucont : ∀ j, ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ u j q.1 q.2)
      (Ioi 0 ×ˢ closure Ω) := fun j ↦
    (hu j).1.mono (prod_mono Ioi_subset_Ici_self subset_rfl)
  have hθq : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ θ q.2)
      (Ioi 0 ×ˢ closure Ω) :=
    hθcont.comp continuous_snd.continuousOn fun _ hq ↦ (mem_prod.1 hq).2
  have hDθq : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ ‖Dθ q.2‖ ^ 2)
      (Ioi 0 ×ˢ closure Ω) :=
    ((hDθc.comp continuous_snd.continuousOn fun _ hq ↦ (mem_prod.1 hq).2).norm).pow 2
  -- the two time functions
  set gS : ℝ → ℝ := fun t ↦ ∫ x in Ω, (∑ j, u j t x - θ x) ^ 2 with hgS
  set gP : Fin N → ℝ → ℝ := fun i t ↦ ∫ x in Ω, u i t x * ‖fderiv ℝ θ x‖ ^ 2 with hgP
  have hgP_eq : ∀ i t, gP i t = ∫ x in Ω, u i t x * ‖Dθ x‖ ^ 2 := fun i t ↦
    setIntegral_congr_fun hΩo.measurableSet fun x hx ↦ by simp only [hDθeq hx]
  have hgS_cont : ContinuousOn gS (Ici c) := by
    refine (continuousOn_setIntegral_of_continuousOn_prod hΩo hΩb isOpen_Ioi
      (G := fun t x ↦ (∑ j, u j t x - θ x) ^ 2) ?_).mono hcI
    exact ((continuousOn_finsetSum _ fun j _ ↦ hucont j).sub hθq).pow 2
  have hgP_cont : ∀ i, ContinuousOn (gP i) (Ici c) := fun i ↦ by
    have : gP i = fun t ↦ ∫ x in Ω, u i t x * ‖Dθ x‖ ^ 2 := funext (hgP_eq i)
    rw [this]
    exact (continuousOn_setIntegral_of_continuousOn_prod hΩo hΩb isOpen_Ioi
      (G := fun t x ↦ u i t x * ‖Dθ x‖ ^ 2) ((hucont i).mul hDθq)).mono hcI
  have hgS_nonneg : ∀ t ∈ Ici c, 0 ≤ gS t := fun t _ ↦
    setIntegral_nonneg hΩo.measurableSet fun x _ ↦ sq_nonneg _
  have hgP_nonneg : ∀ i, ∀ t ∈ Ici c, 0 ≤ gP i t := fun i t ht ↦
    setIntegral_nonneg hΩo.measurableSet fun x hx ↦
      mul_nonneg (hu_nonneg i t (hc.le.trans ht) x (subset_closure hx)) (sq_nonneg _)
  -- the scaled entropy
  have hderiv' : ∀ t ∈ Ici c, HasDerivAt (fun s ↦ ℰ s / κ) (ℰ' t / κ) t := fun t ht ↦
    (hderiv t ht).div_const κ
  have hlow' : ∀ t ∈ Ici c, B / κ ≤ ℰ t / κ := fun t ht ↦
    div_le_div_of_nonneg_right (hlow t ht) hκ.le
  have hsum_nonneg : ∀ t ∈ Ici c, ∀ s ⊆ Finset.univ.erase i₀, 0 ≤ ∑ i ∈ s, gP i t :=
    fun t ht s _ ↦ Finset.sum_nonneg fun i _ ↦ hgP_nonneg i t ht
  have hle_of : ∀ t ∈ Ici c, ∀ g : ℝ, g ≤ gS t + ∑ i ∈ Finset.univ.erase i₀, gP i t →
      g ≤ -(ℰ' t / κ) := fun t ht g hg ↦ by
    rw [neg_div', le_div_iff₀ hκ]
    have := hdiss t ht
    nlinarith
  have hS : IntegrableOn gS (Ioi c) :=
    integrableOn_Ioi_of_hasDerivAt_le hderiv' hlow' hgS_cont hgS_nonneg fun t ht ↦
      hle_of t ht _ (le_add_of_nonneg_right (hsum_nonneg t ht _ subset_rfl))
  have hP : ∀ i : Fin N, i ≠ i₀ → IntegrableOn (gP i) (Ioi c) := fun i hi ↦
    integrableOn_Ioi_of_hasDerivAt_le hderiv' hlow' (hgP_cont i) (hgP_nonneg i) fun t ht ↦ by
      refine hle_of t ht _ ?_
      have hmem : i ∈ Finset.univ.erase i₀ := Finset.mem_erase.2 ⟨hi, Finset.mem_univ _⟩
      have := Finset.single_le_sum (fun j _ ↦ hgP_nonneg j t ht) hmem
      linarith [hgS_nonneg t ht]
  exact exclusionLimit_of_dissipation hA3 hSMP hn hα₀ hα₁ hΩ hΩc hm hm_nc hN hd_pos hu₀_cont
    hu₀_nonneg hu hu_nonneg hu_bdd hθ hS hP

end Dockery.Proof
