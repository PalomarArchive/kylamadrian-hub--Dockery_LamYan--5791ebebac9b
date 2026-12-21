/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Mixture.Dissipation.DissipationQ
public import Dockery.Convergence.ExclusionQ
public import Dockery.Mixture.VarianceCorrection.CertificateHypotheses
public import Dockery.Certificates.Bernstein.Lemma461
public import Dockery.DensityEstimate.Integrated
public import Dockery.NestedGroups.Entropy.AllDims
public import Dockery.Mixture.Assembly.RateRatioAllDims
public import Dockery.WellPosedness.SteadyState.Main
public import Dockery.WellPosedness.Compactness.Main
public import Dockery.Mixture.Entropy.InputE1
public import Dockery.Mixture.Entropy.InputE3

/-!
# Theorem A(ii)

Theorem A(ii) of the joint paper: if `m > 0`, `max m ≤ 2 min m` and `d_N ≤ 20.9 d₁`, the slowest
species is selected. The proof is the one of §4.7: the functional `ℋ` of (4.2.2) (the same
functional as in the `q = 18` version), the dissipation bound (4.7.2)
(`dissipation_lower_boundQ`: Lemma 4.3.1 with Lemma 4.4.1 and Lemma 4.5.1 for the correction
(4.5.8)), and the convergence argument (`exclusionLimit_twoQ`). The cited inputs of the sealed
development are all proved (`inputA1_holds`, `inputA3_holds`, `inputE1_holds`, `inputE3_holds`);
Lemma 3.6.1 is `Dockery.Internal.L361.lemma361_integrated` and Lemma 4.6.1 is
`Dockery.Internal.CertB.lemma461_holds`.

## Main statements

* `Dockery.Internal.MIX.lemma361Hyp_holds`, `Dockery.Internal.MIX.corrHyp_pCB`.
* `Dockery.Proof.thmA_ii_final`: exactly the statement of the frozen `Dockery.thmA_ii`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §1.1 (Theorem A(ii)) and §4 (§4.1–4.7).
-/

public section

namespace Dockery.Internal.MIX

/-- Lemma 3.6.1 (integrated form), from `Dockery.Internal.L361.lemma361_integrated`. -/
theorem lemma361Hyp_holds : Lemma361Hyp :=
  fun hn _ hα₀ hα₁ _ hΩ _ hmc _ hd _ hθ _ _ hθb hlow hup _ _ hηb hηc hηge _ _ hκ hε hεκ _ hS hSc
    hSpos hDS ↦ Dockery.Internal.L361.lemma361_integrated hn hα₀ hα₁ hΩ hmc hd hθ hθb hlow hup
      hηb hηc hηge hκ hε hεκ hS hSc hSpos hDS

/-- The correction (4.5.8) satisfies the hypotheses of Lemma 4.5.1 (Lemma 4.6.1 and (4.5.9)). -/
theorem corrHyp_pCB : CorrHyp Dockery.Internal.CertB.pCB Dockery.Internal.CertB.dpCB :=
  corrHyp_pCB_of Dockery.Internal.CertB.lemma461_holds

end Dockery.Internal.MIX

namespace Dockery.Proof

open Set Finset Filter Topology MeasureTheory InnerProductSpace TauCeti.PDE
  ReactionDiffusionLib.LamLou
open scoped NNReal Gradient Laplacian RealInnerProductSpace
open Dockery.Internal.N1 Dockery.Internal.Wire3 Dockery.Internal.MIX

/-- **Theorem A(ii)** (joint paper, §1.1; proof in §4): `m > 0`, `max m ≤ 2 min m` and
`d_N ≤ 20.9 d₁` imply (S). Exactly the statement of the frozen `Dockery.thmA_ii`. -/
theorem thmA_ii_final {n : ℕ} (hn : 0 < n) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2AlphaDomain hn Ω α)
    (hΩc : IsConnected Ω) {m : EuclideanSpace ℝ (Fin n) → ℝ}
    (hm : ∃ K : ℝ≥0, HolderOnWith K α m (closure Ω)) (hm_nc : ∃ x ∈ Ω, ∃ y ∈ Ω, m x ≠ m y)
    {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ} (hd_pos : ∀ i, 0 < d i) (hd_mono : StrictMono d)
    {u₀ : Fin N → EuclideanSpace ℝ (Fin n) → ℝ} (hu₀_cont : ∀ i, ContinuousOn (u₀ i) (closure Ω))
    (hu₀_nonneg : ∀ i, ∀ x ∈ closure Ω, 0 ≤ u₀ i x) (hu₀_ne : ∀ i, ∃ x ∈ closure Ω, u₀ i x ≠ 0)
    {u : Fin N → ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : Dockery.IsClassicalSolution Ω m d u₀ u)
    (hm_pos : ∀ x ∈ closure Ω, 0 < m x)
    (hCm : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, m x ≤ 2 * m y)
    (hd209 : d ⟨N - 1, by omega⟩ ≤ 20.9 * d ⟨0, by omega⟩) :
    ∃ θ : EuclideanSpace ℝ (Fin n) → ℝ, Dockery.IsPositiveSteadyState Ω m (d ⟨0, by omega⟩) θ ∧
      Dockery.ExclusionLimit Ω ⟨0, by omega⟩ u θ := by
  classical
  have hA1 : Dockery.InputA1 := Internal.A1.inputA1_holds
  have hA3 : Dockery.InputA3 := Internal.A3All.inputA3_holds
  have hE1 : Dockery.InputE1 := Internal.EIN.inputE1_holds
  have hE3 : Dockery.InputE3 := Internal.EIN.inputE3_holds
  have hL : Lemma361Hyp := lemma361Hyp_holds
  have hpc := corrHyp_pCB
  have hN0 : 0 < N := by omega
  set i₀ : Fin N := ⟨0, hN0⟩ with hi₀
  obtain ⟨θ, hθ, -, hbd⟩ := hA1 hn hα₀ hα₁ hΩ hΩc hm hm_pos (hd_pos i₀)
  refine ⟨θ, hθ, ?_⟩
  have hΩo : IsOpen Ω := hΩ.isOpen
  have hΩb : Bornology.IsBounded Ω := hΩ.isBounded
  have hne : (closure Ω).Nonempty := hΩc.nonempty.closure
  have hNe : Nonempty (Fin N) := ⟨i₀⟩
  obtain ⟨Km, hKm⟩ := id hm
  have hmc : ContinuousOn m (closure Ω) := hKm.continuousOn hα₀
  have hθc : ContinuousOn θ (closure Ω) := hθ.1.2.1
  have hθpos : ∀ x ∈ closure Ω, 0 < θ x := hθ.2
  -- normalisation: `m₊`, `β ∈ [1/2, 1]`, `1/2 ≤ m/θ ≤ 1/β`
  obtain ⟨mp, hmp, hm_le, hm_ge, hθmp⟩ := exists_resourceMax hne hm_pos hCm hbd
  have hβ : ∀ x ∈ closure Ω, 1 / 2 ≤ θ x / mp ∧ θ x / mp ≤ 1 := fun x hx ↦
    betaW_mem hmp (hθmp x hx).1 (hθmp x hx).2
  have hr : ∀ x ∈ closure Ω, 1 / 2 ≤ m x / θ x ∧ m x / θ x ≤ 1 / (θ x / mp) := fun x hx ↦
    ⟨half_le_div_theta (hθpos x hx) (hθmp x hx).1 (hm_ge x hx),
      div_theta_le_inv_betaW (hθpos x hx) (hm_le x hx)⟩
  -- the rates
  set k : Fin N → ℝ := rateK hN0 d with hkdef
  set i₁ : Fin N := ⟨1, by omega⟩ with hi₁
  have hi₁₀ : i₁ ≠ i₀ := by simp [hi₁, hi₀, Fin.ext_iff]
  have hk : RateDataQ k (k i₁) i₀ :=
    { zero := rateK_zero hN0 (hd_pos _)
      pos := fun i hi ↦ rateK_pos hN0 (hd_pos _) hd_mono hi
      le := rateK_le_q hN0 (hd_pos _) hd_mono hd209
      kappa_pos := rateK_pos hN0 (hd_pos _) hd_mono hi₁₀
      kappa_le := fun i hi ↦ by
        have h1 : i₁ ≤ i := by
          rw [Fin.le_def]
          have : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
          simp only [hi₁]; omega
        have := hd_mono.monotone h1
        simp only [hkdef, rateK]
        have := div_le_div_of_nonneg_right this (hd_pos i₀).le
        linarith
      two := ⟨i₁, hi₁₀⟩ }
  have hdd : ∀ i, d i = d i₀ * (1 + k i) := fun i ↦ by
    have h0 := (hd_pos ⟨0, hN0⟩).ne'
    change d i = d ⟨0, hN0⟩ * (1 + (d i / d ⟨0, hN0⟩ - 1))
    field_simp
    ring
  -- input A2
  obtain ⟨hu_nonneg, hu_bdd, hu_pos, ut, hut, hderiv⟩ := exists_timeDeriv_all hn hα₀
    hα₁ hΩ hΩc hm hd_pos hu₀_cont hu₀_nonneg hu₀_ne hu
  have hucont : ∀ i, ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ u i q.1 q.2)
      (Set.Ioi 0 ×ˢ closure Ω) := fun i ↦
    (hu i).1.mono (prod_mono Set.Ioi_subset_Ici_self subset_rfl)
  have hρ : ∀ t > (0 : ℝ), ∀ x ∈ closure Ω, 0 < rhoOf θ u t x := fun t ht x hx ↦
    sum_pos (fun i _ ↦ div_pos (hu_pos i t ht x hx) (hθpos x hx)) univ_nonempty
  -- the entropy `ℋ` and its derivative
  set c₀ : ℝ := Internal.ALG6.cZero with hc₀
  have hc₀pos : 0 < c₀ := by rw [hc₀, Internal.ALG6.cZero]; norm_num
  set ℋ : ℝ → ℝ := fun t ↦ entropyMu Ω θ c₀ mp u t + entropyPsi Ω θ mp k u t with hℋ
  set ℋ' : ℝ → ℝ := fun t ↦
    (∫ x in Ω, c₀ * mp * θ x * (1 - (rhoOf θ u t x)⁻¹) * ∑ i, ut i t x / θ x) +
      ∫ x in Ω, θ x ^ 2 * fderiv ℝ (fun y : Fin N → ℝ ↦ Dockery.sEntropy k (θ x / mp) y)
        (fun i ↦ u i t x / θ x) (fun i ↦ ut i t x / θ x) with hℋ'
  have hHd : ∀ t ≥ (1 : ℝ), HasDerivAt ℋ (ℋ' t) t := fun t ht ↦
    (hasDerivAt_entropyMu hΩo hΩb hθc hθpos c₀ mp hucont hut hρ hderiv
      (by linarith)).add
    (hasDerivAt_entropyPsi hE3 hk.zero hk.pos hΩo hΩb hθc hθpos hmp hucont hut hu_pos hderiv
      (by linarith))
  have hHlow : ∀ t ≥ (1 : ℝ), 0 ≤ ℋ t := fun t ht ↦
    add_nonneg (entropyMu_nonneg hΩo (fun x hx ↦ hθpos x (subset_closure hx)) hc₀pos.le hmp.le
      fun x hx ↦ hρ t (by linarith) x (subset_closure hx))
      (entropyPsi_nonneg hΩo (fun x hx ↦ hθpos x (subset_closure hx)) hmp hk.nonneg
        fun i x hx ↦ hu_nonneg i t (by linarith) x (subset_closure hx))
  -- the dissipation inequality at every time `t ≥ 1`
  have hdis : ∀ t ≥ (1 : ℝ), ∃ D : EuclideanSpace ℝ (Fin n) → ℝ, IntegrableOn D Ω ∧
      (∀ x ∈ Ω, θ x ^ 2 * (rhoMap θ (fun i ↦ u i t) x - 1) ^ 2 +
        θ x ^ 2 * qLow k (θ x / mp) Internal.ALG6.cZero (fun i ↦ u i t x / θ x)
          (gradV θ (fun i ↦ u i t) x) ((θ x)⁻¹ • ∇ θ x) ≤ D x) ∧
      min (Internal.ALG6.cZero * mp * cOneSix) (d i₀) * ∫ x in Ω, D x ≤ -ℋ' t := by
    intro t ht
    have htpos : (0 : ℝ) < t := by linarith
    have hDw : ∀ i, ∃ Dw : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ,
        ContinuousOn Dw (closure Ω) ∧ EqOn Dw (fderiv ℝ (u i t)) Ω ∧
        ∀ x ∈ frontier Ω, Dw x (inwardUnitNormal Ω x) = 0 := by
      intro i
      obtain ⟨Dz, hDzc, hDzeq, hDzb⟩ := (hu i).2.2.2.1
      refine ⟨Dz t, hDzc.comp (f := fun x ↦ (t, x)) (Continuous.continuousOn (by fun_prop))
        (fun x hx ↦ ⟨htpos, hx⟩), hDzeq t htpos, fun x hx ↦ ?_⟩
      have := hDzb t htpos x hx
      rwa [map_neg, neg_eq_zero] at this
    exact dissipation_lower_boundQ hE1 hL hpc hk hα₀ hα₁ hΩ hmc (hd_pos i₀) hθ hmp hβ hr hdd
      (w := fun i ↦ u i t) (wt := fun i ↦ ut i t) (fun i ↦ (hu i).2.2.1.2.1 t htpos)
      (fun i ↦ continuousOn_slice_of_continuousOn_prod (hu i).1 (mem_Ici.2 htpos.le))
      (fun i x hx ↦ hu_pos i t htpos x hx) hDw
      (fun i ↦ continuousOn_slice_of_continuousOn_prod (hut i) htpos)
      (fun i x hx ↦ by rw [← (hderiv i t htpos x hx).deriv]; exact (hu i).2.2.2.2 t htpos x hx)
  choose! D hDI hDdom hDdiss using hdis
  have hKd : 0 < min (Internal.ALG6.cZero * mp * cOneSix) (d i₀) :=
    lt_min (by have := cOneSix_pos; positivity) (hd_pos i₀)
  refine exclusionLimit_twoQ hA3 hn hα₀ hα₁ hΩ hΩc hm hm_nc hN hd_pos hu₀_cont hu₀_nonneg hu
    hu_nonneg hu_bdd hu_pos hθ hk hmp one_pos hKd hHd hHlow hDI (fun t ht x hx ↦ ?_) hDdiss
  have htpos : (0 : ℝ) < t := by linarith
  have hx' := subset_closure hx
  have hθx := hθpos x hx'
  have h1 := hDdom t ht x hx
  have h2 := phiTwo_leQ hk (mp := mp)
    (p := (θ x, ∇ θ x, fun i ↦ u i t x, fun i ↦ ∇ (u i t) x))
    (fun i ↦ div_pos (hu_pos i t htpos x hx') hθx) (hβ x hx').1 (hβ x hx').2
  have h3 : (∑ j, u j t x - θ x) ^ 2 = θ x ^ 2 * (rhoMap θ (fun i ↦ u i t) x - 1) ^ 2 := by
    simp only [rhoMap, ← sum_div]
    field_simp
  rw [h3]
  exact (add_le_add_right h2 _).trans h1

end Dockery.Proof
