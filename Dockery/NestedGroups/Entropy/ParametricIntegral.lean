/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Time derivatives of spatial integrals and integrability in time

Two analytic steps of the nested-group argument: the entropy `ℰ(t) = ∫_Ω (S − ∑ᵢ fᵢ log Uᵢ)` is
differentiated under the integral sign, and the lower bound on `ℰ` makes both `∫_Ω (S − θ)²` and
`∫_Ω P|h|²` integrable in time after any positive time (joint paper (3.4.2)).

* `continuousOn_setIntegral_of_continuousOn_prod`: `t ↦ ∫_Ω G(t, ·)` is continuous on an open
  time set `I` when `G` is jointly continuous on `I × Ω̄` (`Ω` bounded, open).
* `hasDerivAt_setIntegral_of_continuousOn_prod`: `∂ₜ ∫_Ω G = ∫_Ω ∂ₜG` when `∂ₜG` is jointly
  continuous on `I × Ω̄` and `G(t, ·)` is continuous on `Ω̄`.
* `integrableOn_Ioi_of_hasDerivAt_le`: if `ℰ' ≤ −g` on `[c, ∞)`, `g ≥ 0` is continuous and `ℰ`
  is bounded below, then `g` is integrable on `(c, ∞)`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, (3.1.11) and
  proof of Proposition 3.4.1.
-/

public section

namespace Dockery.Proof

open Set Filter Topology MeasureTheory

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- A function jointly continuous on `K × Ω̄` (`K` compact, `Ω` bounded) is bounded there. -/
theorem exists_bound_of_continuousOn_prod {Ω : Set E} (hΩb : Bornology.IsBounded Ω)
    {K : Set ℝ} (hK : IsCompact K) {G : ℝ → E → ℝ}
    (hG : ContinuousOn (fun q : ℝ × E ↦ G q.1 q.2) (K ×ˢ closure Ω)) :
    ∃ C, ∀ t ∈ K, ∀ x ∈ closure Ω, ‖G t x‖ ≤ C := by
  obtain ⟨C, hC⟩ := (hK.prod hΩb.isCompact_closure).exists_bound_of_continuousOn hG
  exact ⟨C, fun t ht x hx ↦ hC (t, x) ⟨ht, hx⟩⟩

/-- A function continuous on `Ω̄` (`Ω` bounded, open) is integrable on `Ω`. -/
theorem integrableOn_of_continuousOn_closure {Ω : Set E} (hΩb : Bornology.IsBounded Ω)
    {g : E → ℝ} (hg : ContinuousOn g (closure Ω)) : IntegrableOn g Ω :=
  (hg.integrableOn_compact hΩb.isCompact_closure).mono_set subset_closure

/-- A slice of a function jointly continuous on `I × Ω̄` is continuous on `Ω̄`. -/
theorem continuousOn_slice_of_continuousOn_prod {Ω : Set E} {I : Set ℝ} {G : ℝ → E → ℝ}
    (hG : ContinuousOn (fun q : ℝ × E ↦ G q.1 q.2) (I ×ˢ closure Ω)) {t : ℝ} (ht : t ∈ I) :
    ContinuousOn (G t) (closure Ω) :=
  ContinuousOn.comp (f := fun x : E ↦ (t, x)) hG
    (continuous_const.prodMk continuous_id).continuousOn (fun _ hx ↦ ⟨ht, hx⟩)

/-- Joint continuity on `I × Ω̄` gives, for `x ∈ Ω` and `t₀ ∈ I` (`I` open), continuity of
`t ↦ G t x` at `t₀`. -/
theorem continuousAt_of_continuousOn_prod {Ω : Set E} {I : Set ℝ} (hI : IsOpen I)
    {G : ℝ → E → ℝ} (hG : ContinuousOn (fun q : ℝ × E ↦ G q.1 q.2) (I ×ˢ closure Ω))
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) {x : E} (hx : x ∈ closure Ω) :
    ContinuousAt (fun t ↦ G t x) t₀ := by
  have hf : ContinuousWithinAt (fun t : ℝ ↦ (t, x)) I t₀ :=
    (continuous_id.prodMk continuous_const).continuousWithinAt
  have h1 : ContinuousWithinAt (fun t ↦ G t x) I t₀ :=
    ContinuousWithinAt.comp (f := fun t : ℝ ↦ (t, x)) (hG (t₀, x) ⟨ht₀, hx⟩) hf
      (fun t ht ↦ ⟨ht, hx⟩)
  exact h1.continuousAt (hI.mem_nhds ht₀)

/-- **Continuity in time of a spatial integral.** -/
theorem continuousOn_setIntegral_of_continuousOn_prod {Ω : Set E} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {I : Set ℝ} (hI : IsOpen I) {G : ℝ → E → ℝ}
    (hG : ContinuousOn (fun q : ℝ × E ↦ G q.1 q.2) (I ×ˢ closure Ω)) :
    ContinuousOn (fun t ↦ ∫ x in Ω, G t x) I := by
  intro t₀ ht₀
  refine ContinuousAt.continuousWithinAt ?_
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hI t₀ ht₀
  have hKI : Metric.closedBall t₀ (ε / 2) ⊆ I :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  obtain ⟨C, hC⟩ := exists_bound_of_continuousOn_prod hΩb (isCompact_closedBall t₀ (ε / 2))
    (hG.mono (prod_mono hKI subset_rfl))
  have hnhds : Metric.closedBall t₀ (ε / 2) ∈ 𝓝 t₀ := Metric.closedBall_mem_nhds _ (by linarith)
  have hfin : volume Ω < ⊤ := hΩb.measure_lt_top
  refine continuousAt_of_dominated (bound := fun _ ↦ C) ?_ ?_ ?_ ?_
  · filter_upwards [hnhds] with t ht
    exact ((continuousOn_slice_of_continuousOn_prod hG (hKI ht)).mono
      subset_closure).aestronglyMeasurable hΩo.measurableSet
  · filter_upwards [hnhds] with t ht
    exact (ae_restrict_iff' hΩo.measurableSet).2 (Eventually.of_forall fun x hx ↦
      hC t ht x (subset_closure hx))
  · exact integrableOn_const hfin.ne
  · exact (ae_restrict_iff' hΩo.measurableSet).2 (Eventually.of_forall fun x hx ↦
      continuousAt_of_continuousOn_prod hI hG ht₀ (subset_closure hx))

/-- **Differentiation of a spatial integral in time.** If `G(t, ·)` is continuous on `Ω̄` for
`t ∈ I` (`I` open), `∂ₜG = Gt` on `I × Ω`, and `Gt` is jointly continuous on `I × Ω̄`, then
`∂ₜ ∫_Ω G(t, ·) = ∫_Ω Gt(t, ·)` on `I`. -/
theorem hasDerivAt_setIntegral_of_continuousOn_prod {Ω : Set E} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {I : Set ℝ} (hI : IsOpen I) {G Gt : ℝ → E → ℝ}
    (hG : ∀ t ∈ I, ContinuousOn (G t) (closure Ω))
    (hGt : ContinuousOn (fun q : ℝ × E ↦ Gt q.1 q.2) (I ×ˢ closure Ω))
    (hderiv : ∀ t ∈ I, ∀ x ∈ Ω, HasDerivAt (fun s ↦ G s x) (Gt t x) t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) :
    HasDerivAt (fun t ↦ ∫ x in Ω, G t x) (∫ x in Ω, Gt t₀ x) t₀ := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hI t₀ ht₀
  have hKI : Metric.closedBall t₀ (ε / 2) ⊆ I :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  obtain ⟨C, hC⟩ := exists_bound_of_continuousOn_prod hΩb (isCompact_closedBall t₀ (ε / 2))
    (hGt.mono (prod_mono hKI subset_rfl))
  have hnhds : Metric.closedBall t₀ (ε / 2) ∈ 𝓝 t₀ := Metric.closedBall_mem_nhds _ (by linarith)
  have hfin : volume Ω < ⊤ := hΩb.measure_lt_top
  have hGt₀ : ContinuousOn (Gt t₀) (closure Ω) :=
    continuousOn_slice_of_continuousOn_prod hGt ht₀
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ ↦ C) hnhds ?_ ?_ ?_
    ?_ ?_ ?_).2
  · filter_upwards [hnhds] with t ht
    exact ((hG t (hKI ht)).mono subset_closure).aestronglyMeasurable hΩo.measurableSet
  · exact integrableOn_of_continuousOn_closure hΩb (hG t₀ ht₀)
  · exact (hGt₀.mono subset_closure).aestronglyMeasurable hΩo.measurableSet
  · exact (ae_restrict_iff' hΩo.measurableSet).2 (Eventually.of_forall fun x hx t ht ↦
      hC t ht x (subset_closure hx))
  · exact integrableOn_const hfin.ne
  · exact (ae_restrict_iff' hΩo.measurableSet).2 (Eventually.of_forall fun x hx t ht ↦
      hderiv t (hKI ht) x hx)

/-- **Integrability in time from a dissipation inequality** (joint paper (3.4.2)). If `ℰ` has
derivative `ℰ'` on `[c, ∞)`, is bounded below there, and `0 ≤ g ≤ −ℰ'` with `g` continuous on
`[c, ∞)`, then `g` is integrable on `(c, ∞)`. -/
theorem integrableOn_Ioi_of_hasDerivAt_le {ℰ ℰ' g : ℝ → ℝ} {c B : ℝ}
    (hderiv : ∀ t ∈ Ici c, HasDerivAt ℰ (ℰ' t) t) (hlow : ∀ t ∈ Ici c, B ≤ ℰ t)
    (hg_cont : ContinuousOn g (Ici c)) (hg_nonneg : ∀ t ∈ Ici c, 0 ≤ g t)
    (hle : ∀ t ∈ Ici c, g t ≤ -ℰ' t) : IntegrableOn g (Ioi c) := by
  -- on `[c, T]` the function `ℰ t + ∫_c^t g` is antitone
  have hbound : ∀ T, c ≤ T → ∫ s in c..T, g s ≤ ℰ c - B := by
    intro T hcT
    have hgi : IntervalIntegrable g volume c T :=
      (hg_cont.mono (by rw [uIcc_of_le hcT]; exact Icc_subset_Ici_self)).intervalIntegrable
    have hcont : ContinuousOn (fun t ↦ ℰ t + ∫ s in c..t, g s) (Icc c T) := by
      refine ContinuousOn.add (fun t ht ↦ (hderiv t ht.1).continuousAt.continuousWithinAt) ?_
      have := intervalIntegral.continuousOn_primitive_interval' hgi
        (left_mem_uIcc : c ∈ uIcc c T)
      rwa [uIcc_of_le hcT] at this
    have hd : ∀ t ∈ Ioo c T, HasDerivAt (fun t ↦ ℰ t + ∫ s in c..t, g s) (ℰ' t + g t) t := by
      intro t ht
      have hgt : IntervalIntegrable g volume c t :=
        (hg_cont.mono (by rw [uIcc_of_le ht.1.le]; exact Icc_subset_Ici_self)).intervalIntegrable
      have hopen : IsOpen (Ioi c) := isOpen_Ioi
      have hgo : ContinuousOn g (Ioi c) := hg_cont.mono Ioi_subset_Ici_self
      exact (hderiv t (mem_Ici.2 ht.1.le)).add (intervalIntegral.integral_hasDerivAt_right hgt
        (hgo.stronglyMeasurableAtFilter hopen t ht.1)
        (hgo.continuousAt (hopen.mem_nhds ht.1)))
    have hanti : AntitoneOn (fun t ↦ ℰ t + ∫ s in c..t, g s) (Icc c T) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc c T) hcont ?_ ?_
      · rw [interior_Icc]
        exact fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro t ht
        rw [(hd t ht).deriv]
        linarith [hle t (mem_Ici.2 ht.1.le)]
    have h := hanti ⟨le_rfl, hcT⟩ ⟨hcT, le_rfl⟩ hcT
    simp only [intervalIntegral.integral_same, add_zero] at h
    linarith [hlow T (mem_Ici.2 hcT)]
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (ℰ c - B) c (b := id) ?_
    tendsto_id ?_
  · intro T
    dsimp only [id]
    rcases le_or_gt c T with hcT | hcT
    · exact ((hg_cont.mono Icc_subset_Ici_self).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    · rw [Ioc_eq_empty (not_lt.2 hcT.le)]
      exact integrableOn_empty
  · filter_upwards [eventually_ge_atTop c] with T hcT
    dsimp only [id]
    refine le_trans (le_of_eq ?_) (hbound T hcT)
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hcT] at hs
    exact Real.norm_of_nonneg (hg_nonneg s hs.1)

end Dockery.Proof
