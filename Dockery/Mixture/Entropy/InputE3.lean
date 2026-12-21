/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Mixture.Entropy.InputE1
public import Dockery.Frozen.Inputs.InputE3

/-!
# Input E3: differentiation in time of `∫_Ω w Ψ(β, v(t, ·))`

Proof of the frozen cited input `Dockery.InputE3` (joint paper, Lemma 4.3.1 and (C.3):
differentiation of `ℋ = ⟨θ² F⟩` in time under `∫_Ω ∫₀^∞`).

Route. By E1 (`inputE1_holds`), `Ψ` is `C²`, hence `C¹`, on the open set
`(0, ∞) × (0, ∞)ᴺ`, and `D_vΨ(β, v)[z] = DΨ(β, v)(0, z)`. On the compact set
`[t/2, 3t/2] × Ω̄` the map `(τ, x) ↦ w(x) DΨ(β(x), v(τ, x))(0, ∂_τ v(τ, x))` is continuous,
hence bounded; `Ω` has finite measure. Mathlib's
`hasDerivAt_integral_of_dominated_loc_of_deriv_le` gives the claim.

## Main statements

* `Dockery.Internal.EIN.inputE3_holds : Dockery.InputE3`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, Lemma 4.1.2, Lemma 4.3.1, Appendix C ((C.3)).
-/

public section

namespace Dockery.Internal.EIN

open Set Filter Topology Metric MeasureTheory

/-- **Input E3** (joint paper, Lemma 4.3.1): for `t > 0`,
`d/dt ∫_Ω w Ψ(β, v(t, ·)) = ∫_Ω w ∂_vΨ(β, v(t, ·))[∂_t v(t, ·)]`. -/
theorem inputE3_holds : Dockery.InputE3 := by
  intro n N k i₀ hk0 hpos Ω hΩo hΩb β w hβc hβpos hwc v vt hvc hvtc hvpos hvder t ht
  set S : Set (ℝ × (Fin N → ℝ)) := Ioi 0 ×ˢ {v | ∀ i, 0 < v i} with hSdef
  have hS : IsOpen S := by
    refine isOpen_Ioi.prod ?_
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i)
  set Φ := fun q : ℝ × (Fin N → ℝ) ↦ sEntropy k q.1 q.2 with hΦ
  have hC2 : ContDiffOn ℝ 2 Φ S := (inputE1_holds k i₀ hk0 hpos).1
  have hdiff : ∀ q ∈ S, DifferentiableAt ℝ Φ q := fun q hq ↦
    (hC2.contDiffAt (hS.mem_nhds hq)).differentiableAt (by norm_num)
  have hDc : ContinuousOn (fderiv ℝ Φ) S := hC2.continuousOn_fderiv_of_isOpen hS (by norm_num)
  have hpart : ∀ b y, (b, y) ∈ S → HasFDerivAt (fun y' ↦ sEntropy k b y')
      ((fderiv ℝ Φ (b, y)).comp (ContinuousLinearMap.inr ℝ ℝ (Fin N → ℝ))) y :=
    fun b y h ↦ (hdiff (b, y) h).hasFDerivAt.comp y (hasFDerivAt_prodMk_right b y)
  have hmem : ∀ τ > 0, ∀ x ∈ closure Ω, (β x, v τ x) ∈ S :=
    fun τ hτ x hx ↦ ⟨hβpos x hx, hvpos τ hτ x hx⟩
  have hF'eq : ∀ τ > 0, ∀ x ∈ closure Ω,
      fderiv ℝ (fun y ↦ sEntropy k (β x) y) (v τ x) (vt τ x) =
        fderiv ℝ Φ (β x, v τ x) (0, vt τ x) := by
    intro τ hτ x hx
    rw [(hpart _ _ (hmem τ hτ x hx)).fderiv]
    rfl
  have hvτ : ∀ τ > 0, ContinuousOn (v τ) (closure Ω) := fun τ hτ ↦
    hvc.comp (continuousOn_const.prodMk continuousOn_id) fun x hx ↦ ⟨hτ, hx⟩
  have hG : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        w p.2 * fderiv ℝ Φ (β p.2, v p.1 p.2) (0, vt p.1 p.2)) (Ioi 0 ×ˢ closure Ω) := by
    refine (hwc.comp continuousOn_snd
      fun p (hp : p ∈ Ioi 0 ×ˢ closure Ω) ↦ hp.2).mul ?_
    refine ContinuousOn.clm_apply ?_ (continuousOn_const.prodMk hvtc)
    exact hDc.comp ((hβc.comp continuousOn_snd
      fun p (hp : p ∈ Ioi 0 ×ˢ closure Ω) ↦ hp.2).prodMk hvc)
      fun p hp ↦ hmem p.1 hp.1 p.2 hp.2
  have hK : IsCompact (Icc (t / 2) (3 * t / 2) ×ˢ closure Ω) :=
    isCompact_Icc.prod hΩb.isCompact_closure
  have hKsub : Icc (t / 2) (3 * t / 2) ×ˢ closure Ω ⊆ Ioi 0 ×ˢ closure Ω :=
    fun p hp ↦ ⟨lt_of_lt_of_le (half_pos ht) hp.1.1, hp.2⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hG.mono hKsub)
  have hball : ∀ τ ∈ ball t (t / 2), τ ∈ Icc (t / 2) (3 * t / 2) := by
    intro τ hτ
    rw [Real.ball_eq_Ioo] at hτ
    constructor <;> linarith [hτ.1, hτ.2]
  have hball0 : ∀ τ ∈ ball t (t / 2), 0 < τ :=
    fun τ hτ ↦ lt_of_lt_of_le (half_pos ht) (hball τ hτ).1
  have hFc : ∀ τ > 0, ContinuousOn (fun x ↦ w x * sEntropy k (β x) (v τ x)) (closure Ω) :=
    fun τ hτ ↦ hwc.mul (hC2.continuousOn.comp (hβc.prodMk (hvτ τ hτ))
      fun x hx ↦ hmem τ hτ x hx)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict Ω)
    (F := fun τ x ↦ w x * sEntropy k (β x) (v τ x))
    (F' := fun τ x ↦ w x * fderiv ℝ (fun y ↦ sEntropy k (β x) y) (v τ x) (vt τ x))
    (bound := fun _ ↦ C) (x₀ := t) (s := ball t (t / 2)) (ball_mem_nhds t (half_pos ht))
    ?_ ?_ ?_ ?_ ?_ ?_).2
  · filter_upwards [Ioi_mem_nhds ht] with τ hτ
    exact ((hFc τ hτ).mono subset_closure).aestronglyMeasurable hΩo.measurableSet
  · exact ((hFc t ht).integrableOn_compact hΩb.isCompact_closure).mono_set subset_closure
  · refine ContinuousOn.aestronglyMeasurable ?_ hΩo.measurableSet
    refine (hG.comp (continuousOn_const.prodMk continuousOn_id)
      (fun x hx ↦ ⟨ht, subset_closure hx⟩) : ContinuousOn _ Ω).congr fun x hx ↦ ?_
    rw [hF'eq t ht x (subset_closure hx)]
    rfl
  · filter_upwards [ae_restrict_mem hΩo.measurableSet] with x hx τ hτ
    rw [hF'eq τ (hball0 τ hτ) x (subset_closure hx)]
    exact hC (τ, x) ⟨hball τ hτ, subset_closure hx⟩
  · exact integrableOn_const hΩb.measure_lt_top.ne
  · filter_upwards [ae_restrict_mem hΩo.measurableSet] with x hx τ hτ
    have hτ0 := hball0 τ hτ
    exact (((hpart _ _ (hmem τ hτ0 x (subset_closure hx))).differentiableAt.hasFDerivAt
      ).comp_hasDerivAt τ (hvder τ hτ0 x hx)).const_mul (w x)

end Dockery.Internal.EIN
