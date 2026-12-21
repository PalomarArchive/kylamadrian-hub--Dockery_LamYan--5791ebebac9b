/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Mixture.Entropy.ParamSmooth
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# `C²` regularity of an integral `∫₀^∞ H(y(s), q) ds` with derivatives under the integral

Let `H : Y → E → ℝ` be `C⁴` on `Y × S` (`S ⊆ E` open, `Y`, `E` proper), with `H(0, ·) = 0`, and
let `y : ℝ → Y` be continuous with `‖y(s)‖ ≤ 1` for `s > 0` and `‖y(·)‖` integrable on
`(0, ∞)`. Then `Ψ(q) = ∫₀^∞ H(y(s), q) ds` is `C²` on `S`, and for `j ≤ 2` its `j`-th
derivative is the integral of the `j`-th `q`-derivative of the integrand, which is integrable.

The domination is `‖D_q^j H(y, q)‖ ≤ L ‖y‖` (`exists_norm_le_mul_norm`), locally uniformly in
`q`; in the application `y(s)` collects the factors `e^{−s kᵢ/2}`, `i ≠ i₀`, so this is the
exponential decay in `s` (joint paper, Lemma 4.1.2).

## Main statements

* `Dockery.Internal.EIN.hasFDerivAt_param`: differentiation under the integral, `j ≤ 2`.
* `Dockery.Internal.EIN.param_integral_contDiffOn`: the `C²` statement with the exchange.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §4.1 (Lemma 4.1.2), Appendix C (`Ψᵢ`, `Ψᵢⱼ`,
  `∂_yΨⱼ` in (C.2)–(C.3)).
-/

public section

namespace Dockery.Internal.EIN

open Set Filter Topology Metric MeasureTheory

variable {Y E : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [ProperSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  {H : Y → E → ℝ} {S : Set E} {y : ℝ → Y}

omit [ProperSpace E] in
/-- Local domination of the `q`-derivatives of order `j ≤ 3` by `L ‖y‖`. -/
theorem exists_param_bound (hS : IsOpen S)
    (hH : ContDiffOn ℝ 4 (Function.uncurry H) (univ ×ˢ S)) (h0 : ∀ q, H 0 q = 0) {j : ℕ}
    (hj : j ≤ 3) {K : Set E} (hK : IsCompact K) (hKS : K ⊆ S) :
    ∃ L, ∀ z ∈ closedBall (0 : Y) 1, ∀ q ∈ K, ‖iteratedFDeriv ℝ j (H z) q‖ ≤ L * ‖z‖ :=
  exists_norm_le_mul_norm (P := fun x : Y × E ↦ iteratedFDeriv ℝ j (H x.1) x.2) hS
    (contDiffOn_iteratedFDeriv_param hS j 1 (hH.of_le (by norm_cast; omega)))
    (fun q _ ↦ by simp [show H 0 = fun _ ↦ 0 from funext h0]) hK hKS

omit [ProperSpace Y] [ProperSpace E] in
/-- Continuity in `s` of the `q`-derivatives of the integrand. -/
theorem continuous_param (hS : IsOpen S)
    (hH : ContDiffOn ℝ 4 (Function.uncurry H) (univ ×ˢ S)) (hy : Continuous y) {j : ℕ}
    (hj : j ≤ 4) {q : E} (hq : q ∈ S) :
    Continuous fun s ↦ iteratedFDeriv ℝ j (H (y s)) q :=
  (contDiffOn_iteratedFDeriv_param hS j 0 (hH.of_le (by norm_cast; omega))).continuousOn
    |>.comp_continuous (hy.prodMk continuous_const) fun _ ↦ ⟨trivial, hq⟩

omit [ProperSpace E] in
/-- Integrability on `(0, ∞)` of the `q`-derivatives of the integrand. -/
theorem integrable_param (hS : IsOpen S)
    (hH : ContDiffOn ℝ 4 (Function.uncurry H) (univ ×ˢ S)) (h0 : ∀ q, H 0 q = 0)
    (hy : Continuous y) (hy1 : ∀ s > 0, ‖y s‖ ≤ 1)
    (hyi : IntegrableOn (fun s ↦ ‖y s‖) (Ioi 0)) {j : ℕ} (hj : j ≤ 3) {q : E} (hq : q ∈ S) :
    Integrable (fun s ↦ iteratedFDeriv ℝ j (H (y s)) q) (volume.restrict (Ioi 0)) := by
  obtain ⟨L, hL⟩ := exists_param_bound hS hH h0 hj (isCompact_singleton (x := q))
    (singleton_subset_iff.2 hq)
  refine (hyi.const_mul L).mono'
    (continuous_param hS hH hy (by omega) hq).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  exact hL _ (mem_closedBall_zero_iff.2 (hy1 s hs)) q rfl

/-- Differentiation under the integral of the `j`-th `q`-derivative, `j ≤ 2`. -/
theorem hasFDerivAt_param (hS : IsOpen S)
    (hH : ContDiffOn ℝ 4 (Function.uncurry H) (univ ×ˢ S)) (h0 : ∀ q, H 0 q = 0)
    (hy : Continuous y) (hy1 : ∀ s > 0, ‖y s‖ ≤ 1)
    (hyi : IntegrableOn (fun s ↦ ‖y s‖) (Ioi 0)) {j : ℕ} (hj : j ≤ 2) {q₀ : E} (hq₀ : q₀ ∈ S) :
    HasFDerivAt (fun q ↦ ∫ s in Ioi 0, iteratedFDeriv ℝ j (H (y s)) q)
      (∫ s in Ioi 0, fderiv ℝ (iteratedFDeriv ℝ j (H (y s))) q₀) q₀ := by
  obtain ⟨r, hr, hrS⟩ := Metric.isOpen_iff.1 hS q₀ hq₀
  have hKS : closedBall q₀ (r / 2) ⊆ S :=
    (closedBall_subset_ball (half_lt_self hr)).trans hrS
  obtain ⟨L, hL⟩ := exists_param_bound (j := j + 1) hS hH h0 (by omega : j + 1 ≤ 3)
    (isCompact_closedBall q₀ (r / 2)) hKS
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (s := ball q₀ (r / 2))
    (F := fun q s ↦ iteratedFDeriv ℝ j (H (y s)) q)
    (F' := fun q s ↦ fderiv ℝ (iteratedFDeriv ℝ j (H (y s))) q)
    (bound := fun s ↦ L * ‖y s‖) (ball_mem_nhds q₀ (half_pos hr)) ?_
    (integrable_param (j := j) hS hH h0 hy hy1 hyi (by omega) hq₀) ?_ ?_ (hyi.const_mul L) ?_
  · filter_upwards [hS.mem_nhds hq₀] with q hq
    exact (continuous_param (j := j) hS hH hy (by omega) hq).aestronglyMeasurable
  · have h : (fun s ↦ fderiv ℝ (iteratedFDeriv ℝ j (H (y s))) q₀) = fun s ↦
        continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ E) ℝ
          (iteratedFDeriv ℝ (j + 1) (H (y s)) q₀) := by
      funext s
      rw [fderiv_iteratedFDeriv]
      rfl
    rw [h]
    exact ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ E) ℝ).continuous.comp
      (continuous_param hS hH hy (j := j + 1) (by omega) hq₀)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs q hq
    rw [norm_fderiv_iteratedFDeriv]
    exact hL _ (mem_closedBall_zero_iff.2 (hy1 s hs)) q (ball_subset_closedBall hq)
  · refine ae_of_all _ fun s q hq ↦ ?_
    have hqS : q ∈ S := hKS (ball_subset_closedBall hq)
    have hc : ContDiffAt ℝ 4 (H (y s)) q :=
      (hH.contDiffAt ((isOpen_univ.prod hS).mem_nhds ⟨trivial, hqS⟩)).comp q
        (contDiffAt_const.prodMk contDiffAt_id)
    exact ((hc.iteratedFDeriv_right (m := 1) (i := j) (by norm_cast; omega)).differentiableAt
      one_ne_zero).hasFDerivAt

/-- `Ψ(q) = ∫₀^∞ H(y(s), q) ds` is `C²` on `S`, and its derivatives of order `j ≤ 2` are the
integrals of the (integrable) `q`-derivatives of the integrand. -/
theorem param_integral_contDiffOn (hS : IsOpen S)
    (hH : ContDiffOn ℝ 4 (Function.uncurry H) (univ ×ˢ S)) (h0 : ∀ q, H 0 q = 0)
    (hy : Continuous y) (hy1 : ∀ s > 0, ‖y s‖ ≤ 1)
    (hyi : IntegrableOn (fun s ↦ ‖y s‖) (Ioi 0)) :
    ContDiffOn ℝ 2 (fun q ↦ ∫ s in Ioi 0, H (y s) q) S ∧
    ∀ q ∈ S, ∀ j ≤ 2,
      Integrable (fun s ↦ iteratedFDeriv ℝ j (H (y s)) q) (volume.restrict (Ioi 0)) ∧
      iteratedFDeriv ℝ j (fun q ↦ ∫ s in Ioi 0, H (y s) q) q =
        ∫ s in Ioi 0, iteratedFDeriv ℝ j (H (y s)) q := by
  set Ψ := fun q ↦ ∫ s in Ioi 0, H (y s) q with hΨ
  have key : ∀ j ≤ 2, ∀ q ∈ S,
      iteratedFDeriv ℝ j Ψ q = ∫ s in Ioi 0, iteratedFDeriv ℝ j (H (y s)) q := by
    intro j
    induction j with
    | zero =>
      intro _ q _
      simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, hΨ]
      exact ((continuousMultilinearCurryFin0 ℝ E ℝ).symm.toContinuousLinearEquiv.integral_comp_comm
        _).symm
    | succ j ih =>
      intro hj q hq
      have hev : iteratedFDeriv ℝ j Ψ =ᶠ[𝓝 q]
          fun q ↦ ∫ s in Ioi 0, iteratedFDeriv ℝ j (H (y s)) q :=
        Filter.eventually_of_mem (hS.mem_nhds hq) fun q' hq' ↦ ih (by omega) q' hq'
      simp_rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
      rw [hev.fderiv_eq, (hasFDerivAt_param hS hH h0 hy hy1 hyi (by omega) hq).fderiv]
      exact (ContinuousLinearEquiv.integral_comp_comm (𝕜 := ℝ)
        (E := E →L[ℝ] E [×j]→L[ℝ] ℝ) (F := E [×(j + 1)]→L[ℝ] ℝ)
        (μ := volume.restrict (Ioi (0 : ℝ)))
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ E)
          ℝ).symm.toContinuousLinearEquiv _).symm
  have hdiff : ∀ m : ℕ, m ≤ 2 → DifferentiableOn ℝ (iteratedFDerivWithin ℝ m Ψ S) S := by
    intro m hm q hq
    have hG := (hasFDerivAt_param hS hH h0 hy hy1 hyi hm hq).differentiableAt
    have heq : iteratedFDerivWithin ℝ m Ψ S =ᶠ[𝓝 q]
        fun q ↦ ∫ s in Ioi 0, iteratedFDeriv ℝ m (H (y s)) q :=
      Filter.eventually_of_mem (hS.mem_nhds hq) fun q' hq' ↦
        (iteratedFDerivWithin_of_isOpen m hS hq').trans (key m hm q' hq')
    exact (heq.differentiableAt_iff.2 hG).differentiableWithinAt
  refine ⟨?_, fun q hq j hj ↦ ⟨integrable_param hS hH h0 hy hy1 hyi (by omega) hq,
    key j hj q hq⟩⟩
  exact_mod_cast contDiffOn_of_differentiableOn (n := 2) fun m hm ↦ hdiff m (by exact_mod_cast hm)

end Dockery.Internal.EIN
