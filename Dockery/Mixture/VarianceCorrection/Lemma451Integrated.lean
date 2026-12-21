/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Mixture.VarianceCorrection.Lemma451Pointwise
public import Dockery.Mixture.VarianceCorrection.Integrated
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Lemma 4.5.1, integrated over `σ`

For the tilted family at one spatial point (positive masses, rates `0 ≤ ρᵢ ≤ q = 199/10`, a
zero rate, a positive rate, every nonzero rate `≥ κ > 0`), `1/2 ≤ β ≤ 1` and a correction `p`
satisfying `CorrHyp` (the bounds of Lemma 4.6.1 and (4.5.9)), the integrand `Λ · i58` and
`|∂_σ Y|²` are integrable on `(0, ∞)` and

`(∫₀^∞ |∂_σ Y|² dσ) / 2400000 ≤ ∫₀^∞ Λ · i58 dσ`,

i.e. (4.5.1) with `c* = 1/2400000` (the exact-derivative term of (4.3.3) contributes
`-G(0) ≥ 0`, as `w > 0`). The proof integrates `lemma451_pointwise` and uses `G(0) ≤ 0` and
`G(∞) = 0` (`w ≤ 4180`, Conclusion of the proof of Lemma 4.5.1).

## Main statements

* `Dockery.Internal.MIX.wMix_mem`: `0 < w ≤ 4180`.
* `Dockery.Internal.MIX.lemma451_integrated`: (4.5.1).

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §4.5 (Lemma 4.5.1, (4.5.1), Conclusion).
-/

public section

namespace Dockery.Internal.MIX

open Finset Real Filter Set MeasureTheory Topology Asymptotics Dockery.Internal.ALG2
  Dockery.Internal.ALG3 Dockery.Internal.ALG7 Dockery.Proof
open scoped RealInnerProductSpace

variable {ι : Type*} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `1 ≤ Λ ≤ 21.9` and `0 ≤ χ ≤ M`, `χ ≤ 1` for `1/2 ≤ β ≤ 1`, `0 ≤ M ≤ q`. -/
theorem lOf_xOf_bounds_q {β M : ℝ} (hβ₀ : 1 / 2 ≤ β) (hβ₁ : β ≤ 1) (hM0 : 0 ≤ M)
    (hMq : M ≤ qMix) :
    1 ≤ lOf β M ∧ lOf β M ≤ 219 / 10 ∧ 0 ≤ xOf β M ∧ xOf β M ≤ M ∧ xOf β M ≤ 1 := by
  have hβ0 : 0 < β := by linarith
  have hi1 : 1 ≤ β⁻¹ := by rw [le_inv_comm₀ one_pos hβ0]; simpa using hβ₁
  have hi2 : β⁻¹ ≤ 2 := by rw [inv_le_comm₀ hβ0 (by norm_num)]; linarith
  have hl1 : 1 ≤ lOf β M := by simp only [lOf]; linarith
  refine ⟨hl1, by simp only [lOf]; unfold qMix at hMq; linarith, div_nonneg hM0 (by linarith),
    ?_, ?_⟩
  · rw [xOf, div_le_iff₀ (by linarith)]
    nlinarith
  · rw [xOf, div_le_one (by linarith), lOf]
    linarith

/-- The weight of Lemma 4.5.1 satisfies `0 < w ≤ 4180` (Conclusion of its proof). -/
theorem wMix_mem {p p' : ℝ → ℝ → ℝ} (hp : CorrHyp p p') {S : Finset ι} {k v : ι → ℝ} {β : ℝ}
    (s : ℝ) (hv : ∀ i ∈ S, 0 < v i) (hk0 : ∀ i ∈ S, 0 ≤ k i) (hkq : ∀ i ∈ S, k i ≤ qMix)
    (hi₀ : ∃ i ∈ S, k i = 0) (hi₁ : ∃ i ∈ S, 0 < k i) (hβ₀ : 1 / 2 ≤ β) (hβ₁ : β ≤ 1) :
    0 < wMix p β (tiltMean S k v s) (tiltK S k v s) ∧
      wMix p β (tiltMean S k v s) (tiltK S k v s) ≤ 4180 := by
  obtain ⟨-, -, hx0, -, hA0, hA1, hAm⟩ :=
    tilt_point_bounds s hv hk0 hkq hi₀ hi₁ hβ₀ (k := k) (v := v)
  have hβ0 : 0 < β := by linarith
  obtain ⟨-, -, -, -, h4⟩ := hp.bound _ β hβ₀ hβ₁ hx0.le (le_chiMax_of hβ0 hAm.le)
  have hD := weight_ge hβ₀ hβ₁ hAm hA0 hA1 h4
  have hDpos : 0 < 1 + p (xOf β (tiltMean S k v s)) β * (1 - xOf β (tiltMean S k v s)) *
      aCoef β (tiltMean S k v s) (tiltK S k v s) := by linarith
  refine ⟨inv_pos.mpr hDpos, ?_⟩
  unfold wMix
  rw [inv_le_comm₀ hDpos (by norm_num)]
  linarith

/-- Integrability on `(0, ∞)` of `|Y_σ|²` and of `Λ · i58`, for rates in `[0, q]` (decay only;
no correction needed). -/
theorem integrable_l_i58_q {S : Finset ι} {k v : ι → ℝ} (g : ι → E) (h : E) {β κ : ℝ}
    {i₀ : ι} (hT : TiltData S k v qMix κ i₀) (hβ₀ : 1 / 2 ≤ β) (hβ₁ : β ≤ 1) :
    IntegrableOn (fun s => ‖varVec S k v s g‖ ^ 2) (Ioi 0) ∧
      IntegrableOn (fun s => lOf β (tiltMean S k v s) * i58 β (tiltMean S k v s)
        (tiltVar S k v s) (tiltVec S k v g s) (-varVec S k v s g) h) (Ioi 0) := by
  have hi₀ : ∃ i ∈ S, k i = 0 := ⟨i₀, hT.mem, hT.zero⟩
  have hκ := hT.kappa_pos
  have hβ0 : 0 < β := by linarith
  have hB := fun s => lOf_xOf_bounds_q hβ₀ hβ₁ (hT.bounds s).1.1 (hT.bounds s).1.2
  -- continuity
  have hMc := hT.continuous_tiltMean
  have hVc := hT.continuous_tiltVar
  have hYc := hT.continuous_tiltVec g
  have hvvc := hT.continuous_varVec g
  have hlc : Continuous fun s => lOf β (tiltMean S k v s) := continuous_const.add hMc
  have hl0 : ∀ s, lOf β (tiltMean S k v s) ≠ 0 := fun s => by linarith [(hB s).1]
  have hlic : Continuous fun s => (lOf β (tiltMean S k v s))⁻¹ := hlc.inv₀ hl0
  have hxc : Continuous fun s => xOf β (tiltMean S k v s) := hMc.div hlc hl0
  have hrc : Continuous fun s => rOf β (tiltMean S k v s) (tiltVar S k v s) :=
    hVc.div (hlc.pow 2) fun s => pow_ne_zero 2 (hl0 s)
  have hc58 : Continuous fun s => lOf β (tiltMean S k v s) * i58 β (tiltMean S k v s)
      (tiltVar S k v s) (tiltVec S k v g s) (-varVec S k v s g) h := by
    unfold i58
    fun_prop
  have hcY2 : Continuous fun s => ‖varVec S k v s g‖ ^ 2 :=
    (hT.continuous_varVec g).norm.pow 2
  -- decay
  have hYB : EventuallyBdd fun s => tiltVec S k v g s := hT.isBigO_tiltVec g
  have hYsD : ExpDecayAt κ fun s => -varVec S k v s g := (hT.isBigO_varVec g).neg_left
  have hlB : EventuallyBdd fun s => lOf β (tiltMean S k v s) :=
    TiltData.isBigO_one_of_le (C := 219 / 10) fun s => by
      rw [Real.norm_of_nonneg (by linarith [(hB s).1])]; exact (hB s).2.1
  have hliB : EventuallyBdd fun s => (lOf β (tiltMean S k v s))⁻¹ :=
    TiltData.isBigO_one_of_le (C := 1) fun s => by
      rw [norm_inv, Real.norm_of_nonneg (by linarith [(hB s).1])]
      exact inv_le_one_of_one_le₀ (hB s).1
  have hxB : EventuallyBdd fun s => xOf β (tiltMean S k v s) :=
    TiltData.isBigO_one_of_le (C := 1) fun s => by
      rw [Real.norm_of_nonneg (hB s).2.2.1]; exact (hB s).2.2.2.2
  have hxD : ExpDecayAt κ fun s => xOf β (tiltMean S k v s) := by
    refine IsBigO.trans ?_ hT.isBigO_tiltMean
    refine IsBigO.of_bound 1 (Eventually.of_forall fun s => ?_)
    rw [one_mul, Real.norm_of_nonneg (hB s).2.2.1, Real.norm_of_nonneg (hT.bounds s).1.1]
    exact (hB s).2.2.2.1
  have hrD : ExpDecayAt κ fun s => rOf β (tiltMean S k v s) (tiltVar S k v s) := by
    refine IsBigO.trans ?_ hT.isBigO_tiltVar
    refine IsBigO.of_bound 1 (Eventually.of_forall fun s => ?_)
    have hl1 := (hB s).1
    have hV0 := (hT.bounds s).2.1
    rw [one_mul, Real.norm_of_nonneg hV0, rOf, Real.norm_of_nonneg (by positivity)]
    exact div_le_self hV0 (one_le_pow₀ hl1)
  have hkB : EventuallyBdd fun s => 1 - (1 - β) * (1 - xOf β (tiltMean S k v s)) :=
    TiltData.isBigO_one_of_le (C := 1) fun s => by
      have := (hB s).2.2.1; have := (hB s).2.2.2.2
      rw [Real.norm_eq_abs, abs_le]; constructor <;> nlinarith
  have hzxB : EventuallyBdd fun s => 2 * (1 - β) * xOf β (tiltMean S k v s) :=
    TiltData.isBigO_one_of_le (C := 1) fun s => by
      have := (hB s).2.2.1; have := (hB s).2.2.2.2
      rw [Real.norm_eq_abs, abs_le]; constructor <;> nlinarith
  have hZD : ExpDecayAt κ fun s => (lOf β (tiltMean S k v s))⁻¹ • -varVec S k v s g :=
    EventuallyBdd.smul_dec hliB hYsD
  have hZB := hZD.eventuallyBdd hκ.le
  have hU0B : EventuallyBdd fun s => tiltVec S k v g s + (xOf β (tiltMean S k v s) / 2) • h :=
    IsBigO.add hYB (EventuallyBdd.smul (TiltData.isBigO_one_of_le (C := 1) fun s => by
      have := (hB s).2.2.1; have := (hB s).2.2.2.2
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith) (eventuallyBdd_const h))
  have hD0B : EventuallyBdd fun s => (lOf β (tiltMean S k v s))⁻¹ • -varVec S k v s g -
      (tiltVec S k v g s + xOf β (tiltMean S k v s) • h) :=
    IsBigO.sub hZB (IsBigO.add hYB (EventuallyBdd.smul hxB (eventuallyBdd_const h)))
  have t1 := EventuallyBdd.mul_dec hkB (hZD.norm_sq hZB)
  have t2 := EventuallyBdd.mul_dec hzxB (EventuallyBdd.inner_dec hU0B hZD)
  have t3 := ExpDecayAt.mul_bdd hrD hD0B.norm_sq
  have hD58 : ExpDecayAt κ fun s => lOf β (tiltMean S k v s) * i58 β (tiltMean S k v s)
      (tiltVar S k v s) (tiltVec S k v g s) (-varVec S k v s g) h := by
    refine EventuallyBdd.mul_dec hlB ?_
    unfold i58
    exact (t1.sub t2).add t3
  have hDY2 : ExpDecayAt κ fun s => ‖varVec S k v s g‖ ^ 2 :=
    ExpDecayAt.norm_sq (hT.isBigO_varVec g) (ExpDecayAt.eventuallyBdd hκ.le (hT.isBigO_varVec g))
  have hI58 := hD58.integrableOn hκ hc58.continuousOn
  have hIY := hDY2.integrableOn hκ hcY2.continuousOn
  exact ⟨hIY, hI58⟩

/-- **Lemma 4.5.1, (4.5.1)**. For the tilted family with positive masses, rates
`0 ≤ ρᵢ ≤ q = 199/10` (a zero rate at `i₀`, some positive rate, nonzero rates `≥ κ > 0`) and
`1/2 ≤ β ≤ 1`: `|Y_s|²` and `l · i58` are integrable on `(0, ∞)` and
`(∫₀^∞ |Y_σ|² dσ)/2400000 ≤ ∫₀^∞ Λ · i58 dσ` (`Y_σ = -δ_{∇v}M`, `dψ = Λ dσ`), for a
correction `p` with `CorrHyp p p'`. -/
theorem lemma451_integrated {p p' : ℝ → ℝ → ℝ} (hp : CorrHyp p p') {S : Finset ι}
    {k v : ι → ℝ} (g : ι → E) (h : E) {β κ : ℝ}
    {i₀ : ι} (hT : TiltData S k v qMix κ i₀) (hi₁ : ∃ i ∈ S, 0 < k i) (hβ₀ : 1 / 2 ≤ β)
    (hβ₁ : β ≤ 1) :
    IntegrableOn (fun s => ‖varVec S k v s g‖ ^ 2) (Ioi 0) ∧
      IntegrableOn (fun s => lOf β (tiltMean S k v s) * i58 β (tiltMean S k v s)
        (tiltVar S k v s) (tiltVec S k v g s) (-varVec S k v s g) h) (Ioi 0) ∧
      (∫ s in Ioi 0, ‖varVec S k v s g‖ ^ 2) / 2400000 ≤
        ∫ s in Ioi 0, lOf β (tiltMean S k v s) * i58 β (tiltMean S k v s)
          (tiltVar S k v s) (tiltVec S k v g s) (-varVec S k v s g) h := by
  have hi₀ : ∃ i ∈ S, k i = 0 := ⟨i₀, hT.mem, hT.zero⟩
  have hκ := hT.kappa_pos
  have hβ0 : 0 < β := by linarith
  have hB := fun s => lOf_xOf_bounds_q hβ₀ hβ₁ (hT.bounds s).1.1 (hT.bounds s).1.2
  -- continuity
  have hMc := hT.continuous_tiltMean
  have hVc := hT.continuous_tiltVar
  have hYc := hT.continuous_tiltVec g
  have hvvc := hT.continuous_varVec g
  have hlc : Continuous fun s => lOf β (tiltMean S k v s) := continuous_const.add hMc
  have hl0 : ∀ s, lOf β (tiltMean S k v s) ≠ 0 := fun s => by linarith [(hB s).1]
  have hlic : Continuous fun s => (lOf β (tiltMean S k v s))⁻¹ := hlc.inv₀ hl0
  have hxc : Continuous fun s => xOf β (tiltMean S k v s) := hMc.div hlc hl0
  have hrc : Continuous fun s => rOf β (tiltMean S k v s) (tiltVar S k v s) :=
    hVc.div (hlc.pow 2) fun s => pow_ne_zero 2 (hl0 s)
  have hc58 : Continuous fun s => lOf β (tiltMean S k v s) * i58 β (tiltMean S k v s)
      (tiltVar S k v s) (tiltVec S k v g s) (-varVec S k v s g) h := by
    unfold i58
    fun_prop
  have hcY2 : Continuous fun s => ‖varVec S k v s g‖ ^ 2 :=
    (hT.continuous_varVec g).norm.pow 2
  -- decay
  have hYB : EventuallyBdd fun s => tiltVec S k v g s := hT.isBigO_tiltVec g
  have hYsD : ExpDecayAt κ fun s => -varVec S k v s g := (hT.isBigO_varVec g).neg_left
  have hlB : EventuallyBdd fun s => lOf β (tiltMean S k v s) :=
    TiltData.isBigO_one_of_le (C := 219 / 10) fun s => by
      rw [Real.norm_of_nonneg (by linarith [(hB s).1])]; exact (hB s).2.1
  have hliB : EventuallyBdd fun s => (lOf β (tiltMean S k v s))⁻¹ :=
    TiltData.isBigO_one_of_le (C := 1) fun s => by
      rw [norm_inv, Real.norm_of_nonneg (by linarith [(hB s).1])]
      exact inv_le_one_of_one_le₀ (hB s).1
  have hxB : EventuallyBdd fun s => xOf β (tiltMean S k v s) :=
    TiltData.isBigO_one_of_le (C := 1) fun s => by
      rw [Real.norm_of_nonneg (hB s).2.2.1]; exact (hB s).2.2.2.2
  have hxD : ExpDecayAt κ fun s => xOf β (tiltMean S k v s) := by
    refine IsBigO.trans ?_ hT.isBigO_tiltMean
    refine IsBigO.of_bound 1 (Eventually.of_forall fun s => ?_)
    rw [one_mul, Real.norm_of_nonneg (hB s).2.2.1, Real.norm_of_nonneg (hT.bounds s).1.1]
    exact (hB s).2.2.2.1
  have hrD : ExpDecayAt κ fun s => rOf β (tiltMean S k v s) (tiltVar S k v s) := by
    refine IsBigO.trans ?_ hT.isBigO_tiltVar
    refine IsBigO.of_bound 1 (Eventually.of_forall fun s => ?_)
    have hl1 := (hB s).1
    have hV0 := (hT.bounds s).2.1
    rw [one_mul, Real.norm_of_nonneg hV0, rOf, Real.norm_of_nonneg (by positivity)]
    exact div_le_self hV0 (one_le_pow₀ hl1)
  have hkB : EventuallyBdd fun s => 1 - (1 - β) * (1 - xOf β (tiltMean S k v s)) :=
    TiltData.isBigO_one_of_le (C := 1) fun s => by
      have := (hB s).2.2.1; have := (hB s).2.2.2.2
      rw [Real.norm_eq_abs, abs_le]; constructor <;> nlinarith
  have hzxB : EventuallyBdd fun s => 2 * (1 - β) * xOf β (tiltMean S k v s) :=
    TiltData.isBigO_one_of_le (C := 1) fun s => by
      have := (hB s).2.2.1; have := (hB s).2.2.2.2
      rw [Real.norm_eq_abs, abs_le]; constructor <;> nlinarith
  have hwB : EventuallyBdd fun s => wMix p β (tiltMean S k v s) (tiltK S k v s) :=
    TiltData.isBigO_one_of_le (C := 4180) fun s => by
      obtain ⟨h1, h2⟩ := wMix_mem hp s hT.pos hT.nonneg hT.le_q hi₀ hi₁ hβ₀ hβ₁
      rw [Real.norm_of_nonneg h1.le]; exact h2
  have hZD : ExpDecayAt κ fun s => (lOf β (tiltMean S k v s))⁻¹ • -varVec S k v s g :=
    EventuallyBdd.smul_dec hliB hYsD
  have hZB := hZD.eventuallyBdd hκ.le
  have hU0B : EventuallyBdd fun s => tiltVec S k v g s + (xOf β (tiltMean S k v s) / 2) • h :=
    IsBigO.add hYB (EventuallyBdd.smul (TiltData.isBigO_one_of_le (C := 1) fun s => by
      have := (hB s).2.2.1; have := (hB s).2.2.2.2
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith) (eventuallyBdd_const h))
  have hD0B : EventuallyBdd fun s => (lOf β (tiltMean S k v s))⁻¹ • -varVec S k v s g -
      (tiltVec S k v g s + xOf β (tiltMean S k v s) • h) :=
    IsBigO.sub hZB (IsBigO.add hYB (EventuallyBdd.smul hxB (eventuallyBdd_const h)))
  have t1 := EventuallyBdd.mul_dec hkB (hZD.norm_sq hZB)
  have t2 := EventuallyBdd.mul_dec hzxB (EventuallyBdd.inner_dec hU0B hZD)
  have t3 := ExpDecayAt.mul_bdd hrD hD0B.norm_sq
  have hD58 : ExpDecayAt κ fun s => lOf β (tiltMean S k v s) * i58 β (tiltMean S k v s)
      (tiltVar S k v s) (tiltVec S k v g s) (-varVec S k v s g) h := by
    refine EventuallyBdd.mul_dec hlB ?_
    unfold i58
    exact (t1.sub t2).add t3
  have hDY2 : ExpDecayAt κ fun s => ‖varVec S k v s g‖ ^ 2 :=
    ExpDecayAt.norm_sq (hT.isBigO_varVec g) (ExpDecayAt.eventuallyBdd hκ.le (hT.isBigO_varVec g))
  have hI58 := hD58.integrableOn hκ hc58.continuousOn
  have hIY := hDY2.integrableOn hκ hcY2.continuousOn
  refine ⟨hIY, hI58, ?_⟩
  -- the boundary term
  have hGD : ExpDecayAt κ fun s => boundaryMix p S k v g h β s := by
    unfold boundaryMix
    exact ExpDecayAt.mul_bdd (ExpDecayAt.mul_bdd (EventuallyBdd.mul_dec
      (eventuallyBdd_const (-(1 - β))) hxD) hwB) hU0B.norm_sq
  have hG0 : boundaryMix p S k v g h β 0 ≤ 0 := by
    have hw := (wMix_mem hp 0 hT.pos hT.nonneg hT.le_q hi₀ hi₁ hβ₀ hβ₁).1
    have hx := (hB 0).2.2.1
    unfold boundaryMix
    have : 0 ≤ (1 - β) * xOf β (tiltMean S k v 0) *
        wMix p β (tiltMean S k v 0) (tiltK S k v 0) := by
      have : 0 ≤ 1 - β := by linarith
      positivity
    nlinarith [sq_nonneg ‖tiltVec S k v g 0 + (xOf β (tiltMean S k v 0) / 2) • h‖]
  choose G' hG' hle using fun s => lemma451_pointwise hp g h s hT.pos hT.nonneg hT.le_q hi₀ hi₁
    hβ₀ hβ₁
  have hmain := integral_nonneg_of_hasDerivAt_le (g := fun s => boundaryMix p S k v g h β s)
    (g' := G') (φ := fun s => lOf β (tiltMean S k v s) * i58 β (tiltMean S k v s)
      (tiltVar S k v s) (tiltVec S k v g s) (-varVec S k v s g) h -
        ‖varVec S k v s g‖ ^ 2 / 2400000)
    (fun s _ => hG' s) (fun s _ => by linarith [hle s]) (hI58.sub (hIY.div_const _)) hG0
    (hGD.tendsto_zero hκ)
  rw [integral_sub hI58 (hIY.div_const _), integral_div] at hmain
  linarith

end Dockery.Internal.MIX
