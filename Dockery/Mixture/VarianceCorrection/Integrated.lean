/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Mixture.VarianceCorrection.Pointwise
public import Dockery.Mixture.Tilt.Decay
public import Dockery.Mixture.Tilt.DecayCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The variance correction (`q ≤ 18`), integrated over `s`

For the tilted family at one spatial point (positive masses, rates `0 ≤ kᵢ ≤ 18`, a zero rate,
a positive rate, every nonzero rate `≥ κ > 0`) and `1/2 ≤ β ≤ 1`, the integrand `l · i58` of
the tilt integral `I` (written in `s`, `dτ = l ds`) and `|Y_s|²` are integrable on `(0, ∞)`, and

`(∫₀^∞ |Y_s|² ds) / 4000000 ≤ ∫₀^∞ l · i58 ds`,

i.e. `I ≥ c∗ ∫₀^∞ |Y_s|² ds` with `c∗ = 1/4000000`. The proof integrates
`lemma61_pointwise` over `[0, b]` and lets `b → ∞`, using `G(0) ≤ 0` and `G(∞) = 0` for the
boundary term `G = -z x w |U₀|²`.

## Main statements

* `Dockery.Proof.integral_nonneg_of_hasDerivAt_le`: `g' ≤ φ` on `(0, ∞)`, `g(0) ≤ 0`,
  `g → 0` ⟹ `∫₀^∞ φ ≥ 0`.
* `Dockery.Proof.wCoef_mem`: `0 < w ≤ 1`.
* `Dockery.Proof.lemma61_integrated`: `I ≥ c∗ ∫₀^∞ |Y_s|² ds`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §4.3, (4.3.1)–(4.3.3)
  (the change of variable `dψ = Λ dσ`), Lemma 4.5.1 (a variance correction with
  `q = 199/10` and a signed correction `p`; the version here has `q ≤ 18` and `p ≥ 0`).
-/

public section

namespace Dockery.Proof

open Finset Real Filter Set MeasureTheory Topology Asymptotics Dockery.Internal.ALG2
  Dockery.Internal.ALG3 Dockery.Internal.ALG7 Dockery.Internal.Bernstein
open scoped RealInnerProductSpace

variable {ι : Type*} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If `g' ≤ φ` on `(0, ∞)`, `φ` is integrable there, `g(0) ≤ 0` and `g(s) → 0`, then
`∫₀^∞ φ ≥ 0`. -/
theorem integral_nonneg_of_hasDerivAt_le {g g' φ : ℝ → ℝ}
    (hd : ∀ s, 0 ≤ s → HasDerivAt g (g' s) s) (hle : ∀ s, 0 < s → g' s ≤ φ s)
    (hφ : IntegrableOn φ (Ioi 0)) (hg0 : g 0 ≤ 0) (hglim : Tendsto g atTop (𝓝 0)) :
    0 ≤ ∫ s in Ioi 0, φ s := by
  have hb : ∀ b, 0 ≤ b → g b - g 0 ≤ ∫ s in (0 : ℝ)..b, φ s := by
    intro b hb
    refine intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hb
      (fun s hs => (hd s hs.1).continuousAt.continuousWithinAt)
      (fun s hs => (hd s hs.1.le).hasDerivWithinAt) ?_ (fun s hs => hle s hs.1)
    exact (integrableOn_Icc_iff_integrableOn_Ioc).mpr (hφ.mono_set Ioc_subset_Ioi_self)
  have hlim := intervalIntegral_tendsto_integral_Ioi 0 hφ tendsto_id
  have h := le_of_tendsto_of_tendsto (hglim.sub_const (g 0)) hlim
    (eventually_ge_atTop 0 |>.mono fun b hb' => hb b hb')
  linarith

/-- `1 ≤ l ≤ 20` and `0 ≤ x ≤ M`, `x ≤ 1` for `1/2 ≤ β ≤ 1`, `0 ≤ M ≤ 18`. -/
theorem lOf_xOf_bounds {β M : ℝ} (hβ₀ : 1 / 2 ≤ β) (hβ₁ : β ≤ 1) (hM0 : 0 ≤ M)
    (hM18 : M ≤ 18) :
    1 ≤ lOf β M ∧ lOf β M ≤ 20 ∧ 0 ≤ xOf β M ∧ xOf β M ≤ M ∧ xOf β M ≤ 1 := by
  have hβ0 : 0 < β := by linarith
  have hi1 : 1 ≤ β⁻¹ := by rw [le_inv_comm₀ one_pos hβ0]; simpa using hβ₁
  have hi2 : β⁻¹ ≤ 2 := by rw [inv_le_comm₀ hβ0 (by norm_num)]; linarith
  have hl1 : 1 ≤ lOf β M := by simp only [lOf]; linarith
  refine ⟨hl1, by simp only [lOf]; linarith, div_nonneg hM0 (by linarith), ?_, ?_⟩
  · rw [xOf, div_le_iff₀ (by linarith)]
    nlinarith
  · rw [xOf, div_le_one (by linarith), lOf]
    linarith

/-- The weight of the variance correction satisfies `0 < w ≤ 1` (because `p ≥ 0`, `0 ≤ a ≤ 1`,
`A ≥ 0`). -/
theorem wCoef_mem {S : Finset ι} {k v : ι → ℝ} {β : ℝ} (s : ℝ) (hv : ∀ i ∈ S, 0 < v i)
    (hk0 : ∀ i ∈ S, 0 ≤ k i) (hkq : ∀ i ∈ S, k i ≤ 18) (hi₀ : ∃ i ∈ S, k i = 0)
    (hi₁ : ∃ i ∈ S, 0 < k i) (hβ₀ : 1 / 2 ≤ β) (hβ₁ : β ≤ 1) :
    0 < wCoef β (tiltMean S k v s) (tiltK S k v s) ∧
      wCoef β (tiltMean S k v s) (tiltK S k v s) ≤ 1 := by
  obtain ⟨hU, -, hM, hM18, hV, -⟩ := tilt_facts s hv hk0 hkq hi₀ hi₁
  set M := tiltMean S k v s
  set V := tiltVar S k v s
  set K := tiltK S k v s with hKdef
  have hβ0 : 0 < β := by linarith
  have hlpos : 0 < 1 + β * M := by positivity
  obtain ⟨hl1, -, hx0, -, -⟩ := lOf_xOf_bounds hβ₀ hβ₁ hM.le hM18
  have hl0 : 0 < lOf β M := by linarith
  have hx0' : 0 < xOf β M := div_pos hM hl0
  have hx1 : xOf β M ≤ 1 := by
    rw [xOf, div_le_one hl0, lOf]; have := inv_pos.mpr hβ0; linarith
  have hKeq : K = M + V / M := tiltK_eq S k v hU.ne' hM.ne'
  have hA0 : 0 ≤ aCoef β M K := by
    have := aOf_eq (v := V) hβ0.ne' hlpos.ne' hM.ne'
    rw [← hKeq] at this
    rw [aCoef, ← this]
    exact div_nonneg (div_nonneg hV.le (pow_nonneg hl0.le 2)) hx0
  have hP := pPoly_nonneg (xOf β M) (2 * (1 - β)) (by linarith)
  have hD : 1 ≤ 1 + pPoly (xOf β M) (2 * (1 - β)) * (1 - xOf β M) * aCoef β M K := by
    have : 0 ≤ pPoly (xOf β M) (2 * (1 - β)) * (1 - xOf β M) * aCoef β M K :=
      mul_nonneg (mul_nonneg hP (by linarith)) hA0
    linarith
  exact ⟨inv_pos.mpr (by linarith), inv_le_one_of_one_le₀ hD⟩

/-- **The variance correction, integrated** (`q ≤ 18`). For the tilted family with positive
masses, rates `0 ≤ kᵢ ≤ 18` (a zero rate at `i₀`, some positive rate, nonzero rates `≥ κ > 0`) and
`1/2 ≤ β ≤ 1`: `|Y_s|²` and `l · i58` are integrable on `(0, ∞)` and
`(∫₀^∞ |Y_s|² ds)/4000000 ≤ ∫₀^∞ l · i58 ds` (`Y_s = -δ_{∇v}M`, `dτ = l ds`). -/
theorem lemma61_integrated {S : Finset ι} {k v : ι → ℝ} (g : ι → E) (h : E) {β κ : ℝ}
    {i₀ : ι} (hT : TiltData S k v 18 κ i₀) (hi₁ : ∃ i ∈ S, 0 < k i) (hβ₀ : 1 / 2 ≤ β)
    (hβ₁ : β ≤ 1) :
    IntegrableOn (fun s => ‖varVec S k v s g‖ ^ 2) (Ioi 0) ∧
      IntegrableOn (fun s => lOf β (tiltMean S k v s) * i58 β (tiltMean S k v s)
        (tiltVar S k v s) (tiltVec S k v g s) (-varVec S k v s g) h) (Ioi 0) ∧
      (∫ s in Ioi 0, ‖varVec S k v s g‖ ^ 2) / 4000000 ≤
        ∫ s in Ioi 0, lOf β (tiltMean S k v s) * i58 β (tiltMean S k v s)
          (tiltVar S k v s) (tiltVec S k v g s) (-varVec S k v s g) h := by
  have hi₀ : ∃ i ∈ S, k i = 0 := ⟨i₀, hT.mem, hT.zero⟩
  have hκ := hT.kappa_pos
  have hβ0 : 0 < β := by linarith
  have hB := fun s => lOf_xOf_bounds hβ₀ hβ₁ (hT.bounds s).1.1 (hT.bounds s).1.2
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
    TiltData.isBigO_one_of_le (C := 20) fun s => by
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
  have hwB : EventuallyBdd fun s => wCoef β (tiltMean S k v s) (tiltK S k v s) :=
    TiltData.isBigO_one_of_le (C := 1) fun s => by
      obtain ⟨h1, h2⟩ := wCoef_mem s hT.pos hT.nonneg hT.le_q hi₀ hi₁ hβ₀ hβ₁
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
  have hGD : ExpDecayAt κ fun s => lemma61Boundary S k v g h β s := by
    unfold lemma61Boundary
    exact ExpDecayAt.mul_bdd (ExpDecayAt.mul_bdd (EventuallyBdd.mul_dec
      (eventuallyBdd_const (-(1 - β))) hxD) hwB) hU0B.norm_sq
  have hG0 : lemma61Boundary S k v g h β 0 ≤ 0 := by
    have hw := (wCoef_mem 0 hT.pos hT.nonneg hT.le_q hi₀ hi₁ hβ₀ hβ₁).1
    have hx := (hB 0).2.2.1
    unfold lemma61Boundary
    have : 0 ≤ (1 - β) * xOf β (tiltMean S k v 0) *
        wCoef β (tiltMean S k v 0) (tiltK S k v 0) := by
      have : 0 ≤ 1 - β := by linarith
      positivity
    nlinarith [sq_nonneg ‖tiltVec S k v g 0 + (xOf β (tiltMean S k v 0) / 2) • h‖]
  choose G' hG' hle using fun s => lemma61_pointwise g h s hT.pos hT.nonneg hT.le_q hi₀ hi₁
    hβ₀ hβ₁
  have hmain := integral_nonneg_of_hasDerivAt_le (g := fun s => lemma61Boundary S k v g h β s)
    (g' := G') (φ := fun s => lOf β (tiltMean S k v s) * i58 β (tiltMean S k v s)
      (tiltVar S k v s) (tiltVec S k v g s) (-varVec S k v s g) h -
        ‖varVec S k v s g‖ ^ 2 / 4000000)
    (fun s _ => hG' s) (fun s _ => by linarith [hle s]) (hI58.sub (hIY.div_const _)) hG0
    (hGD.tendsto_zero hκ)
  rw [integral_sub hI58 (hIY.div_const _), integral_div] at hmain
  linarith

end Dockery.Proof
