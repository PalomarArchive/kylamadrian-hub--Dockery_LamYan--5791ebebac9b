/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Mixture.VarianceCorrection.Lemma451Algebra
public import Dockery.Mixture.Tilt.Moments
public import Dockery.Mixture.VarianceCorrection.Pointwise
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Lemma 4.5.1 at one value of `σ`

For the tilted family of §4.1 at one spatial point (finite index set `S`, positive masses `vᵢ`,
rates `0 ≤ ρᵢ ≤ q = 199/10` with some `ρᵢ = 0` and some `ρᵢ > 0`, gradients `gᵢ`, `h = ∇log θ`)
and `1/2 ≤ β ≤ 1`, the integrand `Λ · i58` (the part of `𝒯` of (4.3.3) without its exact
derivative, written in `σ`, `dψ = Λ dσ`) dominates the `σ`-derivative of the boundary term
`G = -(1 - β) χ w |Z₂|²` plus `|∂_σ Y|²/2400000`, for any correction `p(χ, β)` of either sign
satisfying the bounds of Lemma 4.6.1 and (4.5.9) (`CorrHyp`, a hypothesis here; the
correction (4.5.8) satisfies it by the certificate of Lemma 4.6.1).

## Main statements

* `Dockery.Internal.MIX.CorrHyp`: the properties of `p` used in the proof of Lemma 4.5.1.
* `Dockery.Internal.MIX.kx_upper`: Lemma 4.5.2 (upper bound) in the variables of Step 3(d).
* `Dockery.Internal.MIX.lemma451_pointwise`: `∃ G'`, `HasDerivAt G G' σ` and
  `|∂_σ Y|²/2400000 ≤ Λ · i58 - G'`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §4.3 ((4.3.1)–(4.3.3)), §4.5 (Lemmas 4.5.1, 4.5.2,
  (4.5.2)–(4.5.10)) and §4.6 (Lemma 4.6.1).
-/

public section

namespace Dockery.Internal.MIX

open Finset Real Dockery.Internal.ALG2 Dockery.Internal.ALG3 Dockery.Internal.ALG7
  Dockery.Proof
open scoped RealInnerProductSpace

variable {ι : Type*} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The properties of the correction `p(χ, β)` (with `χ`-derivative `p'`) used in the proof
of Lemma 4.5.1: differentiability in `χ`, and on `1/2 ≤ β ≤ 1`, `0 ≤ χ ≤ qβ/(1 + qβ)` the bound
`|p| ≤ 1.02501` of (4.5.9) and the four inequalities (4.6.1) of Lemma 4.6.1. -/
structure CorrHyp (p p' : ℝ → ℝ → ℝ) : Prop where
  deriv : ∀ χ β, HasDerivAt (fun y => p y β) (p' χ β) χ
  bound : ∀ χ β, 1 / 2 ≤ β → β ≤ 1 → 0 ≤ χ → χ ≤ qMix * β / (1 + qMix * β) →
    |p χ β| ≤ 102501 / 100000 ∧
    1 / 10 < dMix β ^ 2 * fStarMix β χ (p χ β) (p' χ β) ∧
    1 / 100 < dMix β * (kappaMix β χ - χ * p χ β) ∧
    1 / 100 < dMix β * (kappaMix β χ + p χ β * aMaxMix β χ) ∧
    1 / 100 < dMix β * (1 + p χ β * (1 - χ) * aMaxMix β χ)

/-- The weight `w = 1/(1 + (1 - χ) p A)` of §4.3, `A = aCoef β M K`. -/
@[expose] noncomputable def wMix (p : ℝ → ℝ → ℝ) (β m kk : ℝ) : ℝ :=
  (1 + p (xOf β m) β * (1 - xOf β m) * aCoef β m kk)⁻¹

/-- The boundary term `G(σ) = -(1 - β) χ w |Z₂|²`, `Z₂ = Y + χ h/2`. -/
@[expose] noncomputable def boundaryMix (p : ℝ → ℝ → ℝ) (S : Finset ι) (k v : ι → ℝ)
    (g : ι → E) (h : E) (β s : ℝ) : ℝ :=
  -(1 - β) * xOf β (tiltMean S k v s) * wMix p β (tiltMean S k v s) (tiltK S k v s) *
    ‖tiltVec S k v g s + (xOf β (tiltMean S k v s) / 2) • h‖ ^ 2

/-- `A_max = (q - M)/Λ` (4.5.3). -/
theorem aMaxMix_eq {β M : ℝ} (hβ : 0 < β) (hM : 0 ≤ M) :
    aMaxMix β (xOf β M) = (qMix - M) / lOf β M := by
  have hl : lOf β M ≠ 0 := by unfold lOf; positivity
  unfold aMaxMix xOf
  field_simp
  unfold lOf
  field_simp
  ring

/-- `χ ≤ qβ/(1 + qβ)` from `A_max ≥ 0`. -/
theorem le_chiMax_of {β x : ℝ} (hβ : 0 < β) (h : 0 ≤ aMaxMix β x) :
    x ≤ qMix * β / (1 + qMix * β) := by
  have hq : 0 < 1 + qMix * β := by unfold qMix; positivity
  rw [le_div_iff₀ hq]
  unfold aMaxMix at h
  linarith

/-- **Lemma 4.5.2 (upper bound) in the variables of Step 3(d).** With `Λ = β⁻¹ + M`,
`χ = M/Λ`, `K = M + V/M`, `χ_σ = -Λ(1 - χ)V/Λ²`, `K_σ ≥ -q V (q - K)/(M (q - M))` and
`K_χ = K_σ/χ_σ`: `χ (1 - χ)² β K_χ ≤ (A_max + χ)(1 - A/A_max)`. -/
theorem kx_upper {β M V K Kp : ℝ} (hβ : 0 < β) (hM : 0 < M) (hV : 0 < V)
    (hMq : M < qMix) (hK : K = M + V / M)
    (hKp : -(qMix * V * (qMix - K)) / (M * (qMix - M)) ≤ Kp) :
    xOf β M * (1 - xOf β M) ^ 2 * β *
        (Kp / (lOf β M * (-(1 - xOf β M) * rOf β M V))) ≤
      (aMaxMix β (xOf β M) + xOf β M) *
        (1 - aCoef β M K / aMaxMix β (xOf β M)) := by
  have hl : 0 < lOf β M := by unfold lOf; positivity
  have hx1 : 0 < 1 - xOf β M := by
    unfold xOf; rw [sub_pos, div_lt_one hl]; unfold lOf; have := inv_pos.mpr hβ; linarith
  have hr : 0 < rOf β M V := by unfold rOf; positivity
  have hx' : lOf β M * (-(1 - xOf β M) * rOf β M V) < 0 := by
    have := mul_pos hl (mul_pos hx1 hr); linarith
  have hc0 : 0 ≤ xOf β M * (1 - xOf β M) ^ 2 * β :=
    mul_nonneg (mul_nonneg (div_nonneg hM.le hl.le) (sq_nonneg _)) hβ.le
  have hstep := div_le_div_of_nonpos_of_le hx'.le hKp
  have hmono := mul_le_mul_of_nonneg_left hstep hc0
  refine hmono.trans (le_of_eq ?_)
  have hqM : 0 < qMix - M := by linarith
  rw [aMaxMix_eq hβ hM.le, hK]
  unfold aCoef
  have hxl : xOf β M = M / lOf β M := rfl
  have h1x : 1 - xOf β M = β⁻¹ / lOf β M := by
    rw [hxl]; unfold lOf; field_simp; ring
  rw [h1x, rOf]
  rw [hxl]
  field_simp
  ring

/-- The change of variable `dψ = Λ dσ` with `Λ ≤ 21.9`: if `Y_σ = Λ Z` with `0 < Λ ≤ 219/10`
and `c ≥ 0`, then `Λ · c |Z|² ≥ (c/21.9) |Y_σ|²`. -/
theorem ds_conversion_mix (Z Ys : E) {l c : ℝ} (hl : 0 < l) (hl20 : l ≤ 219 / 10)
    (hc : 0 ≤ c) (hYs : Ys = l • Z) : c / (219 / 10) * ‖Ys‖ ^ 2 ≤ l * (c * ‖Z‖ ^ 2) := by
  subst hYs
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hl]
  have hZ : 0 ≤ c * ‖Z‖ ^ 2 := by positivity
  have : c / (219 / 10) * (l * ‖Z‖) ^ 2 = l * (l / (219 / 10)) * (c * ‖Z‖ ^ 2) := by ring
  rw [this]
  have hl' : l * (l / (219 / 10)) ≤ l := by
    have : l / (219 / 10) ≤ 1 := by rw [div_le_one (by norm_num)]; exact hl20
    nlinarith
  exact mul_le_mul_of_nonneg_right hl' hZ

/-- The data of the tilted family at one `σ` used by Lemma 4.5.1: `0 < χ < 1`, `A ≥ 0`,
`A ≤ A_max`, `A_max > 0`, `Λ ≤ 21.9`. -/
theorem tilt_point_bounds {S : Finset ι} {k v : ι → ℝ} {β : ℝ} (s : ℝ)
    (hv : ∀ i ∈ S, 0 < v i) (hk0 : ∀ i ∈ S, 0 ≤ k i) (hkq : ∀ i ∈ S, k i ≤ qMix)
    (hi₀ : ∃ i ∈ S, k i = 0) (hi₁ : ∃ i ∈ S, 0 < k i) (hβ₀ : 1 / 2 ≤ β) :
    0 < lOf β (tiltMean S k v s) ∧ lOf β (tiltMean S k v s) ≤ 219 / 10 ∧
      0 < xOf β (tiltMean S k v s) ∧ xOf β (tiltMean S k v s) < 1 ∧
      0 ≤ aCoef β (tiltMean S k v s) (tiltK S k v s) ∧
      aCoef β (tiltMean S k v s) (tiltK S k v s) ≤ aMaxMix β (xOf β (tiltMean S k v s)) ∧
      0 < aMaxMix β (xOf β (tiltMean S k v s)) := by
  obtain ⟨hU, -, hM, hMq, hV, hKq, -⟩ := tilt_facts_q s hv hk0 hkq hi₀ hi₁
  set M := tiltMean S k v s
  set V := tiltVar S k v s
  set K := tiltK S k v s with hKdef
  have hβ0 : 0 < β := by linarith
  have hlpos : 0 < 1 + β * M := by positivity
  have hl0 : 0 < lOf β M := by unfold lOf; positivity
  have hl20 : lOf β M ≤ 219 / 10 := by
    have : β⁻¹ ≤ 2 := by rw [inv_le_comm₀ hβ0 (by norm_num)]; linarith
    unfold lOf; unfold qMix at hMq; linarith
  have hx0 : 0 < xOf β M := div_pos hM hl0
  have hx1 : xOf β M < 1 := by
    rw [xOf, div_lt_one hl0]; unfold lOf; have := inv_pos.mpr hβ0; linarith
  have hKeq : K = M + V / M := tiltK_eq S k v hU.ne' hM.ne'
  have hA0 : 0 ≤ aCoef β M K := by
    have := aOf_eq (v := V) hβ0.ne' hlpos.ne' hM.ne'
    rw [← hKeq] at this
    rw [aCoef, ← this]
    exact div_nonneg (div_nonneg hV.le (pow_nonneg hl0.le 2)) hx0.le
  have hA1 : aCoef β M K ≤ aMaxMix β (xOf β M) := by
    unfold aCoef aMaxMix
    have : 0 ≤ (1 - xOf β M) * β := mul_nonneg (by linarith) hβ0.le
    nlinarith
  have hAm : 0 < aMaxMix β (xOf β M) := by
    rw [aMaxMix_eq hβ0 hM.le]; exact div_pos (by linarith) hl0
  exact ⟨hl0, hl20, hx0, hx1, hA0, hA1, hAm⟩

/-- **Lemma 4.5.1 at one value of `σ`.** For the tilted family with positive masses, rates
`0 ≤ ρᵢ ≤ q = 199/10` (some `ρᵢ = 0`, some `ρᵢ > 0`), `1/2 ≤ β ≤ 1` and a correction `p`
satisfying `CorrHyp`, the boundary term `G` has a derivative `G'` at `σ` with
`|Y_σ|²/2400000 ≤ Λ · i58 - G'`, where `Y_σ = -varVec` and `Λ = β⁻¹ + M`. -/
theorem lemma451_pointwise {p p' : ℝ → ℝ → ℝ} (hp : CorrHyp p p') {S : Finset ι}
    {k v : ι → ℝ} (g : ι → E) (h : E) {β : ℝ} (s : ℝ)
    (hv : ∀ i ∈ S, 0 < v i) (hk0 : ∀ i ∈ S, 0 ≤ k i) (hkq : ∀ i ∈ S, k i ≤ qMix)
    (hi₀ : ∃ i ∈ S, k i = 0) (hi₁ : ∃ i ∈ S, 0 < k i) (hβ₀ : 1 / 2 ≤ β) (hβ₁ : β ≤ 1) :
    ∃ G' : ℝ, HasDerivAt (fun s => boundaryMix p S k v g h β s) G' s ∧
      ‖varVec S k v s g‖ ^ 2 / 2400000 ≤
        lOf β (tiltMean S k v s) * i58 β (tiltMean S k v s) (tiltVar S k v s)
          (tiltVec S k v g s) (-varVec S k v s g) h - G' := by
  obtain ⟨hU, hZ1, hM, hMq, hV, hKq, -⟩ := tilt_facts_q s hv hk0 hkq hi₀ hi₁
  obtain ⟨hl0, hl20, hx0, hx1, hA0, hA1, hAm⟩ :=
    tilt_point_bounds s hv hk0 hkq hi₀ hi₁ hβ₀ (k := k) (v := v)
  set M := tiltMean S k v s with hMdef
  set V := tiltVar S k v s with hVdef
  set K := tiltK S k v s with hKdef
  set Y := tiltVec S k v g s with hYdef
  set Ys := -varVec S k v s g with hYsdef
  have hβ0 : 0 < β := by linarith
  have hlpos : 0 < 1 + β * M := by positivity
  have hl := hl0.ne'
  set l := lOf β M with hldef
  set x := xOf β M with hxdef
  set r := rOf β M V with hrdef
  have hr0 : 0 < r := div_pos hV (pow_pos hl0 2)
  set A := aCoef β M K with hAdef
  have hKeq : K = M + V / M := tiltK_eq S k v hU.ne' hM.ne'
  have hrA : r = x * A := by
    have := aOf_eq (v := V) hβ0.ne' hlpos.ne' hM.ne'
    rw [← hKeq] at this
    rw [hAdef, aCoef, ← this, ← hrdef, ← hxdef]; field_simp
  obtain ⟨hP, h1, h2, h3, h4⟩ := hp.bound x β hβ₀ hβ₁ hx0.le (le_chiMax_of hβ0 hAm.le)
  -- derivatives in `s`
  have hMd : HasDerivAt (fun s => tiltMean S k v s) (-tiltVar S k v s) s :=
    hasDerivAt_tiltMean S k v hU.ne'
  have hxd := hasDerivAt_xOf (M := fun s => tiltMean S k v s) (V := fun s => tiltVar S k v s)
    hβ0.ne' hlpos.ne' hMd
  set x' := l * (-(1 - x) * r) with hx'def
  have hx'neg : x' < 0 := by
    rw [hx'def]; have : 0 < (1 - x) * r := mul_pos (by linarith) hr0; nlinarith
  have hKd := hasDerivAt_tiltK S k v hU.ne' hZ1.ne'
  set K' := -((tiltZ S k v 3 s / tiltU S k v s) * (tiltZ S k v 1 s / tiltU S k v s) -
    (tiltZ S k v 2 s / tiltU S k v s) ^ 2) / (tiltZ S k v 1 s / tiltU S k v s) ^ 2
    with hK'def
  have hK'0 : K' ≤ 0 := tiltK_deriv_nonpos S (fun i hi => (hv i hi).le) hk0 s
  have hK'1 := tiltK_deriv_ge s (fun i hi => (hv i hi).le) hk0 hkq hU hM hMq
  rw [← hK'def] at hK'1
  have hPd : HasDerivAt (fun s => p (xOf β (tiltMean S k v s)) β) (p' x β * x') s := by
    have h0 := hp.deriv x β
    exact h0.comp s hxd
  have hAd : HasDerivAt (fun s => aCoef β (tiltMean S k v s) (tiltK S k v s))
      ((-x') * β * K + (1 - x) * β * K' - x') s := by
    have h1 := (((hxd.const_sub 1).mul_const β).fun_mul hKd).fun_sub hxd
    change HasDerivAt (fun s => (1 - xOf β (tiltMean S k v s)) * β * tiltK S k v s -
      xOf β (tiltMean S k v s)) _ s
    refine h1.congr_deriv ?_
    simp only [← hKdef]
    ring
  set P := p x β with hPdef
  have hDge := weight_ge hβ₀ hβ₁ hAm hA0 hA1 h4
  have hDpos : 0 < 1 + P * (1 - x) * A := by linarith
  set D' := p' x β * x' * (1 - x) * A + P * (-x') * A +
    P * (1 - x) * ((-x') * β * K + (1 - x) * β * K' - x') with hD'def
  have hDd : HasDerivAt (fun s => 1 + p (xOf β (tiltMean S k v s)) β *
      (1 - xOf β (tiltMean S k v s)) * aCoef β (tiltMean S k v s) (tiltK S k v s)) D' s := by
    have h1 := ((hPd.fun_mul (hxd.const_sub 1)).fun_mul hAd).const_add 1
    refine h1.congr_deriv ?_
    simp only [← hxdef, ← hKdef, ← hMdef, ← hAdef, ← hPdef]
    rw [hD'def]; ring
  have hwd : HasDerivAt (fun s => wMix p β (tiltMean S k v s) (tiltK S k v s))
      (-D' / (1 + P * (1 - x) * A) ^ 2) s := hDd.inv hDpos.ne'
  set w := wMix p β M K with hwdef
  have hw_eq : w = (1 + P * (1 - x) * A)⁻¹ := rfl
  have hYd : HasDerivAt (fun s => tiltVec S k v g s) Ys s := hasDerivAt_tiltVec S k v g hU.ne'
  set U₀ := Y + (x / 2) • h with hU₀def
  have hU₀d : HasDerivAt (fun s => tiltVec S k v g s + (xOf β (tiltMean S k v s) / 2) • h)
      (Ys + (x' / 2) • h) s := hYd.add ((hxd.div_const 2).smul_const h)
  set w' := -D' / (1 + P * (1 - x) * A) ^ 2 with hw'def
  have hG := hasDerivAt_G (z := 1 - β) hxd hwd hU₀d
  refine ⟨_, hG, ?_⟩
  -- the algebra of Lemma 4.5.1
  set wx := w' / x' with hwxdef
  set Kx := K' / x' with hKxdef
  have hKx0 : 0 ≤ Kx := div_nonneg_of_nonpos hK'0 hx'neg.le
  have hKx1 : x * (1 - x) ^ 2 * β * Kx ≤ (aMaxMix β x + x) * (1 - A / aMaxMix β x) :=
    kx_upper hβ0 hM hV hMq hKeq hK'1
  have hw1 : w * (1 + P * (1 - x) * A) = 1 := by
    rw [hw_eq]; exact inv_mul_cancel₀ hDpos.ne'
  have hwx : w - x * wx - (1 - β) * (1 - x) * w ^ 2 =
      w ^ 2 * (hZero (kappaMix β x) x (1 - x) P (p' x β) A +
        x * (1 - x) ^ 2 * P * β * Kx) := by
    have key := w_identity_s (β := β) (z := 1 - β) (x := x) (K := K) (K' := K') (P := P)
      (P' := p' x β) (A := A) (D := 1 + P * (1 - x) * A) (D' := D') hx'neg.ne (by ring) rfl
      rfl hDpos.ne' hD'def
    rw [hwxdef, hw'def, hw_eq, hKxdef, kappaMix]
    rw [show (1 : ℝ) - (1 - β) = β by ring] at key
    exact key
  have hq := q62_ge_signed (E := E) hβ₀ hβ₁ hx0.le hx1.le hAm hA0 hA1 h1 h2 h3 hP hrA hw1 hwx
    hKx0 hKx1
  set Z := l⁻¹ • Ys with hZdef
  have hYsZ : Ys = l • Z := by rw [hZdef, smul_smul, mul_inv_cancel₀ hl, one_smul]
  have hq' := hq Z U₀
  have hk : kappaMix β x = 1 - (1 - β) * (1 - x) := rfl
  rw [hk] at hq'
  have hint := integrand_sub_deriv_ge_q62 Z U₀ (Y + x • h) h x (1 - x) r (1 - β)
    (1 - (1 - β) * (1 - x)) w wx (by rw [hU₀def, add_assoc, ← add_smul]; ring_nf) hr0.le
  have hi58 : i58 β M V Y Ys h = (1 - (1 - β) * (1 - x)) * ‖Z‖ ^ 2 -
      2 * (1 - β) * x * ⟪U₀, Z⟫ + r * ‖Z - (Y + x • h)‖ ^ 2 := by
    simp only [i58, ← hxdef, ← hldef, ← hrdef, hZdef, hU₀def]
  have hG' : -(1 - β) * (x' * w + x * w') * ‖U₀‖ ^ 2 -
        2 * (1 - β) * x * w * ⟪U₀, Ys + (x' / 2) • h⟫ =
      l * (-(1 - β) * ((-(1 - x) * r) * w + x * (wx * (-(1 - x) * r))) * ‖U₀‖ ^ 2 -
        2 * (1 - β) * x * w * ⟪U₀, Z + ((-(1 - x) * r) / 2) • h⟫) := by
    have hw' : w' = wx * x' := by rw [hwxdef, div_mul_cancel₀ _ hx'neg.ne]
    rw [hw', hYsZ, hx'def]
    simp only [inner_add_right, real_inner_smul_right]
    ring
  have hfin := ds_conversion_mix Z Ys hl0 hl20 (by norm_num : (0 : ℝ) ≤ 1 / 106000) hYsZ
  have hnorm : ‖varVec S k v s g‖ = ‖Ys‖ := by rw [hYsdef, norm_neg]
  rw [hnorm, hi58, hG']
  have h3' := le_trans hq' hint
  have h4' : l * (1 / 106000 * ‖Z‖ ^ 2) ≤ l * ((1 - (1 - β) * (1 - x)) * ‖Z‖ ^ 2 -
      2 * (1 - β) * x * ⟪U₀, Z⟫ + r * ‖Z - (Y + x • h)‖ ^ 2 -
      (-(1 - β) * ((-(1 - x) * r) * w + x * (wx * (-(1 - x) * r))) * ‖U₀‖ ^ 2 -
        2 * (1 - β) * x * w * ⟪U₀, Z + ((-(1 - x) * r) / 2) • h⟫)) := by
    refine mul_le_mul_of_nonneg_left ?_ hl0.le
    convert h3' using 2
  have hY0 : 0 ≤ ‖Ys‖ ^ 2 := sq_nonneg _
  calc ‖Ys‖ ^ 2 / 2400000 ≤ 1 / 106000 / (219 / 10) * ‖Ys‖ ^ 2 := by
        rw [div_eq_mul_inv, mul_comm]; gcongr; norm_num
    _ ≤ _ := hfin.trans h4'
    _ = _ := by ring

end Dockery.Internal.MIX
