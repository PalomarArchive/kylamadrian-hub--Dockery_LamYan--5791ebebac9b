/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Mixture.VarianceCorrection.Constant
public import Dockery.Mixture.Tilt.Variations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The variance correction (`q ≤ 18`) at one value of `s`

For the tilted family (joint paper, §4.1) at one spatial point (finite index set `S`, positive
masses `vᵢ`, rates `0 ≤ kᵢ ≤ 18` with some `kᵢ = 0` and some `kᵢ > 0`, gradients `gᵢ = ∇vᵢ`,
`h = ∇ log θ`) and `1/2 ≤ β ≤ 1`, the integrand of the tilt integral `I` written in the
variable `s` (`dτ = l ds`) dominates the `s`-derivative of the boundary term `G` plus a fixed
multiple of `|Y_s|²`:

`l · i58(s) - ∂_s G(s) ≥ |Y_s(s)|² / (20 · 200000)`, `G = -z x w |U₀|²`,

with `w = 1/(1 + p(x) a A)`, `A = aβK - x`, `p = v x²(116 − 192x + 159x²)/100` (`pPoly`).
This is the variance-correction argument at one point: the algebra of `Dockery.ALG3`
(`integrand_sub_deriv_ge_q62`, `q62_ge_const`, `ds_conversion`) with the derivative identity
for `w` now derived from the chain rule in `s` (`K_x = K_s/x_s ≥ 0` because `K_s ≤ 0` and
`x_s = -lar < 0`).

## Main statements

* `Dockery.Proof.lemma61Boundary`: `G(s) = -z x(s) w(s) |U₀(s)|²`.
* `Dockery.Proof.lemma61_pointwise`: `∃ G'`, `HasDerivAt G G' s` and
  `|Y_s|²/4000000 ≤ l · i58 - G'`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §4.3, (4.3.1)–(4.3.3);
  Lemma 4.5.2 (the size-biased mean `K`); Lemma 4.5.1 (a variance correction with
  `q = 199/10` and a signed correction `p`; the version here has `q ≤ 18` and `p ≥ 0`).
-/

public section

namespace Dockery.Proof

open Finset Real Dockery.Internal.ALG2 Dockery.Internal.ALG3 Dockery.Internal.ALG7
  Dockery.Internal.Bernstein
open scoped RealInnerProductSpace

variable {ι : Type*} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `A = aβK - x` (cf. joint paper, (4.5.3)), as a function of `β`, `M` and `K`. -/
@[expose] noncomputable def aCoef (β m kk : ℝ) : ℝ :=
  (1 - xOf β m) * β * kk - xOf β m

/-- The weight `w = 1/(1 + p(x) a A)` of the variance correction, with `v = 2(1 - β)` in `p`. -/
@[expose] noncomputable def wCoef (β m kk : ℝ) : ℝ :=
  (1 + pPoly (xOf β m) (2 * (1 - β)) * (1 - xOf β m) * aCoef β m kk)⁻¹

/-- The boundary term `G(s) = -z x w |U₀|²` of the variance correction, `U₀ = Y + xh/2`,
for the tilted family (`M = tiltMean`, `K = tiltK`, `Y = tiltVec`). -/
@[expose] noncomputable def lemma61Boundary (S : Finset ι) (k v : ι → ℝ) (g : ι → E) (h : E)
    (β s : ℝ) : ℝ :=
  -(1 - β) * xOf β (tiltMean S k v s) * wCoef β (tiltMean S k v s) (tiltK S k v s) *
    ‖tiltVec S k v g s + (xOf β (tiltMean S k v s) / 2) • h‖ ^ 2

/-- Positivity facts of the tilted family used in the variance correction. -/
theorem tilt_facts {S : Finset ι} {k v : ι → ℝ} (s : ℝ) (hv : ∀ i ∈ S, 0 < v i)
    (hk0 : ∀ i ∈ S, 0 ≤ k i) (hkq : ∀ i ∈ S, k i ≤ 18) (hi₀ : ∃ i ∈ S, k i = 0)
    (hi₁ : ∃ i ∈ S, 0 < k i) :
    0 < tiltU S k v s ∧ 0 < tiltZ S k v 1 s ∧ 0 < tiltMean S k v s ∧
      tiltMean S k v s ≤ 18 ∧ 0 < tiltVar S k v s ∧ tiltK S k v s ≤ 18 := by
  obtain ⟨i₁, hi₁S, hki₁⟩ := hi₁
  obtain ⟨i₀, hi₀S, hki₀⟩ := hi₀
  have hw : ∀ i ∈ S, 0 < exp (-s * k i) * v i := fun i hi => mul_pos (exp_pos _) (hv i hi)
  have hU : 0 < tiltU S k v s :=
    sum_pos (fun i hi => hw i hi) ⟨i₁, hi₁S⟩
  have hZ1 : 0 < tiltZ S k v 1 s := by
    unfold tiltZ
    refine lt_of_lt_of_le ?_ (single_le_sum (f := fun i => exp (-s * k i) * v i * k i ^ 1)
      (fun i hi => mul_nonneg (hw i hi).le (pow_nonneg (hk0 i hi) _)) hi₁S)
    exact mul_pos (hw i₁ hi₁S) (pow_pos hki₁ _)
  have hM : 0 < tiltMean S k v s := div_pos hZ1 hU
  have hb := tiltMean_tiltVar_bounds S (fun i hi => (hv i hi).le) hU hk0 hkq
  have hV : 0 < tiltVar S k v s := by
    unfold tiltVar
    refine div_pos ?_ hU
    refine lt_of_lt_of_le ?_ (single_le_sum
      (f := fun i => exp (-s * k i) * v i * (k i - tiltMean S k v s) ^ 2)
      (fun i hi => mul_nonneg (hw i hi).le (sq_nonneg _)) hi₀S)
    have h0 := hw i₀ hi₀S
    rw [hki₀] at h0
    rw [hki₀, zero_sub, neg_sq]
    exact mul_pos h0 (pow_pos hM _)
  exact ⟨hU, hZ1, hM, hb.1.2, hV, tiltK_le S (fun i hi => (hv i hi).le) hZ1 hk0 hkq⟩

/-- The derivative identity for `w` (direct differentiation in `x`), in the form
used by `q62_ge_const`, with `w_x = w_s/x_s` and `K_x = K_s/x_s`. Pure algebra. -/
theorem w_identity_s {β z x K x' K' P P' A D D' : ℝ} (hx' : x' ≠ 0) (hβz : β = 1 - z)
    (hA : A = (1 - x) * β * K - x) (hDdef : D = 1 + P * (1 - x) * A) (hD : D ≠ 0)
    (hD' : D' = P' * x' * (1 - x) * A + P * (-x') * A +
      P * (1 - x) * ((-x') * β * K + (1 - x) * β * K' - x')) :
    D⁻¹ - x * ((-D' / D ^ 2) / x') - z * (1 - x) * (D⁻¹) ^ 2 =
      (D⁻¹) ^ 2 * (hZero (1 - z * (1 - x)) x (1 - x) P P' A +
        x * (1 - x) ^ 2 * P * (1 - z) * (K' / x')) := by
  have key : D + x * D' / x' - z * (1 - x) = hZero (1 - z * (1 - x)) x (1 - x) P P' A +
      x * (1 - x) ^ 2 * P * (1 - z) * (K' / x') := by
    rw [hD', hDdef, hZero, hA, hβz]
    field_simp
    ring
  rw [← key]
  field_simp
  ring

/-- **The variance correction at one value of `s`.** For the tilted family with positive masses,
rates `0 ≤ kᵢ ≤ 18` (some `kᵢ = 0`, some `kᵢ > 0`) and `1/2 ≤ β ≤ 1`, the boundary term `G` has a
derivative `G'` at `s` with `|Y_s|²/(20 · 200000) ≤ l · i58 - G'`, where
`Y_s = -δ_{∇v}M = -varVec` and `l = β⁻¹ + M`. -/
theorem lemma61_pointwise {S : Finset ι} {k v : ι → ℝ} (g : ι → E) (h : E) {β : ℝ} (s : ℝ)
    (hv : ∀ i ∈ S, 0 < v i) (hk0 : ∀ i ∈ S, 0 ≤ k i) (hkq : ∀ i ∈ S, k i ≤ 18)
    (hi₀ : ∃ i ∈ S, k i = 0) (hi₁ : ∃ i ∈ S, 0 < k i) (hβ₀ : 1 / 2 ≤ β) (hβ₁ : β ≤ 1) :
    ∃ G' : ℝ, HasDerivAt (fun s => lemma61Boundary S k v g h β s) G' s ∧
      ‖varVec S k v s g‖ ^ 2 / 4000000 ≤
        lOf β (tiltMean S k v s) * i58 β (tiltMean S k v s) (tiltVar S k v s)
          (tiltVec S k v g s) (-varVec S k v s g) h - G' := by
  obtain ⟨hU, hZ1, hM, hM18, hV, hK18⟩ := tilt_facts s hv hk0 hkq hi₀ hi₁
  set M := tiltMean S k v s with hMdef
  set V := tiltVar S k v s with hVdef
  set K := tiltK S k v s with hKdef
  set Y := tiltVec S k v g s with hYdef
  set Ys := -varVec S k v s g with hYsdef
  have hβ0 : 0 < β := by linarith
  have hlpos : 0 < 1 + β * M := by positivity
  have hl := lOf_ne_zero hβ0.ne' hlpos.ne'
  set l := lOf β M with hldef
  have hl0 : 0 < l := by simp only [hldef, lOf]; positivity
  have hl20 : l ≤ 20 := by
    have : β⁻¹ ≤ 2 := by rw [inv_le_comm₀ hβ0 (by norm_num)]; linarith
    simp only [hldef, lOf]; linarith
  set x := xOf β M with hxdef
  have hx0 : 0 < x := div_pos hM hl0
  have hx1 : x < 1 := by
    rw [hxdef, xOf, div_lt_one hl0]
    have h1 : l = β⁻¹ + M := by rw [hldef, lOf]
    have := inv_pos.mpr hβ0; linarith
  set r := rOf β M V with hrdef
  have hr0 : 0 < r := div_pos hV (pow_pos hl0 2)
  set vv := 2 * (1 - β) with hvv
  have hvv0 : 0 ≤ vv := by linarith
  have hvv1 : vv ≤ 1 := by linarith
  have hβv : β = 1 - vv / 2 := by rw [hvv]; ring
  set A := aCoef β M K with hAdef
  have hKeq : K = M + V / M := tiltK_eq S k v hU.ne' hM.ne'
  have hrA : r = x * A := by
    have := aOf_eq (v := V) hβ0.ne' hlpos.ne' hM.ne'
    rw [← hKeq] at this
    rw [hAdef, aCoef, ← this, ← hrdef, ← hxdef]; field_simp
  have hA0 : 0 ≤ A := by
    have : A = r / x := by rw [hrA]; field_simp
    rw [this]; exact div_nonneg hr0.le hx0.le
  have hA1 : A ≤ aMax x vv := by
    rw [hAdef, aCoef, aMax, ← hxdef, ← hβv]
    have : 0 ≤ (1 - x) * β := mul_nonneg (by linarith) hβ0.le
    nlinarith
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
  have hPd : HasDerivAt (fun s => pPoly (xOf β (tiltMean S k v s)) vv)
      (pDeriv x vv * x') s := by
    have h1 := (hasDerivAt_pPoly x vv).comp s hxd
    exact h1
  have hAd : HasDerivAt (fun s => aCoef β (tiltMean S k v s) (tiltK S k v s))
      ((-x') * β * K + (1 - x) * β * K' - x') s := by
    have h1 := (((hxd.const_sub 1).mul_const β).fun_mul hKd).fun_sub hxd
    change HasDerivAt (fun s => (1 - xOf β (tiltMean S k v s)) * β * tiltK S k v s -
      xOf β (tiltMean S k v s)) _ s
    refine h1.congr_deriv ?_
    simp only [← hKdef]
    ring
  set P := pPoly x vv with hPdef
  have hDpos : 0 < 1 + P * (1 - x) * A := by
    have : 0 ≤ P * (1 - x) * A :=
      mul_nonneg (mul_nonneg (pPoly_nonneg x vv hvv0) (by linarith)) hA0
    linarith
  set D' := pDeriv x vv * x' * (1 - x) * A + P * (-x') * A +
    P * (1 - x) * ((-x') * β * K + (1 - x) * β * K' - x') with hD'def
  have hDd : HasDerivAt (fun s => 1 + pPoly (xOf β (tiltMean S k v s)) vv *
      (1 - xOf β (tiltMean S k v s)) * aCoef β (tiltMean S k v s) (tiltK S k v s)) D' s := by
    have h1 := ((hPd.fun_mul (hxd.const_sub 1)).fun_mul hAd).const_add 1
    refine h1.congr_deriv ?_
    simp only [← hxdef, ← hKdef, ← hMdef, ← hAdef, ← hPdef]
    rw [hD'def]; ring
  have hwd : HasDerivAt (fun s => wCoef β (tiltMean S k v s) (tiltK S k v s))
      (-D' / (1 + P * (1 - x) * A) ^ 2) s := hDd.inv hDpos.ne'
  set w := wCoef β M K with hwdef
  have hw_eq : w = (1 + P * (1 - x) * A)⁻¹ := rfl
  have hYd : HasDerivAt (fun s => tiltVec S k v g s) Ys s := hasDerivAt_tiltVec S k v g hU.ne'
  set U₀ := Y + (x / 2) • h with hU₀def
  have hU₀d : HasDerivAt (fun s => tiltVec S k v g s + (xOf β (tiltMean S k v s) / 2) • h)
      (Ys + (x' / 2) • h) s := hYd.add ((hxd.div_const 2).smul_const h)
  set w' := -D' / (1 + P * (1 - x) * A) ^ 2 with hw'def
  have hG := hasDerivAt_G (z := 1 - β) hxd hwd hU₀d
  refine ⟨_, hG, ?_⟩
  -- the algebra of the variance correction
  set wx := w' / x' with hwxdef
  set Kx := K' / x' with hKxdef
  have hKx0 : 0 ≤ Kx := div_nonneg_of_nonpos hK'0 hx'neg.le
  have hw1 : w * (1 + pPoly x vv * (1 - x) * A) = 1 := by
    rw [hw_eq, ← hPdef]; exact inv_mul_cancel₀ hDpos.ne'
  have hwx : w - x * wx - vv / 2 * (1 - x) * w ^ 2 =
      w ^ 2 * (hZero (kOf x vv) x (1 - x) (pPoly x vv) (pDeriv x vv) A +
        x * (1 - x) ^ 2 * pPoly x vv * (1 - vv / 2) * Kx) := by
    have key := w_identity_s (β := β) (z := vv / 2) (x := x) (K := K) (K' := K') (P := P)
      (P' := pDeriv x vv) (A := A) (D := 1 + P * (1 - x) * A) (D' := D') hx'neg.ne hβv rfl
      rfl hDpos.ne' hD'def
    rw [hwxdef, hw'def, hw_eq, ← hPdef, hKxdef, kOf]
    exact key
  obtain ⟨-, hq⟩ := q62_ge_const (E := E) hx0.le hx1.le hvv0 hvv1 hA0 hA1 hKx0 hrA hw1 hwx
  set Z := l⁻¹ • Ys with hZdef
  have hYsZ : Ys = l • Z := by rw [hZdef, smul_smul, mul_inv_cancel₀ hl, one_smul]
  have hq' := hq Z U₀
  have hk : kOf x vv = 1 - (1 - β) * (1 - x) := by rw [kOf, hvv]; ring
  have hz : vv / 2 = 1 - β := by rw [hvv]; ring
  rw [hz, hk] at hq'
  have hint := integrand_sub_deriv_ge_q62 Z U₀ (Y + x • h) h x (1 - x) r (1 - β)
    (1 - (1 - β) * (1 - x)) w wx (by rw [hU₀def, add_assoc, ← add_smul]; ring_nf) hr0.le
  -- `i58` in the variables of ALG3
  have hi58 : i58 β M V Y Ys h = (1 - (1 - β) * (1 - x)) * ‖Z‖ ^ 2 -
      2 * (1 - β) * x * ⟪U₀, Z⟫ + r * ‖Z - (Y + x • h)‖ ^ 2 := by
    simp only [i58, ← hxdef, ← hldef, ← hrdef, hZdef, hU₀def]
  -- `G' = l · G_τ`
  have hG' : -(1 - β) * (x' * w + x * w') * ‖U₀‖ ^ 2 -
        2 * (1 - β) * x * w * ⟪U₀, Ys + (x' / 2) • h⟫ =
      l * (-(1 - β) * ((-(1 - x) * r) * w + x * (wx * (-(1 - x) * r))) * ‖U₀‖ ^ 2 -
        2 * (1 - β) * x * w * ⟪U₀, Z + ((-(1 - x) * r) / 2) • h⟫) := by
    have hw' : w' = wx * x' := by rw [hwxdef, div_mul_cancel₀ _ hx'neg.ne]
    rw [hw', hYsZ, hx'def]
    simp only [inner_add_right, real_inner_smul_right]
    ring
  have hfin := ds_conversion Z Ys hl0 hl20 (by norm_num : (0 : ℝ) ≤ 1 / 200000) hYsZ
  have hnorm : ‖varVec S k v s g‖ = ‖Ys‖ := by rw [hYsdef, norm_neg]
  rw [hnorm, hi58, hG']
  have h3 := le_trans hq' hint
  have h4 : l * (1 / 200000 * ‖Z‖ ^ 2) ≤ l * ((1 - (1 - β) * (1 - x)) * ‖Z‖ ^ 2 -
      2 * (1 - β) * x * ⟪U₀, Z⟫ + r * ‖Z - (Y + x • h)‖ ^ 2 -
      (-(1 - β) * ((-(1 - x) * r) * w + x * (wx * (-(1 - x) * r))) * ‖U₀‖ ^ 2 -
        2 * (1 - β) * x * w * ⟪U₀, Z + ((-(1 - x) * r) / 2) • h⟫)) := by
    refine mul_le_mul_of_nonneg_left ?_ hl0.le
    convert h3 using 2
  calc ‖Ys‖ ^ 2 / 4000000 = 1 / 200000 / 20 * ‖Ys‖ ^ 2 := by ring
    _ ≤ _ := hfin.trans h4
    _ = _ := by ring

end Dockery.Proof
