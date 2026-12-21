/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Mixture.VarianceCorrection.Algebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Lemma 4.5.1 at one point: the signed variance correction

The pointwise algebra of the proof of Lemma 4.5.1 (Steps 3–5 and the Conclusion), at one
value of the integration variable, for a correction `p` of either sign. Notation of §4.3 and
§4.5, with `q = 199/10`: `χ = x`, `a = 1 - χ`, `z = 1 - β`, `κ = 1 - z a`,
`A_max = q β (1 - χ) - χ`, `D = 2 + 2 q β`, `r = χ A`, `X = z a r`,
`H₀ = κ - χ p + A((1 - 3χ) p + χ a p')` (`hZero`),
`H̃ = H₀ + min(p, 0) (A_max + χ)(1 - A/A_max)` (4.5.5) and `F̃ = κ H̃ - X (1 + p)²` (4.5.7).

The four inequalities (4.6.1) of Lemma 4.6.1 at the point and the bound `|p| ≤ 1.02501` of
(4.5.9) are hypotheses here (they are proved by the certificate of Lemma 4.6.1).

## Main statements

* `fTilde_eq_affine`: `F̃` is affine in `A ∈ [0, A_max]` (Step 5).
* `fTilde_ge`: `F̃ ≥ F_♭ = 1/17473` (4.5.10).
* `weight_ge`: `1 + (1 - χ) p A ≥ 1/4180` (Conclusion, the weight `w`).
* `q62_ge_signed`: (Steps 3(d), 4 and the Conclusion) if `w (1 + p a A) = 1`, the derivative
  identity `w - χ w_χ - z a w² = w² [H₀ + χ a² p β K_χ]` holds and
  `0 ≤ χ a² β K_χ ≤ (A_max + χ)(1 - A/A_max)` (Lemma 4.5.2 after multiplication by
  `χ a² β`), then the reduced form (4.5.6) is at least `|Z|²/106000`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §4.5 (proof of Lemma 4.5.1, (4.5.5)–(4.5.10)) and
  §4.6 (Lemma 4.6.1, (4.6.1)).
-/

public section

namespace Dockery.Internal.MIX

open Dockery.Internal.ALG3
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `q = 199/10` (Section 4). -/
@[expose] noncomputable def qMix : ℝ := 199 / 10

/-- `A_max = q β (1 - χ) - χ` (4.5.3). -/
@[expose] noncomputable def aMaxMix (β x : ℝ) : ℝ := qMix * β * (1 - x) - x

/-- `D = 2 + 2 q β = 2 + q (2 - v)`, `v = 2(1 - β)` (Lemma 4.6.1). -/
@[expose] noncomputable def dMix (β : ℝ) : ℝ := 2 + 2 * qMix * β

/-- `κ = 1 - (1 - β)(1 - χ)` (4.3.1). -/
@[expose] noncomputable def kappaMix (β x : ℝ) : ℝ := 1 - (1 - β) * (1 - x)

/-- `F_*` of Lemma 4.6.1: `F̃` at `A = A_max`, i.e. `fGen κ χ (1-χ) (1-β) p p' A_max`. -/
@[expose] noncomputable def fStarMix (β x p p' : ℝ) : ℝ :=
  fGen (kappaMix β x) x (1 - x) (1 - β) p p' (aMaxMix β x)

/-- `H̃` of (4.5.5), with `min p 0` covering both cases. -/
@[expose] noncomputable def hTilde (β x p p' A : ℝ) : ℝ :=
  hZero (kappaMix β x) x (1 - x) p p' A + min p 0 * (aMaxMix β x + x) * (1 - A / aMaxMix β x)

/-- `F̃ = κ H̃ - (1 - β)(1 - χ) χ A (1 + p)²` of (4.5.7). -/
@[expose] noncomputable def fTilde (β x p p' A : ℝ) : ℝ :=
  kappaMix β x * hTilde β x p p' A - (1 - β) * (1 - x) * (x * A) * (1 + p) ^ 2

/-- The value of `F̃` at `A = 0` (Step 5): `κ(κ - χ p)` for `p ≥ 0`, `κ(κ + p A_max)` for
`p < 0`. -/
@[expose] noncomputable def fTildeZero (β x p : ℝ) : ℝ :=
  kappaMix β x * (kappaMix β x - x * p + min p 0 * (aMaxMix β x + x))

/-- **Step 5**: `F̃` is affine in `A`, `F̃ = (1 - A/A_max) F̃(0) + (A/A_max) F_*`. -/
theorem fTilde_eq_affine (β x p p' A : ℝ) (hA : aMaxMix β x ≠ 0) :
    fTilde β x p p' A = (1 - A / aMaxMix β x) * fTildeZero β x p +
      A / aMaxMix β x * fStarMix β x p p' := by
  unfold fTilde hTilde fTildeZero fStarMix fGen hZero
  field_simp
  ring

theorem kappaMix_ge {β x : ℝ} (hβ0 : 1 / 2 ≤ β) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 / 2 ≤ kappaMix β x := by
  unfold kappaMix; nlinarith

theorem dMix_pos {β : ℝ} (hβ0 : 1 / 2 ≤ β) : 0 < dMix β := by
  unfold dMix qMix; linarith

theorem dMix_le {β : ℝ} (hβ1 : β ≤ 1) : dMix β ≤ 209 / 5 := by
  unfold dMix qMix; linarith

/-- `F̃(0) ≥ 1/8360` from the second and third inequalities of (4.6.1) and `κ ≥ 1/2`. -/
theorem fTildeZero_ge {β x p : ℝ} (hβ0 : 1 / 2 ≤ β) (hβ1 : β ≤ 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (h2 : 1 / 100 < dMix β * (kappaMix β x - x * p))
    (h3 : 1 / 100 < dMix β * (kappaMix β x + p * aMaxMix β x)) :
    1 / 8360 ≤ fTildeZero β x p := by
  have hk := kappaMix_ge hβ0 hx0 hx1
  have hD := dMix_pos hβ0
  have hDle := dMix_le hβ1
  have hin : 1 / 4180 ≤ kappaMix β x - x * p + min p 0 * (aMaxMix β x + x) := by
    have e : ∀ y : ℝ, 1 / 100 < dMix β * y → 1 / 4180 ≤ y := fun y hy => by
      by_contra hc
      rw [not_le] at hc
      have : dMix β * y ≤ 209 / 5 * (1 / 4180) := by
        rcases le_or_gt y 0 with hy0 | hy0
        · nlinarith
        · exact mul_le_mul hDle hc.le hy0.le (by norm_num)
      norm_num at this; linarith
    rcases le_or_gt 0 p with hp | hp
    · rw [min_eq_right hp]; simpa using e _ h2
    · rw [min_eq_left hp.le]
      have := e _ h3
      linarith
  unfold fTildeZero
  have : 1 / 2 * (1 / 4180) ≤ kappaMix β x * (kappaMix β x - x * p + min p 0 *
      (aMaxMix β x + x)) := mul_le_mul hk hin (by norm_num) (by linarith)
  linarith

/-- `F_* ≥ 5/87362` from the first inequality of (4.6.1), `D ≤ 209/5`. -/
theorem fStarMix_ge {β x p p' : ℝ} (hβ0 : 1 / 2 ≤ β) (hβ1 : β ≤ 1)
    (h1 : 1 / 10 < dMix β ^ 2 * fStarMix β x p p') :
    5 / 87362 ≤ fStarMix β x p p' := by
  have hD := dMix_pos hβ0
  have hDle := dMix_le hβ1
  have hD2 : dMix β ^ 2 ≤ (209 / 5) ^ 2 := pow_le_pow_left₀ hD.le hDle 2
  by_contra hc
  rw [not_le] at hc
  have hF : 0 < fStarMix β x p p' := by
    by_contra hF; rw [not_lt] at hF
    have : dMix β ^ 2 * fStarMix β x p p' ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hF
    linarith
  have : dMix β ^ 2 * fStarMix β x p p' ≤ (209 / 5) ^ 2 * (5 / 87362) :=
    mul_le_mul hD2 hc.le hF.le (by norm_num)
  norm_num at this; linarith

/-- **(4.5.10)**: `F̃ ≥ F_♭ = 1/17473` for `0 ≤ A ≤ A_max`. -/
theorem fTilde_ge {β x p p' A : ℝ} (hβ0 : 1 / 2 ≤ β) (hβ1 : β ≤ 1) (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) (hAm : 0 < aMaxMix β x) (hA0 : 0 ≤ A) (hA1 : A ≤ aMaxMix β x)
    (h1 : 1 / 10 < dMix β ^ 2 * fStarMix β x p p')
    (h2 : 1 / 100 < dMix β * (kappaMix β x - x * p))
    (h3 : 1 / 100 < dMix β * (kappaMix β x + p * aMaxMix β x)) :
    1 / 17473 ≤ fTilde β x p p' A := by
  rw [fTilde_eq_affine β x p p' A hAm.ne']
  have hF0 := fTildeZero_ge hβ0 hβ1 hx0 hx1 h2 h3
  have hFs := fStarMix_ge (p' := p') hβ0 hβ1 h1
  have ht0 : 0 ≤ A / aMaxMix β x := div_nonneg hA0 hAm.le
  have ht1 : A / aMaxMix β x ≤ 1 := (div_le_one hAm).mpr hA1
  have : 1 / 17473 ≤ (1 - A / aMaxMix β x) * (1 / 8360) + A / aMaxMix β x * (5 / 87362) := by
    nlinarith
  nlinarith

/-- **The weight `w`** (Conclusion of Lemma 4.5.1): `1 + (1 - χ) p A ≥ 1/4180` for
`0 ≤ A ≤ A_max`, from the fourth inequality of (4.6.1). -/
theorem weight_ge {β x p A : ℝ} (hβ0 : 1 / 2 ≤ β) (hβ1 : β ≤ 1)
    (hAm : 0 < aMaxMix β x) (hA0 : 0 ≤ A) (hA1 : A ≤ aMaxMix β x)
    (h4 : 1 / 100 < dMix β * (1 + p * (1 - x) * aMaxMix β x)) :
    1 / 4180 ≤ 1 + p * (1 - x) * A := by
  have hD := dMix_pos hβ0
  have hDle := dMix_le hβ1
  have hend : 1 / 4180 ≤ 1 + p * (1 - x) * aMaxMix β x := by
    by_contra hc
    rw [not_le] at hc
    have : dMix β * (1 + p * (1 - x) * aMaxMix β x) ≤ 209 / 5 * (1 / 4180) := by
      rcases le_or_gt (1 + p * (1 - x) * aMaxMix β x) 0 with hy0 | hy0
      · nlinarith
      · exact mul_le_mul hDle hc.le hy0.le (by norm_num)
    norm_num at this; linarith
  set t := A / aMaxMix β x with ht
  have ht0 : 0 ≤ t := div_nonneg hA0 hAm.le
  have ht1 : t ≤ 1 := (div_le_one hAm).mpr hA1
  have hAt : A = t * aMaxMix β x := by rw [ht]; field_simp
  have e : 1 + p * (1 - x) * A = (1 - t) * 1 + t * (1 + p * (1 - x) * aMaxMix β x) := by
    rw [hAt]; ring
  rw [e]
  nlinarith

/-- `X = (1 - β)(1 - χ) χ A ≤ q/27 = 199/270` for `0 ≤ A ≤ A_max` (Conclusion). -/
theorem xMix_le {β x A : ℝ} (hβ0 : 1 / 2 ≤ β) (hβ1 : β ≤ 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hA1 : A ≤ aMaxMix β x) :
    (1 - β) * (1 - x) * (x * A) ≤ 199 / 270 := by
  have hz : 0 ≤ (1 - β) * (1 - x) * x := mul_nonneg (mul_nonneg (by linarith) (by linarith)) hx0
  have h1 : (1 - β) * (1 - x) * (x * A) ≤ (1 - β) * (1 - x) * x * (qMix * β * (1 - x)) := by
    have : A ≤ qMix * β * (1 - x) := by unfold aMaxMix at hA1; linarith
    have := mul_le_mul_of_nonneg_left this hz
    linarith
  have hb : β * (1 - β) ≤ 1 / 4 := by nlinarith [sq_nonneg (β - 1 / 2)]
  have hc : x * (1 - x) ^ 2 ≤ 4 / 27 := by
    nlinarith [mul_nonneg (sq_nonneg (3 * x - 1)) (show (0 : ℝ) ≤ 4 - 3 * x by linarith)]
  have hb0 : 0 ≤ β * (1 - β) := mul_nonneg (by linarith) (by linarith)
  have hc0 : 0 ≤ x * (1 - x) ^ 2 := mul_nonneg hx0 (sq_nonneg _)
  have e : (1 - β) * (1 - x) * x * (qMix * β * (1 - x)) =
      qMix * (β * (1 - β)) * (x * (1 - x) ^ 2) := by ring
  have : qMix * (β * (1 - β)) * (x * (1 - x) ^ 2) ≤ qMix * (1 / 4) * (4 / 27) := by
    unfold qMix
    have := mul_le_mul hb hc hc0 (by norm_num)
    nlinarith
  unfold qMix at this e h1
  linarith

/-- `X (1 + p)² ≤ 3.03` from `X ≤ 199/270` and `|p| ≤ 1.02501`. -/
theorem xMix_mul_sq_le {X p : ℝ} (hX : X ≤ 199 / 270)
    (hP : |p| ≤ 102501 / 100000) : X * (1 + p) ^ 2 ≤ 303 / 100 := by
  have hp2 : (1 + p) ^ 2 ≤ (1 + 102501 / 100000) ^ 2 := by
    rw [abs_le] at hP
    nlinarith
  have := mul_le_mul hX hp2 (sq_nonneg _) (by norm_num)
  norm_num at this ⊢; linarith

/-- **Steps 3(d), 4 and the Conclusion of Lemma 4.5.1, at one point.** Notation of the module
docstring, `q = 199/10`, `1/2 ≤ β ≤ 1`, `0 ≤ χ ≤ 1`, `0 ≤ A ≤ A_max`, `A_max > 0`. Assume the
four inequalities (4.6.1) at `(χ, β)`, `|p| ≤ 1.02501` (4.5.9), `r = χ A`, `w (1 + p a A) = 1`,
the derivative identity `w - χ w_χ - z a w² = w² [H₀ + χ a² p β K_χ]` (Step 3(d)) and the two
bounds of Lemma 4.5.2 in the form `0 ≤ K_χ`, `χ a² β K_χ ≤ (A_max + χ)(1 - A/A_max)`. Then the
reduced form (4.5.6) is at least `|Z|²/106000` for all `Z`, `Z₂`. -/
theorem q62_ge_signed {β x p p' A r w wx Kx : ℝ} (hβ0 : 1 / 2 ≤ β) (hβ1 : β ≤ 1)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hAm : 0 < aMaxMix β x) (hA0 : 0 ≤ A)
    (hA1 : A ≤ aMaxMix β x)
    (h1 : 1 / 10 < dMix β ^ 2 * fStarMix β x p p')
    (h2 : 1 / 100 < dMix β * (kappaMix β x - x * p))
    (h3 : 1 / 100 < dMix β * (kappaMix β x + p * aMaxMix β x))
    (hP : |p| ≤ 102501 / 100000)
    (hr : r = x * A) (hw : w * (1 + p * (1 - x) * A) = 1)
    (hwx : w - x * wx - (1 - β) * (1 - x) * w ^ 2 =
      w ^ 2 * (hZero (kappaMix β x) x (1 - x) p p' A + x * (1 - x) ^ 2 * p * β * Kx))
    (hKx0 : 0 ≤ Kx)
    (hKx1 : x * (1 - x) ^ 2 * β * Kx ≤ (aMaxMix β x + x) * (1 - A / aMaxMix β x)) :
    ∀ Z U₀ : E, 1 / 106000 * ‖Z‖ ^ 2 ≤
      kappaMix β x * ‖Z‖ ^ 2 -
        2 * (1 - β) * (x * (1 - w) + (1 - x) * w * r) * ⟪U₀, Z⟫ +
        (1 - β) * (1 - x) * r * (w - x * wx - (1 - β) * (1 - x) * w ^ 2) * ‖U₀‖ ^ 2 := by
  intro Z U₀
  set k := kappaMix β x with hkdef
  set z := 1 - β with hzdef
  set a := 1 - x with hadef
  set H := hZero k x a p p' A with hHdef
  set Ht := hTilde β x p p' A with hHtdef
  set F := fTilde β x p p' A with hFdef
  have hk := kappaMix_ge hβ0 hx0 hx1
  have hz : 0 ≤ z := by rw [hzdef]; linarith
  have ha : 0 ≤ a := by rw [hadef]; linarith
  have hr0 : 0 ≤ r := hr ▸ mul_nonneg hx0 hA0
  set X := z * a * r with hXdef
  have hX0 : 0 ≤ X := mul_nonneg (mul_nonneg hz ha) hr0
  have hF := fTilde_ge hβ0 hβ1 hx0 hx1 hAm hA0 hA1 h1 h2 h3 (p' := p')
  rw [← hFdef] at hF
  have hFeq : F = k * Ht - X * (1 + p) ^ 2 := by
    rw [hFdef, fTilde, hXdef, hr]
  -- `H̃ > 0`
  have hHtpos : 0 < Ht := by
    have : 0 < k * Ht := by nlinarith [mul_nonneg hX0 (sq_nonneg (1 + p))]
    exact pos_of_mul_pos_right this (by linarith)
  -- the extra term dominates the correction: `H + χ a² p β K_χ ≥ H̃`
  have hextra : Ht ≤ H + x * a ^ 2 * p * β * Kx := by
    have hcorr : min p 0 * (aMaxMix β x + x) * (1 - A / aMaxMix β x) ≤
        x * a ^ 2 * p * β * Kx := by
      rcases le_or_gt 0 p with hp | hp
      · rw [min_eq_right hp, zero_mul, zero_mul]
        have : 0 ≤ x * a ^ 2 * β * Kx :=
          mul_nonneg (mul_nonneg (mul_nonneg hx0 (sq_nonneg a)) (by linarith)) hKx0
        nlinarith
      · rw [min_eq_left hp.le]
        have e : x * a ^ 2 * p * β * Kx = p * (x * a ^ 2 * β * Kx) := by ring
        rw [e, mul_assoc]
        exact mul_le_mul_of_nonpos_left hKx1 hp.le
    rw [hHtdef, hTilde, ← hkdef, ← hadef, ← hHdef]
    linarith
  rw [cross_coeff_eq hw hr, hwx]
  set δ := X * (1 + p) ^ 2 / Ht with hδ
  have hδ0 : 0 ≤ δ := div_nonneg (mul_nonneg hX0 (sq_nonneg _)) hHtpos.le
  have hkδ : k - δ = F / Ht := by
    rw [hδ, hFeq]; field_simp
  set c := z * a * r * (w ^ 2 * (H + x * a ^ 2 * p * β * Kx)) with hc
  have hc0' : X * (w ^ 2 * Ht) ≤ c := by
    rw [hc, ← hXdef]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hextra (sq_nonneg w)) hX0
  have hc0 : 0 ≤ c := le_trans (mul_nonneg hX0 (mul_nonneg (sq_nonneg w) hHtpos.le)) hc0'
  set b := z * (a * w * r * (1 + p)) with hb
  have hbc : b ^ 2 ≤ δ * c := by
    have h1' : δ * (X * (w ^ 2 * Ht)) = b ^ 2 := by
      rw [hδ, hb, hXdef]; field_simp
    rw [← h1']
    exact mul_le_mul_of_nonneg_left hc0' hδ0
  have hcs : |⟪U₀, Z⟫| ≤ ‖U₀‖ * ‖Z‖ := abs_real_inner_le_norm U₀ Z
  have hq := quad_nonneg (s := ‖Z‖) (t := ‖U₀‖) hδ0 hc0 (b := |b|) (by rw [sq_abs]; exact hbc)
  have hbi : b * ⟪U₀, Z⟫ ≤ |b| * (‖U₀‖ * ‖Z‖) := by
    calc b * ⟪U₀, Z⟫ ≤ |b * ⟪U₀, Z⟫| := le_abs_self _
      _ = |b| * |⟪U₀, Z⟫| := abs_mul _ _
      _ ≤ |b| * (‖U₀‖ * ‖Z‖) := mul_le_mul_of_nonneg_left hcs (abs_nonneg b)
  -- the constant: `F̃/H̃ ≥ 1/106000`
  have hY : X * (1 + p) ^ 2 ≤ 303 / 100 := by
    have hXle : X ≤ 199 / 270 := by
      have := xMix_le hβ0 hβ1 hx0 hx1 hA1
      rw [hXdef, hzdef, hadef, hr]; exact this
    exact xMix_mul_sq_le hXle hP
  have hconst : 1 / 106000 ≤ k - δ := by
    rw [hkδ, le_div_iff₀ hHtpos]
    have hkH : k * Ht = F + X * (1 + p) ^ 2 := by rw [hFeq]; ring
    have hH2 : 1 / 2 * Ht ≤ k * Ht := mul_le_mul_of_nonneg_right hk hHtpos.le
    linarith
  have hmain : (k - δ) * ‖Z‖ ^ 2 ≤ k * ‖Z‖ ^ 2 - 2 * b * ⟪U₀, Z⟫ + c * ‖U₀‖ ^ 2 := by
    have e1 : |b| * (‖U₀‖ * ‖Z‖) = |b| * ‖Z‖ * ‖U₀‖ := by ring
    rw [e1] at hbi
    linarith
  have e2 : z * a * r * (w ^ 2 * (H + x * a ^ 2 * p * β * Kx)) = c := rfl
  calc 1 / 106000 * ‖Z‖ ^ 2 ≤ (k - δ) * ‖Z‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hconst (sq_nonneg _)
    _ ≤ k * ‖Z‖ ^ 2 - 2 * b * ⟪U₀, Z⟫ + c * ‖U₀‖ ^ 2 := hmain
    _ = _ := by rw [hb, hc]; ring

end Dockery.Internal.MIX
