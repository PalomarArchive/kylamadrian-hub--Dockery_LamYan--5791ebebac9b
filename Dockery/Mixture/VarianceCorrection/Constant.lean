/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Mixture.VarianceCorrection.Algebra
public import Dockery.Certificates.Bernstein.VarianceCorrectionPolynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The variance correction for `q ≤ 18`: the quadratic form with an explicit constant

The variance-correction lemma for rate excesses `q ≤ 18` with a nonnegative polynomial
correction (the joint paper proves a version with `q = 199/10` and a signed correction,
Lemma 4.5.1), with the choice:
`v = 2(1 - β) ∈ [0, 1]`, `z = v/2`, `a = 1 - x`, `k = 1 - z a`,
`p = v x² (116 - 192x + 159x²)/100`, `0 ≤ A ≤ 18 β (1 - x) - x`, `K_x ≥ 0`.
Combining the Bernstein certificate `F ≥ 1/1000` with the general reduction of
`Dockery.Internal.ALG3.q62_ge_of_fDet_pos` and the bound `H₀ ≤ 200`, the reduced quadratic form
`k|Z|² - 2z[x(1 - w) + a w r]U₀·Z + z a r[w - x w_x - z a w²]|U₀|²` is at least
`|Z|²/200000`, uniformly in all data (including `z = 0`).

## Main statements

* `fDet_eq_fGen`: BERN's `fDet` is `fGen` at the polynomial choice.
* `hZero_le`: `H₀ ≤ 200` on the parameter range.
* `q62_ge_const`: `H₀ > 0` and the reduced form is `≥ |Z|²/200000`.
-/

public section

namespace Dockery.Internal.ALG3

open scoped RealInnerProductSpace
open Dockery.Internal.Bernstein

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- BERN's `fDet` is the general determinant expression `fGen` at `k = kOf`, `a = 1 - x`, `z = v/2`,
`p = pPoly`, `p' = pDeriv`. -/
theorem fDet_eq_fGen (x v A : ℝ) :
    fDet x v A = fGen (kOf x v) x (1 - x) (v / 2) (pPoly x v) (pDeriv x v) A := by
  unfold fDet fGen; ring

/-- `x (1 - x) p' ≤ 868/100` on `[0, 1]²`. -/
theorem mul_pDeriv_le (x v : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    x * (1 - x) * pDeriv x v ≤ 868 / 100 := by
  unfold pDeriv
  have hq : 0 < 232 - 576 * x + 636 * x ^ 2 := by nlinarith [sq_nonneg (x - 12 / 25)]
  have hB0 : 0 ≤ 232 * x - 576 * x ^ 2 + 636 * x ^ 3 := by
    have : 232 * x - 576 * x ^ 2 + 636 * x ^ 3 = x * (232 - 576 * x + 636 * x ^ 2) := by ring
    rw [this]; positivity
  have hB1 : 232 * x - 576 * x ^ 2 + 636 * x ^ 3 ≤ 868 := by
    nlinarith [pow_le_one₀ (n := 3) hx0 hx1, sq_nonneg x]
  have hvB : v * (232 * x - 576 * x ^ 2 + 636 * x ^ 3) / 100 ≤ 868 / 100 := by
    have : v * (232 * x - 576 * x ^ 2 + 636 * x ^ 3) ≤ 868 := by nlinarith
    linarith
  have hvB0 : 0 ≤ v * (232 * x - 576 * x ^ 2 + 636 * x ^ 3) / 100 := by positivity
  have hxa0 : 0 ≤ x * (1 - x) := mul_nonneg hx0 (by linarith)
  have hxa1 : x * (1 - x) ≤ 1 := by nlinarith
  calc x * (1 - x) * (v * (232 * x - 576 * x ^ 2 + 636 * x ^ 3) / 100)
      ≤ 1 * (v * (232 * x - 576 * x ^ 2 + 636 * x ^ 3) / 100) :=
        mul_le_mul_of_nonneg_right hxa1 hvB0
    _ ≤ 868 / 100 := by linarith

/-- The denominator bound: `H₀ = k - x p + A((1 - 3x) p + x a p') ≤ 200` for
`x, v ∈ [0, 1]` and `0 ≤ A ≤ 18 β (1 - x) - x`. -/
theorem hZero_le (x v A : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hA0 : 0 ≤ A) (hA1 : A ≤ aMax x v) :
    hZero (kOf x v) x (1 - x) (pPoly x v) (pDeriv x v) A ≤ 200 := by
  unfold hZero
  have hp0 := pPoly_nonneg x v hv0
  have hp1 := pPoly_le x v hx0 hx1 hv0 hv1
  have hpd := mul_pDeriv_le x v hx0 hx1 hv0 hv1
  have hk : kOf x v ≤ 1 := by
    unfold kOf; nlinarith
  have hS : (1 - 3 * x) * pPoly x v + x * (1 - x) * pDeriv x v ≤ 10 := by nlinarith
  have hA18 : A ≤ 18 := by
    have : aMax x v ≤ 18 := by unfold aMax; nlinarith
    linarith
  have hAS : A * ((1 - 3 * x) * pPoly x v + x * (1 - x) * pDeriv x v) ≤ A * 10 :=
    mul_le_mul_of_nonneg_left hS hA0
  nlinarith

/-- The variance correction for `q ≤ 18`, quadratic-form step with an explicit constant. For
`x, v ∈ [0, 1]`,
`β = 1 - v/2`, `z = v/2`, `a = 1 - x`, `k = kOf x v`, `p = pPoly x v`, `p' = pDeriv x v`,
`0 ≤ A ≤ 18 β (1 - x) - x`, `r = x A`, `w (1 + p a A) = 1`, `K_x ≥ 0` and the derivative
identity for `w_x` (`w_sub_eq`): `H₀ > 0` and the reduced form is at least `|Z|²/200000`. -/
theorem q62_ge_const {x v A r w wx Kx : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hv0 : 0 ≤ v)
    (hv1 : v ≤ 1) (hA0 : 0 ≤ A) (hA1 : A ≤ aMax x v) (hKx : 0 ≤ Kx) (hr : r = x * A)
    (hw : w * (1 + pPoly x v * (1 - x) * A) = 1)
    (hwx : w - x * wx - v / 2 * (1 - x) * w ^ 2 =
      w ^ 2 * (hZero (kOf x v) x (1 - x) (pPoly x v) (pDeriv x v) A +
        x * (1 - x) ^ 2 * pPoly x v * (1 - v / 2) * Kx)) :
    0 < hZero (kOf x v) x (1 - x) (pPoly x v) (pDeriv x v) A ∧ ∀ Z U₀ : E,
      1 / 200000 * ‖Z‖ ^ 2 ≤
        kOf x v * ‖Z‖ ^ 2 - 2 * (v / 2) * (x * (1 - w) + (1 - x) * w * r) * ⟪U₀, Z⟫ +
          v / 2 * (1 - x) * r * (w - x * wx - v / 2 * (1 - x) * w ^ 2) * ‖U₀‖ ^ 2 := by
  have hF := one_div_thousand_le_fDet x v A hx0 hx1 hv0 hv1 hA0 hA1
  rw [fDet_eq_fGen] at hF
  have hk : 0 < kOf x v := by have := half_le_kOf x v hx0 hx1 hv1; linarith
  obtain ⟨hH, hQ⟩ := q62_ge_of_fDet_pos (E := E) hk (by positivity) (by linarith) hx0 hA0
    (by linarith) (pPoly_nonneg x v hv0) hKx hr hw hwx (by linarith)
  refine ⟨hH, fun Z U₀ => le_trans ?_ (hQ Z U₀)⟩
  have hH200 := hZero_le x v A hx0 hx1 hv0 hv1 hA0 hA1
  have hc : 1 / 200000 ≤ fGen (kOf x v) x (1 - x) (v / 2) (pPoly x v) (pDeriv x v) A /
      hZero (kOf x v) x (1 - x) (pPoly x v) (pDeriv x v) A := by
    rw [le_div_iff₀ hH]; nlinarith
  exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)

end Dockery.Internal.ALG3
