/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The pointwise algebra of the variance correction

The algebra of the variance correction (cf. the joint paper, proof of Lemma 4.5.1, Step 2,
which does the same for a correction `p` of either sign), from the integrand
`k|Z|² - 2zxU₀·Z + r|Z - D₀|²` to the reduction to a determinant bound.
Everything here is pointwise (one spatial point, one value of the integration variable `τ`):
vectors live in a real inner product space `E`, and the scalars are those of the change of
variable (`l`, `τ`, `x`, `k`, `D₀`, `U₀` are `Λ`, `ψ`, `χ`, `κ`, `Z₁`, `Z₂` of the joint paper,
(4.3.1)–(4.3.2)),

`x = M/l`, `a = 1 - x`, `z = 1 - β`, `k = 1 - z a`, `r = V/l²`, `A = r/x = a β K - x`,
`D₀ = Y + x h`, `U₀ = Y + x h/2`, `Z = Y_τ`, `x_τ = -a r`, `w = 1/(1 + p a A)`,
`G = -z x w |U₀|²`.

## Main statements

* `integrand_sub_deriv_eq`: the integrand `k|Z|² - 2zxU₀·Z + r|Z - D₀|²` minus `G_τ`
  (this difference is `𝒯` of (4.3.3) of the joint paper) equals an expanded expression.
* `expanded_eq_q62_add_sq`, `q62_le_expanded`: completing the square in `D₀` leaves the reduced
  quadratic form `k|Z|² - 2z[x(1 - w) + awr] U₀·Z + zar[w - x w_x - zaw²]|U₀|²`, with
  remainder `r |D₀ - Z - z a w U₀|²`.
* `integrand_sub_deriv_ge_q62`: the two steps combined, for `r ≥ 0`.
* `hasDerivAt_G`: `G_τ` is the `τ`-derivative of `G = -z x w |U₀|²`.
* `w_sub_eq`: `w - x w_x - z a w² = w² [k - x p + A((1-3x)p + x a p') + x a² p β K_x]`,
  assuming only `a A_x = -(1 + A) + a² β K_x`; `aDeriv_rel` derives this relation from
  `A = a β K - x`, and `aDeriv_eq_div` gives the form `A_x = -(1+A)/a + a β K_x`.
* `cross_coeff_eq`: `x (1 - w) + a w r = a w r (1 + p)`.
* `fDet_eq_k_mul_h0_sub`: `F = k H₀ - z a r (1 + p)²` (so the determinant of the reduced form
  is `z a r w² F`), and `fGen_p_zero`: for `p = 0` the determinant test `F > 0` is
  `k² - z a r > 0`.
* `q62_ge_of_fDet_pos`: if `F > 0`, `K_x ≥ 0` and the signs of the change of variable hold, then
  `H₀ > 0` and the reduced form is at least `(F/H₀) |Z|²` for all `U₀`, including `z = 0`.
* `ds_conversion`: the change `dτ = l ds` with `l ≤ 20`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, (4.3.1)–(4.3.3), proof of Lemma 4.5.1 (Step 2) and
  Appendix C, (C.9)–(C.10).
-/

public section

namespace Dockery.Internal.ALG3

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Subtracting `G_τ` and completing the square in `D₀` -/

/-- The integrand `k|Z|² - 2zxU₀·Z + r|Z - D₀|²` minus `G_τ`, with `G = -z x w |U₀|²`, `x_τ = -a r`,
`w_τ = w_x x_τ`, `U₀_τ = Z + x_τ h/2`, equals the expanded expression
`k|Z|² + r|Z - D₀|² - 2zx(1 - w) U₀·Z + zar[(w - x w_x)|U₀|² - 2w U₀·D₀]`.
Only `D₀ = U₀ + x h/2` is used (it follows from `D₀ = Y + x h`, `U₀ = Y + x h/2`). -/
theorem integrand_sub_deriv_eq (Z U₀ D₀ h : E) (x a r z k w wx : ℝ)
    (hD₀ : D₀ = U₀ + (x / 2) • h) :
    k * ‖Z‖ ^ 2 - 2 * z * x * ⟪U₀, Z⟫ + r * ‖Z - D₀‖ ^ 2 -
        (-z * ((-a * r) * w + x * (wx * (-a * r))) * ‖U₀‖ ^ 2 -
          2 * z * x * w * ⟪U₀, Z + ((-a * r) / 2) • h⟫) =
      k * ‖Z‖ ^ 2 + r * ‖Z - D₀‖ ^ 2 - 2 * z * x * (1 - w) * ⟪U₀, Z⟫ +
        z * a * r * ((w - x * wx) * ‖U₀‖ ^ 2 - 2 * w * ⟪U₀, D₀⟫) := by
  subst hD₀
  simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
  ring

/-- Completing the square in `D₀`: the expanded expression equals the reduced form
`k|Z|² - 2z[x(1 - w) + awr] U₀·Z + zar[w - x w_x - zaw²]|U₀|²`,
plus `r |D₀ - Z - zaw U₀|²`. -/
theorem expanded_eq_q62_add_sq (Z U₀ D₀ : E) (x a r z k w wx : ℝ) :
    k * ‖Z‖ ^ 2 + r * ‖Z - D₀‖ ^ 2 - 2 * z * x * (1 - w) * ⟪U₀, Z⟫ +
        z * a * r * ((w - x * wx) * ‖U₀‖ ^ 2 - 2 * w * ⟪U₀, D₀⟫) =
      (k * ‖Z‖ ^ 2 - 2 * z * (x * (1 - w) + a * w * r) * ⟪U₀, Z⟫ +
          z * a * r * (w - x * wx - z * a * w ^ 2) * ‖U₀‖ ^ 2) +
        r * ‖D₀ - Z - (z * a * w) • U₀‖ ^ 2 := by
  rw [norm_sub_sq_real (D₀ - Z), norm_sub_sq_real D₀ Z, norm_sub_rev Z D₀,
    norm_sub_sq_real D₀ Z]
  simp only [inner_sub_left, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    real_inner_comm D₀ U₀, real_inner_comm Z U₀]
  ring_nf

/-- For `r ≥ 0`, the reduced form is a lower bound for the expanded expression. -/
theorem q62_le_expanded (Z U₀ D₀ : E) (x a r z k w wx : ℝ) (hr : 0 ≤ r) :
    k * ‖Z‖ ^ 2 - 2 * z * (x * (1 - w) + a * w * r) * ⟪U₀, Z⟫ +
        z * a * r * (w - x * wx - z * a * w ^ 2) * ‖U₀‖ ^ 2 ≤
      k * ‖Z‖ ^ 2 + r * ‖Z - D₀‖ ^ 2 - 2 * z * x * (1 - w) * ⟪U₀, Z⟫ +
        z * a * r * ((w - x * wx) * ‖U₀‖ ^ 2 - 2 * w * ⟪U₀, D₀⟫) := by
  rw [expanded_eq_q62_add_sq]
  have : 0 ≤ r * ‖D₀ - Z - (z * a * w) • U₀‖ ^ 2 := by positivity
  linarith

/-- Combined: the integrand minus `G_τ` is at least the reduced form, for `r ≥ 0`. -/
theorem integrand_sub_deriv_ge_q62 (Z U₀ D₀ h : E) (x a r z k w wx : ℝ)
    (hD₀ : D₀ = U₀ + (x / 2) • h) (hr : 0 ≤ r) :
    k * ‖Z‖ ^ 2 - 2 * z * (x * (1 - w) + a * w * r) * ⟪U₀, Z⟫ +
        z * a * r * (w - x * wx - z * a * w ^ 2) * ‖U₀‖ ^ 2 ≤
      k * ‖Z‖ ^ 2 - 2 * z * x * ⟪U₀, Z⟫ + r * ‖Z - D₀‖ ^ 2 -
        (-z * ((-a * r) * w + x * (wx * (-a * r))) * ‖U₀‖ ^ 2 -
          2 * z * x * w * ⟪U₀, Z + ((-a * r) / 2) • h⟫) := by
  rw [integrand_sub_deriv_eq Z U₀ D₀ h x a r z k w wx hD₀]
  exact q62_le_expanded Z U₀ D₀ x a r z k w wx hr

/-- The `τ`-derivative of `G = -z x w |U₀|²` (`z` constant): if `x`, `w`, `U₀` have
derivatives `x'`, `w'`, `U₀'` at `τ`, then `G` has derivative
`-z (x' w + x w') |U₀|² - 2 z x w U₀·U₀'`. With `x' = -a r`, `w' = w_x x'`,
`U₀' = Z + x' h/2` this is the `G_τ` of `integrand_sub_deriv_eq`. -/
theorem hasDerivAt_G {xf wf : ℝ → ℝ} {U : ℝ → E} {x' w' τ z : ℝ} {U' : E}
    (hx : HasDerivAt xf x' τ) (hw : HasDerivAt wf w' τ) (hU : HasDerivAt U U' τ) :
    HasDerivAt (fun t => -z * xf t * wf t * ‖U t‖ ^ 2)
      (-z * (x' * wf τ + xf τ * w') * ‖U τ‖ ^ 2 -
        2 * z * xf τ * wf τ * ⟪U τ, U'⟫) τ := by
  have h := (((hx.const_mul (-z)).fun_mul hw).fun_mul hU.norm_sq)
  convert h using 1
  ring

/-! ### The derivative identity for `w` -/

/-- The printed form `A_x = -(1 + A)/a + a β K_x` follows from `A = a β K - x`, `a = 1 - x`,
`a ≠ 0`. -/
theorem aDeriv_eq_div {K : ℝ → ℝ} {K' x β : ℝ} (hK : HasDerivAt K K' x) (ha : 1 - x ≠ 0) :
    HasDerivAt (fun y => (1 - y) * β * K y - y)
      (-(1 + ((1 - x) * β * K x - x)) / (1 - x) + (1 - x) * β * K') x := by
  have h1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
    simpa using (hasDerivAt_id' x).const_sub 1
  have h := ((h1.mul_const β).fun_mul hK).fun_sub (hasDerivAt_id' x)
  convert h using 1
  field_simp
  ring

/-- From `A = a β K - x`, `a = 1 - x`: the relation `a A_x = -(1 + A) + a² β K_x`
(the printed `A_x = -(1 + A)/a + a β K_x` multiplied by `a`; no `a ≠ 0` needed). -/
theorem aDeriv_rel {K : ℝ → ℝ} {K' x β : ℝ} (hK : HasDerivAt K K' x) :
    ∃ A', HasDerivAt (fun y => (1 - y) * β * K y - y) A' x ∧
      (1 - x) * A' = -(1 + ((1 - x) * β * K x - x)) + (1 - x) ^ 2 * β * K' := by
  refine ⟨-1 * β * K x + (1 - x) * β * K' - 1, ?_, by ring⟩
  have h1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
    simpa using (hasDerivAt_id' x).const_sub 1
  exact ((h1.mul_const β).fun_mul hK).fun_sub (hasDerivAt_id' x)

/-- The derivative identity of the variance correction (direct differentiation, using
`A_x = -(1 + A)/a + a β K_x`): with `a = 1 - x`, `k = 1 - z a`,
`w = 1/(1 + p a A)` and `w_x` its `x`-derivative (through `p` and `A`),
`w - x w_x - z a w² = w² [k - x p + A((1 - 3x) p + x a p') + x a² p β K_x]`.
Assumed: `p`, `A` differentiable at `x` with derivatives `p'`, `A'`,
`a A' = -(1 + A) + a² β K_x` (the relation for `A_x` above, times `a`), and `1 + p a A ≠ 0`. -/
theorem w_sub_eq {p A : ℝ → ℝ} {p' A' Kx x β z wx : ℝ} (hp : HasDerivAt p p' x)
    (hA : HasDerivAt A A' x)
    (hA' : (1 - x) * A' = -(1 + A x) + (1 - x) ^ 2 * β * Kx)
    (hc : 1 + p x * (1 - x) * A x ≠ 0)
    (hw : HasDerivAt (fun y => (1 + p y * (1 - y) * A y)⁻¹) wx x) :
    (1 + p x * (1 - x) * A x)⁻¹ - x * wx - z * (1 - x) * ((1 + p x * (1 - x) * A x)⁻¹) ^ 2 =
      ((1 + p x * (1 - x) * A x)⁻¹) ^ 2 *
        ((1 - z * (1 - x)) - x * p x + A x * ((1 - 3 * x) * p x + x * (1 - x) * p') +
          x * (1 - x) ^ 2 * p x * β * Kx) := by
  have hd : HasDerivAt (fun y => 1 + p y * (1 - y) * A y)
      (p' * (1 - x) * A x + p x * (-1) * A x + p x * (1 - x) * A') x := by
    have h1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
      simpa using (hasDerivAt_id' x).const_sub 1
    convert ((hp.fun_mul h1).fun_mul hA).const_add 1 using 1
    ring
  have hw' := hw.unique (hd.inv hc)
  subst hw'
  field_simp
  linear_combination (x * p x) * hA'

/-- `w_sub_eq` with `A = a β K - x` (`a = 1 - x`) and `K` differentiable at `x` with derivative
`K_x`: then `a A_x = -(1 + A) + a² β K_x` holds automatically (`aDeriv_rel`). -/
theorem w_sub_eq_of_K {p K : ℝ → ℝ} {p' Kx x β z wx : ℝ} (hp : HasDerivAt p p' x)
    (hK : HasDerivAt K Kx x)
    (hc : 1 + p x * (1 - x) * ((1 - x) * β * K x - x) ≠ 0)
    (hw : HasDerivAt (fun y => (1 + p y * (1 - y) * ((1 - y) * β * K y - y))⁻¹) wx x) :
    (1 + p x * (1 - x) * ((1 - x) * β * K x - x))⁻¹ - x * wx -
        z * (1 - x) * ((1 + p x * (1 - x) * ((1 - x) * β * K x - x))⁻¹) ^ 2 =
      ((1 + p x * (1 - x) * ((1 - x) * β * K x - x))⁻¹) ^ 2 *
        ((1 - z * (1 - x)) - x * p x +
          ((1 - x) * β * K x - x) * ((1 - 3 * x) * p x + x * (1 - x) * p') +
          x * (1 - x) ^ 2 * p x * β * Kx) := by
  obtain ⟨A', hA, hA'⟩ := aDeriv_rel (β := β) hK
  exact w_sub_eq (A := fun y => (1 - y) * β * K y - y) hp hA hA' hc hw

/-- `x (1 - w) + a w r = a w r (1 + p)`, from `w (1 + p a A) = 1` and `r = x A`. -/
theorem cross_coeff_eq {x a r w p A : ℝ} (hw : w * (1 + p * a * A) = 1) (hr : r = x * A) :
    x * (1 - w) + a * w * r = a * w * r * (1 + p) := by
  subst hr
  linear_combination (-x) * hw

/-! ### The determinant and the reduced quadratic form -/

/-- The determinant expression for general `p`:
`F = k (k - x p) + A {k [(1 - 3x) p + x a p'] - z x a (1 + p)²}`. -/
@[expose] noncomputable def fGen (k x a z p p' A : ℝ) : ℝ :=
  k * (k - x * p) + A * (k * ((1 - 3 * x) * p + x * a * p') - z * x * a * (1 + p) ^ 2)

/-- `H₀ = k - x p + A((1 - 3x) p + x a p')`. -/
@[expose] noncomputable def hZero (k x a p p' A : ℝ) : ℝ :=
  k - x * p + A * ((1 - 3 * x) * p + x * a * p')

/-- `F = k H₀ - z a r (1 + p)²` with `r = x A`. Equivalently the determinant of the reduced
form `k|Z|² - 2 z a w r (1 + p) U₀·Z + z a r w² H₀ |U₀|²` is `z a r w² F`. -/
theorem fDet_eq_k_mul_h0_sub (k x a z p p' A r : ℝ) (hr : r = x * A) :
    fGen k x a z p p' A = k * hZero k x a p p' A - z * a * r * (1 + p) ^ 2 := by
  subst hr; unfold fGen hZero; ring

/-- The determinant of the reduced form is `z a r w² F`. -/
theorem det_reduced_eq (k x a z p p' A r w : ℝ) (hr : r = x * A) :
    k * (z * a * r * w ^ 2 * hZero k x a p p' A) - (z * (a * w * r * (1 + p))) ^ 2 =
      z * a * r * w ^ 2 * fGen k x a z p p' A := by
  rw [fDet_eq_k_mul_h0_sub k x a z p p' A r hr]; ring

/-- With `p = 0` the determinant test `F > 0` is `k² - z a r > 0`. -/
theorem fGen_p_zero (k x a z A r : ℝ) (hr : r = x * A) :
    fGen k x a z 0 0 A = k ^ 2 - z * a * r := by
  subst hr; unfold fGen; ring

/-- A scalar `2 × 2` positivity fact: `δ s² - 2 b s t + c t² ≥ 0` if `δ, c ≥ 0`, `b² ≤ δ c`. -/
theorem quad_nonneg {δ b c s t : ℝ} (hδ : 0 ≤ δ) (hc : 0 ≤ c) (hb : b ^ 2 ≤ δ * c) :
    0 ≤ δ * s ^ 2 - 2 * b * s * t + c * t ^ 2 := by
  rcases hδ.lt_or_eq with hδ | hδ
  · have h : 0 ≤ δ * (δ * s ^ 2 - 2 * b * s * t + c * t ^ 2) := by
      nlinarith [sq_nonneg (δ * s - b * t), sq_nonneg t]
    exact nonneg_of_mul_nonneg_right (by linarith) hδ
  · subst hδ
    have hb0 : b = 0 := by nlinarith [sq_nonneg b]
    subst hb0
    nlinarith [sq_nonneg t]

/-- The quadratic-form conclusion of the variance correction. Assume the signs of the change of
variable
(`0 ≤ z, a, x, A, β, p`, `k > 0`, `r = x A`), `w (1 + p a A) = 1`, the derivative identity
`w - x w_x - z a w² = w² [H₀ + x a² p β K_x]` (`w_sub_eq`), `K_x ≥ 0` (joint paper, (4.5.2)),
and `F > 0`.
Then `H₀ > 0` and, for all `Z`, `U₀`, the reduced form is at least `(F/H₀) |Z|²`. This covers
`z = 0` (then the reduced form is `k|Z|² ≥ (F/H₀)|Z|²`) and `x a r w = 0`. -/
theorem q62_ge_of_fDet_pos {k x a z p p' A r w wx β Kx : ℝ} (hk : 0 < k) (hz : 0 ≤ z)
    (ha : 0 ≤ a) (hx : 0 ≤ x) (hA : 0 ≤ A) (hβ : 0 ≤ β) (hp : 0 ≤ p) (hKx : 0 ≤ Kx)
    (hr : r = x * A) (hw : w * (1 + p * a * A) = 1)
    (hwx : w - x * wx - z * a * w ^ 2 =
      w ^ 2 * (hZero k x a p p' A + x * a ^ 2 * p * β * Kx))
    (hF : 0 < fGen k x a z p p' A) :
    0 < hZero k x a p p' A ∧ ∀ Z U₀ : E,
      fGen k x a z p p' A / hZero k x a p p' A * ‖Z‖ ^ 2 ≤
        k * ‖Z‖ ^ 2 - 2 * z * (x * (1 - w) + a * w * r) * ⟪U₀, Z⟫ +
          z * a * r * (w - x * wx - z * a * w ^ 2) * ‖U₀‖ ^ 2 := by
  set H := hZero k x a p p' A with hH
  set F := fGen k x a z p p' A with hFdef
  have hr0 : 0 ≤ r := hr ▸ mul_nonneg hx hA
  have hzar : 0 ≤ z * a * r := mul_nonneg (mul_nonneg hz ha) hr0
  have hFH : F = k * H - z * a * r * (1 + p) ^ 2 := fDet_eq_k_mul_h0_sub k x a z p p' A r hr
  have hHpos : 0 < H := by
    have : 0 < k * H := by nlinarith [mul_nonneg hzar (sq_nonneg (1 + p))]
    exact pos_of_mul_pos_right this hk.le
  refine ⟨hHpos, fun Z U₀ => ?_⟩
  rw [cross_coeff_eq hw hr, hwx]
  set δ := z * a * r * (1 + p) ^ 2 / H with hδ
  have hkδ : k - F / H = δ := by
    rw [hδ, hFH]; field_simp; ring
  have hδ0 : 0 ≤ δ := by positivity
  set c := z * a * r * (w ^ 2 * (H + x * a ^ 2 * p * β * Kx)) with hc
  have hextra : 0 ≤ x * a ^ 2 * p * β * Kx := by positivity
  have hc0 : 0 ≤ c := by positivity
  set b := z * (a * w * r * (1 + p)) with hb
  have hbc : b ^ 2 ≤ δ * c := by
    have h1 : δ * (z * a * r * (w ^ 2 * H)) = b ^ 2 := by
      rw [hδ, hb]; field_simp
    have h2 : z * a * r * (w ^ 2 * H) ≤ c := by
      rw [hc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg w)) hzar
    rw [← h1]
    exact mul_le_mul_of_nonneg_left h2 hδ0
  have hcs : |⟪U₀, Z⟫| ≤ ‖U₀‖ * ‖Z‖ := abs_real_inner_le_norm U₀ Z
  have hq := quad_nonneg (s := ‖Z‖) (t := ‖U₀‖) hδ0 hc0 (b := |b|) (by rw [sq_abs]; exact hbc)
  have hbi : b * ⟪U₀, Z⟫ ≤ |b| * (‖U₀‖ * ‖Z‖) := by
    calc b * ⟪U₀, Z⟫ ≤ |b * ⟪U₀, Z⟫| := le_abs_self _
      _ = |b| * |⟪U₀, Z⟫| := abs_mul _ _
      _ ≤ |b| * (‖U₀‖ * ‖Z‖) := mul_le_mul_of_nonneg_left hcs (abs_nonneg b)
  have hF' : F / H = k - δ := by linarith
  rw [hF']
  have : z * a * r * (w ^ 2 * (H + x * a ^ 2 * p * β * Kx)) = c := rfl
  nlinarith

/-- The change of variable `dτ = l ds` (`dψ = Λ dσ` in the joint paper): if `Y_s = l Y_τ`
with `0 < l ≤ 20` and `c ≥ 0`, then `l · c |Y_τ|² ≥ (c/20) |Y_s|²` (the integrand in `s`). -/
theorem ds_conversion (Z Ys : E) {l c : ℝ} (hl : 0 < l) (hl20 : l ≤ 20) (hc : 0 ≤ c)
    (hYs : Ys = l • Z) : c / 20 * ‖Ys‖ ^ 2 ≤ l * (c * ‖Z‖ ^ 2) := by
  subst hYs
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hl]
  have hZ : 0 ≤ c * ‖Z‖ ^ 2 := by positivity
  have : c / 20 * (l * ‖Z‖) ^ 2 = l * (l / 20) * (c * ‖Z‖ ^ 2) := by ring
  rw [this]
  have hl' : l * (l / 20) ≤ l := by nlinarith
  exact mul_le_mul_of_nonneg_right hl' hZ

end Dockery.Internal.ALG3
