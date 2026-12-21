/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Mixture.Entropy.Phi
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The `s`-integral identities of the derivative of `ℋ` in pointwise form

The tilt integrals in the derivative of the exponential-mixture functional (joint paper,
Appendix C, (C.4)–(C.13); the joint paper writes `σ` for `s`), at one spatial point and one value
of the integration variable `s`. The tilted quantities are arbitrary functions of `s`:
`M, V : ℝ → ℝ` and `Y, Y_s : ℝ → E` (`E` a real inner product space), subject only to

`∂_s M = -V`, `∂_s Y = Y_s`, `∂_s Y_s = Y_ss` at the point `s`

(for the tilted family of the joint paper's (4.1.3) these are `hasDerivAt_tiltMean` and
`hasDerivAt_tiltVec`). With `T = (1 + M)Y - Y_s` every `s`-integral statement is stated as

*integrand difference = `∂_s C(s)` for an explicit `C`*, plus the explicit algebra at `s = 0`,

which is the form also checked symbolically outside Lean. Combined with the `s`-integral
exchange (hypothesis E1–E6) and `C(∞) = 0`, they give (C.4), (C.6)–(C.10) and the
non-integral terms of §C.6.

## Main statements

* `hasDerivAt_tVec`: `∂_s T = (1 + M)Y_s - VY - Y_ss`.
* `hasDerivAt_qPrim` (`𝒬` of (C.4)): `qInt - qLine3 = ∂_s[φ'Y·T - φ''|Y_s|²/2]`, where
  `qInt = φ''Y_s·∂_sT + φ'∂_s(Y·T)` is the integrand before the integration by parts in `s` and
  `qLine3` the integrand of the `s`-integral in `𝒬`.
* `hasDerivAt_jPrim` (`𝒥` of (C.4)): `jInt + φ''_y V T = -∂_s[φ'_y T]`, `jInt = -φ'_y ∂_sT`.
* `hasDerivAt_cPrim` ((C.6), (C.7)): `qInt + h·jInt - iInt = ∂_s C`,
  `C = φ'Y·T - φ''|Y_s|²/2 - φ'_y h·T + (φ + φ_y - M²φ''/2)|h|²`.
* `endpoint_55`: the `s = 0` algebra of (C.6), including the `h·W` coefficient `E₀ - μR`
  (`hW_coeff`).
* `iInt_change_of_variable` ((C.9)): `β² iInt = l · i57` (`dτ = l ds`), and
  `iInt_before_tau` ((C.8), the form before the change of variable).
* `k_eq`, `hasDerivAt_xOf` (`x_s = l x_τ`, `x_τ = -a r`), `aOf_eq` (`A = r/x = aβK - x`).
* `hasDerivAt_gPrim` ((C.10)): `l(i57 - i58) = ∂_s[z x(|Y|² + x h·Y)]`.
* `endpoint_L`, `endpoint_E0`: `β²[L(1+n) - L²/(2f)] = βc₀c + z x₀`, `β²E₀ = z x₀²` ((C.13) and the
  `h·W` coefficient of (C.6)).
* `assembly_64`: the non-integral terms of §C.6.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, (4.3.1), (4.3.4), Appendix C ((C.4)–(C.13)).
-/

public section

namespace Dockery.Internal.ALG7

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### The integrands -/

/-- `T = (1 + M)Y - Y_s`. -/
@[expose] def tVec (m : ℝ) (y ys : E) : E := (1 + m) • y - ys

/-- `∂_s T = (1 + M)Y_s - VY - Y_ss` (joint paper, §C.3). -/
@[expose] def tVecS (m v : ℝ) (y ys yss : E) : E := (1 + m) • ys - v • y - yss

/-- The `𝒬` integrand before the integration by parts in `s`: `φ''Y_s·∂_sT + φ'∂_s(Y·T)`. -/
@[expose] noncomputable def qInt (β m v : ℝ) (y ys yss : E) : ℝ :=
  phi2 β m * ⟪ys, tVecS m v y ys yss⟫ +
    phi1 β m * (⟪ys, tVec m y ys⟫ + ⟪y, tVecS m v y ys yss⟫)

/-- The integrand of the `s`-integral in `𝒬` of (C.4):
`φ''[(1 + M)(|Y_s|² + V|Y|²) - 2V Y·Y_s] - φ'''V|Y_s|²/2`. -/
@[expose] noncomputable def qLine3 (β m v : ℝ) (y ys : E) : ℝ :=
  phi2 β m * ((1 + m) * (‖ys‖ ^ 2 + v * ‖y‖ ^ 2) - 2 * v * ⟪y, ys⟫) -
    phi3 β m * v * ‖ys‖ ^ 2 / 2

/-- The integrand of `𝒥` in (C.4), before the integration by parts: `-φ'_y ∂_sT`
(`= φ'_y δ_{D∇v}M`). -/
@[expose] noncomputable def jInt (β m v : ℝ) (y ys yss : E) : E :=
  -phi1Y β m • tVecS m v y ys yss

/-- The integrand of `I₁` in (C.7): the `𝒬` integrand plus `V[-φ''_y h·T - φ'''M²|h|²/2]`. -/
@[expose] noncomputable def iInt (β m v : ℝ) (y ys h : E) : ℝ :=
  qLine3 β m v y ys + v * (-phi2Y β m * ⟪h, tVec m y ys⟫ - phi3 β m * m ^ 2 * ‖h‖ ^ 2 / 2)

/-- The primitive of `qInt - qLine3`: `φ'Y·T - φ''|Y_s|²/2`. -/
@[expose] noncomputable def qPrim (β m : ℝ) (y ys : E) : ℝ :=
  phi1 β m * ⟪y, tVec m y ys⟫ - phi2 β m * ‖ys‖ ^ 2 / 2

/-- The primitive `C` for (C.6): `φ'Y·T - φ''|Y_s|²/2 - φ'_y h·T + (φ + φ_y - M²φ''/2)|h|²`. -/
@[expose] noncomputable def cPrim (β m : ℝ) (y ys h : E) : ℝ :=
  qPrim β m y ys - phi1Y β m * ⟪h, tVec m y ys⟫ + psi β m * ‖h‖ ^ 2

/-! ### Derivatives along `s` -/

section Deriv

variable {β : ℝ} {M V : ℝ → ℝ} {Y Ys Yss : ℝ → E} {s : ℝ}

theorem hasDerivAt_tVec (hM : HasDerivAt M (-V s) s) (hY : HasDerivAt Y (Ys s) s)
    (hYs : HasDerivAt Ys (Yss s) s) :
    HasDerivAt (fun s => tVec (M s) (Y s) (Ys s)) (tVecS (M s) (V s) (Y s) (Ys s) (Yss s)) s := by
  have h := ((hM.const_add 1).fun_smul hY).fun_sub hYs
  refine h.congr_deriv ?_
  simp only [tVecS, neg_smul]
  abel

/-- `∂_s φ'_y(M) = -φ''_y(M) V` (the mixed partial `∂_M φ'_y = φ''_y`). -/
theorem hasDerivAt_phi1Y_comp (hl : 1 + β * M s ≠ 0) (hM : HasDerivAt M (-V s) s) :
    HasDerivAt (fun s => phi1Y β (M s)) (phi2Y β (M s) * (-V s)) s := by
  have h := ((hasDerivAt_phi1 hl).comp s hM).fun_neg.fun_add (hM.fun_mul
    ((hasDerivAt_phi2 hl).comp s hM))
  refine h.congr_deriv ?_
  simp only [phi2Y, Function.comp_apply, phi2, phi3]
  field_simp
  ring

/-- `𝒬` of (C.4): `qInt - qLine3` is `∂_s[φ'Y·T - φ''|Y_s|²/2]`. -/
theorem hasDerivAt_qPrim (hl : 1 + β * M s ≠ 0) (hM : HasDerivAt M (-V s) s)
    (hY : HasDerivAt Y (Ys s) s) (hYs : HasDerivAt Ys (Yss s) s) :
    HasDerivAt (fun s => qPrim β (M s) (Y s) (Ys s))
      (qInt β (M s) (V s) (Y s) (Ys s) (Yss s) - qLine3 β (M s) (V s) (Y s) (Ys s)) s := by
  have h1 := (hasDerivAt_phi1 hl).comp s hM
  have h2 := (hasDerivAt_phi2 hl).comp s hM
  have hT := hasDerivAt_tVec hM hY hYs
  have h := (h1.fun_mul (hY.inner ℝ hT)).fun_sub ((h2.fun_mul hYs.norm_sq).div_const 2)
  refine h.congr_deriv ?_
  simp only [Function.comp_apply, qInt, qLine3, tVec, tVecS, inner_sub_right,
    real_inner_smul_right, ← real_inner_self_eq_norm_sq, real_inner_comm (Y s) (Ys s)]
  ring

/-- `𝒥` of (C.4): `jInt = -∂_s[φ'_y T] - φ''_y V T`, so that
`J = (μ_y R + φ'_y(n))T₀ - ∫₀^∞ φ''_y V T ds` after integration. -/
theorem hasDerivAt_jPrim (hl : 1 + β * M s ≠ 0) (hM : HasDerivAt M (-V s) s)
    (hY : HasDerivAt Y (Ys s) s) (hYs : HasDerivAt Ys (Yss s) s) :
    HasDerivAt (fun s => phi1Y β (M s) • tVec (M s) (Y s) (Ys s))
      (-jInt β (M s) (V s) (Y s) (Ys s) (Yss s) -
        (phi2Y β (M s) * V s) • tVec (M s) (Y s) (Ys s)) s := by
  have h := (hasDerivAt_phi1Y_comp hl hM).fun_smul (hasDerivAt_tVec hM hY hYs)
  refine h.congr_deriv ?_
  simp only [jInt, neg_smul, neg_neg, mul_neg]
  abel

/-- (C.6)–(C.7): `qInt + h·jInt - iInt = ∂_s C`, with `C = cPrim`. -/
theorem hasDerivAt_cPrim (h : E) (hβ : β ≠ 0) (hl : 1 + β * M s ≠ 0)
    (hM : HasDerivAt M (-V s) s) (hY : HasDerivAt Y (Ys s) s) (hYs : HasDerivAt Ys (Yss s) s) :
    HasDerivAt (fun s => cPrim β (M s) (Y s) (Ys s) h)
      (qInt β (M s) (V s) (Y s) (Ys s) (Yss s) + ⟪h, jInt β (M s) (V s) (Y s) (Ys s) (Yss s)⟫ -
        iInt β (M s) (V s) (Y s) (Ys s) h) s := by
  have hq := hasDerivAt_qPrim hl hM hY hYs
  have hj := (hasDerivAt_phi1Y_comp hl hM).fun_mul
    ((hasDerivAt_const s h).inner ℝ (hasDerivAt_tVec hM hY hYs))
  have hp := ((hasDerivAt_psi hβ hl).comp s hM).mul_const (‖h‖ ^ 2)
  have hall := (hq.fun_sub hj).fun_add hp
  refine hall.congr_deriv ?_
  simp only [iInt, jInt, inner_zero_left, real_inner_smul_right]
  ring

end Deriv

/-! ### The endpoint `s = 0` of (C.6) -/

/-- The `h·W` coefficient of (C.6) (joint paper, §C.4):
`-nL + (1 + n)[-μR - φ'(n) + nφ''(n)] + μnρ = E₀ - μR`, with `L = μ - φ'(n)`, `R = ρ - 1`. -/
theorem hW_coeff (β μ n ρ : ℝ) :
    -n * (μ - phi1 β n) + (1 + n) * (-μ * (ρ - 1) - phi1 β n + n * phi2 β n) + μ * n * ρ =
      e0 β n - μ * (ρ - 1) := by
  simp only [e0]; ring

/-- The `s = 0` algebra of (C.6). The left side is the sum of the non-integral spatial terms
before integrating in `s`: the `μ`-parts `μW·T₀` of `Q` and `μ_yR h·T₀ = -μR h·T₀` of `h·J`, and
the scalar-Laplacian contribution `μh·(nρW + R∇n) + (φ + φ_y)(n)|h|² + φ'(n)h·∇n`, minus the
primitive `C(0)` (`Y(0) = W`, `Y_s(0) = -∇n`, `M(0) = n`). The right side is the non-integral
part of (C.6), with `T₀ = (1 + n)W + ∇n`, `B = ∇n + nh`, `L = μ - φ'(n)`. -/
theorem endpoint_55 (β μ n ρ : ℝ) (W gn h : E) :
    μ * ⟪W, (1 + n) • W + gn⟫ + ⟪h, (-μ * (ρ - 1)) • ((1 + n) • W + gn)⟫ +
        μ * ⟪h, (n * ρ) • W + (ρ - 1) • gn⟫ + (phi β n + phiY β n) * ‖h‖ ^ 2 +
        phi1 β n * ⟪h, gn⟫ - cPrim β n W (-gn) h =
      (μ - phi1 β n) * ((1 + n) * ‖W‖ ^ 2 + ⟪W, gn + n • h⟫) +
        phi2 β n * ‖gn + n • h‖ ^ 2 / 2 + (e0 β n - μ * (ρ - 1)) * ⟪h, W⟫ := by
  simp only [cPrim, qPrim, psi, e0, phi1Y, tVec, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, inner_neg_left, inner_neg_right,
    ← real_inner_self_eq_norm_sq, real_inner_comm W h, real_inner_comm gn h, sub_neg_eq_add]
  ring

/-! ### The change of variable (joint paper, (4.3.1), §C.5) -/

/-- `l = β⁻¹ + M`. -/
@[expose] noncomputable def lOf (β m : ℝ) : ℝ := β⁻¹ + m

/-- `x = M/l`. -/
@[expose] noncomputable def xOf (β m : ℝ) : ℝ := m / lOf β m

/-- `r = V/l²`. -/
@[expose] noncomputable def rOf (β m v : ℝ) : ℝ := v / lOf β m ^ 2

theorem lOf_ne_zero {β m : ℝ} (hβ : β ≠ 0) (hl : 1 + β * m ≠ 0) : lOf β m ≠ 0 := by
  intro h0; apply hl; simp only [lOf] at h0; field_simp at h0; linear_combination h0

/-- The integrand of (C.9): `k|Y_τ|² + r|Y_τ - D₀|² + z x_τ(|Y|² + 2x h·Y)`, with
`Y_τ = Y_s/l`, `D₀ = Y + xh`, `a = 1 - x`, `z = 1 - β`, `k = 1 - za`, `x_τ = -ar`. -/
@[expose] noncomputable def i57 (β m v : ℝ) (y ys h : E) : ℝ :=
  (1 - (1 - β) * (1 - xOf β m)) * ‖(lOf β m)⁻¹ • ys‖ ^ 2 +
    rOf β m v * ‖(lOf β m)⁻¹ • ys - (y + xOf β m • h)‖ ^ 2 +
    (1 - β) * (-(1 - xOf β m) * rOf β m v) * (‖y‖ ^ 2 + 2 * xOf β m * ⟪h, y⟫)

/-- The integrand after (C.10): `k|Y_τ|² - 2zx U₀·Y_τ + r|Y_τ - D₀|²`, `U₀ = Y + xh/2`. -/
@[expose] noncomputable def i58 (β m v : ℝ) (y ys h : E) : ℝ :=
  (1 - (1 - β) * (1 - xOf β m)) * ‖(lOf β m)⁻¹ • ys‖ ^ 2 -
    2 * (1 - β) * xOf β m * ⟪y + (xOf β m / 2) • h, (lOf β m)⁻¹ • ys⟫ +
    rOf β m v * ‖(lOf β m)⁻¹ • ys - (y + xOf β m • h)‖ ^ 2

/-- `k = 1 - za = (1 + M)/l` (joint paper, (4.3.1)). -/
theorem k_eq {β m : ℝ} (hβ : β ≠ 0) (hl : 1 + β * m ≠ 0) :
    1 - (1 - β) * (1 - xOf β m) = (1 + m) / lOf β m := by
  have := lOf_ne_zero hβ hl
  simp only [xOf]
  field_simp
  simp only [lOf]
  field_simp
  ring

/-- `A = r/x = aβK - x` with `K = M + V/M` (for `M ≠ 0`). -/
theorem aOf_eq {β m v : ℝ} (hβ : β ≠ 0) (hl : 1 + β * m ≠ 0) (hm : m ≠ 0) :
    rOf β m v / xOf β m = (1 - xOf β m) * β * (m + v / m) - xOf β m := by
  have := lOf_ne_zero hβ hl
  simp only [rOf, xOf]
  field_simp
  simp only [lOf]
  field_simp
  ring

/-- `∂_s x = l x_τ` with `x_τ = -ar` (`dτ = l ds`). -/
theorem hasDerivAt_xOf {β : ℝ} {M V : ℝ → ℝ} {s : ℝ} (hβ : β ≠ 0) (hl : 1 + β * M s ≠ 0)
    (hM : HasDerivAt M (-V s) s) :
    HasDerivAt (fun s => xOf β (M s))
      (lOf β (M s) * (-(1 - xOf β (M s)) * rOf β (M s) (V s))) s := by
  have hL := lOf_ne_zero hβ hl
  have h := hM.fun_div (hM.const_add β⁻¹) hL
  refine h.congr_deriv ?_
  simp only [xOf, rOf, lOf]
  field_simp
  ring

/-- (C.9), pointwise: `β² · iInt ds = i57 dτ` with `dτ = l ds`. -/
theorem iInt_change_of_variable {β m v : ℝ} (hβ : β ≠ 0) (hl : 1 + β * m ≠ 0) (y ys h : E) :
    β ^ 2 * iInt β m v y ys h = lOf β m * i57 β m v y ys h := by
  simp only [iInt, qLine3, i57, xOf, rOf, lOf, phi2Y, phi2, phi3, tVec, norm_smul,
    inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right, ← real_inner_self_eq_norm_sq,
    real_inner_comm y ys, real_inner_comm y h, real_inner_comm ys h, mul_pow, Real.norm_eq_abs,
    sq_abs]
  field_simp
  ring

/-- (C.8), the form before the change of variable:
`β² iInt = (1 + M)/l² |Y_s|² + V[|Y_s - lY - Mh|²/l³ - (β⁻¹ - 1)/l² (|Y|² + 2x h·Y)]`
(the second part is integrated in `dM`, `dM = -V ds`). -/
theorem iInt_before_tau {β m v : ℝ} (hβ : β ≠ 0) (hl : 1 + β * m ≠ 0) (y ys h : E) :
    β ^ 2 * iInt β m v y ys h =
      (1 + m) / lOf β m ^ 2 * ‖ys‖ ^ 2 +
        v * (‖ys - lOf β m • y - m • h‖ ^ 2 / lOf β m ^ 3 -
          (β⁻¹ - 1) / lOf β m ^ 2 * (‖y‖ ^ 2 + 2 * xOf β m * ⟪h, y⟫)) := by
  have hL := lOf_ne_zero hβ hl
  have hβl : 1 + β * m = β * lOf β m := by simp only [lOf]; field_simp
  have hinv : β⁻¹ = lOf β m - m := by simp only [lOf]; ring
  simp only [iInt, qLine3, xOf, phi2Y, phi2, phi3, hβl, hinv, tVec,
    inner_sub_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right, ← real_inner_self_eq_norm_sq,
    real_inner_comm y ys, real_inner_comm y h, real_inner_comm ys h]
  field_simp
  ring

/-- (C.10): `l(i57 - i58) = ∂_s G`, `G = z x(|Y|² + x h·Y)`; integrating the last term of (C.9)
by parts. At `s = 0` (`Y = W`, `x = x₀`) the endpoint is `z x₀(|W|² + x₀ h·W)`. -/
theorem hasDerivAt_gPrim {β : ℝ} {M V : ℝ → ℝ} {Y Ys : ℝ → E} {s : ℝ} (h : E) (hβ : β ≠ 0)
    (hl : 1 + β * M s ≠ 0) (hM : HasDerivAt M (-V s) s) (hY : HasDerivAt Y (Ys s) s) :
    HasDerivAt (fun s => (1 - β) * xOf β (M s) * (‖Y s‖ ^ 2 + xOf β (M s) * ⟪h, Y s⟫))
      (lOf β (M s) * (i57 β (M s) (V s) (Y s) (Ys s) h - i58 β (M s) (V s) (Y s) (Ys s) h))
      s := by
  have hL := lOf_ne_zero hβ hl
  have hx := hasDerivAt_xOf hβ hl hM
  have hG := (hx.const_mul (1 - β)).fun_mul (hY.norm_sq.fun_add
    (hx.fun_mul ((hasDerivAt_const s h).inner ℝ hY)))
  refine hG.congr_deriv ?_
  simp only [i57, i58, xOf, rOf, lOf, inner_zero_left, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    ← real_inner_self_eq_norm_sq, real_inner_comm (Y s) (Ys s), real_inner_comm (Y s) h,
    real_inner_comm (Ys s) h]
  field_simp
  ring

/-! ### Endpoint algebra and the non-integral terms (joint paper, §C.6) -/

/-- `c = 1 - c₀/(2β) - δ²n(2 + βn)/(2c₀)`, `δ = 1 - c₀` (joint paper, (4.3.4)). -/
@[expose] noncomputable def cOf (β c₀ n : ℝ) : ℝ :=
  1 - c₀ / (2 * β) - (1 - c₀) ^ 2 * n * (2 + β * n) / (2 * c₀)

/-- (C.13): `β²[L(1 + n) - L²/(2f)] = βc₀c + z x₀`, with `L = c₀/β - φ'(n)`, `f = φ''(n)`,
`z = 1 - β`, `x₀ = n/(β⁻¹ + n)`. -/
theorem endpoint_L {β c₀ n : ℝ} (hβ : β ≠ 0) (hc : c₀ ≠ 0) (hl : 1 + β * n ≠ 0) :
    β ^ 2 * ((c₀ / β - phi1 β n) * (1 + n) - (c₀ / β - phi1 β n) ^ 2 / (2 * phi2 β n)) =
      β * c₀ * cOf β c₀ n + (1 - β) * xOf β n := by
  simp only [phi1, phi2, cOf, xOf, lOf]
  field_simp
  ring

/-- `β²E₀ = z x₀²` (the `h·W` coefficient of (C.6)). -/
theorem endpoint_E0 {β n : ℝ} (hβ : β ≠ 0) (hl : 1 + β * n ≠ 0) :
    β ^ 2 * e0 β n = (1 - β) * xOf β n ^ 2 := by
  have hL := lOf_ne_zero hβ hl
  rw [e0_eq]
  have hβl : 1 + β * n = β * lOf β n := by simp only [lOf]; field_simp
  simp only [xOf, hβl]
  field_simp

/-- The non-integral terms of §C.6 (divided by `dθ²`): the non-integral part of (C.6) minus
`β⁻²` times the endpoint `z x₀(|W|² + x₀ h·W)` from (C.10) equals
`μ(c|W|² - R h·W) + (f/2)|B + (L/f)W|²`, with `μ = c₀/β`. With `μθ = c₀m₊` this gives the
non-integral part of the first line of (4.3.5). -/
theorem assembly_64 {β c₀ n ρ : ℝ} (hβ : β ≠ 0) (hc : c₀ ≠ 0) (hl : 1 + β * n ≠ 0)
    (W B h : E) :
    (c₀ / β - phi1 β n) * ((1 + n) * ‖W‖ ^ 2 + ⟪W, B⟫) + phi2 β n * ‖B‖ ^ 2 / 2 +
        (e0 β n - c₀ / β * (ρ - 1)) * ⟪h, W⟫ -
        (1 - β) * xOf β n * (‖W‖ ^ 2 + xOf β n * ⟪h, W⟫) / β ^ 2 =
      c₀ / β * (cOf β c₀ n * ‖W‖ ^ 2 - (ρ - 1) * ⟪h, W⟫) +
        phi2 β n / 2 * ‖B + ((c₀ / β - phi1 β n) / phi2 β n) • W‖ ^ 2 := by
  have hL1 := endpoint_L hβ hc hl
  have hE := endpoint_E0 hβ hl
  have hf : phi2 β n ≠ 0 := by simp only [phi2]; positivity
  have hβ2 : β ^ 2 ≠ 0 := pow_ne_zero 2 hβ
  have e1 : (1 - β) * xOf β n = β ^ 2 * ((c₀ / β - phi1 β n) * (1 + n) -
      (c₀ / β - phi1 β n) ^ 2 / (2 * phi2 β n)) - β * c₀ * cOf β c₀ n := by linarith
  have e2 : (1 - β) * xOf β n ^ 2 = β ^ 2 * e0 β n := hE.symm
  have e3 : (1 - β) * xOf β n * (‖W‖ ^ 2 + xOf β n * ⟪h, W⟫) =
      (1 - β) * xOf β n * ‖W‖ ^ 2 + (1 - β) * xOf β n ^ 2 * ⟪h, W⟫ := by ring
  rw [e3, e1, e2]
  simp only [norm_add_sq_real, norm_smul, real_inner_smul_right, mul_pow, Real.norm_eq_abs,
    sq_abs, real_inner_comm W B]
  field_simp
  ring

end Dockery.Internal.ALG7
