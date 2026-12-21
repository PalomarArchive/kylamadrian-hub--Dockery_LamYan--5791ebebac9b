/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The entropy density `φ`

The function `φ` of the exponential-mixture functional (joint paper, (4.2.1)),

`φ(y, M) = β⁻² [β M - log (1 + β M)]`, `β = e^y`,

its partial derivatives in `M` (primes) and in `y` (subscript `y`), and the scalar identities
involving only `φ` that enter its derivative (joint paper, (C.5), §C.4 and §C.5):

* `φ' = M/(1 + βM)`, `φ'' = (1 + βM)⁻²`, `φ''' = -2β(1 + βM)⁻³` (`hasDerivAt_phi`,
  `hasDerivAt_phi1`, `hasDerivAt_phi2`);
* `φ_y = -2φ + Mφ'`, `φ'_y = -φ' + Mφ''`, `φ''_y = Mφ'''` (`hasDerivAt_phi_y`,
  `hasDerivAt_phi1_y`, `hasDerivAt_phi2_y`), derivatives in `y` with `β = e^y`;
* `φ + φ_y - M²φ''/2 = -∫₀^M t²φ'''(y, t)/2 dt` (`psi_eq_neg_integral`), with its derivative
  form `hasDerivAt_psi` and `psi_zero`;
* `E₀ = (1 + n)nφ''(n) - φ'(n) = (1 - β)n²/(1 + βn)²` (`e0_eq`; this is `β⁻²(1 - β)χ(0)²`, the
  `h·W` coefficient in the joint paper's (C.6), without `-μR`);
* `β²φ'' = l⁻²`, `β²φ''' = -2l⁻³` with `l = β⁻¹ + M` (`sq_mul_phi2`, `sq_mul_phi3`; the joint
  paper writes `Λ` for `l`, §C.5);
* `∂_s[-φ(M(s))] = φ'(M) V` when `∂_s M = -V` (`hasDerivAt_neg_phi_comp`).

Everything is pointwise: `β`, `M`, `n` are real numbers; the only hypothesis is
`1 + βM ≠ 0` (and `β ≠ 0` where `β⁻¹` occurs). In the application `β ∈ [1/2, 1]` and `M ≥ 0`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, (4.2.1), Appendix C ((C.5), §C.4, §C.5).
-/

public section

namespace Dockery.Internal.ALG7

open Real

/-- `φ(β, M) = β⁻²[βM - log(1 + βM)]` (joint paper, (4.2.1); written with `β = e^y`). -/
@[expose] noncomputable def phi (β m : ℝ) : ℝ := (β * m - log (1 + β * m)) / β ^ 2

/-- `φ' = M/(1 + βM)`. -/
@[expose] noncomputable def phi1 (β m : ℝ) : ℝ := m / (1 + β * m)

/-- `φ'' = (1 + βM)⁻²`. -/
@[expose] noncomputable def phi2 (β m : ℝ) : ℝ := 1 / (1 + β * m) ^ 2

/-- `φ''' = -2β(1 + βM)⁻³`. -/
@[expose] noncomputable def phi3 (β m : ℝ) : ℝ := -2 * β / (1 + β * m) ^ 3

/-- `φ_y = -2φ + Mφ'`. -/
@[expose] noncomputable def phiY (β m : ℝ) : ℝ := -2 * phi β m + m * phi1 β m

/-- `φ'_y = -φ' + Mφ''`. -/
@[expose] noncomputable def phi1Y (β m : ℝ) : ℝ := -phi1 β m + m * phi2 β m

/-- `φ''_y = Mφ'''`. -/
@[expose] noncomputable def phi2Y (β m : ℝ) : ℝ := m * phi3 β m

/-- `Ψ = φ + φ_y - M²φ''/2` (cf. the joint paper's (C.5)). -/
@[expose] noncomputable def psi (β m : ℝ) : ℝ := phi β m + phiY β m - m ^ 2 * phi2 β m / 2

/-- `E₀ = (1 + n)nφ''(n) - φ'(n)`. -/
@[expose] noncomputable def e0 (β n : ℝ) : ℝ := (1 + n) * n * phi2 β n - phi1 β n

/-! ### Derivatives in `M` -/

theorem hasDerivAt_phi {β m : ℝ} (hβ : β ≠ 0) (h : 1 + β * m ≠ 0) :
    HasDerivAt (fun t => phi β t) (phi1 β m) m := by
  have h1 : HasDerivAt (fun t => 1 + β * t) β m := by
    simpa using ((hasDerivAt_id m).const_mul β).const_add 1
  have h2 := (((hasDerivAt_id m).const_mul β).fun_sub (h1.log h)).div_const (β ^ 2)
  refine h2.congr_deriv ?_
  simp only [phi1]
  field_simp
  ring

theorem hasDerivAt_phi1 {β m : ℝ} (h : 1 + β * m ≠ 0) :
    HasDerivAt (fun t => phi1 β t) (phi2 β m) m := by
  have h1 : HasDerivAt (fun t => 1 + β * t) β m := by
    simpa using ((hasDerivAt_id m).const_mul β).const_add 1
  refine ((hasDerivAt_id m).fun_div h1 h).congr_deriv ?_
  simp only [phi2, id]
  field_simp
  ring

theorem hasDerivAt_phi2 {β m : ℝ} (h : 1 + β * m ≠ 0) :
    HasDerivAt (fun t => phi2 β t) (phi3 β m) m := by
  have h1 : HasDerivAt (fun t => (1 + β * t) ^ 2) (2 * (1 + β * m) * β) m := by
    have := (((hasDerivAt_id m).const_mul β).const_add 1).fun_pow 2
    simpa [mul_comm] using this
  refine ((hasDerivAt_const m (1 : ℝ)).fun_div h1 (pow_ne_zero 2 h)).congr_deriv ?_
  simp only [phi3]
  field_simp
  ring

/-! ### Derivatives in `y`, with `β = e^y` -/

theorem hasDerivAt_phi_y {y m : ℝ} (h : 1 + exp y * m ≠ 0) :
    HasDerivAt (fun t => phi (exp t) m) (phiY (exp y) m) y := by
  have hb : exp y ≠ 0 := (exp_pos y).ne'
  have hd : HasDerivAt (fun t => 1 + exp t * m) (exp y * m) y := by
    simpa using ((hasDerivAt_exp y).mul_const m).const_add 1
  have h2 := (((hasDerivAt_exp y).mul_const m).fun_sub (hd.log h)).div
    ((hasDerivAt_exp y).fun_pow 2) (pow_ne_zero 2 hb)
  refine h2.congr_deriv ?_
  simp only [phiY, phi, phi1]
  field_simp
  ring

theorem hasDerivAt_phi1_y {y m : ℝ} (h : 1 + exp y * m ≠ 0) :
    HasDerivAt (fun t => phi1 (exp t) m) (phi1Y (exp y) m) y := by
  have hd : HasDerivAt (fun t => 1 + exp t * m) (exp y * m) y := by
    simpa using ((hasDerivAt_exp y).mul_const m).const_add 1
  refine ((hasDerivAt_const y m).fun_div hd h).congr_deriv ?_
  simp only [phi1Y, phi1, phi2]
  field_simp
  ring

theorem hasDerivAt_phi2_y {y m : ℝ} (h : 1 + exp y * m ≠ 0) :
    HasDerivAt (fun t => phi2 (exp t) m) (phi2Y (exp y) m) y := by
  have hd : HasDerivAt (fun t => (1 + exp t * m) ^ 2) (2 * (1 + exp y * m) * (exp y * m)) y := by
    simpa using (((hasDerivAt_exp y).mul_const m).const_add 1).fun_pow 2
  refine ((hasDerivAt_const y (1 : ℝ)).fun_div hd (pow_ne_zero 2 h)).congr_deriv ?_
  simp only [phi2Y, phi3]
  field_simp
  ring

/-! ### `Ψ = φ + φ_y - M²φ''/2` -/

theorem psi_eq (β m : ℝ) : psi β m = -phi β m + m * phi1 β m - m ^ 2 * phi2 β m / 2 := by
  simp only [psi, phiY]; ring

@[simp] theorem psi_zero (β : ℝ) : psi β 0 = 0 := by
  simp [psi_eq, phi]

/-- Derivative form of the last identity of (C.5): `∂_M[φ + φ_y - M²φ''/2] = -M²φ'''/2`. -/
theorem hasDerivAt_psi {β m : ℝ} (hβ : β ≠ 0) (h : 1 + β * m ≠ 0) :
    HasDerivAt (fun t => psi β t) (-(m ^ 2 * phi3 β m / 2)) m := by
  have e : (fun t => psi β t) =
      fun t => -phi β t + t * phi1 β t - t ^ 2 * phi2 β t / 2 := funext (psi_eq β)
  rw [e]
  have h2 := (((hasDerivAt_phi hβ h).fun_neg.fun_add
    ((hasDerivAt_id m).fun_mul (hasDerivAt_phi1 h))).fun_sub
    ((((hasDerivAt_id m).fun_pow 2).fun_mul (hasDerivAt_phi2 h)).div_const 2))
  refine h2.congr_deriv ?_
  simp only [phi1, phi2, phi3, id]
  field_simp
  ring

/-- The last identity of (C.5): `φ + φ_y - M²φ''/2 = -∫₀^M t²φ'''(y, t)/2 dt`, whenever
`1 + βt ≠ 0` on the segment between `0` and `M`. -/
theorem psi_eq_neg_integral {β m : ℝ} (hβ : β ≠ 0)
    (h : ∀ t ∈ Set.uIcc 0 m, 1 + β * t ≠ 0) :
    psi β m = -∫ t in (0 : ℝ)..m, t ^ 2 * phi3 β t / 2 := by
  have hcont : ContinuousOn (fun t => t ^ 2 * phi3 β t / 2) (Set.uIcc 0 m) := by
    refine ContinuousOn.div_const (ContinuousOn.mul (continuousOn_pow 2) ?_) 2
    change ContinuousOn (fun t => -2 * β / (1 + β * t) ^ 3) _
    refine ContinuousOn.div continuousOn_const (by fun_prop) fun t ht => pow_ne_zero 3 (h t ht)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => -psi β t) (f' := fun t => t ^ 2 * phi3 β t / 2)
    (fun t ht => by simpa using (hasDerivAt_psi hβ (h t ht)).fun_neg)
    (hcont.intervalIntegrable)
  rw [hint]
  simp

/-! ### Endpoint scalars -/

/-- `E₀ = (1 + n)nφ''(n) - φ'(n) = (1 - β)n²/(1 + βn)²`. -/
theorem e0_eq (β n : ℝ) : e0 β n = (1 - β) * n ^ 2 / (1 + β * n) ^ 2 := by
  simp only [e0, phi1, phi2]
  field_simp
  ring

/-- `β²φ'' = l⁻²` with `l = β⁻¹ + M`. -/
theorem sq_mul_phi2 {β m : ℝ} (hβ : β ≠ 0) (h : 1 + β * m ≠ 0) :
    β ^ 2 * phi2 β m = 1 / (β⁻¹ + m) ^ 2 := by
  have hl : β⁻¹ + m ≠ 0 := by
    intro h0; apply h; field_simp at h0; linear_combination h0
  simp only [phi2]
  field_simp

/-- `β²φ''' = -2l⁻³` with `l = β⁻¹ + M`. -/
theorem sq_mul_phi3 {β m : ℝ} (hβ : β ≠ 0) (h : 1 + β * m ≠ 0) :
    β ^ 2 * phi3 β m = -2 / (β⁻¹ + m) ^ 3 := by
  have hl : β⁻¹ + m ≠ 0 := by
    intro h0; apply h; field_simp at h0; linear_combination h0
  simp only [phi3]
  field_simp

/-- `∂_s[-φ(M(s))] = φ'(M(s)) V(s)` when `∂_s M = -V`; integrated over
`s ∈ (0, ∞)` (with `M(∞) = 0`) this gives `∫₀^∞ φ'(M) V ds = φ(n)`. -/
theorem hasDerivAt_neg_phi_comp {β : ℝ} {M : ℝ → ℝ} {V s : ℝ} (hβ : β ≠ 0)
    (h : 1 + β * M s ≠ 0) (hM : HasDerivAt M (-V) s) :
    HasDerivAt (fun s => -phi β (M s)) (phi1 β (M s) * V) s := by
  have := ((hasDerivAt_phi hβ h).comp s hM).fun_neg
  simpa using this

end Dockery.Internal.ALG7
