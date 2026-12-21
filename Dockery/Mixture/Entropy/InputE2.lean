/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Frozen.Defs.sEntropy
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.ExpDecay
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The `s`-integral exchange: E2

For rates `kᵢ ≥ 0` with `k_{i₀} = 0`, `β > 0` and densities `v ∈ (0, ∞)^N`, the `s`-integral
`Ψ(β, v) = ∫₀^∞ φ(β, M_v(s)) ds` (frozen `Dockery.sEntropy`) is Fréchet differentiable in `v`
(differentiation under the integral, dominated by the exponential decay of `M_v(s)`; joint
paper, Lemma 4.1.2), and `∑ᵢ kᵢ vᵢ ∂_{vᵢ} Ψ(β, v) = φ(β, M_v(0))`
(`inputE2_holds`).

Route. The tilt `vᵢ ↦ e^{−t kᵢ} vᵢ` shifts `s`: `M_{e^{−tk} v}(s) = M_v(s + t)`, so
`Ψ(β, e^{−tk} v) = ∫_t^∞ φ(β, M_v)`, whose `t`-derivative at `0` is `−φ(β, M_v(0))`; the
chain rule gives the same derivative as `−∑ᵢ kᵢ vᵢ ∂_{vᵢ} Ψ`. This is the identity
`∑ᵢ kᵢ vᵢ ∂_{vᵢ}M = V` (`= -∂_s M`) with `M(∞) = 0`, in integrated form (joint paper, (C.2)).

## Main statements

* `Dockery.Internal.ELEM.tiltMean_le_num_div`: decay `M_v(s) ≤ ∑ᵢ kᵢ e^{−s kᵢ} vᵢ / v_{i₀}`
  (decay of `M`); `tiltMean_le_exp`: the exponential form `M_v(s) ≤ K e^{−κ s}`.
* `Dockery.Internal.ELEM.hasFDerivAt_sEntropy`: `Ψ(β, ·)` is Fréchet differentiable at `v`.
* `Dockery.Internal.ELEM.inputE2_holds`: E2.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §4.1–§4.2 (Lemma 4.1.2, (4.2.1)–(4.2.2)),
  Appendix C ((C.2), §C.3).
-/

public section

namespace Dockery.Internal.ELEM

open Set Filter MeasureTheory Topology Dockery

variable {N : ℕ}

/-! ### The function `φ` -/

theorem phiDens_nonneg {β m : ℝ} (hβ : 0 < β) (hm : 0 ≤ m) : 0 ≤ phiDens β m := by
  unfold phiDens
  have h1 : 0 < 1 + β * m := by positivity
  have := Real.log_le_sub_one_of_pos h1
  exact div_nonneg (by linarith) (by positivity)

theorem phiDens_le {β m : ℝ} (hβ : 0 < β) (hm : 0 ≤ m) : phiDens β m ≤ m / β := by
  unfold phiDens
  have h0 : 0 ≤ Real.log (1 + β * m) := Real.log_nonneg (by nlinarith [mul_nonneg hβ.le hm])
  rw [div_le_div_iff₀ (by positivity) hβ]
  nlinarith [mul_nonneg h0 hβ.le]

/-- `∂_M φ(β, M) = M / (1 + β M)`. -/
theorem hasDerivAt_phiDens {β m : ℝ} (hβ : 0 < β) (hm : 0 ≤ m) :
    HasDerivAt (phiDens β) (m / (1 + β * m)) m := by
  have h1 : 0 < 1 + β * m := by positivity
  have hb : HasDerivAt (fun x : ℝ ↦ β * x) β m := by
    simpa using (hasDerivAt_id m).const_mul β
  have hl : HasDerivAt (fun x : ℝ ↦ 1 + β * x) β m := by
    simpa using hb.const_add 1
  have h := (hb.sub (hl.log h1.ne')).div_const (β ^ 2)
  convert h using 1
  · rfl
  · field_simp
    ring

theorem continuous_phiDens_comp {β : ℝ} (hβ : 0 < β) {g : ℝ → ℝ} (hg : Continuous g)
    (hg0 : ∀ s, 0 ≤ g s) : Continuous fun s ↦ phiDens β (g s) := by
  unfold phiDens
  refine Continuous.div_const (Continuous.sub (by fun_prop)
    (Continuous.log (by fun_prop) fun s ↦ ?_)) _
  exact (by linarith [mul_nonneg hβ.le (hg0 s)] : (0 : ℝ) < 1 + β * g s).ne'

/-! ### Bounds on the tilted family (decay in `s`) -/

theorem term_le_tiltMass {k w : Fin N → ℝ} (hw : ∀ i, 0 ≤ w i) (s : ℝ) (j : Fin N) :
    Real.exp (-(s * k j)) * w j ≤ tiltMass k w s :=
  Finset.single_le_sum (f := fun i ↦ Real.exp (-(s * k i)) * w i)
    (fun i _ ↦ mul_nonneg (Real.exp_pos _).le (hw i)) (Finset.mem_univ j)

theorem le_tiltMass {k w : Fin N → ℝ} {i₀ : Fin N} (hk0 : k i₀ = 0) (hw : ∀ i, 0 ≤ w i)
    (s : ℝ) : w i₀ ≤ tiltMass k w s := by
  simpa [hk0] using term_le_tiltMass (k := k) hw s i₀

theorem tiltNum_nonneg {k w : Fin N → ℝ} (hk : ∀ i, 0 ≤ k i) (hw : ∀ i, 0 ≤ w i) (s : ℝ) :
    0 ≤ ∑ i, k i * Real.exp (-(s * k i)) * w i :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg (hk i) (Real.exp_pos _).le) (hw i)

theorem tiltMean_nonneg {k w : Fin N → ℝ} (hk : ∀ i, 0 ≤ k i) (hw : ∀ i, 0 ≤ w i) (s : ℝ) :
    0 ≤ tiltMean k w s :=
  div_nonneg (tiltNum_nonneg hk hw s)
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (Real.exp_pos _).le (hw i))

/-- Decay of `M` (cf. the joint paper, Lemma 4.1.2):
`M_w(s) ≤ ∑ᵢ kᵢ e^{−s kᵢ} wᵢ / w_{i₀}`. -/
theorem tiltMean_le_num_div {k w : Fin N → ℝ} {i₀ : Fin N} (hk0 : k i₀ = 0)
    (hk : ∀ i, 0 ≤ k i) (hw : ∀ i, 0 ≤ w i) (hwi : 0 < w i₀) (s : ℝ) :
    tiltMean k w s ≤ (∑ i, k i * Real.exp (-(s * k i)) * w i) / w i₀ :=
  div_le_div_of_nonneg_left (tiltNum_nonneg hk hw s) hwi (le_tiltMass hk0 hw s)

/-- Decay of `M`, exponential form: if `κ ≤ kᵢ` whenever `kᵢ ≠ 0`, then for `s ≥ 0`,
`M_w(s) ≤ (∑ᵢ kᵢ wᵢ / w_{i₀}) e^{−κ s}`. -/
theorem tiltMean_le_exp {k w : Fin N → ℝ} {i₀ : Fin N} (hk0 : k i₀ = 0)
    (hk : ∀ i, 0 ≤ k i) (hw : ∀ i, 0 ≤ w i) (hwi : 0 < w i₀) {κ : ℝ}
    (hκ : ∀ i, k i ≠ 0 → κ ≤ k i) {s : ℝ} (hs : 0 ≤ s) :
    tiltMean k w s ≤ (∑ i, k i * w i) / w i₀ * Real.exp (-(κ * s)) := by
  refine (tiltMean_le_num_div hk0 hk hw hwi s).trans ?_
  rw [div_mul_eq_mul_div, Finset.sum_mul]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ ?_) hwi.le
  rcases (hk i).eq_or_lt with h | h
  · simp [← h]
  · have he : Real.exp (-(s * k i)) ≤ Real.exp (-(κ * s)) :=
      Real.exp_le_exp.2 (by nlinarith [hκ i h.ne'])
    have := mul_le_mul_of_nonneg_left he (mul_nonneg (hk i) (hw i))
    linarith [this]

theorem tiltMean_le_sum {k w : Fin N → ℝ} (hk : ∀ i, 0 ≤ k i) (hw : ∀ i, 0 ≤ w i) {s : ℝ}
    (hU : 0 < tiltMass k w s) : tiltMean k w s ≤ ∑ i, k i := by
  unfold tiltMean
  rw [div_le_iff₀ hU, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have := mul_le_mul_of_nonneg_left (term_le_tiltMass (k := k) hw s i) (hk i)
  linarith [this]

theorem continuous_tiltMass (k w : Fin N → ℝ) : Continuous fun s ↦ tiltMass k w s := by
  unfold tiltMass
  fun_prop

theorem continuous_tiltMean (k w : Fin N → ℝ) (hU : ∀ s, tiltMass k w s ≠ 0) :
    Continuous fun s ↦ tiltMean k w s := by
  unfold tiltMean
  exact Continuous.div (by fun_prop) (continuous_tiltMass k w) hU

theorem integrableOn_tiltNum {k : Fin N → ℝ} (hk : ∀ i, 0 ≤ k i) (w : Fin N → ℝ) (a : ℝ) :
    IntegrableOn (fun s ↦ ∑ i, k i * Real.exp (-(s * k i)) * w i) (Ioi a) := by
  refine integrable_finsetSum _ fun i _ ↦ ?_
  rcases (hk i).eq_or_lt with h | h
  · rw [← h]
    simp
  · refine IntegrableOn.congr_fun
      (((exp_neg_integrableOn_Ioi a h).const_mul (k i)).mul_const (w i))
      (fun s _ ↦ ?_) measurableSet_Ioi
    rw [neg_mul, mul_comm (k i) s]

theorem integrableOn_phiDens_tiltMean {k w : Fin N → ℝ} {i₀ : Fin N} (hk0 : k i₀ = 0)
    (hk : ∀ i, 0 ≤ k i) {β : ℝ} (hβ : 0 < β) (hw : ∀ i, 0 < w i) (a : ℝ) :
    IntegrableOn (fun s ↦ phiDens β (tiltMean k w s)) (Ioi a) := by
  have hw' : ∀ i, 0 ≤ w i := fun i ↦ (hw i).le
  have hU : ∀ s, 0 < tiltMass k w s := fun s ↦ (hw i₀).trans_le (le_tiltMass hk0 hw' s)
  have hc := continuous_phiDens_comp hβ (continuous_tiltMean k w fun s ↦ (hU s).ne')
    (tiltMean_nonneg hk hw')
  refine ((integrableOn_tiltNum hk w a).const_mul ((β * w i₀)⁻¹)).mono'
    hc.aestronglyMeasurable (ae_of_all _ fun s ↦ ?_)
  have h0 := tiltMean_nonneg hk hw' s
  rw [Real.norm_of_nonneg (phiDens_nonneg hβ h0)]
  calc phiDens β (tiltMean k w s) ≤ tiltMean k w s / β := phiDens_le hβ h0
    _ ≤ (∑ i, k i * Real.exp (-(s * k i)) * w i) / w i₀ / β :=
        div_le_div_of_nonneg_right (tiltMean_le_num_div hk0 hk hw' (hw i₀) s) hβ.le
    _ = _ := by ring

/-! ### Differentiation in the densities -/

/-- `∂_{w_j} M_w(s) = e^{−s k_j} (k_j − M_w(s)) / U_w(s)` (joint paper, §C.3). -/
@[expose] noncomputable def meanFDeriv (k w : Fin N → ℝ) (s : ℝ) : (Fin N → ℝ) →L[ℝ] ℝ :=
  ∑ j, (Real.exp (-(s * k j)) * (k j - tiltMean k w s) / tiltMass k w s) •
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j

/-- `∂_w φ(β, M_w(s)) = φ'(M) ∂_w M`. -/
@[expose] noncomputable def phiFDeriv (k : Fin N → ℝ) (β : ℝ) (w : Fin N → ℝ) (s : ℝ) :
    (Fin N → ℝ) →L[ℝ] ℝ :=
  (tiltMean k w s / (1 + β * tiltMean k w s)) • meanFDeriv k w s

theorem hasFDerivAt_tiltMean (k w : Fin N → ℝ) (s : ℝ) (hU : tiltMass k w s ≠ 0) :
    HasFDerivAt (fun w ↦ tiltMean k w s) (meanFDeriv k w s) w := by
  have hlin : ∀ c : Fin N → ℝ, HasFDerivAt (fun w : Fin N → ℝ ↦ ∑ i, c i * w i)
      (∑ i, c i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i) w :=
    fun c ↦ HasFDerivAt.fun_sum fun i _ ↦ (hasFDerivAt_apply i w).const_mul (c i)
  have hZ := hlin fun i ↦ k i * Real.exp (-(s * k i))
  have hUd := hlin fun i ↦ Real.exp (-(s * k i))
  have h := hZ.mul ((hasDerivAt_inv hU).comp_hasFDerivAt w hUd)
  convert h using 1
  · funext y
    simp only [tiltMean, tiltMass, div_eq_mul_inv, Function.comp_apply, Pi.mul_apply]
  · refine ContinuousLinearMap.ext fun x ↦ ?_
    simp only [meanFDeriv, add_apply, smul_apply,
      FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, Function.comp_apply]
    unfold tiltMean
    rw [show ∑ i, Real.exp (-(s * k i)) * w i = tiltMass k w s from rfl]
    set U := tiltMass k w s
    set Z := ∑ i, k i * Real.exp (-(s * k i)) * w i
    have e1 : ∑ j, Real.exp (-(s * k j)) * (k j - Z / U) / U * x j =
        (∑ j, k j * Real.exp (-(s * k j)) * x j) / U -
          Z / U * (∑ j, Real.exp (-(s * k j)) * x j) / U := by
      calc ∑ j, Real.exp (-(s * k j)) * (k j - Z / U) / U * x j
          = ∑ j, (k j * Real.exp (-(s * k j)) * x j / U -
              Z / U * (Real.exp (-(s * k j)) * x j) / U) :=
            Finset.sum_congr rfl fun j _ ↦ by ring
        _ = _ := by simp only [Finset.sum_sub_distrib, Finset.sum_div, Finset.mul_sum]
    rw [e1]
    set A := ∑ j, k j * Real.exp (-(s * k j)) * x j
    set B := ∑ j, Real.exp (-(s * k j)) * x j
    field_simp
    ring

theorem hasFDerivAt_phiDens_tiltMean {k w : Fin N → ℝ} (hk : ∀ i, 0 ≤ k i)
    (hw : ∀ i, 0 ≤ w i) {β : ℝ} (hβ : 0 < β) (s : ℝ) (hU : 0 < tiltMass k w s) :
    HasFDerivAt (fun w ↦ phiDens β (tiltMean k w s)) (phiFDeriv k β w s) w := by
  unfold phiFDeriv
  exact (hasDerivAt_phiDens hβ (tiltMean_nonneg hk hw s)).comp_hasFDerivAt w
    (hasFDerivAt_tiltMean k w s hU.ne')

theorem norm_proj_le_one (j : Fin N) :
    ‖ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun h ↦ by
    simpa using norm_le_pi_norm h j

/-- Uniform bound for `w` within a factor `2` of `v`; the bound is integrable in `s`. -/
theorem norm_phiFDeriv_le {k v w : Fin N → ℝ} {i₀ : Fin N} (hk0 : k i₀ = 0)
    (hk : ∀ i, 0 ≤ k i) {β : ℝ} (hβ : 0 < β) (hv : ∀ i, 0 < v i)
    (hw : ∀ i, v i / 2 < w i ∧ w i < 2 * v i) (s : ℝ) :
    ‖phiFDeriv k β w s‖ ≤ 4 / v i₀ * (∑ i, k i * Real.exp (-(s * k i)) * v i) *
      ∑ j, 2 / v j * (k j + ∑ i, k i) := by
  have hwp : ∀ i, 0 < w i := fun i ↦ by linarith [hv i, (hw i).1]
  have hw' : ∀ i, 0 ≤ w i := fun i ↦ (hwp i).le
  have hU : 0 < tiltMass k w s := (hwp i₀).trans_le (le_tiltMass hk0 hw' s)
  have hM0 := tiltMean_nonneg hk hw' s
  have hMK := tiltMean_le_sum hk hw' hU
  -- the scalar factor
  have hφ : ‖tiltMean k w s / (1 + β * tiltMean k w s)‖ ≤
      4 / v i₀ * ∑ i, k i * Real.exp (-(s * k i)) * v i := by
    rw [Real.norm_of_nonneg (div_nonneg hM0 (by positivity))]
    refine (div_le_self hM0 (by nlinarith [mul_nonneg hβ.le hM0])).trans ?_
    refine (tiltMean_le_num_div hk0 hk hw' (hwp i₀) s).trans ?_
    have hZ : ∑ i, k i * Real.exp (-(s * k i)) * w i ≤
        2 * ∑ i, k i * Real.exp (-(s * k i)) * v i := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have := mul_le_mul_of_nonneg_left (hw i).2.le
        (mul_nonneg (hk i) (Real.exp_pos (-(s * k i))).le)
      linarith
    have hv0 := hv i₀
    have hw0 := (hw i₀).1
    rw [div_le_iff₀ (hwp i₀)]
    have hS := tiltNum_nonneg hk (fun i ↦ (hv i).le) s
    calc ∑ i, k i * Real.exp (-(s * k i)) * w i
        ≤ 2 * ∑ i, k i * Real.exp (-(s * k i)) * v i := hZ
      _ = 4 / v i₀ * (∑ i, k i * Real.exp (-(s * k i)) * v i) * (v i₀ / 2) := by
          set S := ∑ i, k i * Real.exp (-(s * k i)) * v i
          field_simp
          ring
      _ ≤ 4 / v i₀ * (∑ i, k i * Real.exp (-(s * k i)) * v i) * w i₀ :=
          mul_le_mul_of_nonneg_left hw0.le (mul_nonneg (div_pos four_pos hv0).le hS)
  -- the linear map
  have hL : ‖meanFDeriv k w s‖ ≤ ∑ j, 2 / v j * (k j + ∑ i, k i) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_smul]
    refine (mul_le_of_le_one_right (norm_nonneg _) (norm_proj_le_one j)).trans ?_
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hU,
      mul_div_right_comm]
    have he : Real.exp (-(s * k j)) / tiltMass k w s ≤ 2 / v j := by
      rw [div_le_div_iff₀ hU (hv j)]
      have h1 := term_le_tiltMass (k := k) hw' s j
      have h2 := (hw j).1
      nlinarith [Real.exp_pos (-(s * k j))]
    have ha : |k j - tiltMean k w s| ≤ k j + ∑ i, k i := by
      rw [abs_le]
      constructor <;> linarith [hk j]
    exact mul_le_mul he ha (abs_nonneg _) (div_pos two_pos (hv j)).le
  unfold phiFDeriv
  rw [norm_smul]
  exact mul_le_mul hφ hL (norm_nonneg _)
    (mul_nonneg (div_pos four_pos (hv i₀)).le (tiltNum_nonneg hk (fun i ↦ (hv i).le) s))

theorem continuous_phiFDeriv {k w : Fin N → ℝ} {i₀ : Fin N} (hk0 : k i₀ = 0)
    (hk : ∀ i, 0 ≤ k i) {β : ℝ} (hβ : 0 < β) (hw : ∀ i, 0 < w i) :
    Continuous fun s ↦ phiFDeriv k β w s := by
  have hw' : ∀ i, 0 ≤ w i := fun i ↦ (hw i).le
  have hU : ∀ s, tiltMass k w s ≠ 0 := fun s ↦ ((hw i₀).trans_le (le_tiltMass hk0 hw' s)).ne'
  have hM := continuous_tiltMean k w hU
  have hden : ∀ s, 1 + β * tiltMean k w s ≠ 0 := fun s ↦
    (by linarith [mul_nonneg hβ.le (tiltMean_nonneg hk hw' s)] :
      (0 : ℝ) < 1 + β * tiltMean k w s).ne'
  unfold phiFDeriv meanFDeriv
  refine Continuous.smul (hM.div (by fun_prop) hden) ?_
  refine continuous_finsetSum _ fun j _ ↦ ?_
  have hc : Continuous fun s ↦ Real.exp (-(s * k j)) * (k j - tiltMean k w s) / tiltMass k w s :=
    ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-(s * k j))).mul
      (continuous_const.sub hM)).div (continuous_tiltMass k w) hU
  exact Continuous.smul
    (g := fun _ : ℝ ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j)
    hc continuous_const

/-- E1-type differentiability (the derivatives `Ψᵢ` of the joint paper's (C.2)): `Ψ(β, ·)` is
Fréchet differentiable at every `v ∈ (0, ∞)^N`, with derivative `∫₀^∞ φ'(M_v) ∂_v M_v ds`. -/
theorem hasFDerivAt_sEntropy (k : Fin N → ℝ) (i₀ : Fin N) (hk0 : k i₀ = 0)
    (hk : ∀ i, 0 ≤ k i) {β : ℝ} (hβ : 0 < β) {v : Fin N → ℝ} (hv : ∀ i, 0 < v i) :
    HasFDerivAt (fun w ↦ sEntropy k β w) (∫ s in Ioi 0, phiFDeriv k β v s) v := by
  obtain ⟨j, -, hj⟩ := Finset.exists_min_image Finset.univ v ⟨i₀, Finset.mem_univ _⟩
  have hε : 0 < v j / 2 := half_pos (hv j)
  have hball : ∀ w ∈ Metric.ball v (v j / 2), ∀ i, v i / 2 < w i ∧ w i < 2 * v i := by
    intro w hw i
    have h1 := (dist_le_pi_dist w v i).trans_lt hw
    rw [Real.dist_eq, abs_lt] at h1
    have := hj i (Finset.mem_univ _)
    constructor <;> linarith [hv i]
  have hpos : ∀ w ∈ Metric.ball v (v j / 2), ∀ i, 0 < w i := fun w hw i ↦ by
    linarith [hv i, (hball w hw i).1]
  unfold sEntropy
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (bound := fun s ↦ 4 / v i₀ * (∑ i, k i * Real.exp (-(s * k i)) * v i) *
      ∑ j, 2 / v j * (k j + ∑ i, k i))
    (Metric.ball_mem_nhds v hε) ?_ ?_ ?_ ?_ ?_ ?_
  · refine Filter.eventually_of_mem (Metric.ball_mem_nhds v hε) fun w hw ↦ ?_
    have hw' : ∀ i, 0 ≤ w i := fun i ↦ (hpos w hw i).le
    exact (continuous_phiDens_comp hβ (continuous_tiltMean k w fun s ↦
      ((hpos w hw i₀).trans_le (le_tiltMass hk0 hw' s)).ne')
      (tiltMean_nonneg hk hw')).aestronglyMeasurable
  · exact integrableOn_phiDens_tiltMean hk0 hk hβ hv 0
  · exact (continuous_phiFDeriv hk0 hk hβ hv).aestronglyMeasurable
  · exact ae_of_all _ fun s w hw ↦ norm_phiFDeriv_le hk0 hk hβ hv (hball w hw) s
  · exact (((integrableOn_tiltNum hk v 0).const_mul (4 / v i₀)).mul_const _)
  · refine ae_of_all _ fun s w hw ↦ ?_
    have hw' : ∀ i, 0 ≤ w i := fun i ↦ (hpos w hw i).le
    exact hasFDerivAt_phiDens_tiltMean hk hw' hβ s
      ((hpos w hw i₀).trans_le (le_tiltMass hk0 hw' s))

/-! ### The tilt shifts `s` -/

theorem tiltMean_tilt (k v : Fin N → ℝ) (t s : ℝ) :
    tiltMean k (fun i ↦ Real.exp (-(t * k i)) * v i) s = tiltMean k v (s + t) := by
  have he : ∀ i, Real.exp (-(s * k i)) * (Real.exp (-(t * k i)) * v i) =
      Real.exp (-((s + t) * k i)) * v i := fun i ↦ by
    rw [show -((s + t) * k i) = -(s * k i) + -(t * k i) by ring, Real.exp_add]
    ring
  unfold tiltMean tiltMass
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_assoc, he i, mul_assoc]
  · exact Finset.sum_congr rfl fun i _ ↦ he i

theorem setIntegral_Ioi_comp_add (f : ℝ → ℝ) (t : ℝ) :
    ∫ s in Ioi 0, f (s + t) = ∫ s in Ioi t, f s := by
  have A : MeasurableEmbedding fun x : ℝ ↦ x + t :=
    (Homeomorph.addRight t).isClosedEmbedding.measurableEmbedding
  have := A.setIntegral_map (μ := volume) f (Ioi t)
  rw [map_add_right_eq_self] at this
  rw [this, preimage_add_const_Ioi, sub_self]

/-- **E2** (joint paper, (C.2): `∑ᵢ kᵢ vᵢ Ψᵢ = μnR + φ(β, n)`, from the homogeneity of `M` and
`∑ᵢ kᵢ vᵢ ∂_{vᵢ}M = V`), the `s`-integral part:
`∑ᵢ kᵢ vᵢ ∂_{vᵢ} Ψ(β, v) = φ(β, M(0))`. -/
theorem inputE2_holds :
    ∀ {N : ℕ} (k : Fin N → ℝ) (i₀ : Fin N), k i₀ = 0 → (∀ i, i ≠ i₀ → 0 < k i) →
      ∀ β : ℝ, 0 < β → ∀ v : Fin N → ℝ, (∀ i, 0 < v i) →
        ∑ i, k i * v i * fderiv ℝ (fun w : Fin N → ℝ ↦ sEntropy k β w) v (Pi.single i 1) =
          phiDens β (tiltMean k v 0) := by
  intro N k i₀ hk0 hkpos β hβ v hv
  have hk : ∀ i, 0 ≤ k i := fun i ↦ by
    by_cases h : i = i₀
    · rw [h, hk0]
    · exact (hkpos i h).le
  have hL := hasFDerivAt_sEntropy k i₀ hk0 hk hβ hv
  set L := ∫ s in Ioi 0, phiFDeriv k β v s
  rw [hL.fderiv]
  -- the left side is `L (k v)`
  have hd : (fun i ↦ k i * v i) = ∑ i, (k i * v i) • (Pi.single i 1 : Fin N → ℝ) := by
    ext j
    simp [Pi.single_apply]
  have hsum : ∑ i, k i * v i * L (Pi.single i 1) = L (fun i ↦ k i * v i) := by
    rw [hd, map_sum]
    simp [map_smul]
  rw [hsum]
  -- the tilt curve
  set γ : ℝ → Fin N → ℝ := fun t i ↦ Real.exp (-(t * k i)) * v i
  have hγ0 : γ 0 = v := by
    ext i
    simp [γ]
  have hγ : HasDerivAt γ (fun i ↦ -(k i * v i)) 0 := by
    rw [hasDerivAt_pi]
    intro i
    have h := (((hasDerivAt_id (0 : ℝ)).mul_const (k i)).neg.exp).mul_const (v i)
    convert h using 1
    · rfl
    · simp
  have h1 : HasDerivAt (fun t ↦ sEntropy k β (γ t)) (L fun i ↦ -(k i * v i)) 0 := by
    rw [← hγ0] at hL
    exact hL.comp_hasDerivAt 0 hγ
  -- the same derivative by the fundamental theorem of calculus
  set f : ℝ → ℝ := fun s ↦ phiDens β (tiltMean k v s)
  have hv' : ∀ i, 0 ≤ v i := fun i ↦ (hv i).le
  have hfc : Continuous f :=
    continuous_phiDens_comp hβ (continuous_tiltMean k v fun s ↦
      ((hv i₀).trans_le (le_tiltMass hk0 hv' s)).ne') (tiltMean_nonneg hk hv')
  have hfi : ∀ a, IntegrableOn f (Ioi a) := integrableOn_phiDens_tiltMean hk0 hk hβ hv
  have hval : ∀ t, sEntropy k β (γ t) = (∫ s in Ioi 0, f s) - ∫ s in (0 : ℝ)..t, f s := by
    intro t
    rw [← intervalIntegral.integral_Ioi_sub_Ioi' (hfi 0) (hfi t), sub_sub_cancel]
    unfold sEntropy
    simp only [γ, tiltMean_tilt]
    exact setIntegral_Ioi_comp_add f t
  have h2 : HasDerivAt (fun t ↦ sEntropy k β (γ t)) (-f 0) 0 := by
    simp only [hval]
    exact ((hfc.integral_hasStrictDerivAt 0 0).hasDerivAt).const_sub _
  have h3 := h1.unique h2
  have hneg : (fun i ↦ -(k i * v i)) = -(fun i ↦ k i * v i) := rfl
  rw [hneg, map_neg] at h3
  exact neg_injective h3

end Dockery.Internal.ELEM
