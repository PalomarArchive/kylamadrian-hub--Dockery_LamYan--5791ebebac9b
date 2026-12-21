/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The weight calculus of the nested-group functional

Real-variable statements about the spatial weights of the nested-group functional (joint paper,
§3.1 and (B.1)), as functions of
`ω = log((1 + T)θ) ∈ [0, 0.56]` and `λ ∈ [0, 1]` (written `l` in Lean), with `T = 0.65`:
`s = T - ω`, `r = ω - log((1 + T)/(1 + s))`, `p = s/(1 + s)`, `b = r/ω` (`T/(1 + T)` at
`ω = 0`), `θ = e^ω/(1 + T)`, `t(λ) = e^{-r(1-λ)}`, `x = λω`,
`J_j(x) = ∫₀¹ v^j (s + ωv) e^{xv} dv`, `B = 1 + s + x J₀(x)`, `H = e^{rλ}B/(1 + s)`,
`F = λH/(1 + λ)`, `D̄ = e^{rλ}(bB + J₀ + xJ₁)/(1 + s)`, `f = H/(1 + λ)² + λD/(1 + λ)` with
`D = ωD̄`, `d = (1 + λ)(1 - 1/B)`, `V = p + (1 + λ)ωJ₀/((1 + s)B)`.

A dot denotes the derivative with respect to `log θ = ω - log(1 + T)`, i.e. with
respect to `ω` at fixed `λ`; the prime is `∂_λ` at fixed `ω`.

Main statements: `bigB_closed` (closed form of `B`), `bigH_zero`, `bigF_zero`,
`tendsto_bigB_closed` (continuity at `λ = 0`), `hasDerivAt_bigH` (`H' = ωD̄`), `dBar_pos`,
`hasDerivAt_bigF` and `smallF_pos` (`f = F' > 0`), `hasDerivAt_rOf` (`ṙ = p`),
`hasDerivAt_bigB_omega` (`Ḃ = λ(B - 1) - 1`), `hasDerivAt_bigF_omega` and `smallD_eq`
(`Ḟ/F = d - p(1 - λ)`, `d = p + λV`), `two_theta_sub_bigH_one` (`2θ - H(1) = θ(1 - T)e^ω > 0`).

## References
* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §3.1 ((3.1.2)–(3.1.10)), (3.3.4) (the term
  `2θ - H(1)`), Appendix B, (B.1).
-/

public section

namespace Dockery.Internal.ALG1

open Real Filter Topology

/-! ### Definitions -/

/-- `T = 0.65`. -/
@[expose] noncomputable def tConst : ℝ := 13 / 20

/-- `s = T - ω`. -/
@[expose] noncomputable def sOf (ω : ℝ) : ℝ := tConst - ω

/-- `r = ω - log((1 + T)/(1 + s))`. -/
@[expose] noncomputable def rOf (ω : ℝ) : ℝ := ω - log ((1 + tConst) / (1 + sOf ω))

/-- `p = s/(1 + s)`. -/
@[expose] noncomputable def pOf (ω : ℝ) : ℝ := sOf ω / (1 + sOf ω)

/-- `b = r/ω`, with its continuous extension `T/(1 + T)` at `ω = 0`. -/
@[expose] noncomputable def bOf (ω : ℝ) : ℝ := if ω = 0 then tConst / (1 + tConst) else rOf ω / ω

/-- `θ = e^ω/(1 + T)` (inverse of `ω = log((1 + T)θ)`). -/
@[expose] noncomputable def thetaOf (ω : ℝ) : ℝ := exp ω / (1 + tConst)

/-- `t(λ) = e^{-r(1-λ)}`. -/
@[expose] noncomputable def tOf (ω l : ℝ) : ℝ := exp (-(rOf ω * (1 - l)))

/-- `J_j(x) = ∫₀¹ v^j (s + ωv) e^{xv} dv`. -/
@[expose] noncomputable def jInt (j : ℕ) (ω x : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..1, v ^ j * (sOf ω + ω * v) * exp (x * v)

/-- `B = 1 + s + xJ₀(x)`, `x = λω`. -/
@[expose] noncomputable def bigB (ω l : ℝ) : ℝ := 1 + sOf ω + l * ω * jInt 0 ω (l * ω)

/-- `H(λ) = e^{rλ}B/(1 + s)`. -/
@[expose] noncomputable def bigH (ω l : ℝ) : ℝ := exp (rOf ω * l) * bigB ω l / (1 + sOf ω)

/-- `F(λ) = λH(λ)/(1 + λ)`. -/
@[expose] noncomputable def bigF (ω l : ℝ) : ℝ := l * bigH ω l / (1 + l)

/-- `D̄ = e^{rλ}(bB + J₀ + xJ₁)/(1 + s)`. -/
@[expose] noncomputable def dBar (ω l : ℝ) : ℝ :=
  exp (rOf ω * l) / (1 + sOf ω) *
    (bOf ω * bigB ω l + jInt 0 ω (l * ω) + l * ω * jInt 1 ω (l * ω))

/-- `f = H/(1 + λ)² + λD/(1 + λ)` with `D = ωD̄`. -/
@[expose] noncomputable def smallF (ω l : ℝ) : ℝ :=
  bigH ω l / (1 + l) ^ 2 + l * (ω * dBar ω l) / (1 + l)

/-- `d = (1 + λ)(1 - 1/B)`. -/
@[expose] noncomputable def smallD (ω l : ℝ) : ℝ := (1 + l) * (1 - 1 / bigB ω l)

/-- `V = p + (1 + λ)ωJ₀/((1 + s)B)`. -/
@[expose] noncomputable def bigV (ω l : ℝ) : ℝ :=
  pOf ω + (1 + l) * ω * jInt 0 ω (l * ω) / ((1 + sOf ω) * bigB ω l)

/-! ### Elementary facts -/

lemma sOf_add (ω : ℝ) : sOf ω + ω = tConst := by unfold sOf; ring

/-- `0 ≤ ω ≤ 0.56` gives `0.09 ≤ s ≤ 0.65`. -/
lemma sOf_bounds {ω : ℝ} (h0 : 0 ≤ ω) (h1 : ω ≤ 14 / 25) :
    9 / 100 ≤ sOf ω ∧ sOf ω ≤ 13 / 20 := by
  unfold sOf tConst
  constructor <;> linarith

lemma one_add_sOf_pos {ω : ℝ} (h : ω < 1 + tConst) : 0 < 1 + sOf ω := by
  unfold sOf
  linarith

lemma rOf_zero : rOf 0 = 0 := by
  have : (1 + tConst) / (1 + sOf 0) = 1 := by
    unfold sOf tConst
    norm_num
  simp [rOf, this]

/-- `r = bω` (also at `ω = 0`). -/
lemma rOf_eq_bOf_mul (ω : ℝ) : rOf ω = bOf ω * ω := by
  unfold bOf
  split_ifs with h
  · subst h
    simp [rOf_zero]
  · field_simp

/-- `θ = e^r/(1 + s)`. -/
lemma thetaOf_eq {ω : ℝ} (h : ω < 1 + tConst) : thetaOf ω = exp (rOf ω) / (1 + sOf ω) := by
  have hs := one_add_sOf_pos h
  have hT : 0 < 1 + tConst := by unfold tConst; norm_num
  unfold thetaOf rOf
  rw [exp_sub, exp_log (by positivity)]
  field_simp

/-- `H = θ t(λ) B`. -/
lemma bigH_eq_theta_mul {ω : ℝ} (h : ω < 1 + tConst) (l : ℝ) :
    bigH ω l = thetaOf ω * tOf ω l * bigB ω l := by
  rw [thetaOf_eq h]
  unfold bigH tOf
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← exp_add]
  ring_nf

/-- `ṙ = p`: the derivative of `r` with respect to `ω` (equivalently `log θ`). -/
lemma hasDerivAt_rOf {ω : ℝ} (h : ω < 1 + tConst) : HasDerivAt rOf (pOf ω) ω := by
  have hs : 1 + (tConst - ω) ≠ 0 := by linarith
  have hT : 0 < 1 + tConst := by unfold tConst; norm_num
  have hd : HasDerivAt (fun ω => 1 + (tConst - ω)) (-1) ω := by
    simpa using ((hasDerivAt_id' ω).const_sub tConst).const_add 1
  have hq := (hasDerivAt_const ω (1 + tConst)).div hd hs
  have hlog := hq.log (div_ne_zero hT.ne' hs)
  have hr := (hasDerivAt_id' ω).sub hlog
  refine hr.congr_deriv ?_
  simp only [Pi.div_apply]
  unfold pOf sOf
  field_simp
  ring

/-- `b` has the continuous extension `T/(1 + T)` at `ω = 0`. -/
lemma tendsto_rOf_div :
    Tendsto (fun ω => rOf ω / ω) (𝓝[≠] 0) (𝓝 (tConst / (1 + tConst))) := by
  have h := hasDerivAt_rOf (ω := 0) (by unfold tConst; norm_num)
  rw [hasDerivAt_iff_tendsto_slope] at h
  have hp : pOf 0 = tConst / (1 + tConst) := by simp [pOf, sOf]
  rw [hp] at h
  refine h.congr' (Eventually.of_forall fun ω => ?_)
  simp [slope_def_field, rOf_zero]

lemma continuousAt_bOf_zero : ContinuousAt bOf 0 := by
  rw [← continuousWithinAt_compl_self, ContinuousWithinAt]
  have h0 : bOf 0 = tConst / (1 + tConst) := by simp [bOf]
  rw [h0]
  refine tendsto_rOf_div.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ω hω
  simp [bOf, show ω ≠ 0 from hω]

/-- `r ≥ ωs/(1 + s)`; in particular `r > 0` for `0 < ω ≤ 0.56`. -/
lemma rOf_ge {ω : ℝ} (h : ω < 1 + tConst) : ω * sOf ω / (1 + sOf ω) ≤ rOf ω := by
  have hs := one_add_sOf_pos h
  have hT : 0 < 1 + tConst := by unfold tConst; norm_num
  have hl := log_le_sub_one_of_pos (div_pos hT hs)
  have : (1 + tConst) / (1 + sOf ω) - 1 = ω / (1 + sOf ω) := by
    field_simp
    unfold sOf
    ring
  unfold rOf
  rw [this] at hl
  have : ω * sOf ω / (1 + sOf ω) = ω - ω / (1 + sOf ω) := by
    field_simp
    ring
  linarith

lemma bOf_pos {ω : ℝ} (h0 : 0 ≤ ω) (h1 : ω ≤ 14 / 25) : 0 < bOf ω := by
  unfold bOf
  split_ifs with h
  · unfold tConst
    norm_num
  · have hω : 0 < ω := lt_of_le_of_ne h0 (Ne.symm h)
    have hlt : ω < 1 + tConst := by unfold tConst; linarith
    have hs := sOf_bounds h0 h1
    have := rOf_ge hlt
    have : 0 < ω * sOf ω / (1 + sOf ω) := by
      apply div_pos (mul_pos hω (by linarith)) (by linarith)
    exact div_pos (by linarith) hω

/-! ### The integrals `J_j` -/

/-- `x ∫₀¹ e^{xv} dv = e^x - 1`. -/
lemma mul_integral_exp_mul (x : ℝ) : x * ∫ v in (0 : ℝ)..1, exp (x * v) = exp x - 1 := by
  rw [← intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun v => exp (x * v))
    (fun v _ => (((hasDerivAt_id' v).const_mul x).exp).congr_deriv (by ring))
    ((by fun_prop : Continuous fun v => x * exp (x * v)).intervalIntegrable 0 1)]
  simp

/-- Integration by parts: `∫₀¹ (s + ωv) x e^{xv} dv = (s + ω)e^x - s - ω∫₀¹ e^{xv} dv`. -/
lemma integral_lin_mul_exp (s ω x : ℝ) :
    ∫ v in (0 : ℝ)..1, (s + ω * v) * (x * exp (x * v)) =
      (s + ω) * exp x - s - ω * ∫ v in (0 : ℝ)..1, exp (x * v) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun v => (s + ω * v) * exp (x * v))
    (f' := fun v => ω * exp (x * v) + (s + ω * v) * (x * exp (x * v)))
    (a := 0) (b := 1)
    (fun v _ => ((((hasDerivAt_id' v).const_mul ω).const_add s).mul
      (((hasDerivAt_id' v).const_mul x).exp)).congr_deriv (by ring))
    ((by fun_prop : Continuous fun v =>
      ω * exp (x * v) + (s + ω * v) * (x * exp (x * v))).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_add
    ((by fun_prop : Continuous fun v => ω * exp (x * v)).intervalIntegrable 0 1)
    ((by fun_prop : Continuous fun v =>
      (s + ω * v) * (x * exp (x * v))).intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul] at h
  simp only [mul_one, mul_zero, add_zero, exp_zero] at h
  linarith

/-- `J_j' = J_{j+1}` (differentiation under the integral sign). -/
lemma hasDerivAt_jInt (j : ℕ) (ω x : ℝ) :
    HasDerivAt (fun x => jInt j ω x) (jInt (j + 1) ω x) x := by
  set K := (|sOf ω| + |ω|) * exp (|x| + 1) with hK
  have hb : ∀ᵐ v ∂MeasureTheory.volume, v ∈ Set.uIoc (0 : ℝ) 1 → ∀ y ∈ Metric.ball x 1,
      ‖v ^ (j + 1) * (sOf ω + ω * v) * exp (y * v)‖ ≤ K := by
    refine Eventually.of_forall fun v hv y hy => ?_
    rw [Set.uIoc_of_le zero_le_one] at hv
    obtain ⟨hv0, hv1⟩ := hv
    rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_exp]
    have h1 : |v ^ (j + 1)| ≤ 1 := by
      rw [abs_pow, abs_of_pos hv0]
      exact pow_le_one₀ hv0.le hv1
    have h2 : |sOf ω + ω * v| ≤ |sOf ω| + |ω| := by
      calc |sOf ω + ω * v| ≤ |sOf ω| + |ω * v| := abs_add_le _ _
        _ ≤ |sOf ω| + |ω| := by
          rw [abs_mul, abs_of_pos hv0]
          nlinarith [abs_nonneg ω]
    have h3 : exp (y * v) ≤ exp (|x| + 1) := by
      apply exp_le_exp.2
      have hy' : dist y x < 1 := hy
      rw [Real.dist_eq] at hy'
      have hy2 : y ≤ |x| + 1 := by linarith [abs_sub_lt_iff.1 hy', le_abs_self x]
      rcases le_total 0 y with hy0 | hy0
      · nlinarith [abs_nonneg x]
      · nlinarith [abs_nonneg x]
    calc |v ^ (j + 1)| * |sOf ω + ω * v| * exp (y * v)
        ≤ 1 * (|sOf ω| + |ω|) * exp (|x| + 1) :=
          mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one) h3 (exp_pos _).le
            (by positivity)
      _ = K := by rw [one_mul]
  have hd : ∀ᵐ v ∂MeasureTheory.volume, v ∈ Set.uIoc (0 : ℝ) 1 → ∀ y ∈ Metric.ball x 1,
      HasDerivAt (fun x => v ^ j * (sOf ω + ω * v) * exp (x * v))
        (v ^ (j + 1) * (sOf ω + ω * v) * exp (y * v)) y := by
    refine Eventually.of_forall fun v _ y _ => ?_
    exact ((((hasDerivAt_id' y).mul_const v).exp).const_mul
      (v ^ j * (sOf ω + ω * v))).congr_deriv (by ring)
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := MeasureTheory.volume) (a := 0) (b := 1)
    (F := fun x v => v ^ j * (sOf ω + ω * v) * exp (x * v))
    (F' := fun x v => v ^ (j + 1) * (sOf ω + ω * v) * exp (x * v))
    (x₀ := x) (s := Metric.ball x 1) (bound := fun _ => K)
    (Metric.ball_mem_nhds x one_pos)
    (Eventually.of_forall fun y =>
      (by fun_prop : Continuous fun v =>
        v ^ j * (sOf ω + ω * v) * exp (y * v)).aestronglyMeasurable)
    ((by fun_prop : Continuous fun v =>
      v ^ j * (sOf ω + ω * v) * exp (x * v)).intervalIntegrable 0 1)
    ((by fun_prop : Continuous fun v =>
      v ^ (j + 1) * (sOf ω + ω * v) * exp (x * v)).aestronglyMeasurable)
    hb intervalIntegrable_const hd
  exact key.2

lemma continuous_jInt (j : ℕ) (ω : ℝ) : Continuous (fun x => jInt j ω x) :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_jInt j ω x).continuousAt

lemma jInt_nonneg (j : ℕ) {ω x : ℝ} (h0 : 0 ≤ ω) (h1 : ω ≤ 14 / 25) : 0 ≤ jInt j ω x := by
  unfold jInt
  apply intervalIntegral.integral_nonneg zero_le_one
  intro v hv
  have hs := sOf_bounds h0 h1
  have : 0 ≤ sOf ω + ω * v := by nlinarith [hv.1]
  have : 0 ≤ v ^ j := pow_nonneg hv.1 j
  positivity

/-! ### `B`, `H`, `F` as functions of `λ` -/

/-- The closed form `B = 1 + Te^x - (e^x - 1)/λ` for `λ ≠ 0`. -/
lemma bigB_closed (ω : ℝ) {l : ℝ} (hl : l ≠ 0) :
    bigB ω l = 1 + tConst * exp (l * ω) - (exp (l * ω) - 1) / l := by
  have h1 : l * ω * jInt 0 ω (l * ω) =
      ∫ v in (0 : ℝ)..1, (sOf ω + ω * v) * ((l * ω) * exp ((l * ω) * v)) := by
    unfold jInt
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext v
    ring
  have h2 := mul_integral_exp_mul (l * ω)
  have h3 : ω * ∫ v in (0 : ℝ)..1, exp (l * ω * v) = (exp (l * ω) - 1) / l := by
    rw [eq_div_iff hl, ← h2]
    ring
  unfold bigB
  rw [h1, integral_lin_mul_exp, h3, sOf_add]
  ring

lemma bigB_zero (ω : ℝ) : bigB ω 0 = 1 + sOf ω := by simp [bigB]

/-- `H(0) = 1`. -/
lemma bigH_zero {ω : ℝ} (h : ω < 1 + tConst) : bigH ω 0 = 1 := by
  have hs := one_add_sOf_pos h
  simp [bigH, bigB_zero, hs.ne']

/-- `F(0) = 0`. -/
lemma bigF_zero (ω : ℝ) : bigF ω 0 = 0 := by simp [bigF]

lemma continuous_bigB (ω : ℝ) : Continuous (fun l => bigB ω l) := by
  have hc := continuous_jInt 0 ω
  unfold bigB
  fun_prop

/-- The quotient at `λ = 0` is defined by continuity: the closed form of `B` tends to
`B(0) = 1 + s` as `λ → 0`. -/
lemma tendsto_bigB_closed (ω : ℝ) :
    Tendsto (fun l => 1 + tConst * exp (l * ω) - (exp (l * ω) - 1) / l) (𝓝[≠] 0)
      (𝓝 (1 + sOf ω)) := by
  have hc : Tendsto (fun l => bigB ω l) (𝓝[≠] 0) (𝓝 (bigB ω 0)) :=
    ((continuous_bigB ω).tendsto 0).mono_left nhdsWithin_le_nhds
  rw [bigB_zero] at hc
  refine hc.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with l hl using bigB_closed ω hl

/-- The derivative of `B` in `λ`: `B' = ω(J₀ + xJ₁)`. -/
lemma hasDerivAt_bigB (ω l : ℝ) :
    HasDerivAt (fun l => bigB ω l)
      (ω * (jInt 0 ω (l * ω) + l * ω * jInt 1 ω (l * ω))) l := by
  have hx : HasDerivAt (fun l : ℝ => l * ω) ω l := by
    simpa using (hasDerivAt_id' l).mul_const ω
  have hJ := (hasDerivAt_jInt 0 ω (l * ω)).comp l hx
  have := (hx.mul hJ).const_add (1 + sOf ω)
  refine this.congr_deriv ?_
  simp only [Function.comp_apply]
  ring

/-- `D = H' = ωD̄`. -/
lemma hasDerivAt_bigH (ω l : ℝ) : HasDerivAt (fun l => bigH ω l) (ω * dBar ω l) l := by
  have hE : HasDerivAt (fun l => exp (rOf ω * l)) (exp (rOf ω * l) * rOf ω) l := by
    simpa using ((hasDerivAt_id' l).const_mul (rOf ω)).exp
  have := (hE.mul (hasDerivAt_bigB ω l)).div_const (1 + sOf ω)
  refine this.congr_deriv ?_
  unfold dBar
  rw [rOf_eq_bOf_mul]
  ring

/-- `D̄ > 0` for `0 ≤ ω ≤ 0.56` and `λ ≥ 0`. -/
lemma dBar_pos {ω l : ℝ} (h0 : 0 ≤ ω) (h1 : ω ≤ 14 / 25) (hl : 0 ≤ l) : 0 < dBar ω l := by
  have hs := sOf_bounds h0 h1
  have hJ0 := jInt_nonneg 0 (x := l * ω) h0 h1
  have hJ1 := jInt_nonneg 1 (x := l * ω) h0 h1
  have hB : 0 < bigB ω l := by
    unfold bigB
    have : 0 ≤ l * ω * jInt 0 ω (l * ω) := by positivity
    linarith
  have hb := bOf_pos h0 h1
  unfold dBar
  have : 0 < 1 + sOf ω := by linarith
  have : 0 ≤ l * ω * jInt 1 ω (l * ω) := by positivity
  have : 0 < bOf ω * bigB ω l := mul_pos hb hB
  positivity

lemma bigB_pos {ω l : ℝ} (h0 : 0 ≤ ω) (h1 : ω ≤ 14 / 25) (hl : 0 ≤ l) : 0 < bigB ω l := by
  have hs := sOf_bounds h0 h1
  have hJ0 := jInt_nonneg 0 (x := l * ω) h0 h1
  unfold bigB
  have : 0 ≤ l * ω * jInt 0 ω (l * ω) := by positivity
  linarith

lemma bigH_pos {ω l : ℝ} (h0 : 0 ≤ ω) (h1 : ω ≤ 14 / 25) (hl : 0 ≤ l) : 0 < bigH ω l := by
  have hs := sOf_bounds h0 h1
  have hB := bigB_pos h0 h1 hl
  unfold bigH
  have : 0 < 1 + sOf ω := by linarith
  positivity

/-- `f = F'` (at every `λ ≠ -1`). -/
lemma hasDerivAt_bigF (ω : ℝ) {l : ℝ} (hl : 1 + l ≠ 0) :
    HasDerivAt (fun l => bigF ω l) (smallF ω l) l := by
  have hd : HasDerivAt (fun l : ℝ => 1 + l) 1 l := (hasDerivAt_id' l).const_add 1
  have := (((hasDerivAt_id' l).mul (hasDerivAt_bigH ω l))).div hd hl
  refine this.congr_deriv ?_
  simp only [Pi.mul_apply]
  unfold smallF
  field_simp
  ring

/-- `F` is continuous at every `λ ≠ -1`, in particular at `λ = 0`, where `F(0) = 0`. -/
lemma continuousAt_bigF (ω : ℝ) {l : ℝ} (hl : 1 + l ≠ 0) : ContinuousAt (fun l => bigF ω l) l :=
  (hasDerivAt_bigF ω hl).continuousAt

/-- `f > 0` for `0 ≤ ω ≤ 0.56` and `λ ≥ 0`. -/
lemma smallF_pos {ω l : ℝ} (h0 : 0 ≤ ω) (h1 : ω ≤ 14 / 25) (hl : 0 ≤ l) : 0 < smallF ω l := by
  have hH := bigH_pos h0 h1 hl
  have hD := dBar_pos h0 h1 hl
  unfold smallF
  have : 0 ≤ l * (ω * dBar ω l) / (1 + l) := by positivity
  have : 0 < bigH ω l / (1 + l) ^ 2 := by positivity
  linarith

/-! ### Derivatives with respect to `log θ` (i.e. `ω`) and the coefficient identity -/

/-- `Ḃ = λ(B - 1) - 1` (derivative in `ω` at fixed `λ`; all real `ω`, `λ`). -/
lemma hasDerivAt_bigB_omega (ω l : ℝ) :
    HasDerivAt (fun ω => bigB ω l) (l * (bigB ω l - 1) - 1) ω := by
  rcases eq_or_ne l 0 with hl | hl
  · subst hl
    have hf : (fun ω => bigB ω 0) = fun ω => 1 + (tConst - ω) := by
      funext ω
      rw [bigB_zero, sOf]
    rw [hf]
    refine (((hasDerivAt_id' ω).const_sub tConst).const_add 1).congr_deriv ?_
    ring
  · have hf : (fun ω => bigB ω l) =
        fun ω => 1 + tConst * exp (l * ω) - (exp (l * ω) - 1) / l := by
      funext ω
      exact bigB_closed ω hl
    rw [hf]
    have hE : HasDerivAt (fun ω => exp (l * ω)) (exp (l * ω) * l) ω := by
      simpa using ((hasDerivAt_id' ω).const_mul l).exp
    have := ((hE.const_mul tConst).const_add 1).sub ((hE.sub_const 1).div_const l)
    refine this.congr_deriv ?_
    rw [bigB_closed ω hl]
    field_simp
    ring

/-- For `λ > 0`, `Ḟ = F (d - p(1 - λ))`, i.e. `Ḟ/F = d(λ) - p(1 - λ)` (equivalent to
(3.1.4a)–(3.1.5)
of the joint paper). -/
lemma hasDerivAt_bigF_omega {ω l : ℝ} (hl : 0 < l) (h : ω < 1 + tConst)
    (hB : bigB ω l ≠ 0) :
    HasDerivAt (fun ω => bigF ω l) (bigF ω l * (smallD ω l - pOf ω * (1 - l))) ω := by
  have hs := (one_add_sOf_pos h).ne'
  have hsd : HasDerivAt (fun ω => 1 + sOf ω) (-1) ω := by
    unfold sOf
    simpa using ((hasDerivAt_id' ω).const_sub tConst).const_add 1
  have hE : HasDerivAt (fun ω => exp (rOf ω * l)) (exp (rOf ω * l) * (pOf ω * l)) ω :=
    ((hasDerivAt_rOf h).mul_const l).exp
  have hH := (hE.mul (hasDerivAt_bigB_omega ω l)).div hsd hs
  have hF := (hH.const_mul l).div_const (1 + l)
  refine hF.congr_deriv ?_
  simp only [Pi.mul_apply]
  have hl1 : 1 + l ≠ 0 := by linarith
  unfold bigF bigH smallD pOf
  field_simp
  ring

/-- `d = (1 + λ)(1 - 1/B) = p + λV`. -/
lemma smallD_eq {ω l : ℝ} (h : ω < 1 + tConst) (hB : bigB ω l ≠ 0) :
    smallD ω l = pOf ω + l * bigV ω l := by
  have hs := (one_add_sOf_pos h).ne'
  have hdef : bigB ω l - 1 - sOf ω = l * ω * jInt 0 ω (l * ω) := by
    unfold bigB
    ring
  unfold smallD bigV pOf
  field_simp
  linear_combination (1 + l) * hdef

/-- `2θ - H(1) = θ(1 - T)e^ω`. -/
lemma two_theta_sub_bigH_one {ω : ℝ} (h : ω < 1 + tConst) :
    2 * thetaOf ω - bigH ω 1 = thetaOf ω * (1 - tConst) * exp ω := by
  rw [bigH_eq_theta_mul h, bigB_closed ω one_ne_zero]
  simp only [tOf, sub_self, mul_zero, neg_zero, exp_zero, mul_one, one_mul, div_one]
  ring

/-- `2θ - H(1) > 0`. -/
lemma two_theta_sub_bigH_one_pos {ω : ℝ} (h : ω < 1 + tConst) : 0 < 2 * thetaOf ω - bigH ω 1 := by
  rw [two_theta_sub_bigH_one h]
  have : 0 < 1 - tConst := by unfold tConst; norm_num
  have : 0 < thetaOf ω := by unfold thetaOf tConst; positivity
  positivity

end Dockery.Internal.ALG1
