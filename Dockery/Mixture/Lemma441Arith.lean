/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.DensityEstimate.TruncationConstants
public import Dockery.Mixture.VarianceCorrection.Lemma451Algebra
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Lemma 4.4.1: the numerical steps

Steps 1–3 of the proof of Lemma 4.4.1 (the density inequality for Theorem A(ii)), with the
choice `θ♭ = m♯/2` of the reference level (any `θ♭ ≤ min θ` with `θ ≤ e^Θ θ♭` is allowed in
Lemma 3.6.1; the paper takes `θ♭ = min θ`, `b = θ♭/m♯ ≥ 1/2`, and only uses `b ≥ 1/2`; here
`b = 1/2`, so that the bound (4.4.3) on `𝒢` is an identity). Then `β = θ/m♯ = e^ω/2`,

* Step 1: `2βc ≥ A₀(β) = 1.98β − 0.9885` for `0 ≤ n ≤ q`, `1/2 ≤ β ≤ 1` (`aZeroMix_le`);
* Step 2: `η(ω) = A₀(β)/(2β) = 0.99 − 0.9885 e^{−ω} ≥ 3/2000` (`etaMix`, `etaMix_ge`), and
  `𝒢(ω) = ∫₀^ω dω'/(4η(ω')) = log(1320β − 659)/3.96` (`integral_etaMix`);
* Step 3: `(1/β − 1) log(1320β − 659) < 3.454` (4.4.4), hence `κ_η < 0.873`
  (`calG_mul_le`); with `ε = 1/7` the constant is `c₁ = 3/16000` (`c441_eq`).

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §4.4 (Lemma 4.4.1, (4.4.2)–(4.4.4)) and §3.6
  (Lemma 3.6.1, (3.6.1)).
-/

public section

namespace Dockery.Internal.MIX

open Real Dockery.Internal.ALG6

/-- `A₀(β) = 1.98 β − 0.9885`. -/
@[expose] noncomputable def aZeroMix (β : ℝ) : ℝ := 99 / 50 * β - 1977 / 2000

/-- **Step 1** (4.4.2): `A₀(β) ≤ 2βc(β, n)` for `1/2 ≤ β ≤ 1`, `0 ≤ n ≤ q = 199/10`. -/
theorem aZeroMix_le {β n : ℝ} (hβ0 : 1 / 2 ≤ β) (hβ1 : β ≤ 1) (hn0 : 0 ≤ n) (hn : n ≤ qMix) :
    aZeroMix β ≤ 2 * β * cCoef β n := by
  have hβ : 0 < β := by linarith
  have e : 2 * β * cCoef β n = 2 * β - 199 / 200 - β * n * (2 + β * n) / 39800 := by
    unfold cCoef cZero; field_simp; ring
  rw [e]
  unfold qMix at hn
  have hmono : β * n * (2 + β * n) ≤ β * (199 / 10) * (2 + β * (199 / 10)) := by
    have h1 : β * n ≤ β * (199 / 10) := mul_le_mul_of_nonneg_left hn hβ.le
    have h2 : 0 ≤ β * n := mul_nonneg hβ.le hn0
    nlinarith
  unfold aZeroMix
  nlinarith [mul_nonneg (sub_nonneg.2 hβ0) (sub_nonneg.2 hβ1)]

/-- `c ≥ A₀(β)/(2β)`. -/
theorem aZeroMix_div_le {β n : ℝ} (hβ0 : 1 / 2 ≤ β) (hβ1 : β ≤ 1) (hn0 : 0 ≤ n)
    (hn : n ≤ qMix) : aZeroMix β / (2 * β) ≤ cCoef β n := by
  rw [div_le_iff₀ (by linarith)]
  have := aZeroMix_le hβ0 hβ1 hn0 hn
  linarith

/-- The variable reserve `η(ω) = A₀(β)/(2β) = 0.99 − 0.9885 e^{−ω}`, `β = e^ω/2`. -/
@[expose] noncomputable def etaMix (ω : ℝ) : ℝ := 99 / 100 - 1977 / 2000 * exp (-ω)

theorem etaMix_eq {β : ℝ} (hβ : 0 < β) : etaMix (log (2 * β)) = aZeroMix β / (2 * β) := by
  unfold etaMix aZeroMix
  rw [exp_neg, exp_log (by positivity)]
  field_simp
  ring

theorem etaMix_ge {ω : ℝ} (hω : 0 ≤ ω) : 3 / 2000 ≤ etaMix ω := by
  unfold etaMix
  have : exp (-ω) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  linarith

theorem continuous_etaMix : Continuous etaMix := by
  unfold etaMix; fun_prop

/-- **Step 2** (4.4.3) with `b = 1/2`: for `ω ≥ 0`,
`∫₀^ω dω'/(4η(ω')) = (25/99) log(660 e^ω − 659)` (`= log(1320β − 659)/3.96`). -/
theorem integral_etaMix {ω : ℝ} (hω : 0 ≤ ω) :
    ∫ t in (0 : ℝ)..ω, 1 / (4 * etaMix t) = 25 / 99 * log (660 * exp ω - 659) := by
  have hpos : ∀ t, 0 ≤ t → 0 < 660 * exp t - 659 := fun t ht => by
    have := add_one_le_exp t; linarith
  have hη : ∀ t, 0 ≤ t → 0 < etaMix t := fun t ht => by
    have := etaMix_ge ht; linarith
  have hderiv : ∀ t ∈ Set.uIcc 0 ω, HasDerivAt (fun t => 25 / 99 * log (660 * exp t - 659))
      (1 / (4 * etaMix t)) t := by
    intro t ht
    rw [Set.uIcc_of_le hω] at ht
    have h1 := ((((hasDerivAt_exp t).const_mul 660).sub_const 659).log
      (hpos t ht.1).ne').const_mul (25 / 99)
    refine h1.congr_deriv ?_
    have h0 := hpos t ht.1
    have he := exp_pos t
    have key : etaMix t = 3 / 2000 * (660 * exp t - 659) / exp t := by
      unfold etaMix; rw [exp_neg]; field_simp; ring
    rw [key]
    field_simp
    ring
  have hint : IntervalIntegrable (fun t => 1 / (4 * etaMix t)) MeasureTheory.volume 0 ω := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.div continuousOn_const
      (continuous_const.mul continuous_etaMix).continuousOn fun t ht => ?_
    rw [Set.uIcc_of_le hω] at ht
    have := hη t ht.1
    positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, exp_zero]
  norm_num

/-- `75 < e^{4.32}`, i.e. `log 75 < 4.32`. -/
theorem log_seventyfive_lt : log 75 < 108 / 25 := by
  rw [log_lt_iff_lt_exp (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg (x := (108 / 25 : ℝ)) (by norm_num) 16
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

/-- **Step 3** (4.4.4): `(1/β − 1) log(1320β − 659) ≤ 3.454` for `1/2 ≤ β ≤ 1`. -/
theorem inv_sub_one_mul_log_le {β : ℝ} (hβ0 : 1 / 2 ≤ β) (hβ1 : β ≤ 1) :
    (1 / β - 1) * log (1320 * β - 659) ≤ 1727 / 500 := by
  have hβ : 0 < β := by linarith
  have hy : 0 < 1320 * β - 659 := by linarith
  -- tangent line at `y = 75`
  have hlog : log (1320 * β - 659) ≤ 83 / 25 + (1320 * β - 659) / 75 := by
    have h1 : log ((1320 * β - 659) / 75) ≤ (1320 * β - 659) / 75 - 1 :=
      log_le_sub_one_of_pos (by positivity)
    rw [log_div hy.ne' (by norm_num)] at h1
    have := log_seventyfive_lt
    linarith
  have hf : 0 ≤ 1 / β - 1 := by
    rw [sub_nonneg, le_div_iff₀ hβ]; linarith
  have h2 := mul_le_mul_of_nonneg_left hlog hf
  refine h2.trans ?_
  rw [div_sub_one hβ.ne', div_mul_eq_mul_div, div_le_iff₀ hβ]
  nlinarith [sq_nonneg (β - 557 / 1000)]

/-- **Step 3**, the bound on `κ_η`: with `θ♭ = m♯/2` and `β = θ/m♯ ∈ [1/2, 1]`, `m/θ ≤ 1/β`:
`𝒢(log(θ/θ♭)) · max(m/θ − 1, 0) ≤ 0.873`. -/
theorem calG_mul_le {β r : ℝ} (hβ0 : 1 / 2 ≤ β) (hβ1 : β ≤ 1) (hr : r ≤ 1 / β) :
    (∫ t in (0 : ℝ)..log (2 * β), 1 / (4 * etaMix t)) * max (r - 1) 0 ≤ 873 / 1000 := by
  have hβ : 0 < β := by linarith
  have hω : 0 ≤ log (2 * β) := log_nonneg (by linarith)
  rw [integral_etaMix hω, exp_log (by positivity)]
  have hy : 1 ≤ 660 * (2 * β) - 659 := by linarith
  have hlog0 : 0 ≤ log (660 * (2 * β) - 659) := log_nonneg hy
  have hf : 0 ≤ 1 / β - 1 := by
    rw [sub_nonneg, le_div_iff₀ hβ]; linarith
  have hmax : max (r - 1) 0 ≤ 1 / β - 1 := max_le (by linarith) hf
  have h3 := inv_sub_one_mul_log_le hβ0 hβ1
  have e : 660 * (2 * β) - 659 = 1320 * β - 659 := by ring
  rw [e] at hlog0 ⊢
  calc 25 / 99 * log (1320 * β - 659) * max (r - 1) 0
      ≤ 25 / 99 * log (1320 * β - 659) * (1 / β - 1) :=
        mul_le_mul_of_nonneg_left hmax (by positivity)
    _ = 25 / 99 * ((1 / β - 1) * log (1320 * β - 659)) := by ring
    _ ≤ 25 / 99 * (1727 / 500) := mul_le_mul_of_nonneg_left h3 (by norm_num)
    _ ≤ 873 / 1000 := by norm_num

/-- **Conclusion** of the proof of Lemma 4.4.1: with `κ = 0.873`, `ε = 1/7`, `η♭ = 3/2000`,
`min{1 − (1+ε)κ, ε η♭/(1+ε)} = 3/16000`. -/
theorem c441_eq :
    min (1 - (1 + 1 / 7) * (873 / 1000 : ℝ)) (1 / 7 * (3 / 2000) / (1 + 1 / 7)) =
      3 / 16000 := by
  norm_num

end Dockery.Internal.MIX
