/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Numerical constants of the two applications of the density estimate with a truncation weight

Exact, PDE-free versions of the numerical facts used where the density estimate with a
truncation weight `t∗` (hypotheses `1 + t∗(1 - m/θ) ≥ ε₀` and
`4c dt∗/dy ≥ (1 + ε₀) max{1, (2t∗ - 1)²}`) is applied. Decimal constants are exact rationals here:
`0.56 = 14/25`, `η = 0.141 = 141/1000`, `.99 = 99/100`, `.0025 = 1/400`, `0.26 = 13/50`,
`1.69 = 169/100`, `1.4 = 7/5`, `0.6 = 3/5`, `1.0296 = 1287/1250`.

* From contrast `7/4` to the scalar profile: `log_seven_fourths_lt` (`log (7/4) < 0.56`) and
  `log_ratio_le_of_contrast`, `div_le_of_contrast` (from `C_m ≤ 7/4` to
  `log(max θ/min θ) ≤ 0.56` and `m/θ ≤ 7/4`; cf. the joint paper's proof of Theorem A(i)).
* The scalar-profile criterion: `tStarOne` (`t∗ = ω/0.56`), `proofI_densityCoeff`
  (`1 + t∗(1 - m/θ) ≥ 2 - max (m/θ)`), `proofI_four_eta` (`4η/0.56 > 1`), `proofI_gradTest`.
* The rate-ratio criterion (`C_m ≤ 2`, `d_N ≤ 19 d₁`): `cCoef` (the coefficient `c` of the
  joint paper's (4.3.4) with `c₀ = 199/200`),
  `aZero` (`A₀`), `aZero_add_le_two_mul_cCoef` (`2βc ≥ A₀ + 1/79600`, sharp at `n = 18`,
  `β = 1/2`), `cCoef_ge` (`c ≥ 1/800`), `zetaOf` (`ζ`), `zetaOf_lt` (`ζ < 1.69`),
  `tStarOfZeta` (the piecewise `t∗(ζ)`), `hasDerivAt_tStarOfZeta`
  (`dt∗/dζ = max{1, (2t∗ - 1)²}`, which contains the `C¹` joining), `tStarTwo`
  (`t∗` as a function of `y = log β`), `hasDerivAt_tStarTwo`, `four_mul_cCoef_mul_zetaDeriv`
  (`4cζ_y ≥ 1.0296`), `tStarOfZeta_ge`, `tStarOfZeta_lt` (`-3/2 ≤ t∗ < 1.4`),
  `tStarTwo_lt_one` (`t∗ < 1` for `β ≤ 0.6`), `densityCoeff_ge` (the density coefficient is
  at least `1/15`), `gradTest_two`.

## References
* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §1.1 (proof of Theorem A(i)), Definition 4.2.1
  (`c₀ = 199/200`), (4.3.4) (the coefficient `c`).
-/

public section

namespace Dockery.Internal.ALG6

open Real

/-! ### `log (7/4) < 0.56` -/

lemma seven_fourths_lt_exp : (7 / 4 : ℝ) < exp (14 / 25) := by
  have h := Real.sum_le_exp_of_nonneg (x := (14 / 25 : ℝ)) (by norm_num) 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

/-- `log(7/4) < 0.56`. -/
theorem log_seven_fourths_lt : log (7 / 4) < 14 / 25 := by
  rw [log_lt_iff_lt_exp (by norm_num)]
  exact seven_fourths_lt_exp

/-- From `C_m ≤ 7/4` to the oscillation bound of the scalar profile: if `min m ≤ θ ≤ max m` and
`max m ≤ (7/4) min m`, then `log (max θ / min θ) ≤ 0.56`. -/
theorem log_ratio_le_of_contrast {mmin mmax θmin θmax : ℝ} (hmin : 0 < mmin)
    (h1 : mmin ≤ θmin) (h12 : θmin ≤ θmax) (h2 : θmax ≤ mmax) (hC : mmax ≤ 7 / 4 * mmin) :
    log (θmax / θmin) ≤ 14 / 25 := by
  have hθ : 0 < θmin := hmin.trans_le h1
  have hle : θmax / θmin ≤ 7 / 4 := by
    rw [div_le_iff₀ hθ]
    nlinarith
  have hpos : 0 < θmax / θmin := div_pos (hθ.trans_le h12) hθ
  exact (log_le_log hpos hle).trans log_seven_fourths_lt.le

/-- From `C_m ≤ 7/4` to the bound on `m/θ`, pointwise: `m/θ ≤ 7/4 < 2`. -/
theorem div_le_of_contrast {m θ mmin mmax : ℝ} (hmin : 0 < mmin) (hθ : mmin ≤ θ)
    (hm : m ≤ mmax) (hC : mmax ≤ 7 / 4 * mmin) : m / θ ≤ 7 / 4 := by
  rw [div_le_iff₀ (hmin.trans_le hθ)]
  nlinarith

/-! ### The scalar-profile criterion: `c = η = 0.141`, `y = ω`, `t∗ = ω/0.56` -/

/-- `t∗ = ω/0.56`. -/
@[expose] noncomputable def tStarOne (ω : ℝ) : ℝ := ω / (14 / 25)

lemma hasDerivAt_tStarOne (ω : ℝ) : HasDerivAt tStarOne (25 / 14) ω := by
  have := (hasDerivAt_id ω).div_const (14 / 25 : ℝ)
  refine this.congr_deriv ?_
  norm_num

/-- `t∗ = ω/0.56 ∈ [0, 1]` for `0 ≤ ω ≤ 0.56`. -/
lemma tStarOne_mem {ω : ℝ} (h0 : 0 ≤ ω) (h1 : ω ≤ 14 / 25) :
    0 ≤ tStarOne ω ∧ tStarOne ω ≤ 1 := by
  unfold tStarOne
  constructor
  · positivity
  · rw [div_le_one (by norm_num)]
    exact h1

/-- The density coefficient for `0 ≤ t ≤ 1` and `m/θ = r ≤ r_max`, without using `r_max ≥ 1`:
`1 + t(1 - r) ≥ min {1, 2 - r_max}`. -/
lemma proofI_densityCoeff_min {t r rmax : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hr : r ≤ rmax) :
    min 1 (2 - rmax) ≤ 1 + t * (1 - r) := by
  rcases le_total r 1 with h | h
  · have : 0 ≤ t * (1 - r) := mul_nonneg ht0 (by linarith)
    linarith [min_le_left 1 (2 - rmax)]
  · have : t * (1 - r) ≥ 1 * (1 - r) := by nlinarith
    linarith [min_le_right 1 (2 - rmax)]

/-- `1 + t∗(1 - m/θ) ≥ 2 - max_Ω (m/θ)`. This form uses `max_Ω (m/θ) ≥ 1`, which
holds since `∫_Ω θ(m - θ) = 0` by (1.2) of the joint paper; see
`proofI_densityCoeff_min` for the version without it. -/
lemma proofI_densityCoeff {t r rmax : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hr : r ≤ rmax)
    (h1 : 1 ≤ rmax) : 2 - rmax ≤ 1 + t * (1 - r) := by
  have := proofI_densityCoeff_min ht0 ht1 hr
  rwa [min_eq_right (by linarith)] at this

/-- `4η/0.56 > 1` with `η = 0.141`; exactly `4η/0.56 = 1 + 1/140`. -/
lemma proofI_four_eta : 4 * (141 / 1000 : ℝ) / (14 / 25) = 1 + 1 / 140 := by norm_num

/-- The second hypothesis for the scalar-profile criterion: with `c = η = 0.141`,
`dt∗/dy = 1/0.56 = 25/14` and `t∗ ∈ [0, 1]`, it holds with `ε₀ = 1/140`. -/
lemma proofI_gradTest {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 + 1 / 140) * max 1 ((2 * t - 1) ^ 2) ≤ 4 * (141 / 1000) * (25 / 14) := by
  have : (2 * t - 1) ^ 2 ≤ 1 := by nlinarith
  rw [max_eq_left this]
  norm_num

/-! ### The rate-ratio criterion: the coefficient `c` and `A₀` -/

/-- `c₀ = 199/200` (joint paper, Definition 4.2.1). -/
@[expose] noncomputable def cZero : ℝ := 199 / 200

/-- The coefficient `c = 1 - c₀/(2β) - (1 - c₀)² n(2 + βn)/(2c₀)` (joint paper, (4.3.4)), with
`c₀ = 199/200`. -/
@[expose] noncomputable def cCoef (β n : ℝ) : ℝ :=
  1 - cZero / (2 * β) - (1 - cZero) ^ 2 * n * (2 + β * n) / (2 * cZero)

/-- `A₀ = .99(2β - 1) + .0025`. -/
@[expose] noncomputable def aZero (β : ℝ) : ℝ := 99 / 100 * (2 * β - 1) + 1 / 400

/-- The exact margin `2βc - A₀ = β/50 - 3/400 - βn/19900 - β²n²/39800`. -/
lemma two_mul_cCoef_sub_aZero {β : ℝ} (hβ : β ≠ 0) (n : ℝ) :
    2 * β * cCoef β n - aZero β =
      β / 50 - 3 / 400 - β * n / 19900 - β ^ 2 * n ^ 2 / 39800 := by
  unfold cCoef aZero cZero
  field_simp
  ring

/-- For `n ≤ 18`, `2βc ≥ A₀ = .99(2β - 1) + .0025`, with the exact margin
`1/79600`. -/
theorem aZero_add_le_two_mul_cCoef {β n : ℝ} (hβ1 : 1 / 2 ≤ β) (hβ2 : β ≤ 1) (hn0 : 0 ≤ n)
    (hn : n ≤ 18) : aZero β + 1 / 79600 ≤ 2 * β * cCoef β n := by
  have h := two_mul_cCoef_sub_aZero (show β ≠ 0 by linarith) n
  have hb : 0 ≤ β := by linarith
  have e1 : β * n ≤ β * 18 := mul_le_mul_of_nonneg_left hn hb
  have e2 : β ^ 2 * n ^ 2 ≤ β ^ 2 * 18 ^ 2 := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 hβ1) (sub_nonneg.2 hβ2)]

/-- `2βc ≥ A₀`. -/
theorem aZero_le_two_mul_cCoef {β n : ℝ} (hβ1 : 1 / 2 ≤ β) (hβ2 : β ≤ 1) (hn0 : 0 ≤ n)
    (hn : n ≤ 18) : aZero β ≤ 2 * β * cCoef β n := by
  linarith [aZero_add_le_two_mul_cCoef hβ1 hβ2 hn0 hn]

/-- The margin `1/79600` is attained at `n = 18`, `β = 1/2`. -/
lemma two_mul_cCoef_sub_aZero_min : 2 * (1 / 2) * cCoef (1 / 2) 18 - aZero (1 / 2) = 1 / 79600 := by
  rw [two_mul_cCoef_sub_aZero (by norm_num)]
  norm_num

/-- With these constants `n ≤ 18` cannot be relaxed to `n ≤ 19`. -/
lemma two_mul_cCoef_lt_aZero_nineteen : 2 * (1 / 2) * cCoef (1 / 2) 19 < aZero (1 / 2) := by
  have := two_mul_cCoef_sub_aZero (β := 1 / 2) (by norm_num) 19
  norm_num at this ⊢
  linarith

lemma one_div_400_le_aZero {β : ℝ} (hβ : 1 / 2 ≤ β) : 1 / 400 ≤ aZero β := by
  unfold aZero
  linarith

lemma aZero_pos {β : ℝ} (hβ : 1 / 2 ≤ β) : 0 < aZero β :=
  lt_of_lt_of_le (by norm_num) (one_div_400_le_aZero hβ)

lemma aZero_le {β : ℝ} (hβ : β ≤ 1) : aZero β ≤ 397 / 400 := by
  unfold aZero
  linarith

lemma aZero_le_of_le_three_fifths {β : ℝ} (hβ : β ≤ 3 / 5) : aZero β ≤ 401 / 2000 := by
  unfold aZero
  linarith

/-- `c ≥ A₀/(2β)`. -/
theorem aZero_div_le_cCoef {β n : ℝ} (hβ1 : 1 / 2 ≤ β) (hβ2 : β ≤ 1) (hn0 : 0 ≤ n)
    (hn : n ≤ 18) : aZero β / (2 * β) ≤ cCoef β n := by
  rw [div_le_iff₀ (by linarith)]
  linarith [aZero_le_two_mul_cCoef hβ1 hβ2 hn0 hn]

/-- `c ≥ A₀/(2β) ≥ 1/400` (`1/800` is what is used below). -/
theorem one_div_400_le_cCoef {β n : ℝ} (hβ1 : 1 / 2 ≤ β) (hβ2 : β ≤ 1) (hn0 : 0 ≤ n)
    (hn : n ≤ 18) : 1 / 400 ≤ cCoef β n := by
  refine le_trans ?_ (aZero_div_le_cCoef hβ1 hβ2 hn0 hn)
  rw [le_div_iff₀ (by linarith)]
  unfold aZero
  linarith

/-- `c ≥ A₀/(2β) ≥ 1/800`. -/
theorem cCoef_ge {β n : ℝ} (hβ1 : 1 / 2 ≤ β) (hβ2 : β ≤ 1) (hn0 : 0 ≤ n) (hn : n ≤ 18) :
    1 / 800 ≤ cCoef β n :=
  le_trans (by norm_num) (one_div_400_le_cCoef hβ1 hβ2 hn0 hn)

/-! ### The rate-ratio criterion: `ζ` and its bounds -/

/-- `ζ = 1/8 + 0.26 log(A₀/0.0025)`, as a function of `β`. -/
@[expose] noncomputable def zetaOf (β : ℝ) : ℝ := 1 / 8 + 13 / 50 * log (aZero β / (1 / 400))

/-- `ζ_y = dζ/dy` at `y = log β`: `0.26 · (1.98 β)/A₀`. -/
@[expose] noncomputable def zetaDeriv (β : ℝ) : ℝ := 13 / 50 * (99 / 50 * β) / aZero β

lemma one_div_eight_le_zetaOf {β : ℝ} (hβ : 1 / 2 ≤ β) : 1 / 8 ≤ zetaOf β := by
  unfold zetaOf
  have : 1 ≤ aZero β / (1 / 400) := by
    rw [le_div_iff₀ (by norm_num)]
    linarith [one_div_400_le_aZero hβ]
  have := log_nonneg this
  linarith

lemma three_ninety_seven_lt_exp_six : (397 : ℝ) < exp 6 := by
  have h := exp_one_gt_d9
  have h6 : exp 6 = exp 1 ^ 6 := by
    rw [← exp_nat_mul]
    norm_num
  rw [h6]
  have h0 : (0 : ℝ) ≤ 2.7182818283 := by norm_num
  have : (2.7182818283 : ℝ) ^ 6 ≤ exp 1 ^ 6 := pow_le_pow_left₀ h0 h.le 6
  norm_num at this ⊢
  linarith

lemma log_397_lt_six : log 397 < 6 := by
  rw [log_lt_iff_lt_exp (by norm_num)]
  exact three_ninety_seven_lt_exp_six

/-- `ζ ≤ 1/8 + 0.26 log 397`. -/
lemma zetaOf_le {β : ℝ} (hβ1 : 1 / 2 ≤ β) (hβ2 : β ≤ 1) :
    zetaOf β ≤ 1 / 8 + 13 / 50 * log 397 := by
  unfold zetaOf
  have hpos : 0 < aZero β / (1 / 400) := div_pos (aZero_pos hβ1) (by norm_num)
  have hle : aZero β / (1 / 400) ≤ 397 := by
    rw [div_le_iff₀ (by norm_num)]
    linarith [aZero_le hβ2]
  have := log_le_log hpos hle
  linarith

/-- `ζ ≤ 1/8 + 0.26 log 397 < 1.69`; in fact `ζ < 1.685`. -/
theorem zetaOf_lt {β : ℝ} (hβ1 : 1 / 2 ≤ β) (hβ2 : β ≤ 1) : zetaOf β < 337 / 200 := by
  have := zetaOf_le hβ1 hβ2
  have := log_397_lt_six
  linarith

/-- `ζ < 1.69`. -/
theorem zetaOf_lt' {β : ℝ} (hβ1 : 1 / 2 ≤ β) (hβ2 : β ≤ 1) : zetaOf β < 169 / 100 :=
  (zetaOf_lt hβ1 hβ2).trans (by norm_num)

lemma eighty_lt_exp_five : (401 / 5 : ℝ) < exp 5 := by
  have h := exp_one_gt_d9
  have h5 : exp 5 = exp 1 ^ 5 := by
    rw [← exp_nat_mul]
    norm_num
  rw [h5]
  have h0 : (0 : ℝ) ≤ 2.7182818283 := by norm_num
  have : (2.7182818283 : ℝ) ^ 5 ≤ exp 1 ^ 5 := pow_le_pow_left₀ h0 h.le 5
  norm_num at this ⊢
  linarith

/-- For `β ≤ 0.6`: `A₀/0.0025 ≤ 80.2 < e⁵`, so `ζ < 1/8 + 0.26 · 5 = 1.425`. -/
theorem zetaOf_lt_of_le_three_fifths {β : ℝ} (hβ1 : 1 / 2 ≤ β) (hβ2 : β ≤ 3 / 5) :
    zetaOf β < 57 / 40 := by
  unfold zetaOf
  have hpos : 0 < aZero β / (1 / 400) := div_pos (aZero_pos hβ1) (by norm_num)
  have hle : aZero β / (1 / 400) < exp 5 := by
    rw [div_lt_iff₀ (by norm_num)]
    linarith [aZero_le_of_le_three_fifths hβ2, eighty_lt_exp_five]
  have := (log_lt_iff_lt_exp hpos).2 hle
  linarith

/-- `ζ_y ≥ 1/4` (a uniform lower bound for `dζ/dy`, hence for `dt∗/dy`). -/
lemma one_fourth_le_zetaDeriv {β : ℝ} (hβ1 : 1 / 2 ≤ β) :
    1 / 4 ≤ zetaDeriv β := by
  unfold zetaDeriv
  rw [le_div_iff₀ (aZero_pos hβ1)]
  unfold aZero
  linarith

/-- `4cζ_y ≥ 4(0.99)(0.26) = 1.0296`, from `2βc ≥ A₀`. -/
theorem four_mul_cCoef_mul_zetaDeriv {β n : ℝ} (hβ1 : 1 / 2 ≤ β) (hβ2 : β ≤ 1) (hn0 : 0 ≤ n)
    (hn : n ≤ 18) : 1287 / 1250 ≤ 4 * cCoef β n * zetaDeriv β := by
  have hA := aZero_pos hβ1
  have h := aZero_le_two_mul_cCoef hβ1 hβ2 hn0 hn
  have : 4 * cCoef β n * zetaDeriv β = 1287 / 1250 * (2 * β * cCoef β n) / aZero β := by
    unfold zetaDeriv
    field_simp
    ring
  rw [this, le_div_iff₀ hA]
  nlinarith

/-! ### The rate-ratio criterion: the piecewise `t∗(ζ)` -/

/-- `t∗ = 1/2 - 1/(4ζ)` for `ζ < 1/2`, `ζ - 1/2` for `1/2 ≤ ζ ≤ 3/2`,
`1/2 + 1/[4(2 - ζ)]` for `ζ > 3/2`. -/
@[expose] noncomputable def tStarOfZeta (ζ : ℝ) : ℝ :=
  if ζ < 1 / 2 then 1 / 2 - 1 / (4 * ζ) else if ζ ≤ 3 / 2 then ζ - 1 / 2
  else 1 / 2 + 1 / (4 * (2 - ζ))

/-- `t∗` as a function of `y`: `t∗(ζ(e^y))`. -/
@[expose] noncomputable def tStarTwo (y : ℝ) : ℝ := tStarOfZeta (zetaOf (exp y))

lemma hasDerivAt_piece1 {ζ : ℝ} (hζ : 0 < ζ) :
    HasDerivAt (fun z : ℝ => 1 / 2 - 1 / (4 * z)) (1 / (4 * ζ ^ 2)) ζ := by
  have h := (((hasDerivAt_id ζ).const_mul 4).inv (by simp only [id]; positivity)).const_sub
    (1 / 2)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp only [id]
    field_simp
  · filter_upwards with z
    simp [one_div]

lemma hasDerivAt_piece3 {ζ : ℝ} (hζ : ζ < 2) :
    HasDerivAt (fun z : ℝ => 1 / 2 + 1 / (4 * (2 - z))) (1 / (4 * (2 - ζ) ^ 2)) ζ := by
  have h0 : HasDerivAt (fun z : ℝ => 4 * (2 - z)) (4 * (-1)) ζ :=
    ((hasDerivAt_id ζ).const_sub 2).const_mul 4
  have h := (h0.inv (mul_ne_zero (by norm_num) (by linarith))).const_add (1 / 2)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
  · have : 2 - ζ ≠ 0 := by linarith
    field_simp
  · filter_upwards with z
    simp [one_div]

lemma tStarOfZeta_of_lt {ζ : ℝ} (h : ζ < 1 / 2) : tStarOfZeta ζ = 1 / 2 - 1 / (4 * ζ) := by
  simp only [tStarOfZeta, h, ↓reduceIte]

lemma tStarOfZeta_of_mem {ζ : ℝ} (h1 : 1 / 2 ≤ ζ) (h2 : ζ ≤ 3 / 2) :
    tStarOfZeta ζ = ζ - 1 / 2 := by
  simp only [tStarOfZeta, not_lt.2 h1, h2, ↓reduceIte]

lemma tStarOfZeta_of_gt {ζ : ℝ} (h : 3 / 2 < ζ) : tStarOfZeta ζ = 1 / 2 + 1 / (4 * (2 - ζ)) := by
  simp only [tStarOfZeta, not_lt.2 (show (1 / 2 : ℝ) ≤ ζ by linarith), not_le.2 h, ↓reduceIte]

lemma max_piece1 {ζ : ℝ} (h0 : 0 < ζ) (h : ζ ≤ 1 / 2) :
    max 1 ((2 * (1 / 2 - 1 / (4 * ζ)) - 1) ^ 2) = 1 / (4 * ζ ^ 2) := by
  have e : (2 * (1 / 2 - 1 / (4 * ζ)) - 1) ^ 2 = 1 / (4 * ζ ^ 2) := by
    field_simp
    ring
  rw [e, max_eq_right]
  rw [le_div_iff₀ (by positivity)]
  nlinarith

lemma max_piece2 {ζ : ℝ} (h1 : 1 / 2 ≤ ζ) (h2 : ζ ≤ 3 / 2) :
    max 1 ((2 * (ζ - 1 / 2) - 1) ^ 2) = 1 := by
  rw [max_eq_left]
  nlinarith

lemma max_piece3 {ζ : ℝ} (h2 : ζ < 2) (h : 3 / 2 ≤ ζ) :
    max 1 ((2 * (1 / 2 + 1 / (4 * (2 - ζ))) - 1) ^ 2) = 1 / (4 * (2 - ζ) ^ 2) := by
  have hz : 0 < 2 - ζ := by linarith
  have e : (2 * (1 / 2 + 1 / (4 * (2 - ζ))) - 1) ^ 2 = 1 / (4 * (2 - ζ) ^ 2) := by
    field_simp
    ring
  rw [e, max_eq_right]
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-- The pieces join in `C¹`, and `dt∗/dζ = max{1, (2t∗ - 1)²}`, for
`0 < ζ < 2` (the range where the formula is defined). -/
theorem hasDerivAt_tStarOfZeta {ζ : ℝ} (h0 : 0 < ζ) (h2 : ζ < 2) :
    HasDerivAt tStarOfZeta (max 1 ((2 * tStarOfZeta ζ - 1) ^ 2)) ζ := by
  rcases lt_trichotomy ζ (1 / 2) with h | h | h
  · rw [tStarOfZeta_of_lt h, max_piece1 h0 h.le]
    apply (hasDerivAt_piece1 h0).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds h] with z hz
    exact tStarOfZeta_of_lt hz
  · subst h
    rw [tStarOfZeta_of_mem le_rfl (by norm_num), max_piece2 le_rfl (by norm_num)]
    have hl : HasDerivWithinAt tStarOfZeta 1 (Set.Icc (1 / 4) (1 / 2)) (1 / 2) := by
      have := (hasDerivAt_piece1 (ζ := 1 / 2) (by norm_num)).hasDerivWithinAt
        (s := Set.Icc (1 / 4) (1 / 2))
      norm_num at this
      refine this.congr (fun z hz => ?_) ?_
      · rcases hz.2.lt_or_eq with h' | h'
        · rw [tStarOfZeta_of_lt h']
          norm_num
        · subst h'
          rw [tStarOfZeta_of_mem le_rfl (by norm_num)]
          norm_num
      · rw [tStarOfZeta_of_mem le_rfl (by norm_num)]
        norm_num
    have hr : HasDerivWithinAt tStarOfZeta 1 (Set.Icc (1 / 2) 1) (1 / 2) := by
      have := ((hasDerivAt_id (1 / 2 : ℝ)).sub_const (1 / 2)).hasDerivWithinAt
        (s := Set.Icc (1 / 2) 1)
      refine this.congr (fun z hz => ?_) ?_
      · rw [tStarOfZeta_of_mem hz.1 (by linarith [hz.2])]
        rfl
      · rw [tStarOfZeta_of_mem le_rfl (by norm_num)]
        rfl
    have := hl.union hr
    rw [Set.Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at this
    exact this.hasDerivAt (Icc_mem_nhds (by norm_num) (by norm_num))
  · rcases lt_trichotomy ζ (3 / 2) with h' | h' | h'
    · rw [tStarOfZeta_of_mem h.le h'.le, max_piece2 h.le h'.le]
      apply ((hasDerivAt_id ζ).sub_const (1 / 2)).congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds h h'] with z hz
      exact tStarOfZeta_of_mem hz.1.le hz.2.le
    · subst h'
      rw [tStarOfZeta_of_mem (by norm_num) le_rfl, max_piece2 (by norm_num) le_rfl]
      have hl : HasDerivWithinAt tStarOfZeta 1 (Set.Icc 1 (3 / 2)) (3 / 2) := by
        have := ((hasDerivAt_id (3 / 2 : ℝ)).sub_const (1 / 2)).hasDerivWithinAt
          (s := Set.Icc 1 (3 / 2))
        refine this.congr (fun z hz => ?_) ?_
        · rw [tStarOfZeta_of_mem (by linarith [hz.1]) hz.2]
          rfl
        · rw [tStarOfZeta_of_mem (by norm_num) le_rfl]
          rfl
      have hr : HasDerivWithinAt tStarOfZeta 1 (Set.Icc (3 / 2) (7 / 4)) (3 / 2) := by
        have := ((hasDerivAt_piece3 (ζ := 3 / 2) (by norm_num)).congr_deriv
          (show 1 / (4 * (2 - 3 / 2 : ℝ) ^ 2) = 1 by norm_num)).hasDerivWithinAt
          (s := Set.Icc (3 / 2) (7 / 4))
        refine this.congr (fun z hz => ?_) ?_
        · rcases hz.1.lt_or_eq with h'' | h''
          · rw [tStarOfZeta_of_gt h'']
          · subst h''
            rw [tStarOfZeta_of_mem (by norm_num) le_rfl]
            norm_num
        · rw [tStarOfZeta_of_mem (by norm_num) le_rfl]
          norm_num
      have := hl.union hr
      rw [Set.Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at this
      exact this.hasDerivAt (Icc_mem_nhds (by norm_num) (by norm_num))
    · rw [tStarOfZeta_of_gt h', max_piece3 h2 h'.le]
      apply (hasDerivAt_piece3 h2).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds h'] with z hz
      exact tStarOfZeta_of_gt hz

/-- `−3/2 ≤ t∗` (from `ζ ≥ 1/8`). -/
theorem tStarOfZeta_ge {ζ : ℝ} (h : 1 / 8 ≤ ζ) (h2' : ζ < 2) : -3 / 2 ≤ tStarOfZeta ζ := by
  rcases lt_or_ge ζ (1 / 2) with h1 | h1
  · rw [tStarOfZeta_of_lt h1]
    have : 1 / (4 * ζ) ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    linarith
  · rcases le_or_gt ζ (3 / 2) with h2 | h2
    · rw [tStarOfZeta_of_mem h1 h2]
      linarith
    · rw [tStarOfZeta_of_gt h2]
      have : 0 < 1 / (4 * (2 - ζ)) := div_pos one_pos (by linarith)
      linarith

/-- `t∗ < 1.4` (from `1/8 ≤ ζ < 1.69`; in fact `t∗ < 1/2 + 1/(4 · 0.31) < 1.31`). -/
theorem tStarOfZeta_lt {ζ : ℝ} (h0 : 1 / 8 ≤ ζ) (h : ζ < 169 / 100) :
    tStarOfZeta ζ < 7 / 5 := by
  rcases lt_or_ge ζ (1 / 2) with h1 | h1
  · rw [tStarOfZeta_of_lt h1]
    have : 0 < 1 / (4 * ζ) := div_pos one_pos (by linarith)
    linarith
  · rcases le_or_gt ζ (3 / 2) with h2 | h2
    · rw [tStarOfZeta_of_mem h1 h2]
      linarith
    · rw [tStarOfZeta_of_gt h2]
      have : 1 / (4 * (2 - ζ)) < 9 / 10 := by
        rw [div_lt_iff₀ (by linarith)]
        linarith
      linarith

/-- `t∗ < 37/40 < 1` for `1/8 ≤ ζ < 1.425`. -/
theorem tStarOfZeta_lt_of_lt {ζ : ℝ} (h0 : 1 / 8 ≤ ζ) (h : ζ < 57 / 40) :
    tStarOfZeta ζ < 37 / 40 := by
  rcases lt_or_ge ζ (1 / 2) with h1 | h1
  · rw [tStarOfZeta_of_lt h1]
    have : 0 < 1 / (4 * ζ) := div_pos one_pos (by linarith)
    linarith
  · rw [tStarOfZeta_of_mem h1 (by linarith)]
    linarith

/-! ### The rate-ratio criterion: `t∗` as a function of `y = log β` -/

/-- `ζ` as a function of `y = log β`: `dζ/dy = ζ_y` wherever `A₀ > 0`. -/
lemma hasDerivAt_zetaOf_exp {y : ℝ} (hA : 0 < aZero (exp y)) :
    HasDerivAt (fun y => zetaOf (exp y)) (zetaDeriv (exp y)) y := by
  have hA' : HasDerivAt (fun y => aZero (exp y) / (1 / 400))
      (99 / 100 * (2 * exp y) / (1 / 400)) y := by
    have := (((hasDerivAt_exp y).const_mul 2).sub_const 1).const_mul (99 / 100 : ℝ)
    exact (this.add_const (1 / 400 : ℝ)).div_const (1 / 400 : ℝ)
  have hlog := ((hA'.log (by positivity)).const_mul (13 / 50 : ℝ)).const_add (1 / 8 : ℝ)
  refine hlog.congr_deriv ?_
  unfold zetaDeriv
  field_simp
  norm_num

/-- `t∗(y)` is differentiable, `dt∗/dy = max{1, (2t∗ - 1)²} ζ_y`, for `1/2 ≤ β = e^y ≤ 1`. -/
theorem hasDerivAt_tStarTwo {y : ℝ} (hβ1 : 1 / 2 ≤ exp y) (hβ2 : exp y ≤ 1) :
    HasDerivAt tStarTwo (max 1 ((2 * tStarTwo y - 1) ^ 2) * zetaDeriv (exp y)) y := by
  have hz0 := one_div_eight_le_zetaOf hβ1
  have hz2 := zetaOf_lt hβ1 hβ2
  exact (hasDerivAt_tStarOfZeta (ζ := zetaOf (exp y)) (by linarith) (by linarith)).comp y
    (hasDerivAt_zetaOf_exp (aZero_pos hβ1))

/-- The derivative `dt∗/dy` is continuous on the range `1/2 ≤ e^y ≤ 1` (so `t∗` is `C¹`). -/
theorem continuousOn_deriv_tStarTwo :
    ContinuousOn (fun y => max 1 ((2 * tStarTwo y - 1) ^ 2) * zetaDeriv (exp y))
      {y | 1 / 2 ≤ exp y ∧ exp y ≤ 1} := by
  intro y hy
  apply ContinuousAt.continuousWithinAt
  have ht : ContinuousAt tStarTwo y := (hasDerivAt_tStarTwo hy.1 hy.2).continuousAt
  have hA : aZero (exp y) ≠ 0 := (aZero_pos hy.1).ne'
  have hz : ContinuousAt (fun y => zetaDeriv (exp y)) y := by
    unfold zetaDeriv
    exact ContinuousAt.div (by fun_prop) (by unfold aZero; fun_prop) hA
  exact (continuousAt_const.max (((ht.const_mul 2).sub continuousAt_const).pow 2)).mul hz

/-- `dt∗/dy ≥ 1/4` for `β = e^y ≥ 1/2`. -/
lemma one_fourth_le_deriv_tStarTwo {y : ℝ} (hβ1 : 1 / 2 ≤ exp y) :
    1 / 4 ≤ max 1 ((2 * tStarTwo y - 1) ^ 2) * zetaDeriv (exp y) := by
  have h1 := one_fourth_le_zetaDeriv hβ1
  have h2 : (1 : ℝ) ≤ max 1 ((2 * tStarTwo y - 1) ^ 2) := le_max_left _ _
  nlinarith

/-- `−3/2 ≤ t∗ < 1.4` on `1/2 ≤ β ≤ 1`. -/
theorem tStarTwo_mem {β : ℝ} (hβ1 : 1 / 2 ≤ β) (hβ2 : β ≤ 1) :
    -3 / 2 ≤ tStarTwo (log β) ∧ tStarTwo (log β) < 7 / 5 := by
  have hβ : exp (log β) = β := exp_log (by linarith)
  unfold tStarTwo
  rw [hβ]
  exact ⟨tStarOfZeta_ge (one_div_eight_le_zetaOf hβ1) ((zetaOf_lt hβ1 hβ2).trans (by norm_num)),
    tStarOfZeta_lt (one_div_eight_le_zetaOf hβ1) (zetaOf_lt' hβ1 hβ2)⟩

/-- For `β ≤ 0.6`, `t∗ < 1` (in fact `t∗ < 37/40`). -/
theorem tStarTwo_lt_one {β : ℝ} (hβ1 : 1 / 2 ≤ β) (hβ2 : β ≤ 3 / 5) :
    tStarTwo (log β) < 37 / 40 := by
  have hβ : exp (log β) = β := exp_log (by linarith)
  unfold tStarTwo
  rw [hβ]
  exact tStarOfZeta_lt_of_lt (one_div_eight_le_zetaOf hβ1)
    (zetaOf_lt_of_le_three_fifths hβ1 hβ2)

/-! ### The rate-ratio criterion: the two hypotheses of the density estimate -/

/-- The density coefficient, abstractly: for `-3/2 ≤ t < 1.4`, `t < 37/40` when `β ≤ 0.6`,
`1/2 ≤ β` and `1/2 ≤ r ≤ 1/β`, we have `1 + t(1 - r) ≥ 1/15`. -/
lemma densityCoeff_ge_of {t β r : ℝ} (ht0 : -3 / 2 ≤ t) (ht1 : t < 7 / 5)
    (ht2 : β ≤ 3 / 5 → t < 37 / 40) (hβ1 : 1 / 2 ≤ β) (hr1 : 1 / 2 ≤ r) (hr2 : r ≤ 1 / β) :
    1 / 15 ≤ 1 + t * (1 - r) := by
  have hβ0 : 0 < β := by linarith
  have hrβ : r * β ≤ 1 := by rwa [le_div_iff₀ hβ0] at hr2
  rcases lt_or_ge t 0 with h | h
  · -- for `t∗ < 0` it is at least `1/4`
    nlinarith
  · rcases le_or_gt β (3 / 5) with hb | hb
    · -- use `1 - t∗` when `β ≤ 0.6`
      have := ht2 hb
      have hr : r ≤ 2 := by nlinarith
      nlinarith
    · -- `1 - 1.4(1/0.6 - 1) > 0` otherwise
      have hr : 3 * r ≤ 5 := by nlinarith
      nlinarith

/-- Since `1/2 ≤ m/θ ≤ 1/β`, the density coefficient `1 + t∗(1 − m/θ)` is positive,
uniformly at least `1/15 = min {1/4, 3/40, 1/15}`. -/
theorem densityCoeff_ge {β r : ℝ} (hβ1 : 1 / 2 ≤ β) (hβ2 : β ≤ 1) (hr1 : 1 / 2 ≤ r)
    (hr2 : r ≤ 1 / β) : 1 / 15 ≤ 1 + tStarTwo (log β) * (1 - r) :=
  densityCoeff_ge_of (tStarTwo_mem hβ1 hβ2).1 (tStarTwo_mem hβ1 hβ2).2
    (fun hb => tStarTwo_lt_one hβ1 hb) hβ1 hr1 hr2

/-- The second hypothesis for the rate-ratio criterion: with `e = dt∗/dy = max{1, (2t∗ − 1)²} ζ_y`,
`4ce ≥ 1.0296 max{1, (2t∗ − 1)²}`. -/
theorem gradTest_two {β n t : ℝ} (hβ1 : 1 / 2 ≤ β) (hβ2 : β ≤ 1) (hn0 : 0 ≤ n)
    (hn : n ≤ 18) :
    (1 + 37 / 1250) * max 1 ((2 * t - 1) ^ 2) ≤
      4 * cCoef β n * (max 1 ((2 * t - 1) ^ 2) * zetaDeriv β) := by
  have h := four_mul_cCoef_mul_zetaDeriv hβ1 hβ2 hn0 hn
  have hm : (0 : ℝ) ≤ max 1 ((2 * t - 1) ^ 2) := le_trans zero_le_one (le_max_left _ _)
  have : 4 * cCoef β n * (max 1 ((2 * t - 1) ^ 2) * zetaDeriv β) =
      max 1 ((2 * t - 1) ^ 2) * (4 * cCoef β n * zetaDeriv β) := by ring
  rw [this]
  nlinarith

end Dockery.Internal.ALG6
