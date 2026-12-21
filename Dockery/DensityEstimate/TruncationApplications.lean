/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.DensityEstimate.TruncationPointwise
public import Dockery.DensityEstimate.TruncationConstants

/-!
# The two applications of the density estimate with a truncation weight, pointwise

The numerical constants (`tStarOne`, `cCoef`, `tStarTwo`, …) give the two hypotheses
`1 + t∗(1 - m/θ) ≥ ε₀` and `4c dt∗/dy ≥ (1 + ε₀) max{1, (2t∗ - 1)²}` of the density estimate
with a truncation weight `t∗`, in the form of `ibpIntegrand_lower_bound`, with explicit
constants `c♭`, `e♭`, `ε₀`:

* `proofI_hypotheses`, `proofI_ibpIntegrand_lower_bound`: the scalar-profile criterion
  (`log(max θ/min θ) ≤ 0.56`, `max_Ω (m/θ) < 2`), `c = η = 0.141`, `y = ω`, `t∗ = ω/0.56`,
  `e = dt∗/dy = 1/0.56`; `c♭ = 0.141`, `e♭ = 1/0.56`, `ε₀ = min {1/140, 2 - r_max}`, where
  `m/θ ≤ r_max < 2`.
* `secSixOne_hypotheses`, `secSixOne_ibpIntegrand_lower_bound`: the rate-ratio criterion
  (`C_m ≤ 2`, `d_N ≤ 19 d₁`), `c` of the joint paper's (4.3.4) with `c₀ = 199/200` and
  `0 ≤ n ≤ 18`, `y = log β`, `t∗ = tStarTwo y`,
  `e = dt∗/dy = max{1, (2t∗ - 1)²} ζ_y`; `c♭ = 1/800`, `e♭ = 1/4`, `ε₀ = 0.0296`, under
  `1/2 ≤ β ≤ 1` and `1/2 ≤ m/θ ≤ 1/β`.

Since `e♭` is an explicit constant here, no compactness argument for a positive lower bound of
`dt∗/dy` over the range of `y` is needed in either application.

## References
* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, (2.1), (2.2) (`B_c` and the density inequality),
  Definition 4.2.1 and (4.3.4) (`c₀` and `c`).
-/

public section

namespace Dockery.Internal.ALG6

open Real Dockery.Internal.ALG1

/-! ### The scalar-profile criterion -/

/-- The hypotheses of `ibpIntegrand_lower_bound` for the scalar-profile criterion: with `c = η`,
`y = ω` and `t∗ = ω/0.56 ∈ [0, 1]`, `1 + t∗(1 − m/θ) ≥ 2 − max_Ω (m/θ) > 0` (as
`max_Ω (m/θ) < 2`) and `4η/0.56 > 1`, so both hypotheses hold with a fixed positive margin. -/
theorem proofI_hypotheses {θ m ω rmax : ℝ} (hθ : 0 < θ) (hω0 : 0 ≤ ω) (hω1 : ω ≤ 14 / 25)
    (hr : m / θ ≤ rmax) (hr2 : rmax < 2) :
    m ≤ 2 * θ ∧ 0 < min (1 / 140 : ℝ) (2 - rmax) ∧
      min (1 / 140 : ℝ) (2 - rmax) ≤ 1 + tStarOne ω * (1 - m / θ) ∧
      (1 + min (1 / 140 : ℝ) (2 - rmax)) * max 1 ((2 * tStarOne ω - 1) ^ 2) ≤
        4 * (141 / 1000) * (25 / 14) := by
  obtain ⟨ht0, ht1⟩ := tStarOne_mem hω0 hω1
  refine ⟨?_, lt_min (by norm_num) (by linarith), ?_, ?_⟩
  · have : m / θ ≤ 2 := by linarith
    rwa [div_le_iff₀ hθ] at this
  · have := proofI_densityCoeff_min ht0 ht1 hr
    have h1 : min (1 / 140 : ℝ) (2 - rmax) ≤ min 1 (2 - rmax) :=
      min_le_min_right _ (by norm_num)
    linarith
  · have hm : (0 : ℝ) ≤ max 1 ((2 * tStarOne ω - 1) ^ 2) :=
      le_trans zero_le_one (le_max_left _ _)
    have h := proofI_gradTest ht0 ht1
    have : (1 + min (1 / 140 : ℝ) (2 - rmax)) * max 1 ((2 * tStarOne ω - 1) ^ 2) ≤
        (1 + 1 / 140) * max 1 ((2 * tStarOne ω - 1) ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith [min_le_left (1 / 140 : ℝ) (2 - rmax)]) hm
    linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The density estimate, pointwise, for the scalar-profile criterion: with `c = 0.141`,
`t∗ = ω/0.56`, `e = dt∗/dω = 1/0.56`, `0 ≤ ω ≤ 0.56`, `m/θ ≤ r_max < 2` and
`ε₀ = min {1/140, 2 - r_max}`. -/
theorem proofI_ibpIntegrand_lower_bound {θ m R d ω rmax : ℝ} (W g : E) (hθ : 0 < θ)
    (hd : 0 < d) (hR : -1 < R) (hω0 : 0 ≤ ω) (hω1 : ω ≤ 14 / 25) (hr : m / θ ≤ rmax)
    (hr2 : rmax < 2) :
    min (min (1 / 2) (min (1 / 140) (2 - rmax)))
        (min (1 / 140) (2 - rmax) / (2 * (1 + min (1 / 140) (2 - rmax))) *
          min (141 / 1000) (25 / 14)) * (θ ^ 2 * R ^ 2 + d * θ * ‖W‖ ^ 2) ≤
      ibpIntegrand θ m R d (141 / 1000) (tStarOne ω) (25 / 14) W g := by
  obtain ⟨hm, hε, h1, h2⟩ := proofI_hypotheses hθ hω0 hω1 hr hr2
  exact ibpIntegrand_lower_bound W g hθ hd hR hm (by norm_num) (by norm_num) le_rfl le_rfl hε
    h1 h2

/-! ### The rate-ratio criterion (`C_m ≤ 2`, `d_N ≤ 19 d₁`) -/

/-- The hypotheses of `ibpIntegrand_lower_bound` for the rate-ratio criterion: for `1/2 ≤ β ≤ 1`,
`0 ≤ n ≤ 18` and `1/2 ≤ m/θ ≤ 1/β`, with `c = cCoef β n`, `t∗ = tStarTwo (log β)` and
`e = dt∗/dy = max{1, (2t∗ − 1)²} ζ_y`: `m ≤ 2θ`, `c ≥ 1/800`, `e ≥ 1/4`, and both hypotheses
with `ε₀ = 0.0296`. -/
theorem secSixOne_hypotheses {θ m β n : ℝ} (hθ : 0 < θ) (hβ1 : 1 / 2 ≤ β) (hβ2 : β ≤ 1)
    (hn0 : 0 ≤ n) (hn : n ≤ 18) (hr1 : 1 / 2 ≤ m / θ) (hr2 : m / θ ≤ 1 / β) :
    m ≤ 2 * θ ∧ 1 / 800 ≤ cCoef β n ∧
      1 / 4 ≤ max 1 ((2 * tStarTwo (log β) - 1) ^ 2) * zetaDeriv β ∧
      37 / 1250 ≤ 1 + tStarTwo (log β) * (1 - m / θ) ∧
      (1 + 37 / 1250) * max 1 ((2 * tStarTwo (log β) - 1) ^ 2) ≤
        4 * cCoef β n * (max 1 ((2 * tStarTwo (log β) - 1) ^ 2) * zetaDeriv β) := by
  have hβ : exp (log β) = β := exp_log (by linarith)
  refine ⟨?_, cCoef_ge hβ1 hβ2 hn0 hn, ?_, ?_, gradTest_two hβ1 hβ2 hn0 hn⟩
  · have h2 : 1 / β ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have : m / θ ≤ 2 := hr2.trans h2
    rwa [div_le_iff₀ hθ] at this
  · have := one_fourth_le_deriv_tStarTwo (y := log β) (by rw [hβ]; exact hβ1)
    rwa [hβ] at this
  · have := densityCoeff_ge hβ1 hβ2 hr1 hr2
    linarith

/-- `t∗ = tStarTwo` has derivative `max{1, (2t∗ − 1)²} ζ_y` at `y = log β`, `1/2 ≤ β ≤ 1`. -/
theorem hasDerivAt_tStarTwo_log {β : ℝ} (hβ1 : 1 / 2 ≤ β) (hβ2 : β ≤ 1) :
    HasDerivAt tStarTwo (max 1 ((2 * tStarTwo (log β) - 1) ^ 2) * zetaDeriv β) (log β) := by
  have hβ : exp (log β) = β := exp_log (by linarith)
  have := hasDerivAt_tStarTwo (y := log β) (by rw [hβ]; exact hβ1) (by rw [hβ]; exact hβ2)
  rwa [hβ] at this

/-- The density estimate, pointwise, for the rate-ratio criterion: for `1/2 ≤ β ≤ 1`, `0 ≤ n ≤ 18`
and `1/2 ≤ m/θ ≤ 1/β`, with `c = cCoef β n`, `t∗ = tStarTwo (log β)`, `e = dt∗/dy`, the bound of
`ibpIntegrand_lower_bound` holds with `c♭ = 1/800`, `e♭ = 1/4`, `ε₀ = 0.0296`. -/
theorem secSixOne_ibpIntegrand_lower_bound {θ m R d β n : ℝ} (W g : E) (hθ : 0 < θ)
    (hd : 0 < d) (hR : -1 < R) (hβ1 : 1 / 2 ≤ β) (hβ2 : β ≤ 1) (hn0 : 0 ≤ n) (hn : n ≤ 18)
    (hr1 : 1 / 2 ≤ m / θ) (hr2 : m / θ ≤ 1 / β) :
    min (min (1 / 2) (37 / 1250)) (37 / 1250 / (2 * (1 + 37 / 1250)) * min (1 / 800) (1 / 4)) *
        (θ ^ 2 * R ^ 2 + d * θ * ‖W‖ ^ 2) ≤
      ibpIntegrand θ m R d (cCoef β n) (tStarTwo (log β))
        (max 1 ((2 * tStarTwo (log β) - 1) ^ 2) * zetaDeriv β) W g := by
  obtain ⟨hm, hc, he, h1, h2⟩ := secSixOne_hypotheses hθ hβ1 hβ2 hn0 hn hr1 hr2
  exact ibpIntegrand_lower_bound W g hθ hd hR hm (by norm_num) (by norm_num) hc he
    (by norm_num) h1 h2

end Dockery.Internal.ALG6
