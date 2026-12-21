/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The pointwise bound in the proof of Lemma 3.6.1 (joint paper, §3.6)

The integrand of `𝓑_η` plus `d div V` is (3.6.4)
`θ²[R² + Φ(1 − m/θ)] + dθ[η|W|² − R̃ W·h + ((1 + ε)/(4η)) R̃²|h|²]`.
"Where `m ≤ θ`, the first bracket is `≥ R²`, as `Φ ≥ 0`; elsewhere it is
`≥ R²(1 − (m/θ − 1)τ(ω)) ≥ (1 − (1 + ε)κ_η)R²`, as `Φ ≤ τR²`. Minimising the second bracket
over `h` gives `≥ (1 − 1/(1 + ε))η|W|² ≥ (εη♭/(1 + ε))|W|²`."

* `first_bracket_bound`: `(1 − (1 + ε)κ)θ²R² ≤ θ²R² + Φθ(θ − m)`.
* `second_bracket_bound`: `(εη♭/(1 + ε))|W|² ≤ η|W|² − R̃⟪h, W⟫ + ((1 + ε)/(4η))R̃²|h|²`.
* `pointwise_bound`: the two combined with `c₁ = min{1 − (1 + ε)κ, εη♭/(1 + ε)}`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §3.6 (Lemma 3.6.1 and its proof, (3.6.4)).
-/

public section

namespace Dockery.Internal.L361

open scoped RealInnerProductSpace

/-- **The first bracket of (3.6.4).** If `0 ≤ Φ ≤ τR²`, `τ(m/θ − 1)⁺ ≤ (1 + ε)κ`, `0 ≤ κ`,
`θ > 0` and `ε > -1`, then `(1 − (1 + ε)κ)θ²R² ≤ θ²R² + Φθ(θ − m)`. -/
theorem first_bracket_bound {θ m R Φ τ κ ε : ℝ} (hθ : 0 < θ) (hΦ0 : 0 ≤ Φ)
    (hΦ1 : Φ ≤ τ * R ^ 2) (hτ : τ * max (m / θ - 1) 0 ≤ (1 + ε) * κ) (hκ : 0 ≤ κ)
    (hε : -1 < ε) :
    (1 - (1 + ε) * κ) * (θ ^ 2 * R ^ 2) ≤ θ ^ 2 * R ^ 2 + Φ * θ * (θ - m) := by
  have hθ2 : 0 ≤ θ ^ 2 * R ^ 2 := by positivity
  have hεκ : 0 ≤ (1 + ε) * κ := mul_nonneg (by linarith) hκ
  rcases le_total m θ with hm | hm
  · have : 0 ≤ Φ * θ * (θ - m) := mul_nonneg (mul_nonneg hΦ0 hθ.le) (by linarith)
    nlinarith
  · have hq : max (m / θ - 1) 0 = m / θ - 1 := by
      refine max_eq_left ?_
      rw [sub_nonneg, le_div_iff₀ hθ]; linarith
    rw [hq] at hτ
    have hmθ : m - θ = θ * (m / θ - 1) := by field_simp
    have hq0 : 0 ≤ m / θ - 1 := by rw [sub_nonneg, le_div_iff₀ hθ]; linarith
    -- `Φθ(m − θ) = Φθ²(m/θ − 1) ≤ τR²θ²(m/θ − 1) ≤ (1 + ε)κθ²R²`
    have h1 : Φ * θ * (m - θ) ≤ τ * R ^ 2 * θ ^ 2 * (m / θ - 1) := by
      rw [hmθ]
      have : Φ * (θ ^ 2 * (m / θ - 1)) ≤ τ * R ^ 2 * (θ ^ 2 * (m / θ - 1)) :=
        mul_le_mul_of_nonneg_right hΦ1 (by positivity)
      nlinarith
    have h2 : τ * R ^ 2 * θ ^ 2 * (m / θ - 1) ≤ (1 + ε) * κ * (θ ^ 2 * R ^ 2) := by
      have := mul_le_mul_of_nonneg_right hτ hθ2
      nlinarith
    nlinarith

/-- **The second bracket of (3.6.4)**, minimised over `h`: for `η ≥ η♭ > 0`, `ε > 0`,
`(εη♭/(1 + ε))|W|² ≤ η|W|² − R̃⟪h, W⟫ + ((1 + ε)/(4η))R̃²|h|²`. -/
theorem second_bracket_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {η ηb ε Rt : ℝ} (h W : E) (hηb : 0 < ηb) (hη : ηb ≤ η) (hε : 0 < ε) :
    ε * ηb / (1 + ε) * ‖W‖ ^ 2 ≤
      η * ‖W‖ ^ 2 - Rt * ⟪h, W⟫ + (1 + ε) / (4 * η) * Rt ^ 2 * ‖h‖ ^ 2 := by
  have hη0 : 0 < η := lt_of_lt_of_le hηb hη
  set a := ‖W‖
  set t := |Rt| * ‖h‖
  have hi : Rt * ⟪h, W⟫ ≤ a * t := by
    calc Rt * ⟪h, W⟫ ≤ |Rt * ⟪h, W⟫| := le_abs_self _
      _ = |Rt| * |⟪h, W⟫| := abs_mul _ _
      _ ≤ |Rt| * (‖h‖ * ‖W‖) := by gcongr; exact abs_real_inner_le_norm h W
      _ = a * t := by ring
  have ht2 : Rt ^ 2 * ‖h‖ ^ 2 = t ^ 2 := by rw [mul_pow, sq_abs]
  -- `ηa²/(1 + ε) − at + (1 + ε)t²/(4η) = (2ηa − (1 + ε)t)²/(4η(1 + ε)) ≥ 0`
  have hsq : 0 ≤ (2 * η * a - (1 + ε) * t) ^ 2 / (4 * η * (1 + ε)) := by positivity
  have hid : (2 * η * a - (1 + ε) * t) ^ 2 / (4 * η * (1 + ε)) =
      η * a ^ 2 / (1 + ε) - a * t + (1 + ε) / (4 * η) * t ^ 2 := by
    field_simp; ring
  have hmono : ε * ηb / (1 + ε) * a ^ 2 ≤ ε * η / (1 + ε) * a ^ 2 := by
    gcongr
  have hsplit : ε * η / (1 + ε) * a ^ 2 = η * a ^ 2 - η * a ^ 2 / (1 + ε) := by
    field_simp; ring
  rw [mul_assoc ((1 + ε) / (4 * η)), ht2]
  linarith

/-- **The pointwise bound in the proof of Lemma 3.6.1**: with `c₁ = min{1 − (1 + ε)κ,
εη♭/(1 + ε)}`, the integrand (3.6.4) is at least `c₁(θ²R² + dθ|W|²)`. -/
theorem pointwise_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {θ m R Φ τ κ ε d η ηb Rt : ℝ} (h W : E) (hθ : 0 < θ) (hd : 0 < d) (hΦ0 : 0 ≤ Φ)
    (hΦ1 : Φ ≤ τ * R ^ 2) (hτ : τ * max (m / θ - 1) 0 ≤ (1 + ε) * κ) (hκ : 0 ≤ κ)
    (hε : 0 < ε) (hηb : 0 < ηb) (hη : ηb ≤ η) :
    min (1 - (1 + ε) * κ) (ε * ηb / (1 + ε)) * (θ ^ 2 * R ^ 2 + d * θ * ‖W‖ ^ 2) ≤
      θ ^ 2 * R ^ 2 + Φ * θ * (θ - m) +
        d * θ * (η * ‖W‖ ^ 2 - Rt * ⟪h, W⟫ + (1 + ε) / (4 * η) * Rt ^ 2 * ‖h‖ ^ 2) := by
  have h1 := first_bracket_bound hθ hΦ0 hΦ1 hτ hκ (by linarith)
  have h2 := second_bracket_bound (Rt := Rt) h W hηb hη hε
  have hdθ : 0 ≤ d * θ := by positivity
  have hm1 := min_le_left (1 - (1 + ε) * κ) (ε * ηb / (1 + ε))
  have hm2 := min_le_right (1 - (1 + ε) * κ) (ε * ηb / (1 + ε))
  have hA : min (1 - (1 + ε) * κ) (ε * ηb / (1 + ε)) * (θ ^ 2 * R ^ 2) ≤
      (1 - (1 + ε) * κ) * (θ ^ 2 * R ^ 2) :=
    mul_le_mul_of_nonneg_right hm1 (by positivity)
  have hB : min (1 - (1 + ε) * κ) (ε * ηb / (1 + ε)) * (d * θ * ‖W‖ ^ 2) ≤
      d * θ * (ε * ηb / (1 + ε) * ‖W‖ ^ 2) := by
    have := mul_le_mul_of_nonneg_right hm2 (mul_nonneg hdθ (sq_nonneg ‖W‖))
    linarith
  have hC := mul_le_mul_of_nonneg_left h2 hdθ
  rw [mul_add]
  linarith

end Dockery.Internal.L361
