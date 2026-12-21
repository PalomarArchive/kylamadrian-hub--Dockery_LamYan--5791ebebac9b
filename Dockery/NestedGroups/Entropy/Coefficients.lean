/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.Monotone.Defs
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete coefficients of the cumulative entropy

Finite-sum facts about the discrete coefficients of the nested-group functional (joint paper,
(3.1.4), (3.1.10), (3.2.3)), stated for sequences of reals indexed by `ℕ`. Species are indexed
from `0`: the index `i` here is the species `i + 1` of the mathematical text, so `F 0 = θ` is
`F₁ = θ` there. The convention that the next term is omitted at `N` is encoded by the
hypothesis `F N = 0`.

* `sum_coeff_f`: `∑_{i<N} f_i = θ` with `f_i = F_i - F_{i+1}`.
* `sum_coeff_D`: `∑_{i<N} D_i = 2θ` with `D_i = (1 + a_i) F_i - (1 + a_{i+1}) F_{i+1}`, `a_0 = 1`.
* `coeff_f_pos`, `coeff_D_nonneg`: `f_i > 0`, `D_i ≥ 0` from the monotonicity of the
  coefficient functions `F(λ)`, `H(λ)` and `2θ > H(1)`.
* `one_add_inv_mul_coeffF`: `(1 + 1/λ) F(λ) = H(λ)` for `F(λ) = λ H(λ)/(1 + λ)`.
* `coeff_identity_32`: the identity `a(Ḟ + pτF) = (1 + a)F - θt` (joint paper, (3.1.4a)–(3.1.5)) at
  one rate, and `coeff_identity_32_one` at the slowest rate.
* `diag_coeff`: the diagonal coefficient `[D_i + (a_i - 1) f_i + Δ_i F_{i+1}]/2 = a_i f_i`
  (equivalent to (A.7) of the joint paper).

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §3.1.2–§3.1.3 ((3.1.4a)–(3.1.10)), (3.2.3), (3.3.4) and
  Appendix A ((A.7), `∑_i D_i = 2θ`).
-/

public section

namespace Dockery.Internal.ALG2

open Finset

/-- The separate value `F₁ = θ` fixes `∑_i f_i = θ`, where `f_i = F_i - F_{i+1}`
and the next term is omitted at `N` (encoded as `F N = 0`). -/
theorem sum_coeff_f {N : ℕ} {F : ℕ → ℝ} {θ : ℝ} (h0 : F 0 = θ) (hN : F N = 0) :
    ∑ i ∈ range N, (F i - F (i + 1)) = θ := by
  rw [sum_range_sub' F N, h0, hN, sub_zero]

/-- `∑_i D_i = 2θ` (joint paper, Appendix A), where `D_i = (1 + a_i) F_i - (1 + a_{i+1}) F_{i+1}`,
the next term omitted at `N` (encoded as `F N = 0`), and `a₁ = 1`, `F₁ = θ`. -/
theorem sum_coeff_D {N : ℕ} {a F : ℕ → ℝ} {θ : ℝ} (ha0 : a 0 = 1) (h0 : F 0 = θ)
    (hN : F N = 0) :
    ∑ i ∈ range N, ((1 + a i) * F i - (1 + a (i + 1)) * F (i + 1)) = 2 * θ := by
  rw [sum_range_sub' (fun i => (1 + a i) * F i) N]
  simp only [ha0, h0, hN, mul_zero, sub_zero]
  ring

/-- `f_i > 0` for `i < N`. Here `F_i = F(λ_i)` for `i ≥ 1` with `F` strictly
increasing on `[0, 1]`, `F(0) = 0`, `F(1) < θ` (which follows from `2θ > H(1)`), and
`1 = λ_0 > λ_1 > ⋯ > λ_{N-1} > 0`. -/
theorem coeff_f_pos {N : ℕ} {lam F : ℕ → ℝ} {Fn : ℝ → ℝ} {θ : ℝ}
    (hlam_pos : ∀ i < N, 0 < lam i) (hlam_le : ∀ i < N, lam i ≤ 1)
    (hlam_anti : ∀ i, i + 1 < N → lam (i + 1) < lam i)
    (hFn : StrictMonoOn Fn (Set.Icc 0 1)) (hFn0 : Fn 0 = 0) (hFn1 : Fn 1 < θ)
    (hF0 : F 0 = θ) (hF : ∀ i, 1 ≤ i → i < N → F i = Fn (lam i)) (hFN : F N = 0) :
    ∀ i < N, 0 < F i - F (i + 1) := by
  have hmem : ∀ i < N, lam i ∈ Set.Icc (0 : ℝ) 1 :=
    fun i hi => ⟨(hlam_pos i hi).le, hlam_le i hi⟩
  have h01 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hθ : 0 < θ := lt_trans (hFn0 ▸ hFn h01 h11 zero_lt_one) hFn1
  intro i hi
  rcases Nat.lt_or_ge (i + 1) N with hi1 | hi1
  · have hnext : F (i + 1) = Fn (lam (i + 1)) := hF (i + 1) (by omega) hi1
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · rw [hF0, hnext, sub_pos]
      exact lt_of_le_of_lt (hFn.monotoneOn (hmem 1 hi1) h11 (hlam_le 1 hi1)) hFn1
    · rw [hF i hipos hi, hnext, sub_pos]
      exact hFn (hmem _ hi1) (hmem i hi) (hlam_anti i hi1)
  · have hiN : i + 1 = N := by omega
    rw [hiN, hFN, sub_zero]
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · rwa [hF0]
    · rw [hF i hipos hi, ← hFn0]
      exact hFn h01 (hmem i hi) (hlam_pos i hi)

/-- `D_i ≥ 0` for `i < N`, where `(1 + a_i) F_i = H(λ_i)` for `i ≥ 1` with `H`
monotone and nonnegative on `[0, 1]`, `2θ > H(1)`, `a₀ = 1`, `F₀ = θ` and the next term omitted
at `N` (encoded as `F N = 0`). -/
theorem coeff_D_nonneg {N : ℕ} {lam a F : ℕ → ℝ} {Hn : ℝ → ℝ} {θ : ℝ}
    (hlam_pos : ∀ i < N, 0 < lam i) (hlam_le : ∀ i < N, lam i ≤ 1)
    (hlam_anti : ∀ i, i + 1 < N → lam (i + 1) ≤ lam i)
    (hHn : MonotoneOn Hn (Set.Icc 0 1)) (hHn_nonneg : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ Hn y)
    (hHn1 : Hn 1 < 2 * θ) (ha0 : a 0 = 1) (hF0 : F 0 = θ)
    (hFH : ∀ i, 1 ≤ i → i < N → (1 + a i) * F i = Hn (lam i)) (hFN : F N = 0) :
    ∀ i < N, 0 ≤ (1 + a i) * F i - (1 + a (i + 1)) * F (i + 1) := by
  have hmem : ∀ i < N, lam i ∈ Set.Icc (0 : ℝ) 1 :=
    fun i hi => ⟨(hlam_pos i hi).le, hlam_le i hi⟩
  have h11 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hθ : 0 ≤ 2 * θ := (hHn_nonneg 1 h11).trans hHn1.le
  intro i hi
  rcases Nat.lt_or_ge (i + 1) N with hi1 | hi1
  · have hnext := hFH (i + 1) (by omega) hi1
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · rw [ha0, hF0, hnext, sub_nonneg]
      calc Hn (lam (0 + 1)) ≤ Hn 1 := hHn (hmem _ hi1) h11 (hlam_le _ hi1)
        _ ≤ (1 + 1) * θ := by linarith
    · rw [hFH i hipos hi, hnext, sub_nonneg]
      exact hHn (hmem _ hi1) (hmem i hi) (hlam_anti i hi1)
  · have hiN : i + 1 = N := by omega
    rw [hiN, hFN, mul_zero, sub_zero]
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · rw [ha0, hF0]; linarith
    · rw [hFH i hipos hi]; exact hHn_nonneg _ (hmem i hi)

/-- For `F(λ) = λ H(λ)/(1 + λ)` and `a = 1/λ`, `(1 + a) F(λ) = H(λ)`. -/
theorem one_add_inv_mul_coeffF {lam H : ℝ} (hlam : 0 < lam) :
    (1 + lam⁻¹) * (lam * H / (1 + lam)) = H := by
  field_simp
  ring

/-- The identity (3.1.4a)–(3.1.5) of the joint paper at one rate `λ = λ_i > 0`: with `H = θ t B`,
`F = λ H/(1 + λ)`, `d = (1 + λ)(1 - 1/B)` and `Ḟ = F (d - p (1 - λ))`, the
rate ratio `a = 1/λ` and `τ = 1 - λ` satisfy `a (Ḟ + p τ F) = (1 + a) F - θ t`. -/
theorem coeff_identity_32 {lam B θ t p Fdot : ℝ} (hlam : 0 < lam) (hB : B ≠ 0)
    (hFdot : Fdot = lam * (θ * t * B) / (1 + lam) *
      ((1 + lam) * (1 - 1 / B) - p * (1 - lam))) :
    lam⁻¹ * (Fdot + p * (1 - lam) * (lam * (θ * t * B) / (1 + lam))) =
      (1 + lam⁻¹) * (lam * (θ * t * B) / (1 + lam)) - θ * t := by
  subst hFdot
  have h1 : (1 + lam) ≠ 0 := by positivity
  field_simp
  ring

/-- The same identity at the slowest rate (species `1`): `a₁ = 1`, `τ₁ = 0`, `t₁ = 1`,
`F₁ = θ` and `Ḟ₁ = θ` (the derivative of `θ` with respect to `log θ`). -/
theorem coeff_identity_32_one (θ p : ℝ) :
    (1 : ℝ) * (θ + p * 0 * θ) = (1 + 1) * θ - θ * 1 := by ring

/-- The diagonal coefficient (equivalent to (A.7) of the joint paper). With `f_i = F_i - F_{i+1}`,
`D_i = (1 + a_i) F_i - (1 + a_{i+1}) F_{i+1}` and `Δ_i = a_{i+1} - a_i`,
`[D_i + (a_i - 1) f_i + Δ_i F_{i+1}]/2 = a_i f_i`. -/
theorem diag_coeff (a F : ℕ → ℝ) (i : ℕ) :
    (((1 + a i) * F i - (1 + a (i + 1)) * F (i + 1)) + (a i - 1) * (F i - F (i + 1)) +
      (a (i + 1) - a i) * F (i + 1)) / 2 = a i * (F i - F (i + 1)) := by
  ring

end Dockery.Internal.ALG2
