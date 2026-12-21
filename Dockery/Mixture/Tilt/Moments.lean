/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Mixture.Tilt.FiniteMoments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Moments along the tilt (Lemmas 4.1.1 and 4.5.2)

For a finite family of positive masses `vᵢ` and rates `0 ≤ kᵢ ≤ q` (some `kᵢ = 0`, some
`kᵢ > 0`), the tilted probability measure `ν_s ∝ e^{-s kᵢ} vᵢ δ_{kᵢ}` has mean `M = m₁`,
variance `V = m₂ - m₁²` and size-biased mean `K = m₂/m₁`, `m_j = E k^j = Z_j/U`.

* `tilt_facts_q`: `U > 0`, `Z₁ > 0`, `0 < M < q`, `V > 0`, `K ≤ q`, `V ≤ M (q - M)`
  (Lemma 4.1.1, (4.1.7); the strict bound `M < q` as in Lemma 4.5.2).
* `moment_three_le`: `m₁ m₃ - m₂² ≤ q V (q m₁ - m₂)/(q - m₁)` (proof of Lemma 4.5.2, from
  `E[(q - k)(k - c)²] ≥ 0` with `c = (q m₁ - m₂)/(q - m₁)`).
* `tiltK_deriv_ge`: the upper bound of (4.5.2) written in `s`:
  `∂_s K ≥ -q V (q - K)/(M (q - M))`. (Dividing by `∂_s χ = -V/(βΛ²) < 0` gives (4.5.2).)

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §4.1 (Lemma 4.1.1) and §4.5 (Lemma 4.5.2).
-/

public section

namespace Dockery.Internal.MIX

open Finset Real Dockery.Internal.ALG2

variable {ι : Type*}

/-- `M < q` as soon as some rate `kᵢ < q` carries positive mass (`U > 0`, `0 ≤ kⱼ ≤ q`). -/
theorem tiltMean_lt {S : Finset ι} {k v : ι → ℝ} {q : ℝ} (s : ℝ) (hv : ∀ i ∈ S, 0 < v i)
    (hkq : ∀ i ∈ S, k i ≤ q) (hU : 0 < tiltU S k v s) (hlt : ∃ i ∈ S, k i < q) :
    tiltMean S k v s < q := by
  obtain ⟨i₀, hi₀S, hki₀⟩ := hlt
  rw [tiltMean, div_lt_iff₀ hU]
  have hsum : 0 < ∑ i ∈ S, exp (-s * k i) * v i * (q - k i) := by
    refine lt_of_lt_of_le ?_ (single_le_sum (f := fun i => exp (-s * k i) * v i * (q - k i))
      (fun i hi => mul_nonneg (mul_pos (exp_pos _) (hv i hi)).le (by linarith [hkq i hi]))
      hi₀S)
    exact mul_pos (mul_pos (exp_pos _) (hv i₀ hi₀S)) (by linarith)
  have heq : ∑ i ∈ S, exp (-s * k i) * v i * (q - k i) =
      q * tiltU S k v s - tiltZ S k v 1 s := by
    simp only [tiltU, tiltZ, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  linarith

/-- **Lemma 4.1.1** (the bounds (4.1.7)) for rates in `[0, q]` with a zero rate and a positive
rate: `U > 0`, `Z₁ > 0`, `0 < M < q`, `V > 0`, `K ≤ q`, `V ≤ M (q - M)`. -/
theorem tilt_facts_q {S : Finset ι} {k v : ι → ℝ} {q : ℝ} (s : ℝ) (hv : ∀ i ∈ S, 0 < v i)
    (hk0 : ∀ i ∈ S, 0 ≤ k i) (hkq : ∀ i ∈ S, k i ≤ q) (hi₀ : ∃ i ∈ S, k i = 0)
    (hi₁ : ∃ i ∈ S, 0 < k i) :
    0 < tiltU S k v s ∧ 0 < tiltZ S k v 1 s ∧ 0 < tiltMean S k v s ∧
      tiltMean S k v s < q ∧ 0 < tiltVar S k v s ∧ tiltK S k v s ≤ q ∧
      tiltVar S k v s ≤ tiltMean S k v s * (q - tiltMean S k v s) := by
  obtain ⟨i₁, hi₁S, hki₁⟩ := hi₁
  obtain ⟨i₀, hi₀S, hki₀⟩ := hi₀
  have hw : ∀ i ∈ S, 0 < exp (-s * k i) * v i := fun i hi => mul_pos (exp_pos _) (hv i hi)
  have hU : 0 < tiltU S k v s := sum_pos (fun i hi => hw i hi) ⟨i₁, hi₁S⟩
  have hZ1 : 0 < tiltZ S k v 1 s := by
    unfold tiltZ
    refine lt_of_lt_of_le ?_ (single_le_sum (f := fun i => exp (-s * k i) * v i * k i ^ 1)
      (fun i hi => mul_nonneg (hw i hi).le (pow_nonneg (hk0 i hi) _)) hi₁S)
    exact mul_pos (hw i₁ hi₁S) (pow_pos hki₁ _)
  have hM : 0 < tiltMean S k v s := div_pos hZ1 hU
  have hb := tiltMean_tiltVar_bounds S (fun i hi => (hv i hi).le) hU hk0 hkq
  have hq : 0 < q := hki₁.trans_le (hkq i₁ hi₁S)
  have hMq : tiltMean S k v s < q :=
    tiltMean_lt s hv hkq hU ⟨i₀, hi₀S, by rw [hki₀]; exact hq⟩
  have hV : 0 < tiltVar S k v s := by
    unfold tiltVar
    refine div_pos ?_ hU
    refine lt_of_lt_of_le ?_ (single_le_sum
      (f := fun i => exp (-s * k i) * v i * (k i - tiltMean S k v s) ^ 2)
      (fun i hi => mul_nonneg (hw i hi).le (sq_nonneg _)) hi₀S)
    have h0 := hw i₀ hi₀S
    rw [hki₀] at h0
    rw [hki₀, zero_sub, neg_sq]
    exact mul_pos h0 (pow_pos hM _)
  exact ⟨hU, hZ1, hM, hMq, hV, tiltK_le S (fun i hi => (hv i hi).le) hZ1 hk0 hkq, hb.2.2⟩

/-- `E[(q - k)(k - c)²] ≥ 0`, expanded: `q m₂ - m₃ - 2c(q m₁ - m₂) + c²(q - m₁) ≥ 0`. -/
theorem moment_quad_nonneg {S : Finset ι} {k v : ι → ℝ} {q : ℝ} (s c : ℝ)
    (hv : ∀ i ∈ S, 0 ≤ v i) (hkq : ∀ i ∈ S, k i ≤ q) (hU : 0 < tiltU S k v s) :
    0 ≤ q * (tiltZ S k v 2 s / tiltU S k v s) - tiltZ S k v 3 s / tiltU S k v s -
      2 * c * (q * (tiltZ S k v 1 s / tiltU S k v s) - tiltZ S k v 2 s / tiltU S k v s) +
      c ^ 2 * (q - tiltZ S k v 1 s / tiltU S k v s) := by
  have hsum : 0 ≤ ∑ i ∈ S, exp (-s * k i) * v i * ((q - k i) * (k i - c) ^ 2) :=
    sum_nonneg fun i hi => mul_nonneg (mul_nonneg (exp_pos _).le (hv i hi))
      (mul_nonneg (by linarith [hkq i hi]) (sq_nonneg _))
  have heq : ∑ i ∈ S, exp (-s * k i) * v i * ((q - k i) * (k i - c) ^ 2) =
      q * tiltZ S k v 2 s - tiltZ S k v 3 s - 2 * c * (q * tiltZ S k v 1 s - tiltZ S k v 2 s) +
        c ^ 2 * (q * tiltU S k v s - tiltZ S k v 1 s) := by
    simp only [tiltU, tiltZ, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [heq] at hsum
  have e : q * (tiltZ S k v 2 s / tiltU S k v s) - tiltZ S k v 3 s / tiltU S k v s -
      2 * c * (q * (tiltZ S k v 1 s / tiltU S k v s) - tiltZ S k v 2 s / tiltU S k v s) +
      c ^ 2 * (q - tiltZ S k v 1 s / tiltU S k v s) =
      (q * tiltZ S k v 2 s - tiltZ S k v 3 s - 2 * c * (q * tiltZ S k v 1 s - tiltZ S k v 2 s) +
        c ^ 2 * (q * tiltU S k v s - tiltZ S k v 1 s)) / tiltU S k v s := by
    field_simp
  rw [e]
  exact div_nonneg hsum hU.le

/-- **Proof of Lemma 4.5.2, upper bound**: for rates in `[0, q]`, `U > 0` and `M < q`,
`m₁ m₃ - m₂² ≤ q V (q m₁ - m₂)/(q - m₁)`, `m_j = Z_j/U`. -/
theorem moment_three_le {S : Finset ι} {k v : ι → ℝ} {q : ℝ} (s : ℝ)
    (hv : ∀ i ∈ S, 0 ≤ v i) (hk0 : ∀ i ∈ S, 0 ≤ k i) (hkq : ∀ i ∈ S, k i ≤ q)
    (hU : 0 < tiltU S k v s) (hMq : tiltMean S k v s < q) :
    tiltZ S k v 1 s / tiltU S k v s * (tiltZ S k v 3 s / tiltU S k v s) -
        (tiltZ S k v 2 s / tiltU S k v s) ^ 2 ≤
      q * tiltVar S k v s * (q * (tiltZ S k v 1 s / tiltU S k v s) -
        tiltZ S k v 2 s / tiltU S k v s) / (q - tiltZ S k v 1 s / tiltU S k v s) := by
  set m1 := tiltZ S k v 1 s / tiltU S k v s with hm1
  set m2 := tiltZ S k v 2 s / tiltU S k v s with hm2
  set m3 := tiltZ S k v 3 s / tiltU S k v s with hm3
  have hMeq : tiltMean S k v s = m1 := rfl
  have hVeq : tiltVar S k v s = m2 - m1 ^ 2 := by rw [tiltVar_eq, hMeq]
  have hd : 0 < q - m1 := by rw [← hMeq]; linarith
  have hquad := moment_quad_nonneg (q := q) s ((q * m1 - m2) / (q - m1)) hv hkq hU
  rw [← hm1, ← hm2, ← hm3] at hquad
  have hm1q : 0 ≤ m1 := by
    rw [← hMeq]; exact (tiltMean_tiltVar_bounds S hv hU hk0 hkq).1.1
  rw [hVeq, le_div_iff₀ hd]
  have key : 0 ≤ (q * m2 - m3) * (q - m1) - (q * m1 - m2) ^ 2 := by
    have e : q * m2 - m3 - 2 * ((q * m1 - m2) / (q - m1)) * (q * m1 - m2) +
        ((q * m1 - m2) / (q - m1)) ^ 2 * (q - m1) =
        ((q * m2 - m3) * (q - m1) - (q * m1 - m2) ^ 2) / (q - m1) := by
      field_simp; ring
    rw [e] at hquad
    exact (div_nonneg_iff.mp hquad).elim (fun h => h.1) fun h => absurd h.2 (not_le.mpr hd)
  nlinarith [mul_nonneg hm1q key]

/-- **Lemma 4.5.2, upper bound, in `s`**: for rates in `[0, q]`, `U > 0`, `0 < M < q`,
`∂_s K ≥ -q V (q - K)/(M (q - M))`, where `∂_s K = -(m₃ m₁ - m₂²)/m₁²` (`hasDerivAt_tiltK`). -/
theorem tiltK_deriv_ge {S : Finset ι} {k v : ι → ℝ} {q : ℝ} (s : ℝ)
    (hv : ∀ i ∈ S, 0 ≤ v i) (hk0 : ∀ i ∈ S, 0 ≤ k i) (hkq : ∀ i ∈ S, k i ≤ q)
    (hU : 0 < tiltU S k v s) (hM : 0 < tiltMean S k v s) (hMq : tiltMean S k v s < q) :
    -(q * tiltVar S k v s * (q - tiltK S k v s)) /
        (tiltMean S k v s * (q - tiltMean S k v s)) ≤
      -((tiltZ S k v 3 s / tiltU S k v s) * (tiltZ S k v 1 s / tiltU S k v s) -
        (tiltZ S k v 2 s / tiltU S k v s) ^ 2) / (tiltZ S k v 1 s / tiltU S k v s) ^ 2 := by
  have h := moment_three_le s hv hk0 hkq hU hMq
  have hMeq : tiltMean S k v s = tiltZ S k v 1 s / tiltU S k v s := rfl
  have hZ1 : tiltZ S k v 1 s ≠ 0 := by
    intro h0; rw [hMeq, h0, zero_div] at hM; exact lt_irrefl _ hM
  have hKeq : tiltK S k v s = (tiltZ S k v 2 s / tiltU S k v s) /
      (tiltZ S k v 1 s / tiltU S k v s) := by
    rw [tiltK]; field_simp
  rw [hKeq]
  rw [← hMeq] at h ⊢
  set m1 := tiltMean S k v s
  set m2 := tiltZ S k v 2 s / tiltU S k v s
  set m3 := tiltZ S k v 3 s / tiltU S k v s
  set V := tiltVar S k v s
  have hd : 0 < q - m1 := by linarith
  have e1 : -(q * V * (q - m2 / m1)) / (m1 * (q - m1)) =
      -(q * V * (q * m1 - m2) / (q - m1)) / m1 ^ 2 := by
    field_simp
  rw [e1, neg_div, neg_div, neg_le_neg_iff]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  linarith

end Dockery.Internal.MIX
