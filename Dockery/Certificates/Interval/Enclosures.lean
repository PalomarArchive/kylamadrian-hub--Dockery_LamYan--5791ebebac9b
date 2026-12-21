/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Enclosures with explicit remainders for the certificate of the computer step

Real-variable bounds behind the interval checker of the computer step (joint paper, Lemma 3.3.3
and Appendix B.2), with
explicit Taylor remainders and no infinite series in the statements:

* `expSum_le_exp`, `exp_le_expSum_add`: `∑_{k<n} x^k/k! ≤ e^x ≤ ∑_{k<n} x^k/k! + x^n/n!·(n+1)/n`
  for `0 ≤ x ≤ 1` (Mathlib's `Real.exp_bound'`);
* `gLogFun u = -log(1 - u)/u` (`= 1` at `u = 0`), with
  `∑_{k<N} u^k/(k+1) ≤ g(u) ≤ ∑_{k<N} u^k/(k+1) + u^N/(1 - u)` on `[0, 1)`
  (`logSum_le_gLogFun`, `gLogFun_le_logSum_add`), and its monotone endpoint bounds;
* `integral_moment`: `∫₀¹ v^j (s + ωv) dv = s/(j+1) + ω/(j+2)`;
* `jSum_le_integral`, `integral_le_jSum_add`: for `s, ω ≥ 0`, `0 ≤ x ≤ 1`,
  `∑_{k<n} x^k/k!·c_{k+j} ≤ ∫₀¹ v^j (s + ωv) e^{xv} dv ≤ ∑_{k<n} x^k/k!·c_{k+j}
  + x^n/n!·(n+1)/n·c_{n+j}` with `c_m = s/(m+1) + ω/(m+2)` (Taylor of `e^{xv}` under the
  integral, with the remainder of `Real.exp_bound'`).

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, (B.1) (`J_j`, `b`),
  Lemma 3.3.3 and Appendix B.2.
-/

public section

namespace Dockery.Internal.P9S

open Finset Real Nat

/-! ### The exponential -/

theorem expSum_le_exp {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    ∑ k ∈ range n, x ^ k / (k ! : ℝ) ≤ exp x :=
  Real.sum_le_exp_of_nonneg hx n

theorem exp_le_expSum_add {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) {n : ℕ} (hn : 0 < n) :
    exp x ≤ ∑ k ∈ range n, x ^ k / (k ! : ℝ) + x ^ n / (n ! : ℝ) * ((n + 1 : ℕ) : ℝ) / n := by
  have h := Real.exp_bound' h0 h1 hn
  have e : x ^ n * (n + 1) / (n ! * n) = x ^ n / (n ! : ℝ) * ((n + 1 : ℕ) : ℝ) / n := by
    push_cast; ring
  rw [e] at h
  exact h

/-- The partial sums of the exponential series are monotone on `[0, ∞)`. -/
theorem expSum_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (n : ℕ) :
    ∑ k ∈ range n, x ^ k / (k ! : ℝ) ≤ ∑ k ∈ range n, y ^ k / (k ! : ℝ) := by
  gcongr

/-! ### `g(u) = -log(1 - u)/u` -/

/-- `g(u) = -log(1 - u)/u`, continued by `g(0) = 1`; `b = 1 - g(ω/(1+T))/(1+T)`. -/
@[expose] noncomputable def gLogFun (u : ℝ) : ℝ := if u = 0 then 1 else -Real.log (1 - u) / u

private theorem logSum_zero {N : ℕ} (hN : 0 < N) :
    ∑ k ∈ range N, (0 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) = 1 := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  rw [Finset.sum_range_succ']
  simp

private theorem logSum_div {u : ℝ} (hu : u ≠ 0) (N : ℕ) :
    (∑ i ∈ range N, u ^ (i + 1) / ((i : ℝ) + 1)) / u =
      ∑ k ∈ range N, u ^ k / ((k + 1 : ℕ) : ℝ) := by
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast
  field_simp
  ring

theorem logSum_le_gLogFun {u : ℝ} (h0 : 0 ≤ u) (h1 : u < 1) {N : ℕ} (hN : 0 < N) :
    ∑ k ∈ range N, u ^ k / ((k + 1 : ℕ) : ℝ) ≤ gLogFun u := by
  rcases eq_or_lt_of_le h0 with h | h
  · subst h; rw [logSum_zero hN]; simp [gLogFun]
  have habs : |u| < 1 := by rw [abs_of_nonneg h0]; exact h1
  have hs := Real.hasSum_pow_div_log_of_abs_lt_one habs
  have hle : ∑ i ∈ range N, u ^ (i + 1) / ((i : ℝ) + 1) ≤ -Real.log (1 - u) :=
    sum_le_hasSum (range N) (fun i _ => by positivity) hs
  simp only [gLogFun, h.ne', ↓reduceIte]
  rw [← logSum_div h.ne']
  gcongr

theorem gLogFun_le_logSum_add {u : ℝ} (h0 : 0 ≤ u) (h1 : u < 1) {N : ℕ} (hN : 0 < N) :
    gLogFun u ≤ ∑ k ∈ range N, u ^ k / ((k + 1 : ℕ) : ℝ) + u ^ N / (1 - u) := by
  rcases eq_or_lt_of_le h0 with h | h
  · subst h; rw [logSum_zero hN]; simp [gLogFun, hN.ne']
  have habs : |u| < 1 := by rw [abs_of_nonneg h0]; exact h1
  have hb := Real.abs_log_sub_add_sum_range_le habs N
  rw [abs_of_nonneg h0] at hb
  have hb' := (abs_le.1 hb).1
  have h1u : 0 < 1 - u := by linarith
  have key : -Real.log (1 - u) ≤
      ∑ i ∈ range N, u ^ (i + 1) / ((i : ℝ) + 1) + u ^ (N + 1) / (1 - u) := by linarith
  simp only [gLogFun, h.ne', ↓reduceIte]
  rw [← logSum_div h.ne']
  have e : (∑ i ∈ range N, u ^ (i + 1) / ((i : ℝ) + 1)) / u + u ^ N / (1 - u) =
      (∑ i ∈ range N, u ^ (i + 1) / ((i : ℝ) + 1) + u ^ (N + 1) / (1 - u)) / u := by
    field_simp
    ring
  rw [e]
  gcongr

theorem logSum_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (N : ℕ) :
    ∑ k ∈ range N, x ^ k / ((k + 1 : ℕ) : ℝ) ≤ ∑ k ∈ range N, y ^ k / ((k + 1 : ℕ) : ℝ) := by
  gcongr

theorem logRem_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < 1) (N : ℕ) :
    x ^ N / (1 - x) ≤ y ^ N / (1 - y) := by
  have : 0 < 1 - y := by linarith
  have := pow_nonneg (hx.trans hxy) N
  gcongr

/-- `b = 1 - g(ω/(1+T))/(1+T)` for `r = ω - log((1+T)/(1+T-ω))`, `b = r/ω`, `b(0) = T/(1+T)`. -/
theorem b_eq_gLogFun {T ω : ℝ} (hT : 0 < 1 + T) (h0 : 0 ≤ ω) (h1 : ω < 1 + T) :
    (if ω = 0 then T / (1 + T) else (ω - Real.log ((1 + T) / (1 + (T - ω)))) / ω) =
      1 - gLogFun (ω / (1 + T)) / (1 + T) := by
  rcases eq_or_lt_of_le h0 with h | h
  · subst h; simp only [gLogFun, ↓reduceIte, zero_div]; field_simp; ring
  have hu : ω / (1 + T) ≠ 0 := by positivity
  simp only [h.ne', hu, gLogFun, ↓reduceIte]
  have hs : 0 < 1 + (T - ω) := by linarith
  have e1 : (1 + T) / (1 + (T - ω)) = (1 - ω / (1 + T))⁻¹ := by
    field_simp
    ring
  rw [e1, Real.log_inv]
  field_simp

/-! ### The integrals `J_j` -/

theorem integral_moment (j : ℕ) (s ω : ℝ) :
    ∫ v in (0 : ℝ)..1, v ^ j * (s + ω * v) = s / ((j : ℝ) + 1) + ω / ((j : ℝ) + 2) := by
  have e : (fun v : ℝ => v ^ j * (s + ω * v)) = fun v => s * v ^ j + ω * v ^ (j + 1) := by
    funext v; ring
  rw [e, intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow,
    integral_pow]
  push_cast
  ring

theorem integral_weight_taylor (j n : ℕ) (s ω x : ℝ) :
    ∫ v in (0 : ℝ)..1, v ^ j * (s + ω * v) * ∑ k ∈ range n, (x * v) ^ k / (k ! : ℝ) =
      ∑ k ∈ range n, x ^ k / (k ! : ℝ) *
        (s / ((k : ℝ) + j + 1) + ω / ((k : ℝ) + j + 2)) := by
  simp_rw [Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum
    (fun k _ => Continuous.intervalIntegrable (by fun_prop) _ _)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : (fun v : ℝ => v ^ j * (s + ω * v) * ((x * v) ^ k / (k ! : ℝ))) =
      fun v => x ^ k / (k ! : ℝ) * (v ^ (j + k) * (s + ω * v)) := by
    funext v; rw [mul_pow, pow_add]; ring
  rw [e, intervalIntegral.integral_const_mul, integral_moment]
  push_cast
  ring

theorem jSum_le_integral {j n : ℕ} {s ω x : ℝ} (hs : 0 ≤ s) (hω : 0 ≤ ω) (hx : 0 ≤ x) :
    ∑ k ∈ range n, x ^ k / (k ! : ℝ) * (s / ((k : ℝ) + j + 1) + ω / ((k : ℝ) + j + 2)) ≤
      ∫ v in (0 : ℝ)..1, v ^ j * (s + ω * v) * exp (x * v) := by
  rw [← integral_weight_taylor]
  refine intervalIntegral.integral_mono_on zero_le_one
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) ?_
  intro v hv
  have hw : 0 ≤ v ^ j * (s + ω * v) := by
    have := hv.1; positivity
  exact mul_le_mul_of_nonneg_left (expSum_le_exp (mul_nonneg hx hv.1) n) hw

theorem integral_le_jSum_add {j n : ℕ} (hn : 0 < n) {s ω x : ℝ} (hs : 0 ≤ s) (hω : 0 ≤ ω)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    ∫ v in (0 : ℝ)..1, v ^ j * (s + ω * v) * exp (x * v) ≤
      ∑ k ∈ range n, x ^ k / (k ! : ℝ) * (s / ((k : ℝ) + j + 1) + ω / ((k : ℝ) + j + 2)) +
        x ^ n / (n ! : ℝ) * ((n + 1 : ℕ) : ℝ) / n *
          (s / ((n : ℝ) + j + 1) + ω / ((n : ℝ) + j + 2)) := by
  set c := x ^ n / (n ! : ℝ) * ((n + 1 : ℕ) : ℝ) / n
  have hR : ∫ v in (0 : ℝ)..1, v ^ j * (s + ω * v) *
      (∑ k ∈ range n, (x * v) ^ k / (k ! : ℝ) + (x * v) ^ n / (n ! : ℝ) * ((n + 1 : ℕ) : ℝ) / n)
      = ∑ k ∈ range n, x ^ k / (k ! : ℝ) * (s / ((k : ℝ) + j + 1) + ω / ((k : ℝ) + j + 2)) +
        c * (s / ((n : ℝ) + j + 1) + ω / ((n : ℝ) + j + 2)) := by
    have e : (fun v : ℝ => v ^ j * (s + ω * v) * (∑ k ∈ range n, (x * v) ^ k / (k ! : ℝ) +
        (x * v) ^ n / (n ! : ℝ) * ((n + 1 : ℕ) : ℝ) / n)) =
        fun v => v ^ j * (s + ω * v) * ∑ k ∈ range n, (x * v) ^ k / (k ! : ℝ) +
          c * (v ^ (j + n) * (s + ω * v)) := by
      funext v; simp only [c]; rw [mul_pow, pow_add]; ring
    rw [e, intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      integral_weight_taylor, intervalIntegral.integral_const_mul, integral_moment]
    congr 1
    push_cast
    ring
  rw [← hR]
  refine intervalIntegral.integral_mono_on zero_le_one
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) ?_
  intro v hv
  have hw : 0 ≤ v ^ j * (s + ω * v) := by
    have := hv.1; positivity
  have hxv1 : x * v ≤ 1 := by nlinarith [hv.1, hv.2]
  exact mul_le_mul_of_nonneg_left (exp_le_expSum_add (mul_nonneg hx hv.1) hxv1 hn) hw

end Dockery.Internal.P9S
