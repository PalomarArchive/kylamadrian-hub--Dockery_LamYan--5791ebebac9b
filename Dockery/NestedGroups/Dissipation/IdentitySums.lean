/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.NestedGroups.Weights.Increments
public import Dockery.NestedGroups.Entropy.Coefficients
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Finite sums behind the dissipation identity

Three finite-sum facts used in the proof of the dissipation identity (joint paper, Appendix A):
Abel summation of a weighted sum against partial sums, the diagonal coefficients of the quadratic
form `Q`, and the coefficients of the linear terms after (3.1.4a)–(3.1.5). Species are indexed
`0, …, M` (Lean `i` = paper `i + 1`), with `F_{N+1} = 0` encoded as `F (M + 1) = 0`.

## Main statements

* `Dockery.Internal.KEY.abel_sum`: `∑_{j ≤ i} c_j G_j = c_i S_i − ∑_{k < i} (c_{k+1} − c_k) S_k`.
* `Dockery.Internal.KEY.quad_scalar`: `2 ∑ f_j a_j n_j = ∑_{i<j} Δ_i f_j (n_i + n_j) + ∑ D_i n_i`.
* `Dockery.Internal.KEY.lin_coeff`: the coefficients of the `q_i` in the linear part of `L`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, Appendix A,
  (A.5)–(A.7).
-/

public section

namespace Dockery.Internal.KEY

open Finset

/-- Abel summation: `∑_{j ≤ i} c_j G_j = c_i S_i − ∑_{k < i} (c_{k+1} − c_k) S_k` with the
partial sums `S_k = ∑_{l ≤ k} G_l`. -/
theorem abel_sum {E : Type*} [AddCommGroup E] [Module ℝ E] (c : ℕ → ℝ) (G : ℕ → E) (i : ℕ) :
    ∑ j ∈ range (i + 1), c j • G j =
      c i • ∑ k ∈ range (i + 1), G k -
        ∑ k ∈ range i, (c (k + 1) - c k) • ∑ l ∈ range (k + 1), G l := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun k ↦ (c (k + 1) - c k) • ∑ l ∈ range (k + 1), G l),
      sum_range_succ (fun k ↦ G k) (i + 1)]
    simp only [smul_add, sub_smul]
    abel

/-- The diagonal bookkeeping of `Q` (compare joint paper (A.7)): with `f_j = F_j − F_{j+1}`,
`D_i = (1 + a_i)F_i − (1 + a_{i+1})F_{i+1}`, `Δ_i = a_{i+1} − a_i`, `a_0 = 1`, `F_{M+1} = 0`,
`2 ∑_j f_j a_j n_j = ∑_{i<j} Δ_i f_j (n_i + n_j) + ∑_i D_i n_i`. -/
theorem quad_scalar {M : ℕ} {a F : ℕ → ℝ} (ha0 : a 0 = 1) (hFM : F (M + 1) = 0) (n : ℕ → ℝ) :
    2 * ∑ j ∈ range (M + 1), (F j - F (j + 1)) * a j * n j =
      ∑ j ∈ range (M + 1), ∑ i ∈ range j,
          (a (i + 1) - a i) * (F j - F (j + 1)) * (n i + n j) +
        ∑ i ∈ range (M + 1), ((1 + a i) * F i - (1 + a (i + 1)) * F (i + 1)) * n i := by
  have h1 : ∑ j ∈ range (M + 1), ∑ i ∈ range j, (a (i + 1) - a i) * (F j - F (j + 1)) * n j =
      ∑ j ∈ range (M + 1), (F j - F (j + 1)) * (a j - 1) * n j := by
    refine sum_congr rfl fun j _ ↦ ?_
    rw [← sum_mul, ← sum_mul, sum_range_sub (fun i ↦ a i) j, ha0]
    ring
  have h2 : ∑ j ∈ range (M + 1), ∑ i ∈ range j, (a (i + 1) - a i) * (F j - F (j + 1)) * n i =
      ∑ i ∈ range (M + 1), (a (i + 1) - a i) * F (i + 1) * n i := by
    have := ALG2.sum_sum_smul_telescope (E := ℝ) (fun i ↦ a (i + 1) - a i) F n (M + 1)
    simp only [smul_eq_mul, hFM, sub_zero] at this
    rw [← this]
  have hsplit : ∑ j ∈ range (M + 1), ∑ i ∈ range j,
      (a (i + 1) - a i) * (F j - F (j + 1)) * (n i + n j) =
      ∑ j ∈ range (M + 1), ∑ i ∈ range j, (a (i + 1) - a i) * (F j - F (j + 1)) * n i +
        ∑ j ∈ range (M + 1), ∑ i ∈ range j, (a (i + 1) - a i) * (F j - F (j + 1)) * n j := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsplit, h1, h2, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  ring

/-- The coefficients of the `q_i` in the linear part of `L` (joint paper, Appendix A). With
`K_j = Ḟ_j + p F_j` and (3.1.4a)–(3.1.5) in the form `a_i K_i = (1 + a_i)F_i + pF_i − θt_i` (`i ≤
M`),
`K_{M+1} = F_{M+1} = 0`:
`−∑ (K_j − K_{j+1}) a_j q_j + ∑_{i<j} Δ_i (K_j − K_{j+1}) q_i + ∑ p f_j q_j + ∑ D_j q_j
  = ∑_{i ≤ M} θ (t_i − t_{i+1}) q_i + θ t_{M+1} q_M`. -/
theorem lin_coeff {E : Type*} [AddCommGroup E] [Module ℝ E] {M : ℕ} {θ p : ℝ}
    {a t F K : ℕ → ℝ} (q : ℕ → E)
    (hK : ∀ i ≤ M, a i * K i = (1 + a i) * F i + p * F i - θ * t i)
    (hKM : K (M + 1) = 0) (hFM : F (M + 1) = 0) :
    -(∑ j ∈ range (M + 1), ((K j - K (j + 1)) * a j) • q j) +
        ∑ j ∈ range (M + 1), ∑ i ∈ range j, ((a (i + 1) - a i) * (K j - K (j + 1))) • q i +
        ∑ j ∈ range (M + 1), (p * (F j - F (j + 1))) • q j +
        ∑ j ∈ range (M + 1), ((1 + a j) * F j - (1 + a (j + 1)) * F (j + 1)) • q j =
      ∑ i ∈ range (M + 1), (θ * (t i - t (i + 1))) • q i + (θ * t (M + 1)) • q M := by
  rw [ALG2.sum_sum_smul_telescope (fun i ↦ a (i + 1) - a i) K q (M + 1), hKM]
  simp only [sub_zero]
  set c : ℕ → ℝ := fun j ↦ -((K j - K (j + 1)) * a j) + (a (j + 1) - a j) * K (j + 1) +
    p * (F j - F (j + 1)) + ((1 + a j) * F j - (1 + a (j + 1)) * F (j + 1)) with hc
  have hL : -(∑ j ∈ range (M + 1), ((K j - K (j + 1)) * a j) • q j) +
        ∑ i ∈ range (M + 1), ((a (i + 1) - a i) * K (i + 1)) • q i +
        ∑ j ∈ range (M + 1), (p * (F j - F (j + 1))) • q j +
        ∑ j ∈ range (M + 1), ((1 + a j) * F j - (1 + a (j + 1)) * F (j + 1)) • q j =
      ∑ j ∈ range (M + 1), c j • q j := by
    rw [← sum_neg_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    simp only [hc, add_smul, neg_smul]
  rw [hL, sum_range_succ, sum_range_succ (fun i ↦ (θ * (t i - t (i + 1))) • q i)]
  have hlow : ∀ i ∈ range M, c i • q i = (θ * (t i - t (i + 1))) • q i := fun i hi ↦ by
    have hi' : i < M := mem_range.1 hi
    congr 1
    have h1 := hK i hi'.le
    have h2 := hK (i + 1) (by omega)
    simp only [hc]
    linear_combination -h1 + h2
  rw [sum_congr rfl hlow, add_assoc, ← add_smul]
  congr 2
  have h1 := hK M le_rfl
  simp only [hc, hKM, hFM]
  linear_combination -h1

end Dockery.Internal.KEY
