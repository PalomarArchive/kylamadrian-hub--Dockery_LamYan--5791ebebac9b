/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Increments of the weighted mean

Finite-sum facts about the increments of the weighted fast fraction (joint paper, §3.3.1 and
Lemma 3.3.2, Claim 1) and one summation identity of Appendix A of the joint paper, for
positive masses `m_j` (the weighted masses `m*_j`) and reciprocal rates `λ_j ∈ (0, 1]`.
Species are indexed from `0`: the index `i` here is the species `i + 1` of the
mathematical text. In particular `k > 1` there becomes `k + 1` with `k ≥ 0`, and
`v_{ik} = x_{i,k-1} α_k` is `massRatio m i k * newShare m (k + 1)` here.

* `cumMass m i = U_i = ∑_{j ≤ i} m_j`, `meanTau lam m i = P_i = ∑_{j ≤ i} τ_j m_j / U_i` with
  `τ_j = 1 - λ_j`, `massRatio m i j = x_{ij} = U_i/U_j`, `newShare m k = α_k = m_k/U_k`;
  `R_i = 1 - P_i` is written out.
* `meanTau_succ_sub`: `δ_k = P_k - P_{k-1} = α_k (R_{k-1} - λ_k)`; `meanTau_succ_sub_nonneg`,
  `meanTau_mid_mem`: `δ_k ≥ 0`, `0 ≤ M_k ≤ 1 - λ_k`.
* `sum_increments`, `sum_two_mid_mul_increments`: `∑_{k>1} δ_k = P`,
  `∑_{k>1} 2M_kδ_k = P²` (joint paper, the claim after (3.3.2)).
* `one_sub_massRatio_eq_sum`, `R_sub_massRatio_mul_R_eq_sum`: the two telescoping identities.
* `sum_rateGap_mul_massRatio`, `sum_rateGap_mul_massRatio_le`: the slower-member identity and
  Jensen bound; `sum_rateGap_coeff_le`: the following bound by `δ_k H(L)/((1 + L)(1 - M_k))`.
* `sum_rateGap_one_sub_massRatio`, `meanTau_le_sum_rateGap_one_sub_massRatio`: the faster
  member.
* `sum_coeff_mul_A`: the identity for `∑_j f_j P_j A_j` (joint paper, Appendix A, from (A.5)
  and (A.7)), in any real vector space.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, (3.1.3), (3.2.7) (`U_i`, `P_i`), §3.3.1, (3.3.2),
  Lemma 3.3.2 (Claim 1) and Appendix A.
-/

public section

namespace Dockery.Internal.ALG2

open Finset

/-- The partial sum `U_i = ∑_{j ≤ i} m_j` (joint paper, (3.1.3)). -/
@[expose] def cumMass (m : ℕ → ℝ) (i : ℕ) : ℝ := ∑ j ∈ range (i + 1), m j

/-- The weighted mean `P_i = ∑_{j ≤ i} τ_j m_j / U_i`, `τ_j = 1 - λ_j` (joint paper, (3.2.7)). -/
@[expose] noncomputable def meanTau (lam m : ℕ → ℝ) (i : ℕ) : ℝ :=
  (∑ j ∈ range (i + 1), (1 - lam j) * m j) / cumMass m i

/-- The mass ratio `x_{ij} = U_i / U_j`. -/
@[expose] noncomputable def massRatio (m : ℕ → ℝ) (i j : ℕ) : ℝ := cumMass m i / cumMass m j

/-- The share `α_k = m_k / U_k` of the newest member (`π_k` in the joint paper, §3.3.1). -/
@[expose] noncomputable def newShare (m : ℕ → ℝ) (k : ℕ) : ℝ := m k / cumMass m k

theorem cumMass_succ (m : ℕ → ℝ) (k : ℕ) : cumMass m (k + 1) = cumMass m k + m (k + 1) := by
  simp only [cumMass]
  exact sum_range_succ m (k + 1)

theorem cumMass_pos {m : ℕ → ℝ} {i : ℕ} (hm : ∀ j ≤ i, 0 < m j) : 0 < cumMass m i :=
  sum_pos (fun j hj => hm j (by simp at hj; omega)) nonempty_range_add_one

/-- `P_1 = 0` since `λ_1 = 1`. -/
theorem meanTau_zero {lam m : ℕ → ℝ} (h : lam 0 = 1) : meanTau lam m 0 = 0 := by
  simp [meanTau, h]

/-- `R_i = 1 - P_i = ∑_{j ≤ i} λ_j m_j / U_i`. -/
theorem one_sub_meanTau {lam m : ℕ → ℝ} {i : ℕ} (hU : 0 < cumMass m i) :
    1 - meanTau lam m i = (∑ j ∈ range (i + 1), lam j * m j) / cumMass m i := by
  rw [meanTau, eq_div_iff hU.ne', sub_mul, div_mul_cancel₀ _ hU.ne', one_mul, cumMass,
    ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by ring

/-- `δ_k = P_k - P_{k-1} = α_k (R_{k-1} - λ_k)`. -/
theorem meanTau_succ_sub {lam m : ℕ → ℝ} {k : ℕ} (hU : 0 < cumMass m k)
    (hU1 : 0 < cumMass m (k + 1)) :
    meanTau lam m (k + 1) - meanTau lam m k =
      newShare m (k + 1) * ((1 - meanTau lam m k) - lam (k + 1)) := by
  have hs := cumMass_succ m k
  simp only [meanTau, newShare]
  rw [sum_range_succ, hs]
  rw [hs] at hU1
  field_simp
  ring

/-- `0 ≤ P_i ≤ c` when every `τ_j = 1 - λ_j` (`j ≤ i`) lies in `[0, c]`. -/
theorem meanTau_mem {lam m : ℕ → ℝ} {i : ℕ} {c : ℝ} (hm : ∀ j ≤ i, 0 < m j)
    (hlam1 : ∀ j ≤ i, lam j ≤ 1) (hc : ∀ j ≤ i, 1 - lam j ≤ c) :
    0 ≤ meanTau lam m i ∧ meanTau lam m i ≤ c := by
  have hU := cumMass_pos hm
  have hj : ∀ j ∈ range (i + 1), j ≤ i := fun j hj => by simp at hj; omega
  refine ⟨div_nonneg (sum_nonneg fun j hj' => ?_) hU.le, ?_⟩
  · exact mul_nonneg (by linarith [hlam1 j (hj j hj')]) (hm j (hj j hj')).le
  · rw [meanTau, div_le_iff₀ hU, cumMass, mul_sum]
    exact sum_le_sum fun j hj' => by
      exact mul_le_mul_of_nonneg_right (hc j (hj j hj')) (hm j (hj j hj')).le

/-- `δ_k ≥ 0`, for positive masses and `1 ≥ λ_1 ≥ ⋯ ≥ λ_k`. -/
theorem meanTau_succ_sub_nonneg {lam m : ℕ → ℝ} {k : ℕ} (hm : ∀ j ≤ k + 1, 0 < m j)
    (hlam1 : ∀ j ≤ k + 1, lam j ≤ 1) (hanti : ∀ j ≤ k + 1, lam (k + 1) ≤ lam j) :
    0 ≤ meanTau lam m (k + 1) - meanTau lam m k := by
  have hU := cumMass_pos (m := m) (i := k) fun j hj => hm j (by omega)
  have hU1 := cumMass_pos hm
  rw [meanTau_succ_sub hU hU1]
  have hP := (meanTau_mem (lam := lam) (i := k) (c := 1 - lam (k + 1))
    (fun j hj => hm j (by omega))
    (fun j hj => hlam1 j (by omega)) fun j hj => by linarith [hanti j (by omega)]).2
  exact mul_nonneg (div_nonneg (hm _ le_rfl).le hU1.le) (by linarith)

/-- `0 ≤ M_k = (P_{k-1} + P_k)/2 ≤ 1 - λ_k`. -/
theorem meanTau_mid_mem {lam m : ℕ → ℝ} {k : ℕ} (hm : ∀ j ≤ k + 1, 0 < m j)
    (hlam1 : ∀ j ≤ k + 1, lam j ≤ 1) (hanti : ∀ j ≤ k + 1, lam (k + 1) ≤ lam j) :
    0 ≤ (meanTau lam m k + meanTau lam m (k + 1)) / 2 ∧
      (meanTau lam m k + meanTau lam m (k + 1)) / 2 ≤ 1 - lam (k + 1) := by
  have h1 := meanTau_mem (lam := lam) (i := k) (c := 1 - lam (k + 1))
    (fun j hj => hm j (by omega))
    (fun j hj => hlam1 j (by omega)) fun j hj => by linarith [hanti j (by omega)]
  have h2 := meanTau_mem (lam := lam) (c := 1 - lam (k + 1)) hm hlam1
    fun j hj => by linarith [hanti j hj]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The first telescoping identity after (3.3.2) of the joint paper: `∑_{k>1} δ_k = P` (for any
sequence with `P_1 = 0`). -/
theorem sum_increments {P : ℕ → ℝ} (h0 : P 0 = 0) (n : ℕ) :
    ∑ k ∈ range n, (P (k + 1) - P k) = P n := by
  rw [sum_range_sub, h0, sub_zero]

/-- The second telescoping identity after (3.3.2) of the joint paper: `∑_{k>1} 2 M_k δ_k = P²`
with `M_k = (P_{k-1} + P_k)/2`. -/
theorem sum_two_mid_mul_increments {P : ℕ → ℝ} (h0 : P 0 = 0) (n : ℕ) :
    ∑ k ∈ range n, 2 * ((P k + P (k + 1)) / 2) * (P (k + 1) - P k) = P n ^ 2 := by
  have := sum_range_sub (fun k => P k ^ 2) n
  simp only [h0] at this
  rw [show P n ^ 2 = P n ^ 2 - 0 ^ 2 by ring, ← this]
  exact sum_congr rfl fun k _ => by ring

/-- `x_{ik} = x_{i,k-1} (1 - α_k)`. -/
theorem massRatio_succ {m : ℕ → ℝ} {i k : ℕ} (hU : 0 < cumMass m k)
    (hU1 : 0 < cumMass m (k + 1)) :
    massRatio m i (k + 1) = massRatio m i k * (1 - newShare m (k + 1)) := by
  have hs := cumMass_succ m k
  simp only [massRatio, newShare]
  rw [hs] at hU1 ⊢
  field_simp
  ring

theorem massRatio_self {m : ℕ → ℝ} {i : ℕ} (hU : 0 < cumMass m i) : massRatio m i i = 1 :=
  div_self hU.ne'

/-- `1 - x_{ij} = ∑_{k=i+1}^{j} v_{ik}`, `v_{ik} = x_{i,k-1} α_k`. -/
theorem one_sub_massRatio_eq_sum {m : ℕ → ℝ} {i j : ℕ} (hij : i ≤ j)
    (hm : ∀ l ≤ j, 0 < m l) :
    1 - massRatio m i j = ∑ k ∈ Ico i j, massRatio m i k * newShare m (k + 1) := by
  induction j, hij using Nat.le_induction with
  | base => rw [Ico_self, sum_empty, massRatio_self (cumMass_pos hm), sub_self]
  | succ j hij ih =>
    have hU := cumMass_pos (m := m) (i := j) fun l hl => hm l (by omega)
    rw [sum_Ico_succ_top hij, ← ih fun l hl => hm l (by omega),
      massRatio_succ hU (cumMass_pos hm)]
    ring

/-- `R_i - x_{ij} R_j = ∑_{k=i+1}^{j} v_{ik} (R_{k-1} + R_k - λ_k)`. -/
theorem R_sub_massRatio_mul_R_eq_sum {lam m : ℕ → ℝ} {i j : ℕ} (hij : i ≤ j)
    (hm : ∀ l ≤ j, 0 < m l) :
    (1 - meanTau lam m i) - massRatio m i j * (1 - meanTau lam m j) =
      ∑ k ∈ Ico i j, massRatio m i k * newShare m (k + 1) *
        ((1 - meanTau lam m k) + (1 - meanTau lam m (k + 1)) - lam (k + 1)) := by
  induction j, hij using Nat.le_induction with
  | base => rw [Ico_self, sum_empty, massRatio_self (cumMass_pos hm)]; ring
  | succ j hij ih =>
    have hU := cumMass_pos (m := m) (i := j) fun l hl => hm l (by omega)
    have hU1 := cumMass_pos hm
    rw [sum_Ico_succ_top hij, ← ih fun l hl => hm l (by omega), massRatio_succ hU hU1]
    linear_combination (massRatio m i j) * meanTau_succ_sub (lam := lam) hU hU1

/-- Summation by parts: `∑_{i ≤ k} (a_{i+1} - a_i) U_i = a_{k+1} U_k - ∑_{j ≤ k} a_j m_j`. -/
theorem sum_rateGap_mul_cumMass (a m : ℕ → ℝ) (k : ℕ) :
    ∑ i ∈ range (k + 1), (a (i + 1) - a i) * cumMass m i =
      a (k + 1) * cumMass m k - ∑ j ∈ range (k + 1), a j * m j := by
  induction k with
  | zero => simp [cumMass]; ring
  | succ k ih =>
    rw [sum_range_succ, ih, cumMass_succ, sum_range_succ (fun j => a j * m j) (k + 1)]
    ring

/-- The slower member:
`∑_{i<k} Δ_i x_{i,k-1} = a_k - ∑_{j<k} a_j m*_j / U_{k-1}`, `Δ_i = a_{i+1} - a_i`. -/
theorem sum_rateGap_mul_massRatio {a m : ℕ → ℝ} {k : ℕ} (hU : 0 < cumMass m k) :
    ∑ i ∈ range (k + 1), (a (i + 1) - a i) * massRatio m i k =
      a (k + 1) - (∑ j ∈ range (k + 1), a j * m j) / cumMass m k := by
  simp only [massRatio, mul_div_assoc']
  rw [← sum_div, sum_rateGap_mul_cumMass, sub_div, mul_div_cancel_right₀ _ hU.ne']

/-- The slower member (Jensen's inequality for `1/λ`): with `a_j = 1/λ_j`,
`λ_j > 0` and `L = λ_k`, `∑_{i<k} Δ_i x_{i,k-1} ≤ (R_{k-1} - L)/(L R_{k-1})`. -/
theorem sum_rateGap_mul_massRatio_le {lam a m : ℕ → ℝ} {k : ℕ} (hm : ∀ j ≤ k, 0 < m j)
    (hlam : ∀ j ≤ k + 1, 0 < lam j) (ha : ∀ j ≤ k + 1, a j = (lam j)⁻¹) :
    ∑ i ∈ range (k + 1), (a (i + 1) - a i) * massRatio m i k ≤
      ((1 - meanTau lam m k) - lam (k + 1)) / (lam (k + 1) * (1 - meanTau lam m k)) := by
  have hU := cumMass_pos hm
  have hj : ∀ j ∈ range (k + 1), j ≤ k := fun j hj => by simp at hj; omega
  set S := ∑ j ∈ range (k + 1), lam j * m j with hS
  have hSpos : 0 < S := sum_pos (fun j hj' => mul_pos (hlam j (by have := hj j hj'; omega))
    (hm j (hj j hj'))) nonempty_range_add_one
  -- Cauchy–Schwarz (Sedrakyan form): `U² / S ≤ ∑ m_j / λ_j`.
  have hCS : cumMass m k ^ 2 / S ≤ ∑ j ∈ range (k + 1), a j * m j := by
    have h := sq_sum_div_le_sum_sq_div (range (k + 1)) m
      (g := fun j => lam j * m j) fun j hj' =>
        mul_pos (hlam j (by have := hj j hj'; omega)) (hm j (hj j hj'))
    refine h.trans (le_of_eq (sum_congr rfl fun j hj' => ?_))
    have hl := (hlam j (by have := hj j hj'; omega)).ne'
    have hmj := (hm j (hj j hj')).ne'
    rw [ha j (by have := hj j hj'; omega)]
    field_simp
  rw [sum_rateGap_mul_massRatio hU, one_sub_meanTau hU, ← hS, ha (k + 1) le_rfl]
  have hL := hlam (k + 1) le_rfl
  have key : cumMass m k / S ≤ (∑ j ∈ range (k + 1), a j * m j) / cumMass m k := by
    rw [le_div_iff₀ hU]
    calc cumMass m k / S * cumMass m k = cumMass m k ^ 2 / S := by ring
      _ ≤ _ := hCS
  have hR : (S / cumMass m k - lam (k + 1)) / (lam (k + 1) * (S / cumMass m k)) =
      (lam (k + 1))⁻¹ - cumMass m k / S := by
    field_simp
  rw [hR]
  linarith

/-- The slower member, final bound (joint paper, Lemma 3.3.2, Claim 1): with
`F_k = L H(L)/(1 + L)`, `L = λ_k`,
`H(L) ≥ 0`, `∑_{i<k} Δ_i F_k v_{ik} ≤ α_k H(L)/(1 + L) · (R_{k-1} - L)/R_{k-1}
≤ δ_k H(L)/((1 + L)(1 - M_k))`. -/
theorem sum_rateGap_coeff_le {lam a m : ℕ → ℝ} {k : ℕ} {H : ℝ} (hH : 0 ≤ H)
    (hm : ∀ j ≤ k + 1, 0 < m j) (hlam : ∀ j ≤ k + 1, 0 < lam j)
    (hlam1 : ∀ j ≤ k + 1, lam j ≤ 1) (hanti : ∀ j ≤ k + 1, lam (k + 1) ≤ lam j)
    (ha : ∀ j ≤ k + 1, a j = (lam j)⁻¹) :
    ∑ i ∈ range (k + 1), (a (i + 1) - a i) * (lam (k + 1) * H / (1 + lam (k + 1))) *
        (massRatio m i k * newShare m (k + 1)) ≤
      newShare m (k + 1) * H / (1 + lam (k + 1)) *
        (((1 - meanTau lam m k) - lam (k + 1)) / (1 - meanTau lam m k)) ∧
    newShare m (k + 1) * H / (1 + lam (k + 1)) *
        (((1 - meanTau lam m k) - lam (k + 1)) / (1 - meanTau lam m k)) ≤
      (meanTau lam m (k + 1) - meanTau lam m k) * H /
        ((1 + lam (k + 1)) * (1 - (meanTau lam m k + meanTau lam m (k + 1)) / 2)) := by
  have hmk : ∀ j ≤ k, 0 < m j := fun j hj => hm j (by omega)
  have hU := cumMass_pos hmk
  have hU1 := cumMass_pos hm
  have hL := hlam (k + 1) le_rfl
  have hα : 0 ≤ newShare m (k + 1) := div_nonneg (hm _ le_rfl).le hU1.le
  have hδ := meanTau_succ_sub (lam := lam) hU hU1
  have hδ0 := meanTau_succ_sub_nonneg hm hlam1 hanti
  have hP := (meanTau_mem (lam := lam) (c := 1 - lam (k + 1)) hmk
    (fun j hj => hlam1 j (by omega)) fun j hj => by linarith [hanti j (by omega)]).2
  have hR : 0 < 1 - meanTau lam m k := by linarith
  have hJ := sum_rateGap_mul_massRatio_le hmk hlam ha
  set R := 1 - meanTau lam m k with hRdef
  set L := lam (k + 1)
  constructor
  · have hrw : ∑ i ∈ range (k + 1), (a (i + 1) - a i) * (L * H / (1 + L)) *
        (massRatio m i k * newShare m (k + 1)) = L * H / (1 + L) * newShare m (k + 1) *
        ∑ i ∈ range (k + 1), (a (i + 1) - a i) * massRatio m i k := by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    rw [hrw]
    calc L * H / (1 + L) * newShare m (k + 1) *
          ∑ i ∈ range (k + 1), (a (i + 1) - a i) * massRatio m i k ≤
        L * H / (1 + L) * newShare m (k + 1) * ((R - L) / (L * R)) :=
          mul_le_mul_of_nonneg_left hJ (by positivity)
      _ = _ := by field_simp
  · have hM : 1 - (meanTau lam m k + meanTau lam m (k + 1)) / 2 ≤ R := by
      rw [hRdef]; linarith
    have hM0 : 0 < 1 - (meanTau lam m k + meanTau lam m (k + 1)) / 2 := by
      have := (meanTau_mid_mem hm hlam1 hanti).2; linarith
    have heq : newShare m (k + 1) * H / (1 + L) * ((R - L) / R) =
        (meanTau lam m (k + 1) - meanTau lam m k) * H / ((1 + L) * R) := by
      rw [hδ]; field_simp
    rw [heq]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hM (by positivity))

/-- The faster member: with `a_1 = 1`,
`∑_{i<j} Δ_i (1 - x_{ij}) = ∑_{i ≤ j} (a_i - 1) m*_i / U_j`. -/
theorem sum_rateGap_one_sub_massRatio {a m : ℕ → ℝ} {j : ℕ} (ha0 : a 0 = 1)
    (hU : 0 < cumMass m j) :
    ∑ i ∈ range j, (a (i + 1) - a i) * (1 - massRatio m i j) =
      (∑ i ∈ range (j + 1), (a i - 1) * m i) / cumMass m j := by
  have hext : ∑ i ∈ range j, (a (i + 1) - a i) * (1 - massRatio m i j) =
      ∑ i ∈ range (j + 1), (a (i + 1) - a i) * (1 - massRatio m i j) := by
    rw [sum_range_succ, massRatio_self hU]; ring
  have hsplit : ∑ i ∈ range (j + 1), (a (i + 1) - a i) * (1 - massRatio m i j) =
      ∑ i ∈ range (j + 1), (a (i + 1) - a i) -
        ∑ i ∈ range (j + 1), (a (i + 1) - a i) * massRatio m i j := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
  rw [hext, hsplit, sum_range_sub, sum_rateGap_mul_massRatio hU, ha0]
  have hsum : ∑ i ∈ range (j + 1), (a i - 1) * m i =
      ∑ i ∈ range (j + 1), a i * m i - cumMass m j := by
    rw [cumMass, ← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
  rw [hsum, sub_div, div_self hU.ne']
  ring

/-- The faster member (joint paper, proof of Lemma 3.3.1):
`∑_{i<j} Δ_i (1 - x_{ij}) ≥ P_j` for `a_i = 1/λ_i`,
`λ_i ∈ (0, 1]`, `a_1 = 1`. -/
theorem meanTau_le_sum_rateGap_one_sub_massRatio {lam a m : ℕ → ℝ} {j : ℕ}
    (hm : ∀ l ≤ j, 0 < m l) (hlam : ∀ l ≤ j, 0 < lam l) (ha : ∀ l ≤ j, a l = (lam l)⁻¹)
    (ha0 : a 0 = 1) :
    meanTau lam m j ≤ ∑ i ∈ range j, (a (i + 1) - a i) * (1 - massRatio m i j) := by
  have hU := cumMass_pos hm
  rw [sum_rateGap_one_sub_massRatio ha0 hU, meanTau]
  refine div_le_div_of_nonneg_right (sum_le_sum fun i hi => ?_) hU.le
  have hi' : i ≤ j := by simp at hi; omega
  have hl := hlam i hi'
  refine mul_le_mul_of_nonneg_right ?_ (hm i hi').le
  rw [ha i hi']
  have : (lam i)⁻¹ - 1 - (1 - lam i) = (1 - lam i) ^ 2 / lam i := by field_simp
  have h2 : 0 ≤ (1 - lam i) ^ 2 / lam i := by positivity
  linarith

/-- Exchange of a double sum with telescoping inner coefficients:
`∑_{j<N} ∑_{i<j} (c_i (F_j - F_{j+1})) • q_i = ∑_{i<N} (c_i (F_{i+1} - F_N)) • q_i`. -/
theorem sum_sum_smul_telescope {E : Type*} [AddCommGroup E] [Module ℝ E] (c F : ℕ → ℝ)
    (q : ℕ → E) (N : ℕ) :
    ∑ j ∈ range N, ∑ i ∈ range j, (c i * (F j - F (j + 1))) • q i =
      ∑ i ∈ range N, (c i * (F (i + 1) - F N)) • q i := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun i => (c i * (F (i + 1) - F (N + 1))) • q i),
      sub_self, mul_zero, zero_smul, add_zero, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [← add_smul]; congr 1; ring

/-- A summation identity of Appendix A of the joint paper: with `f_j = F_j - F_{j+1}`,
`D_i = (1 + a_i) F_i - (1 + a_{i+1}) F_{i+1}` (next terms omitted at `N`, i.e. `F N = 0`),
`Δ_i = a_{i+1} - a_i` and `A_j = a_j q_j - ∑_{i<j} Δ_i x_{ij} q_i`,
`∑_j f_j P_j A_j = ∑_i (D_i - f_i) P_i q_i + ∑_{i<j} Δ_i f_j (P_i - x_{ij} P_j) q_i`.
The identity holds for arbitrary reals `P_i`, `x_{ij}` and vectors `q_i`. -/
theorem sum_coeff_mul_A {E : Type*} [AddCommGroup E] [Module ℝ E] {N : ℕ} {a F P : ℕ → ℝ}
    (x : ℕ → ℕ → ℝ) (q : ℕ → E) (hFN : F N = 0) :
    ∑ j ∈ range N, ((F j - F (j + 1)) * P j) •
        (a j • q j - ∑ i ∈ range j, ((a (i + 1) - a i) * x i j) • q i) =
      ∑ i ∈ range N, ((((1 + a i) * F i - (1 + a (i + 1)) * F (i + 1)) - (F i - F (i + 1))) *
          P i) • q i +
        ∑ j ∈ range N, ∑ i ∈ range j,
          ((a (i + 1) - a i) * (F j - F (j + 1)) * (P i - x i j * P j)) • q i := by
  have hL : ∀ j, ((F j - F (j + 1)) * P j) •
      (a j • q j - ∑ i ∈ range j, ((a (i + 1) - a i) * x i j) • q i) =
      ((F j - F (j + 1)) * P j * a j) • q j -
        ∑ i ∈ range j, ((F j - F (j + 1)) * P j * ((a (i + 1) - a i) * x i j)) • q i := by
    intro j
    rw [smul_sub, smul_smul, smul_sum]
    simp_rw [smul_smul]
  have hR : ∀ j, ∑ i ∈ range j,
      ((a (i + 1) - a i) * (F j - F (j + 1)) * (P i - x i j * P j)) • q i =
      ∑ i ∈ range j, (((a (i + 1) - a i) * P i) * (F j - F (j + 1))) • q i -
        ∑ i ∈ range j, ((F j - F (j + 1)) * P j * ((a (i + 1) - a i) * x i j)) • q i := by
    intro j
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by rw [← sub_smul]; congr 1; ring
  simp_rw [hL, hR]
  rw [sum_sub_distrib, sum_sub_distrib, sum_sum_smul_telescope, hFN]
  have hdiag : ∑ j ∈ range N, ((F j - F (j + 1)) * P j * a j) • q j =
      ∑ i ∈ range N, ((((1 + a i) * F i - (1 + a (i + 1)) * F (i + 1)) - (F i - F (i + 1))) *
          P i) • q i +
        ∑ i ∈ range N, ((a (i + 1) - a i) * P i * (F (i + 1) - 0)) • q i := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [← add_smul]; congr 1; ring
  rw [hdiag]
  abel

end Dockery.Internal.ALG2
