/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Bernstein basis in one variable

For `m : ℕ` the Bernstein basis of degree `m` is `bern m i x = C(m,i) x^i (1-x)^(m-i)`. We prove:

* `bern_nonneg`, `bsum_one`: on `[0, 1]` the basis functions are nonnegative and sum to `1`;
* `lt_bsum`: hence a Bernstein sum with all coefficients `> c` is `> c` on `[0, 1]`;
* `bsum_succ`: the recurrence `B_{m+1}(f) = (1-x) B_m(f) + x B_m(f(· + 1))` behind de Casteljau's
  algorithm;
* `bsum_conv`: the coefficient formula (D.2): the monomial `∑ a_k x^k` (`k ≤ m`) has the Bernstein
  coefficients `b_i = ∑_{k ≤ i} C(i,k) / C(m,k) a_k`.

`bev l x` is the Bernstein sum of degree `l.length - 1` with coefficient list `l`; its list
versions of the recurrence and of linearity are `bev_eq_dropLast_tail`, `bev_zipWith_add`,
`bev_map_mul`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, Appendix D, (D.2).
-/

@[expose] public section

namespace Dockery.Internal.CertA

open Finset

/-- The Bernstein basis function `C(m,i) x^i (1-x)^(m-i)`. -/
noncomputable def bern (m i : ℕ) (x : ℝ) : ℝ := (m.choose i : ℝ) * x ^ i * (1 - x) ^ (m - i)

/-- The Bernstein sum `∑_{i ≤ m} f i · bern m i x`. -/
noncomputable def bsum (m : ℕ) (f : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ range (m + 1), f i * bern m i x

theorem bern_nonneg (m i : ℕ) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ bern m i x := by
  have : 0 ≤ 1 - x := by linarith
  unfold bern; positivity

theorem bsum_one (m : ℕ) (x : ℝ) : bsum m (fun _ => 1) x = 1 := by
  have h := (add_pow x (1 - x) m).symm
  rw [add_sub_cancel, one_pow] at h
  simp only [bsum, bern, one_mul]
  exact Eq.trans (sum_congr rfl fun i _ => by ring) h

theorem bsum_congr {m : ℕ} {f g : ℕ → ℝ} (h : ∀ i ≤ m, f i = g i) (x : ℝ) :
    bsum m f x = bsum m g x :=
  sum_congr rfl fun i hi => by rw [h i (Nat.lt_succ_iff.mp (mem_range.mp hi))]

theorem bsum_add (m : ℕ) (f g : ℕ → ℝ) (x : ℝ) :
    bsum m (fun i => f i + g i) x = bsum m f x + bsum m g x := by
  simp only [bsum, add_mul, sum_add_distrib]

theorem bsum_mul (m : ℕ) (c : ℝ) (f : ℕ → ℝ) (x : ℝ) :
    bsum m (fun i => c * f i) x = c * bsum m f x := by
  simp only [bsum, mul_sum, mul_assoc]

/-- A Bernstein sum whose coefficients all exceed `c` exceeds `c` on `[0, 1]`. -/
theorem lt_bsum {m : ℕ} {f : ℕ → ℝ} {c : ℝ} (hf : ∀ i ≤ m, c < f i) {x : ℝ} (h0 : 0 ≤ x)
    (h1 : x ≤ 1) : c < bsum m f x := by
  have hsum : bsum m f x - c = ∑ i ∈ range (m + 1), (f i - c) * bern m i x := by
    have := bsum_one m x
    rw [bsum] at this
    rw [bsum, ← sub_eq_zero]
    simp only [sub_mul, sum_sub_distrib, ← mul_sum, one_mul] at this ⊢
    rw [this]; ring
  have hex : ∃ i ∈ range (m + 1), 0 < bern m i x := by
    by_contra! hne
    have := bsum_one m x
    rw [bsum] at this
    have : ∑ i ∈ range (m + 1), (1 : ℝ) * bern m i x ≤ 0 :=
      sum_nonpos fun i hi => by rw [one_mul]; exact hne i hi
    linarith
  obtain ⟨j, hj, hpos⟩ := hex
  have hterm : ∀ i ∈ range (m + 1), 0 ≤ (f i - c) * bern m i x := fun i hi =>
    mul_nonneg (by linarith [hf i (Nat.lt_succ_iff.mp (mem_range.mp hi))])
      (bern_nonneg m i h0 h1)
  have hj' : 0 < (f j - c) * bern m j x :=
    mul_pos (by linarith [hf j (Nat.lt_succ_iff.mp (mem_range.mp hj))]) hpos
  have := single_le_sum hterm hj
  linarith

/-- Pascal's rule for the Bernstein basis. -/
theorem bern_succ_succ (m i : ℕ) (x : ℝ) :
    bern (m + 1) (i + 1) x = (1 - x) * bern m (i + 1) x + x * bern m i x := by
  unfold bern
  rcases lt_trichotomy i m with h | rfl | h
  · have e1 : m + 1 - (i + 1) = (m - (i + 1)) + 1 := by omega
    have e2 : m - i = (m - (i + 1)) + 1 := by omega
    rw [Nat.choose_succ_succ', Nat.cast_add, e1, e2]
    ring
  · simp [Nat.choose_succ_self, pow_succ]
    ring
  · rw [Nat.choose_eq_zero_of_lt (by omega : m + 1 < i + 1),
      Nat.choose_eq_zero_of_lt (by omega : m < i + 1), Nat.choose_eq_zero_of_lt h]
    simp

/-- The recurrence behind de Casteljau's algorithm. -/
theorem bsum_succ (m : ℕ) (f : ℕ → ℝ) (x : ℝ) :
    bsum (m + 1) f x = (1 - x) * bsum m f x + x * bsum m (fun i => f (i + 1)) x := by
  have h1 : bsum (m + 1) f x = ∑ i ∈ range (m + 1), f (i + 1) * bern (m + 1) (i + 1) x +
      f 0 * bern (m + 1) 0 x := sum_range_succ' _ _
  have h2 : ∑ i ∈ range (m + 1), f (i + 1) * bern (m + 1) (i + 1) x =
      (1 - x) * ∑ i ∈ range (m + 1), f (i + 1) * bern m (i + 1) x +
        x * bsum m (fun i => f (i + 1)) x := by
    rw [bsum, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [bern_succ_succ]; ring
  have h3 : ∑ i ∈ range (m + 1 + 1), f i * bern m i x =
      ∑ i ∈ range (m + 1), f (i + 1) * bern m (i + 1) x + f 0 * bern m 0 x :=
    sum_range_succ' _ _
  have h4 : ∑ i ∈ range (m + 1 + 1), f i * bern m i x =
      bsum m f x + f (m + 1) * bern m (m + 1) x := sum_range_succ _ _
  have h5 : bern m (m + 1) x = 0 := by simp [bern, Nat.choose_succ_self]
  have h6 : bern (m + 1) 0 x = (1 - x) * bern m 0 x := by simp [bern, pow_succ]; ring
  rw [h1, h2, h6]
  linear_combination (1 - x) * (h4 - h3) + (1 - x) * f (m + 1) * h5

/-- The coefficient formula (D.2) in one variable. -/
theorem bsum_conv (m : ℕ) (a : ℕ → ℝ) (x : ℝ) :
    bsum m (fun i => ∑ k ∈ range (i + 1),
        ((i.choose k : ℝ) / (m.choose k : ℝ)) * a k) x =
      ∑ k ∈ range (m + 1), a k * x ^ k := by
  simp only [bsum, sum_mul]
  rw [range_eq_Ico]
  simp only [range_eq_Ico]
  rw [← sum_Ico_Ico_comm]
  refine sum_congr rfl fun k hk => ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_Ico.mp hk).2
  have hc : (m.choose k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hkm).ne'
  rw [sum_Ico_eq_sum_range]
  have hterm : ∀ j ∈ range (m + 1 - k),
      ((k + j).choose k : ℝ) / (m.choose k : ℝ) * a k * bern m (k + j) x =
        a k * x ^ k * (((m - k).choose j : ℝ) * x ^ j * (1 - x) ^ (m - k - j)) := by
    intro j hj
    have hjm : k + j ≤ m := by have := mem_range.mp hj; omega
    have hch : (m.choose (k + j) : ℝ) * ((k + j).choose k : ℝ) =
        (m.choose k : ℝ) * ((m - k).choose j : ℝ) := by
      have := Nat.choose_mul (n := m) (Nat.le_add_right k j)
      rw [Nat.add_sub_cancel_left] at this
      exact_mod_cast this
    have he : m - (k + j) = m - k - j := by omega
    rw [bern, he, pow_add]
    field_simp
    linear_combination (a k * x ^ k * x ^ j * (1 - x) ^ (m - k - j)) * hch
  rw [sum_congr rfl hterm, ← mul_sum]
  have h := (add_pow x (1 - x) (m - k)).symm
  rw [add_sub_cancel, one_pow] at h
  have e : m + 1 - k = m - k + 1 := by omega
  rw [e]
  have h2 : ∑ j ∈ range (m - k + 1), ((m - k).choose j : ℝ) * x ^ j * (1 - x) ^ (m - k - j) =
      1 := by
    exact Eq.trans (sum_congr rfl fun j _ => by ring) h
  rw [h2, mul_one]

/-! ### Lists of Bernstein coefficients -/

/-- The Bernstein sum of degree `l.length - 1` with coefficient list `l`. -/
noncomputable def bev (l : List ℝ) (x : ℝ) : ℝ := bsum (l.length - 1) (fun i => l.getD i 0) x

theorem bev_singleton (a x : ℝ) : bev [a] x = a := by
  simp [bev, bsum, bern]

theorem bev_cons_cons_eq (a b : ℝ) (t : List ℝ) (x : ℝ) :
    bev (a :: b :: t) x =
      (1 - x) * bev (a :: b :: t).dropLast x + x * bev (b :: t) x := by
  have hl : (a :: b :: t).dropLast.length = t.length + 1 := by simp
  rw [bev, bev, bev, hl]
  simp only [List.length_cons, Nat.add_sub_cancel]
  rw [bsum_succ]
  congr 2
  refine bsum_congr (fun i hi => ?_) x
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_dropLast]
  have hi' : i < t.length + 1 := by omega
  simp [hi']

/-- The list form of the recurrence: for `l` of length `≥ 2`,
`bev l x = (1-x) bev (dropLast l) x + x bev (tail l) x`. -/
theorem bev_eq_dropLast_tail {l : List ℝ} (hl : 2 ≤ l.length) (x : ℝ) :
    bev l x = (1 - x) * bev l.dropLast x + x * bev l.tail x := by
  match l, hl with
  | a :: b :: t, _ => exact bev_cons_cons_eq a b t x

theorem getD_zipWith_add {l l' : List ℝ} (h : l.length = l'.length) (i : ℕ) :
    (List.zipWith (· + ·) l l').getD i 0 = l.getD i 0 + l'.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_zipWith]
  rcases lt_or_ge i l.length with hi | hi
  · rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (h ▸ hi)]
    simp
  · rw [List.getElem?_eq_none hi, List.getElem?_eq_none (h ▸ hi)]
    simp

theorem bev_zipWith_add {l l' : List ℝ} (h : l.length = l'.length) (x : ℝ) :
    bev (List.zipWith (· + ·) l l') x = bev l x + bev l' x := by
  rw [bev, bev, bev, List.length_zipWith, ← h, min_self, ← bsum_add]
  exact bsum_congr (fun i _ => getD_zipWith_add h i) x

theorem bev_map_mul (c : ℝ) (l : List ℝ) (x : ℝ) :
    bev (l.map (c * ·)) x = c * bev l x := by
  rw [bev, bev, List.length_map, ← bsum_mul]
  refine bsum_congr (fun i _ => ?_) x
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> simp

/-- A Bernstein coefficient list with all entries `> c` gives a value `> c` on `[0, 1]`. -/
theorem lt_bev {l : List ℝ} (hne : l ≠ []) {c : ℝ} (hc : ∀ y ∈ l, c < y) {x : ℝ} (h0 : 0 ≤ x)
    (h1 : x ≤ 1) : c < bev l x := by
  refine lt_bsum (fun i hi => ?_) h0 h1
  have hlen : 0 < l.length := List.length_pos_iff.mpr hne
  have hi' : i < l.length := by omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
  exact hc _ (List.getElem_mem hi')

end Dockery.Internal.CertA
