/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Certificates.Bernstein.Poly2
public import Dockery.Certificates.Bernstein.Basis
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Tactic.Ring

/-!
# Monomial to Bernstein coefficients in two variables (D.2)

The kernel-computable conversion of a `Poly2` to its tensor Bernstein coefficients on `[0, 1]²`,
by the coefficient formula (D.2), `b_i = ∑_{k ≤ i} C(i,k) / C(m,k) a_k`, applied in `v` to every
row (padded with zeros to the common length) and then in `u` to the rows. Binomial coefficients
are read from Pascal rows (`binomRow`), which the kernel computes quickly.

Main statement: `val2Q_toBern`: the tensor Bernstein sum `val2Q (toBern P)` equals `P.evalR` on
all of `ℝ²`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, Appendix D, (D.2).
-/

@[expose] public section

namespace Dockery.Internal.CertA

open Finset

/-! ### Pascal rows -/

/-- The row `[C(n,0), …, C(n,n)]` of Pascal's triangle. -/
def binomRow : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => List.zipWith (· + ·) (0 :: binomRow n) (binomRow n ++ [0])

theorem length_binomRow (n : ℕ) : (binomRow n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [binomRow, ih]

theorem getD_zipWith_add' {M : Type*} [AddZeroClass M] {l l' : List M}
    (h : l.length = l'.length) (i : ℕ) :
    (List.zipWith (· + ·) l l').getD i 0 = l.getD i 0 + l'.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_zipWith]
  rcases lt_or_ge i l.length with hi | hi
  · rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (h ▸ hi)]
    simp
  · rw [List.getElem?_eq_none hi, List.getElem?_eq_none (h ▸ hi)]
    simp

theorem getD_append_zero {M : Type*} [Zero M] (r : List M) (k : ℕ) :
    (r ++ [0]).getD k 0 = r.getD k 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
  split_ifs with h
  · rfl
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt h)]
    rcases (Nat.le_of_not_lt h).eq_or_lt with h' | h'
    · simp [← h']
    · rw [List.getElem?_eq_none (by simp; omega)]

theorem getD_binomRow (n k : ℕ) : (binomRow n).getD k 0 = n.choose k := by
  induction n generalizing k with
  | zero => cases k <;> simp [binomRow]
  | succ n ih =>
    rw [binomRow, getD_zipWith_add' (by simp), getD_append_zero]
    cases k with
    | zero => rw [List.getD_cons_zero, ih, zero_add, Nat.choose_zero_right, Nat.choose_zero_right]
    | succ k => rw [List.getD_cons_succ, ih, ih, Nat.choose_succ_succ]

/-! ### The coefficient formula (D.2) -/

/-- The weight `C(i,k) / C(m,k)` of (D.2). -/
def convW (m i k : ℕ) : ℚ := ((binomRow i).getD k 0 : ℚ) / ((binomRow m).getD k 0 : ℚ)

theorem convW_cast (m i k : ℕ) :
    ((convW m i k : ℚ) : ℝ) = (i.choose k : ℝ) / (m.choose k : ℝ) := by
  simp only [convW, getD_binomRow, Rat.cast_div, Rat.cast_natCast]

/-- The coefficient formula (D.2) on a list `a` of length `m + 1` with entries in `α` (numbers
or rows): entry `i` is `∑_{k ≤ i} C(i,k)/C(m,k) • a_k`. -/
def bconv {α : Type*} (add : α → α → α) (smul : ℚ → α → α) (zero : α) (a : List α) :
    List α :=
  (List.range a.length).map fun i =>
    ((List.range (i + 1)).map fun k => smul (convW (a.length - 1) i k) (a.getD k zero)).foldr
      add zero

theorem length_bconv {α : Type*} (add : α → α → α) (smul : ℚ → α → α) (zero : α)
    (a : List α) : (bconv add smul zero a).length = a.length := by
  simp [bconv]

theorem list_sum_map_range (n : ℕ) (g : ℕ → ℝ) :
    ((List.range n).map g).sum = ∑ i ∈ range n, g i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

section Transport

variable {α : Type*} {add : α → α → α} {smul : ℚ → α → α} {zero : α} {P : α → Prop}
  {f : α → ℝ}

theorem map_foldr (hz : P zero) (hP : ∀ a b, P a → P b → P (add a b))
    (hf : ∀ a b, P a → P b → f (add a b) = f a + f b) (hf0 : f zero = 0) :
    ∀ l : List α, (∀ x ∈ l, P x) → P (l.foldr add zero) ∧ f (l.foldr add zero) = (l.map f).sum
  | [], _ => ⟨hz, by simp [hf0]⟩
  | x :: l, h => by
    obtain ⟨h1, h2⟩ := map_foldr hz hP hf hf0 l (fun y hy => h y (List.mem_cons_of_mem x hy))
    refine ⟨hP _ _ (h x (by simp)) h1, ?_⟩
    rw [List.foldr_cons, hf _ _ (h x (by simp)) h1, h2, List.map_cons, List.sum_cons]

theorem forall_getD (hz : P zero) {a : List α} (ha : ∀ x ∈ a, P x) (k : ℕ) :
    P (a.getD k zero) := by
  rw [List.getD_eq_getElem?_getD]
  rcases lt_or_ge k a.length with hk | hk
  · rw [List.getElem?_eq_getElem hk]; exact ha _ (List.getElem_mem hk)
  · rw [List.getElem?_eq_none hk]; exact hz

/-- Transport of the coefficient formula along a map `f` respecting the operations on a class
`P` closed under them. -/
theorem map_bconv (hz : P zero) (hP : ∀ a b, P a → P b → P (add a b))
    (hs : ∀ c a, P a → P (smul c a)) (hf : ∀ a b, P a → P b → f (add a b) = f a + f b)
    (hfs : ∀ c a, P a → f (smul c a) = (c : ℝ) * f a) (hf0 : f zero = 0) (a : List α)
    (ha : ∀ x ∈ a, P x) :
    (∀ x ∈ bconv add smul zero a, P x) ∧
      (bconv add smul zero a).map f = (List.range a.length).map fun i =>
        ∑ k ∈ range (i + 1), (convW (a.length - 1) i k : ℝ) * f (a.getD k zero) := by
  have key : ∀ i, (∀ x ∈ (List.range (i + 1)).map fun k =>
      smul (convW (a.length - 1) i k) (a.getD k zero), P x) := by
    intro i x hx
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hx
    exact hs _ _ (forall_getD hz ha k)
  refine ⟨fun x hx => ?_, ?_⟩
  · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    exact (map_foldr hz hP hf hf0 _ (key i)).1
  · rw [bconv, List.map_map]
    refine List.map_congr_left fun i _ => ?_
    rw [Function.comp_apply, (map_foldr hz hP hf hf0 _ (key i)).2, List.map_map,
      ← list_sum_map_range]
    congr 1
    refine List.map_congr_left fun k _ => ?_
    rw [Function.comp_apply, hfs _ _ (forall_getD hz ha k)]

end Transport

/-- The Bernstein sum of the list `(i ↦ ∑_{k ≤ i} C(i,k)/C(m,k) a_k)` is `∑_k a_k x^k`. -/
theorem bev_conv_list (m : ℕ) (a : ℕ → ℝ) (x : ℝ) :
    bev ((List.range (m + 1)).map fun i =>
        ∑ k ∈ range (i + 1), (convW m i k : ℝ) * a k) x = ∑ k ∈ range (m + 1), a k * x ^ k := by
  rw [← bsum_conv m a x, bev, List.length_map, List.length_range, Nat.add_sub_cancel]
  refine bsum_congr (fun i hi => ?_) x
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
  simp only [Option.map_some, Option.getD_some, convW_cast]

/-! ### Rational and real coefficient lists -/

/-- `eval1` as a finite sum. -/
theorem eval1_eq_sum (r : List ℚ) (x : ℝ) :
    eval1 r x = ∑ l ∈ range r.length, ((r.getD l 0 : ℚ) : ℝ) * x ^ l := by
  induction r with
  | nil => simp
  | cons a r ih =>
    rw [eval1_cons, ih, List.length_cons, sum_range_succ', mul_sum]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one, pow_succ]
    rw [add_comm]
    congr 1
    refine sum_congr rfl fun l _ => ?_
    ring

/-- Padding a row with zeros to length `n`. -/
def padRow (n : ℕ) (r : List ℚ) : List ℚ := r ++ List.replicate (n - r.length) 0

theorem eval1_append_replicate (r : List ℚ) (j : ℕ) (x : ℝ) :
    eval1 (r ++ List.replicate j 0) x = eval1 r x := by
  induction r with
  | nil =>
    induction j with
    | zero => rfl
    | succ j ih =>
      simp only [List.nil_append] at ih ⊢
      rw [List.replicate_succ, eval1_cons, ih]; simp
  | cons a r ih => simp [ih]

theorem eval1_padRow (n : ℕ) (r : List ℚ) (x : ℝ) : eval1 (padRow n r) x = eval1 r x :=
  eval1_append_replicate r _ x

theorem length_padRow {n : ℕ} {r : List ℚ} (h : r.length ≤ n) : (padRow n r).length = n := by
  simp [padRow]; omega

/-- `eval1` of a list of length `m + 1` with the Bernstein form of (D.2). -/
theorem eval1_eq_sum' {r : List ℚ} {m : ℕ} (h : r.length = m + 1) (x : ℝ) :
    eval1 r x = ∑ k ∈ range (m + 1), ((r.getD k 0 : ℚ) : ℝ) * x ^ k := by
  rw [eval1_eq_sum, h]

/-- (D.2) in one variable with rational coefficients. -/
def bconvQ (a : List ℚ) : List ℚ := bconv (· + ·) (· * ·) 0 a

theorem length_bconvQ (a : List ℚ) : (bconvQ a).length = a.length := length_bconv _ _ _ a

/-- The Bernstein form (D.2) of a coefficient list represents the same polynomial. -/
theorem bev_bconvQ {a : List ℚ} {m : ℕ} (h : a.length = m + 1) (x : ℝ) :
    bev ((bconvQ a).map (fun q : ℚ => (q : ℝ))) x = eval1 a x := by
  obtain ⟨-, hm⟩ := map_bconv (P := fun _ => True) (f := fun q : ℚ => (q : ℝ))
    (add := (· + ·)) (smul := (· * ·)) (zero := 0) trivial (fun _ _ _ _ => trivial)
    (fun _ _ _ => trivial) (fun a b _ _ => Rat.cast_add a b) (fun c a _ => Rat.cast_mul c a)
    Rat.cast_zero a (fun _ _ => trivial)
  rw [bconvQ, hm, h, Nat.add_sub_cancel, bev_conv_list, eval1_eq_sum' h]

/-! ### Two variables -/

/-- Coefficientwise sum of two rows of equal length. -/
def addRowQ (r s : List ℚ) : List ℚ := List.zipWith (· + ·) r s

/-- Scalar multiple of a row. -/
def smulRowQ (c : ℚ) (r : List ℚ) : List ℚ := r.map (c * ·)

/-- The polynomial with at least one row (`[]` is replaced by `[[]]`, also the zero
polynomial). -/
def nonemptyRows : Poly2 → Poly2
  | [] => [[]]
  | r :: P => r :: P

/-- The common row length: the maximal length of a row, and at least `1`. -/
def width (P : Poly2) : ℕ := P.foldr (fun r a => max r.length a) 1

/-- The tensor Bernstein coefficients (D.2) of a polynomial on `[0, 1]²`: entry `[i][j]` is the
coefficient of `C(m,i) u^i (1-u)^(m-i) C(n,j) v^j (1-v)^(n-j)`. -/
def toBern (P : Poly2) : List (List ℚ) :=
  bconv addRowQ smulRowQ (List.replicate (width (nonemptyRows P)) 0)
    ((nonemptyRows P).map fun r => bconvQ (padRow (width (nonemptyRows P)) r))

/-- The tensor Bernstein sum with rational coefficient array `B` at `(u, v)`. -/
noncomputable def val2Q (B : List (List ℚ)) (u v : ℝ) : ℝ :=
  bev (B.map fun r => bev (r.map (fun q : ℚ => (q : ℝ))) v) u

theorem le_width {P : Poly2} {r : List ℚ} (h : r ∈ P) : r.length ≤ width P := by
  induction P with
  | nil => simp at h
  | cons s P ih =>
    rw [width, List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem one_le_width (P : Poly2) : 1 ≤ width P := by
  induction P with
  | nil => rfl
  | cons s P ih => rw [width, List.foldr_cons]; exact ih.trans (le_max_right _ _)

theorem evalR_nonemptyRows (P : Poly2) (u v : ℝ) :
    (nonemptyRows P).evalR u v = P.evalR u v := by
  cases P <;> simp [nonemptyRows]

theorem length_nonemptyRows_pos (P : Poly2) : 0 < (nonemptyRows P).length := by
  cases P <;> simp [nonemptyRows]

theorem evalR_eq_sum (P : Poly2) (u v : ℝ) :
    P.evalR u v = ∑ k ∈ range P.length, eval1 (P.getD k []) v * u ^ k := by
  induction P with
  | nil => simp
  | cons r P ih =>
    rw [Poly2.evalR_cons, ih, List.length_cons, sum_range_succ', mul_sum]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one, pow_succ]
    rw [add_comm]
    congr 1
    refine sum_congr rfl fun l _ => ?_
    ring

theorem getD_map_of_lt {α β : Type*} (g : α → β) {l : List α} {k : ℕ} (h : k < l.length)
    (d : β) (d' : α) : (l.map g).getD k d = g (l.getD k d') := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem h]
  rfl

theorem map_cast_zipWith (r s : List ℚ) :
    (List.zipWith (· + ·) r s).map (fun q : ℚ => (q : ℝ)) =
      List.zipWith (· + ·) (r.map (fun q : ℚ => (q : ℝ))) (s.map (fun q : ℚ => (q : ℝ))) := by
  induction r generalizing s with
  | nil => simp
  | cons a r ih => cases s <;> simp [ih]

/-- The row evaluation `r ↦ bev r v`. -/
theorem rowEval_add {r s : List ℚ} (h : r.length = s.length) (v : ℝ) :
    bev ((addRowQ r s).map (fun q : ℚ => (q : ℝ))) v =
      bev (r.map (fun q : ℚ => (q : ℝ))) v + bev (s.map (fun q : ℚ => (q : ℝ))) v := by
  rw [addRowQ, map_cast_zipWith, bev_zipWith_add (by simp [h])]

theorem rowEval_smul (c : ℚ) (r : List ℚ) (v : ℝ) :
    bev ((smulRowQ c r).map (fun q : ℚ => (q : ℝ))) v =
      (c : ℝ) * bev (r.map (fun q : ℚ => (q : ℝ))) v := by
  rw [← bev_map_mul, smulRowQ, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun q _ => ?_
  simp

theorem rowEval_zero (n : ℕ) (v : ℝ) :
    bev ((List.replicate n (0 : ℚ)).map (fun q : ℚ => (q : ℝ))) v = 0 := by
  have : (List.replicate n (0 : ℚ)).map (fun q : ℚ => (q : ℝ)) =
      ((List.replicate n (0 : ℚ)).map (fun q : ℚ => (q : ℝ))).map ((0 : ℝ) * ·) := by
    simp
  rw [this, bev_map_mul, zero_mul]

/-- The rows of `toBern P` have the common length `width`. -/
theorem toBern_shape (P : Poly2) :
    (toBern P).length = (nonemptyRows P).length ∧
      ∀ r ∈ toBern P, r.length = width (nonemptyRows P) := by
  set n := width (nonemptyRows P)
  have hrows : ∀ r ∈ (nonemptyRows P).map fun r => bconvQ (padRow n r), r.length = n := by
    intro r hr
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
    rw [length_bconvQ, length_padRow (le_width hs)]
  refine ⟨by simp [toBern, length_bconv], ?_⟩
  obtain ⟨h1, -⟩ := map_bconv (P := fun r : List ℚ => r.length = n) (f := fun _ => (0 : ℝ))
    (add := addRowQ) (smul := smulRowQ) (zero := List.replicate n 0) (by simp)
    (fun a b ha hb => by simp [addRowQ, ha, hb]) (fun c a ha => by simp [smulRowQ, ha])
    (fun _ _ _ _ => by simp) (fun _ _ _ => by simp) rfl _ hrows
  exact h1

/-- **(D.2) in two variables**: the tensor Bernstein sum of `toBern P` is `P`. -/
theorem val2Q_toBern (P : Poly2) (u v : ℝ) : val2Q (toBern P) u v = P.evalR u v := by
  set n := width (nonemptyRows P) with hn
  set Q := nonemptyRows P
  set rowsV := Q.map fun r => bconvQ (padRow n r) with hrowsV
  have hrows : ∀ r ∈ rowsV, r.length = n := by
    intro r hr
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
    rw [length_bconvQ, length_padRow (le_width hs)]
  obtain ⟨-, hmap⟩ := map_bconv (P := fun r : List ℚ => r.length = n)
    (f := fun r => bev (r.map (fun q : ℚ => (q : ℝ))) v)
    (add := addRowQ) (smul := smulRowQ) (zero := List.replicate n 0) (by simp)
    (fun a b ha hb => by simp [addRowQ, ha, hb]) (fun c a ha => by simp [smulRowQ, ha])
    (fun a b ha hb => rowEval_add (ha.trans hb.symm) v) (fun c a _ => rowEval_smul c a v)
    (rowEval_zero n v) rowsV hrows
  obtain ⟨m, hm⟩ : ∃ m, rowsV.length = m + 1 :=
    ⟨Q.length - 1, by
      have hpos : 0 < Q.length := length_nonemptyRows_pos P
      rw [hrowsV, List.length_map]; omega⟩
  have hQ : Q.length = m + 1 := by rw [← hm, hrowsV, List.length_map]
  rw [val2Q, toBern, ← hrowsV, hmap, hm, Nat.add_sub_cancel, bev_conv_list,
    ← evalR_nonemptyRows, evalR_eq_sum, hQ]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k < Q.length := by rw [hQ]; exact mem_range.mp hk
  have h1 : 1 ≤ n := one_le_width _
  have hr : (Q.getD k []).length ≤ n := le_width (by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk']
    exact List.getElem_mem hk')
  rw [hrowsV, getD_map_of_lt _ hk' _ [],
    bev_bconvQ (m := n - 1) (by rw [length_padRow hr]; omega),
    eval1_padRow]

end Dockery.Internal.CertA
