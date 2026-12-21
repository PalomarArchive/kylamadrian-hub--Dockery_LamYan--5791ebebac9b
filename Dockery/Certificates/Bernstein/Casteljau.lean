/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Certificates.Bernstein.Basis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# De Casteljau subdivision at the midpoint

Appendix D obtains the Bernstein coefficients on a half interval by de Casteljau subdivision at
the midpoint. To stay in integer arithmetic we use sums instead of averages: `midS` replaces a
list `b₀, …, b_m` by `b₀ + b₁, …, b_{m-1} + b_m`, and the left and right halves are

* `leftAux`: `2^m b₀ :: leftAux (midS b)` (the `i`-th entry is `2^(m-i)` times the first entry of
  the `i`-th sum level),
* `rightAux`: `rightAux (midS b) ++ [2^m b_m]`,

so both are `2^m` times the usual de Casteljau coefficients. The operations are generic in the
coefficient type (numbers, or rows of a two-variable array), with a transport lemma
`map_leftAux`/`map_rightAux` along any map that respects the operations on a closed class.

Main statements (real coefficients): `bev_leftR`, `bev_rightR`:
`bev (left b) x = 2^m bev b (x/2)` and `bev (right b) x = 2^m bev b ((1+x)/2)` for `x` real.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, Appendix D (de Casteljau subdivision at the midpoint).
-/

@[expose] public section

namespace Dockery.Internal.CertA

variable {α β : Type*}

/-- Pairwise sums of neighbours: `[b₀ + b₁, b₁ + b₂, …]`. -/
def midS (add : α → α → α) : List α → List α
  | a :: b :: t => add a b :: midS add (b :: t)
  | _ => []

/-- The left half of de Casteljau's midpoint subdivision, scaled by `2^m` (`m + 1 = k` the
length): the `i`-th entry is `2^(m-i)` times the head of the `i`-th sum level. -/
def leftAux (add : α → α → α) (sc : ℕ → α → α) : ℕ → List α → List α
  | 0, _ => []
  | _ + 1, [] => []
  | k + 1, a :: t => sc t.length a :: leftAux add sc k (midS add (a :: t))

/-- The right half of de Casteljau's midpoint subdivision, scaled by `2^m`. -/
def rightAux (add : α → α → α) (sc : ℕ → α → α) : ℕ → List α → List α
  | 0, _ => []
  | _ + 1, [] => []
  | k + 1, a :: t =>
    rightAux add sc k (midS add (a :: t)) ++ [sc t.length (t.getLastD a)]

section Generic

variable (add : α → α → α) (sc : ℕ → α → α)

theorem midS_eq_zipWith (l : List α) : midS add l = List.zipWith add l.dropLast l.tail := by
  match l with
  | [] => rfl
  | [_] => rfl
  | a :: b :: t =>
    rw [midS, midS_eq_zipWith (b :: t)]
    simp

theorem length_midS (l : List α) : (midS add l).length = l.length - 1 := by
  rw [midS_eq_zipWith]; simp

theorem midS_dropLast (l : List α) : (midS add l).dropLast = midS add l.dropLast := by
  match l with
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | a :: b :: c :: t =>
    change add a b :: (midS add (b :: c :: t)).dropLast =
      add a b :: midS add (b :: c :: t).dropLast
    rw [midS_dropLast (b :: c :: t)]

theorem midS_tail (l : List α) : (midS add l).tail = midS add l.tail := by
  match l with
  | [] => rfl
  | [_] => rfl
  | _ :: b :: t => rw [midS]; rfl

theorem length_leftAux (k : ℕ) (l : List α) (h : l.length = k) :
    (leftAux add sc k l).length = k := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    match l with
    | a :: t =>
      rw [leftAux, List.length_cons, ih _ (by rw [length_midS]; simpa using h)]

theorem length_rightAux (k : ℕ) (l : List α) (h : l.length = k) :
    (rightAux add sc k l).length = k := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    match l with
    | a :: t =>
      rw [rightAux, List.length_append, ih _ (by rw [length_midS]; simpa using h)]
      rfl

theorem getLastD_mem_cons (a : α) (t : List α) : t.getLastD a ∈ a :: t := by
  induction t generalizing a with
  | nil => simp
  | cons b t ih => rw [List.getLastD_cons]; exact List.mem_cons_of_mem a (ih b)

variable {add sc} {P : α → Prop}

theorem forall_midS (hP : ∀ a b, P a → P b → P (add a b)) :
    ∀ l : List α, (∀ a ∈ l, P a) → ∀ a ∈ midS add l, P a
  | [], _ => by simp [midS]
  | [_], _ => by simp [midS]
  | a :: b :: t, h => by
    intro x hx
    rw [midS, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hP a b (h a (by simp)) (h b (by simp))
    · exact forall_midS hP (b :: t) (fun y hy => h y (List.mem_cons_of_mem a hy)) x hx

theorem forall_leftAux (hP : ∀ a b, P a → P b → P (add a b)) (hs : ∀ k a, P a → P (sc k a))
    (k : ℕ) (l : List α) (h : ∀ a ∈ l, P a) : ∀ a ∈ leftAux add sc k l, P a := by
  induction k generalizing l with
  | zero => simp [leftAux]
  | succ k ih =>
    match l with
    | [] => simp [leftAux]
    | a :: t =>
      intro x hx
      rw [leftAux, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hs _ _ (h a (by simp))
      · exact ih _ (forall_midS hP _ h) x hx

theorem forall_rightAux (hP : ∀ a b, P a → P b → P (add a b)) (hs : ∀ k a, P a → P (sc k a))
    (k : ℕ) (l : List α) (h : ∀ a ∈ l, P a) : ∀ a ∈ rightAux add sc k l, P a := by
  induction k generalizing l with
  | zero => simp [rightAux]
  | succ k ih =>
    match l with
    | [] => simp [rightAux]
    | a :: t =>
      intro x hx
      rw [rightAux, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact ih _ (forall_midS hP _ h) x hx
      · exact hs _ _ (h _ (getLastD_mem_cons a t))

variable {add' : β → β → β} {sc' : ℕ → β → β} {f : α → β}

theorem map_midS (hP : ∀ a b, P a → P b → P (add a b))
    (hf : ∀ a b, P a → P b → f (add a b) = add' (f a) (f b)) :
    ∀ l : List α, (∀ a ∈ l, P a) → (midS add l).map f = midS add' (l.map f)
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: t, h => by
    have ih := map_midS hP hf (b :: t) (fun y hy => h y (List.mem_cons_of_mem a hy))
    simp only [List.map_cons] at ih ⊢
    rw [midS, midS, List.map_cons, ih, hf a b (h a (by simp)) (h b (by simp))]

theorem map_leftAux (hP : ∀ a b, P a → P b → P (add a b))
    (hf : ∀ a b, P a → P b → f (add a b) = add' (f a) (f b))
    (hs : ∀ k a, P a → f (sc k a) = sc' k (f a)) (k : ℕ) (l : List α) (h : ∀ a ∈ l, P a) :
    (leftAux add sc k l).map f = leftAux add' sc' k (l.map f) := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    match l with
    | [] => rfl
    | a :: t =>
      have hm := map_midS hP hf _ h
      simp only [List.map_cons] at hm ⊢
      rw [leftAux, leftAux, List.map_cons, List.length_map, ih _ (forall_midS hP _ h), hm,
        hs _ _ (h a (by simp))]

theorem map_rightAux (hP : ∀ a b, P a → P b → P (add a b))
    (hf : ∀ a b, P a → P b → f (add a b) = add' (f a) (f b))
    (hs : ∀ k a, P a → f (sc k a) = sc' k (f a)) (k : ℕ) (l : List α) (h : ∀ a ∈ l, P a) :
    (rightAux add sc k l).map f = rightAux add' sc' k (l.map f) := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    match l with
    | [] => rfl
    | a :: t =>
      have hl : P (t.getLastD a) := h _ (getLastD_mem_cons a t)
      have hm := map_midS hP hf _ h
      simp only [List.map_cons] at hm ⊢
      rw [rightAux, rightAux, List.map_append, List.length_map, ih _ (forall_midS hP _ h), hm,
        List.map_cons, List.map_nil, hs _ _ hl, List.getLastD_eq_getLast?,
        List.getLastD_eq_getLast?, List.getLast?_map]
      cases t.getLast? <;> rfl

end Generic

/-! ### Real coefficients -/

/-- The scaling `2^k a` on real numbers. -/
noncomputable abbrev scR (k : ℕ) (a : ℝ) : ℝ := 2 ^ k * a

/-- Left half on real coefficient lists. -/
noncomputable abbrev leftR (k : ℕ) (l : List ℝ) : List ℝ := leftAux (· + ·) scR k l

/-- Right half on real coefficient lists. -/
noncomputable abbrev rightR (k : ℕ) (l : List ℝ) : List ℝ := rightAux (· + ·) scR k l

theorem bev_midS {l : List ℝ} (x : ℝ) :
    bev (midS (· + ·) l) x = bev l.dropLast x + bev l.tail x := by
  rw [midS_eq_zipWith, bev_zipWith_add (by simp)]

theorem leftR_dropLast (k : ℕ) (l : List ℝ) (h : l.length = k + 1) :
    (leftR (k + 1) l).dropLast = (leftR k l.dropLast).map (2 * ·) := by
  induction k generalizing l with
  | zero =>
    match l with
    | [_] => rfl
  | succ k ih =>
    match l with
    | a :: b :: t =>
      have hm : (midS (· + ·) (a :: b :: t)).length = k + 1 := by
        rw [length_midS]; simpa using h
      have hne : leftR (k + 1) (midS (· + ·) (a :: b :: t)) ≠ [] := by
        rw [← List.length_pos_iff, length_leftAux _ _ _ _ hm]; omega
      simp only [leftR] at hne ih ⊢
      rw [leftAux, List.dropLast_cons_of_ne_nil hne, ih _ hm, midS_dropLast,
        List.dropLast_cons_of_ne_nil (by simp), leftAux, List.map_cons]
      simp only [List.length_cons, List.length_dropLast] at h ⊢
      congr 1
      simp only [scR, Nat.add_sub_cancel, pow_succ]
      ring

theorem rightR_tail (k : ℕ) (l : List ℝ) (h : l.length = k + 1) :
    (rightR (k + 1) l).tail = (rightR k l.tail).map (2 * ·) := by
  induction k generalizing l with
  | zero =>
    match l with
    | [_] => rfl
  | succ k ih =>
    match l with
    | a :: b :: t =>
      have hm : (midS (· + ·) (a :: b :: t)).length = k + 1 := by
        rw [length_midS]; simpa using h
      have hne : rightR (k + 1) (midS (· + ·) (a :: b :: t)) ≠ [] := by
        rw [← List.length_pos_iff, length_rightAux _ _ _ _ hm]; omega
      simp only [rightR] at hne ih ⊢
      rw [rightAux, List.tail_append_of_ne_nil hne, ih _ hm, midS_tail, List.tail_cons,
        rightAux, List.map_append, List.map_cons, List.map_nil]
      simp only [List.length_cons] at h ⊢
      congr 2
      rw [List.getLastD_cons]
      simp only [scR, pow_succ]
      ring

/-- Left half: `bev (leftR (m+1) b) x = 2^m bev b (x/2)` for `b` of length `m + 1`. -/
theorem bev_leftR (k : ℕ) (l : List ℝ) (h : l.length = k + 1) (x : ℝ) :
    bev (leftR (k + 1) l) x = 2 ^ k * bev l (x / 2) := by
  induction k generalizing l with
  | zero =>
    match l with
    | [a] => simp [leftR, leftAux, bev_singleton, scR]
  | succ k ih =>
    match l with
    | a :: b :: t =>
      have hl2 : 2 ≤ (leftR (k + 1 + 1) (a :: b :: t)).length := by
        rw [length_leftAux _ _ _ _ h]; omega
      have hm : (midS (· + ·) (a :: b :: t)).length = k + 1 := by
        rw [length_midS]; simpa using h
      have hd : (a :: b :: t).dropLast.length = k + 1 := by simpa using h
      rw [bev_eq_dropLast_tail hl2, leftR_dropLast _ _ h, bev_map_mul, ih _ hd]
      have ht : (leftR (k + 1 + 1) (a :: b :: t)).tail =
          leftR (k + 1) (midS (· + ·) (a :: b :: t)) := by
        rw [leftR, leftAux]; rfl
      rw [ht, ih _ hm, bev_midS, bev_eq_dropLast_tail (l := a :: b :: t) (by simp)]
      ring

/-- Right half: `bev (rightR (m+1) b) x = 2^m bev b ((1+x)/2)` for `b` of length `m + 1`. -/
theorem bev_rightR (k : ℕ) (l : List ℝ) (h : l.length = k + 1) (x : ℝ) :
    bev (rightR (k + 1) l) x = 2 ^ k * bev l ((1 + x) / 2) := by
  induction k generalizing l with
  | zero =>
    match l with
    | [a] => simp [rightR, rightAux, bev_singleton, scR]
  | succ k ih =>
    match l with
    | a :: b :: t =>
      have hl2 : 2 ≤ (rightR (k + 1 + 1) (a :: b :: t)).length := by
        rw [length_rightAux _ _ _ _ h]; omega
      have hm : (midS (· + ·) (a :: b :: t)).length = k + 1 := by
        rw [length_midS]; simpa using h
      have ht : (a :: b :: t).tail.length = k + 1 := by simpa using h
      rw [bev_eq_dropLast_tail hl2, rightR_tail _ _ h, bev_map_mul, ih _ ht]
      have hd : (rightR (k + 1 + 1) (a :: b :: t)).dropLast =
          rightR (k + 1) (midS (· + ·) (a :: b :: t)) := by
        rw [rightR, rightAux, List.dropLast_concat]
      rw [hd, ih _ hm, bev_midS, bev_eq_dropLast_tail (l := a :: b :: t) (by simp)]
      ring

end Dockery.Internal.CertA
