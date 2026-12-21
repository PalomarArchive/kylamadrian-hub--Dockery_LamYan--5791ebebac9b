/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Polynomials in two variables with rational coefficients

A kernel-computable representation of the polynomials of Lemma 4.6.1: `Poly2 = List (List ℚ)`,
entry `[k][l]` the coefficient of `u^k v^l`. Rows may have different lengths (missing entries
are `0`). The operations `const`, `U`, `V`, `add`, `mul`, `neg`, `sub`, `smul`, `pow` are
computed on coefficient lists, and the `@[simp]` lemmas `evalR_*` say that `Poly2.evalR`
(evaluation at real `u, v`) is a ring homomorphism, so that an expression built from these
operations can be identified with its real value by `simp` and `ring`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, Lemma 4.6.1 and Appendix D, (D.1).
-/

@[expose] public section

namespace Dockery.Internal.CertA

/-- Polynomials in `u, v` with rational coefficients: entry `[k][l]` is the coefficient of
`u^k v^l` (rows may have different lengths; missing entries are `0`). -/
abbrev Poly2 : Type := List (List ℚ)

/-! ### One variable -/

/-- Evaluation of a coefficient list `[a₀, a₁, …]` at `x` (Horner form `a₀ + x (a₁ + …)`). -/
noncomputable def eval1 : List ℚ → ℝ → ℝ
  | [], _ => 0
  | a :: r, x => (a : ℝ) + x * eval1 r x

/-- Coefficientwise sum of two coefficient lists (the shorter one padded with zeros). -/
def addRow : List ℚ → List ℚ → List ℚ
  | [], s => s
  | r@(_ :: _), [] => r
  | a :: r, b :: s => (a + b) :: addRow r s

/-- Multiplication of a coefficient list by a scalar. -/
def smulRow (c : ℚ) (r : List ℚ) : List ℚ := r.map (c * ·)

/-- Product of two coefficient lists. -/
def mulRow : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | a :: r, s => addRow (smulRow a s) (0 :: mulRow r s)

@[simp] theorem eval1_nil (x : ℝ) : eval1 [] x = 0 := rfl

@[simp] theorem eval1_cons (a : ℚ) (r : List ℚ) (x : ℝ) :
    eval1 (a :: r) x = a + x * eval1 r x := rfl

theorem eval1_addRow (r s : List ℚ) (x : ℝ) :
    eval1 (addRow r s) x = eval1 r x + eval1 s x := by
  induction r generalizing s with
  | nil => simp [addRow]
  | cons a r ih =>
    cases s with
    | nil => simp [addRow]
    | cons b s => simp only [addRow, eval1_cons, ih]; push_cast; ring

theorem eval1_smulRow (c : ℚ) (r : List ℚ) (x : ℝ) :
    eval1 (smulRow c r) x = c * eval1 r x := by
  induction r with
  | nil => simp [smulRow]
  | cons a r ih =>
    simp only [smulRow, List.map_cons, eval1_cons] at ih ⊢
    rw [ih]; push_cast; ring

theorem eval1_mulRow (r s : List ℚ) (x : ℝ) :
    eval1 (mulRow r s) x = eval1 r x * eval1 s x := by
  induction r with
  | nil => simp [mulRow]
  | cons a r ih =>
    simp only [mulRow, eval1_addRow, eval1_smulRow, eval1_cons, ih]
    push_cast; ring

/-! ### Two variables -/

namespace Poly2

/-- Evaluation at real `u, v`: `∑_k u^k ∑_l a_{kl} v^l` (Horner form in `u`). -/
noncomputable def evalR : Poly2 → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | r :: P, u, v => eval1 r v + u * evalR P u v

@[simp] theorem evalR_nil (u v : ℝ) : evalR [] u v = 0 := rfl

@[simp] theorem evalR_cons (r : List ℚ) (P : Poly2) (u v : ℝ) :
    evalR (r :: P) u v = eval1 r v + u * evalR P u v := rfl

/-- The constant polynomial `c`. -/
def const (c : ℚ) : Poly2 := [[c]]

/-- The polynomial `u`. -/
def U : Poly2 := [[], [1]]

/-- The polynomial `v`. -/
def V : Poly2 := [[0, 1]]

/-- Sum of two polynomials. -/
def add : Poly2 → Poly2 → Poly2
  | [], Q => Q
  | P@(_ :: _), [] => P
  | r :: P, s :: Q => addRow r s :: add P Q

/-- Scalar multiple `c P`. -/
def smul (c : ℚ) (P : Poly2) : Poly2 := P.map (smulRow c)

/-- Negation. -/
def neg (P : Poly2) : Poly2 := smul (-1) P

/-- Difference. -/
def sub (P Q : Poly2) : Poly2 := add P (neg Q)

/-- Product of two polynomials. -/
def mul : Poly2 → Poly2 → Poly2
  | [], _ => []
  | r :: P, Q => add (Q.map (mulRow r)) ([] :: mul P Q)

/-- Power `P ^ n`. -/
def pow (P : Poly2) : ℕ → Poly2
  | 0 => const 1
  | n + 1 => mul (pow P n) P

@[simp] theorem evalR_const (c : ℚ) (u v : ℝ) : (const c).evalR u v = (c : ℝ) := by
  simp [const]

@[simp] theorem evalR_U (u v : ℝ) : U.evalR u v = u := by
  simp [U]

@[simp] theorem evalR_V (u v : ℝ) : V.evalR u v = v := by
  simp [V]

@[simp] theorem evalR_add (P Q : Poly2) (u v : ℝ) :
    (P.add Q).evalR u v = P.evalR u v + Q.evalR u v := by
  induction P generalizing Q with
  | nil => simp [add]
  | cons r P ih =>
    cases Q with
    | nil => simp [add]
    | cons s Q => simp only [add, evalR_cons, eval1_addRow, ih]; ring

@[simp] theorem evalR_smul (c : ℚ) (P : Poly2) (u v : ℝ) :
    (P.smul c).evalR u v = (c : ℝ) * P.evalR u v := by
  induction P with
  | nil => simp [smul]
  | cons r P ih =>
    simp only [smul, List.map_cons, evalR_cons, eval1_smulRow] at ih ⊢
    rw [ih]; ring

@[simp] theorem evalR_neg (P : Poly2) (u v : ℝ) : P.neg.evalR u v = -P.evalR u v := by
  simp [neg]

@[simp] theorem evalR_sub (P Q : Poly2) (u v : ℝ) :
    (P.sub Q).evalR u v = P.evalR u v - Q.evalR u v := by
  simp [sub, sub_eq_add_neg]

theorem evalR_map_mulRow (r : List ℚ) (Q : Poly2) (u v : ℝ) :
    evalR (Q.map (mulRow r)) u v = eval1 r v * Q.evalR u v := by
  induction Q with
  | nil => simp
  | cons s Q ih => simp only [List.map_cons, evalR_cons, eval1_mulRow, ih]; ring

@[simp] theorem evalR_mul (P Q : Poly2) (u v : ℝ) :
    (P.mul Q).evalR u v = P.evalR u v * Q.evalR u v := by
  induction P with
  | nil => simp [mul]
  | cons r P ih =>
    simp only [mul, evalR_add, evalR_map_mulRow, evalR_cons, eval1_nil, ih]; ring

@[simp] theorem evalR_pow (P : Poly2) (n : ℕ) (u v : ℝ) :
    (P.pow n).evalR u v = P.evalR u v ^ n := by
  induction n with
  | zero => simp [pow]
  | succ n ih => simp [pow, ih, pow_succ]

end Poly2

end Dockery.Internal.CertA
