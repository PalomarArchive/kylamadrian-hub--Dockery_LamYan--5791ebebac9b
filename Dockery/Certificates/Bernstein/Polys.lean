/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Certificates.Bernstein.Poly2
public import Dockery.Certificates.Bernstein.Chebyshev

/-!
# The four polynomials of Appendix D as rational polynomial terms

We build the correction `p` of (4.5.8), its `u`-derivative, and the four left sides of
(4.6.1) as terms of `Dockery.Internal.CertA.Poly2` (rational polynomials in `u`, `v`), using
only ring operations (the Chebyshev polynomials through their three-term recurrences), and
prove that each evaluates to the corresponding real expression of
`Dockery.Certificates.Bernstein.Defs`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*
  (version of 21 December 2026), §4.5, (4.5.8), and Appendix D, (D.1), Table D.1.
-/

public section

namespace Dockery.Internal.CertB

open Dockery.Internal.CertA

/-- `q = 199/10` as a rational number. -/
@[expose] def qQ : ℚ := 199 / 10

/-- The polynomial `2u - 1`. -/
@[expose] def xU : Poly2 := (Poly2.U.smul 2).sub (Poly2.const 1)

/-- The polynomial `2v - 1`. -/
@[expose] def xV : Poly2 := (Poly2.V.smul 2).sub (Poly2.const 1)

/-- `(T_n(x), T_{n+1}(x))` by the three-term recurrence. -/
@[expose] def tPair (x : Poly2) : ℕ → Poly2 × Poly2
  | 0 => (Poly2.const 1, x)
  | n + 1 => match tPair x n with
    | (a, b) => (b, ((x.smul 2).mul b).sub a)

/-- `(U_n(x), U_{n+1}(x))` by the three-term recurrence. -/
@[expose] def uPair (x : Poly2) : ℕ → Poly2 × Poly2
  | 0 => (Poly2.const 1, x.smul 2)
  | n + 1 => match uPair x n with
    | (a, b) => (b, ((x.smul 2).mul b).sub a)

/-- `T_n'(x) = n U_{n-1}(x)`. -/
@[expose] def tDer (x : Poly2) : ℕ → Poly2
  | 0 => []
  | n + 1 => (uPair x n).1.smul (n + 1)

/-- Sum of a list of polynomials, indexed by a list. -/
@[expose] def sumP {α : Type} (L : List α) (f : α → Poly2) : Poly2 :=
  L.foldr (fun a acc => (f a).add acc) []

/-- The correction `p` of (4.5.8). -/
@[expose] def pP : Poly2 :=
  (sumP (List.finRange 13) fun j => sumP (List.finRange 3) fun l =>
    (((tPair xU j).1.mul (tPair xV l).1).smul (cTab j l : ℚ))).smul (1 / 10 ^ 6)

/-- `∂_u p = 10⁻⁶ ∑ c_{jl} 2 T_j'(2u - 1) T_l(2v - 1)`. -/
@[expose] def dpP : Poly2 :=
  (sumP (List.finRange 13) fun j => sumP (List.finRange 3) fun l =>
    ((((tDer xU j).smul 2).mul (tPair xV l).1).smul (cTab j l : ℚ))).smul (1 / 10 ^ 6)

/-- `D = 2 + q(2 - v)`. -/
@[expose] def dP : Poly2 := (Poly2.const 2).add (((Poly2.const 2).sub Poly2.V).smul qQ)

/-- `D χ = u q (2 - v)`. -/
@[expose] def dChiP : Poly2 := (Poly2.U.mul ((Poly2.const 2).sub Poly2.V)).smul qQ

/-- `D (1 - χ) = D - u q (2 - v)`. -/
@[expose] def d1ChiP : Poly2 := dP.sub dChiP

/-- `D κ = D - (v/2) D(1 - χ)`. -/
@[expose] def dKappaP : Poly2 := dP.sub ((Poly2.V.smul (1 / 2)).mul d1ChiP)

/-- `A_max = (q/2)(2 - v)(1 - u)`. -/
@[expose] def aMaxP : Poly2 :=
  (((Poly2.const 2).sub Poly2.V).mul ((Poly2.const 1).sub Poly2.U)).smul (qQ / 2)

/-- `D² F_*` (Appendix D). -/
@[expose] def e1P : Poly2 :=
  (dKappaP.mul (dKappaP.sub (dChiP.mul pP))).add
    (aMaxP.mul ((dKappaP.mul ((((dP.sub (dChiP.smul 3)).mul pP)).add
        ((Poly2.U.mul d1ChiP).mul dpP))).sub
      ((((Poly2.V.smul (1 / 2)).mul dChiP).mul d1ChiP).mul (((Poly2.const 1).add pP).pow 2))))

/-- `D(κ - χ p)` (Appendix D). -/
@[expose] def e2P : Poly2 := dKappaP.sub (dChiP.mul pP)

/-- `D(κ + p A_max)` (Appendix D). -/
@[expose] def e3P : Poly2 := dKappaP.add ((dP.mul pP).mul aMaxP)

/-- `D(1 + p(1 - χ)A_max)` (Appendix D). -/
@[expose] def e4P : Poly2 := dP.add ((pP.mul d1ChiP).mul aMaxP)

/-! ### Evaluation -/

theorem evalR_sumP {α : Type} (L : List α) (f : α → Poly2) (u v : ℝ) :
    (sumP L f).evalR u v = (L.map fun a => (f a).evalR u v).sum := by
  induction L with
  | nil => simp [sumP]
  | cons a L ih => simp only [sumP, List.foldr_cons, Poly2.evalR_add, List.map_cons,
      List.sum_cons] at ih ⊢; rw [ih]

theorem evalR_tPair (x : Poly2) (u v : ℝ) (n : ℕ) :
    (tPair x n).1.evalR u v = chebT n (x.evalR u v) ∧
      (tPair x n).2.evalR u v = chebT (n + 1) (x.evalR u v) := by
  induction n with
  | zero => simp [tPair, chebT_zero, chebT_one]
  | succ n ih =>
    rcases h : tPair x n with ⟨a, b⟩
    rw [h] at ih
    simp only [tPair, h, Poly2.evalR_sub, Poly2.evalR_mul, Poly2.evalR_smul]
    refine ⟨ih.2, ?_⟩
    rw [ih.1, ih.2, chebT_add_two]
    push_cast; ring

theorem evalR_uPair (x : Poly2) (u v : ℝ) (n : ℕ) :
    (uPair x n).1.evalR u v = chebU n (x.evalR u v) ∧
      (uPair x n).2.evalR u v = chebU (n + 1) (x.evalR u v) := by
  induction n with
  | zero => simp [uPair, chebU_zero, chebU_one]
  | succ n ih =>
    rcases h : uPair x n with ⟨a, b⟩
    rw [h] at ih
    simp only [uPair, h, Poly2.evalR_sub, Poly2.evalR_mul, Poly2.evalR_smul]
    refine ⟨ih.2, ?_⟩
    rw [ih.1, ih.2, chebU_add_two]
    push_cast; ring

theorem evalR_tDer (x : Poly2) (u v : ℝ) (n : ℕ) :
    (tDer x n).evalR u v = chebT' n (x.evalR u v) := by
  cases n with
  | zero => simp [tDer, chebT'_zero]
  | succ n =>
    simp only [tDer, Poly2.evalR_smul, (evalR_uPair x u v n).1, chebT'_succ]
    push_cast; ring

theorem evalR_xU (u v : ℝ) : xU.evalR u v = 2 * u - 1 := by
  simp only [xU, Poly2.evalR_sub, Poly2.evalR_smul, Poly2.evalR_const, Poly2.evalR_U]
  push_cast; ring

theorem evalR_xV (u v : ℝ) : xV.evalR u v = 2 * v - 1 := by
  simp only [xV, Poly2.evalR_sub, Poly2.evalR_smul, Poly2.evalR_const, Poly2.evalR_V]
  push_cast; ring

theorem evalR_pP (u v : ℝ) : pP.evalR u v = pCorr u v := by
  simp only [pP, pCorr, Poly2.evalR_smul, evalR_sumP, Poly2.evalR_mul,
    (evalR_tPair _ u v _).1, evalR_xU, evalR_xV, Fin.sum_univ_def]
  push_cast
  ring_nf

theorem evalR_dpP (u v : ℝ) : dpP.evalR u v = dpCorr u v := by
  simp only [dpP, dpCorr, Poly2.evalR_smul, evalR_sumP, Poly2.evalR_mul, evalR_tDer,
    (evalR_tPair _ u v _).1, evalR_xU, evalR_xV, Fin.sum_univ_def]
  push_cast
  ring_nf

theorem evalR_dP (u v : ℝ) : dP.evalR u v = dD v := by
  simp only [dP, dD, qQ, q, Poly2.evalR_add, Poly2.evalR_sub, Poly2.evalR_smul,
    Poly2.evalR_const, Poly2.evalR_V]
  push_cast; ring

theorem evalR_dChiP (u v : ℝ) : dChiP.evalR u v = eDchi u v := by
  simp only [dChiP, eDchi, qQ, q, Poly2.evalR_sub, Poly2.evalR_mul, Poly2.evalR_smul,
    Poly2.evalR_const, Poly2.evalR_U, Poly2.evalR_V]
  push_cast; ring

theorem evalR_d1ChiP (u v : ℝ) : d1ChiP.evalR u v = eD1chi u v := by
  simp only [d1ChiP, eD1chi, Poly2.evalR_sub, evalR_dP, evalR_dChiP]

theorem evalR_dKappaP (u v : ℝ) : dKappaP.evalR u v = eDkappa u v := by
  simp only [dKappaP, eDkappa, evalR_dP, evalR_d1ChiP, Poly2.evalR_sub, Poly2.evalR_mul,
    Poly2.evalR_smul, Poly2.evalR_V]
  push_cast; ring

theorem evalR_aMaxP (u v : ℝ) : aMaxP.evalR u v = eAmax u v := by
  simp only [aMaxP, eAmax, qQ, q, Poly2.evalR_sub, Poly2.evalR_mul, Poly2.evalR_smul,
    Poly2.evalR_const, Poly2.evalR_U, Poly2.evalR_V]
  push_cast; ring

theorem evalR_e1P (u v : ℝ) : e1P.evalR u v = e1 u v := by
  simp only [e1P, e1, Poly2.evalR_add, Poly2.evalR_sub, Poly2.evalR_mul, Poly2.evalR_smul,
    Poly2.evalR_pow, Poly2.evalR_const, Poly2.evalR_U, Poly2.evalR_V, evalR_pP, evalR_dpP,
    evalR_dP, evalR_dChiP, evalR_d1ChiP, evalR_dKappaP, evalR_aMaxP]
  push_cast; ring

theorem evalR_e2P (u v : ℝ) : e2P.evalR u v = e2 u v := by
  simp only [e2P, e2, Poly2.evalR_sub, Poly2.evalR_mul, evalR_pP, evalR_dChiP, evalR_dKappaP]

theorem evalR_e3P (u v : ℝ) : e3P.evalR u v = e3 u v := by
  simp only [e3P, e3, Poly2.evalR_add, Poly2.evalR_mul, evalR_pP, evalR_dP, evalR_dKappaP,
    evalR_aMaxP]

theorem evalR_e4P (u v : ℝ) : e4P.evalR u v = e4 u v := by
  simp only [e4P, e4, Poly2.evalR_add, Poly2.evalR_mul, evalR_pP, evalR_dP, evalR_d1ChiP,
    evalR_aMaxP]

end Dockery.Internal.CertB
