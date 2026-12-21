/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Fixed-point interval arithmetic for the kernel check of the computer step

An interval `⟨lo, hi⟩ : Iv` (natural numbers) stands for `[lo / 2³⁰, hi / 2³⁰] ⊆ [0, ∞)`;
`none : Option Iv` stands for "no information" (`Mem x none` holds for every `x`). Every operation
rounds outward to the grid `2⁻³⁰ ℕ`; a subtraction that might be negative, or a division by an
interval that is not positive, returns `none`. All operations are kernel-computable (natural
number arithmetic only, which the kernel evaluates with GMP).

Main results: `Mem` and the membership lemmas `mem_add`, `mem_sub`, `mem_adiff` (`|x - y|`),
`mem_mul`, `mem_div`, `mem_divNat`, `mem_sq`, `mem_frac`, `mem_hull`, `mem_zeroTo`, `mem_imax`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, Lemma 3.3.3 and
  Appendix B.
-/

@[expose] public section

namespace Dockery.Internal.P9K

/-- The scale `2³⁰`. -/
def S : ℕ := 1073741824

/-- Ceiling division. -/
def cdiv (a b : ℕ) : ℕ := (a + b - 1) / b

/-- An interval `[lo/S, hi/S]`. -/
structure Iv where
  /-- lower endpoint (scaled) -/
  lo : ℕ
  /-- upper endpoint (scaled) -/
  hi : ℕ

/-- Intervals with "no information" (`none`). -/
abbrev IvO := Option Iv

namespace IvO

/-- The point `a / b` (rounded outward), `b > 0`. -/
def frac (a b : ℕ) : IvO := some ⟨a * S / b, cdiv (a * S) b⟩

/-- The point `1`. -/
def one : IvO := some ⟨S, S⟩

/-- The point `a / S`. -/
def pt (a : ℕ) : IvO := some ⟨a, a⟩

/-- The natural number `k`. -/
def nat (k : ℕ) : IvO := some ⟨k * S, k * S⟩

/-- Sum. -/
def add : IvO → IvO → IvO
  | some I, some J => some ⟨I.lo + J.lo, I.hi + J.hi⟩
  | _, _ => none

/-- Difference, when it is certainly nonnegative. -/
def sub : IvO → IvO → IvO
  | some I, some J => if J.hi ≤ I.lo then some ⟨I.lo - J.hi, I.hi - J.lo⟩ else none
  | _, _ => none

/-- Absolute difference `|x - y|`. -/
def adiff : IvO → IvO → IvO
  | some I, some J =>
    if J.hi ≤ I.lo then some ⟨I.lo - J.hi, I.hi - J.lo⟩
    else if I.hi ≤ J.lo then some ⟨J.lo - I.hi, J.hi - I.lo⟩
    else some ⟨0, max (I.hi - J.lo) (J.hi - I.lo)⟩
  | _, _ => none

/-- Product. -/
def mul : IvO → IvO → IvO
  | some I, some J => some ⟨I.lo * J.lo / S, cdiv (I.hi * J.hi) S⟩
  | _, _ => none

/-- Quotient by a positive interval (`none` otherwise). -/
def div : IvO → IvO → IvO
  | some I, some J => if 0 < J.lo then some ⟨I.lo * S / J.hi, cdiv (I.hi * S) J.lo⟩ else none
  | _, _ => none

/-- Quotient by a positive natural number. -/
def divNat : IvO → ℕ → IvO
  | some I, k => if 0 < k then some ⟨I.lo / k, cdiv I.hi k⟩ else none
  | none, _ => none

/-- Square. -/
def sq (I : IvO) : IvO := mul I I

/-- The interval `[lo(A), hi(B)]`. -/
def hull : IvO → IvO → IvO
  | some a, some b => some ⟨a.lo, b.hi⟩
  | _, _ => none

/-- The interval `[0, hi(A)]`. -/
def zeroTo : IvO → IvO
  | some a => some ⟨0, a.hi⟩
  | none => none

/-- Maximum. -/
def imax : IvO → IvO → IvO
  | some a, some b => some ⟨max a.lo b.lo, max a.hi b.hi⟩
  | _, _ => none

end IvO

/-! ### Membership -/

/-- `x` lies in the interval (always true for `none`). -/
def Mem (x : ℝ) : IvO → Prop
  | some I => (I.lo : ℝ) / S ≤ x ∧ x ≤ (I.hi : ℝ) / S
  | none => True

theorem S_pos : (0 : ℝ) < S := by norm_num [S]

theorem natCast_div_le (a b : ℕ) : ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / b := Nat.cast_div_le

theorem le_natCast_cdiv (a b : ℕ) (hb : 0 < b) : (a : ℝ) / b ≤ (cdiv a b : ℝ) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_le_iff₀ hb']
  have h := Nat.lt_div_mul_add (a := a + b - 1) hb
  have h2 : a ≤ (a + b - 1) / b * b := by omega
  exact_mod_cast (show a ≤ cdiv a b * b from h2)

theorem cdiv_S_bound (m : ℕ) : (m : ℝ) / S / S ≤ (cdiv m S : ℝ) / S := by
  gcongr
  exact le_natCast_cdiv m S (by norm_num [S])

theorem div_S_bound (m : ℕ) : ((m / S : ℕ) : ℝ) / S ≤ (m : ℝ) / S / S := by
  gcongr
  exact natCast_div_le m S

theorem sub_le_natCast_sub (a b : ℕ) : (a : ℝ) - b ≤ ((a - b : ℕ) : ℝ) := by
  rcases le_total b a with h | h
  · rw [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, sub_nonpos]; exact_mod_cast h

theorem Mem.nonneg {x : ℝ} {I : Iv} (h : Mem x (some I)) : 0 ≤ x :=
  le_trans (by positivity) h.1

theorem Mem.congr {x y : ℝ} {I : IvO} (h : Mem x I) (e : x = y) : Mem y I := e ▸ h

theorem mem_none (x : ℝ) : Mem x none := trivial

open IvO

theorem mem_add {x y : ℝ} {I J : IvO} (hx : Mem x I) (hy : Mem y J) : Mem (x + y) (add I J) := by
  rcases I with _ | I <;> rcases J with _ | J <;> simp only [add, Mem] at hx hy ⊢
  push_cast
  constructor <;> [skip; skip] <;> rw [add_div] <;> linarith [hx.1, hx.2, hy.1, hy.2]

theorem mem_sub {x y : ℝ} {I J : IvO} (hx : Mem x I) (hy : Mem y J) : Mem (x - y) (sub I J) := by
  rcases I with _ | I <;> rcases J with _ | J <;> simp only [sub] <;> try trivial
  split_ifs with h
  · simp only [Mem] at hx hy ⊢
    have h' : J.lo ≤ I.hi := by
      have := hx.1.trans hx.2
      have := hy.1.trans hy.2
      have hS := S_pos
      have : (J.lo : ℝ) ≤ I.hi := by
        have e1 : (J.lo : ℝ) / S ≤ (I.hi : ℝ) / S := by
          have : (J.hi : ℝ) ≤ I.lo := by exact_mod_cast h
          have : (J.hi : ℝ) / S ≤ (I.lo : ℝ) / S := by gcongr
          linarith
        exact (div_le_div_iff_of_pos_right hS).1 e1
      exact_mod_cast this
    rw [Nat.cast_sub h, Nat.cast_sub h', sub_div, sub_div]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  · trivial

theorem mem_adiff {x y : ℝ} {I J : IvO} (hx : Mem x I) (hy : Mem y J) :
    Mem |x - y| (adiff I J) := by
  rcases I with _ | I <;> rcases J with _ | J <;> simp only [adiff] <;> try trivial
  simp only [Mem] at hx hy
  have hS := S_pos
  split_ifs with h1 h2
  · have hJ : (J.hi : ℝ) / S ≤ (I.lo : ℝ) / S := by
      have : (J.hi : ℝ) ≤ I.lo := by exact_mod_cast h1
      gcongr
    have hxy : 0 ≤ x - y := by linarith [hx.1, hy.2]
    have h' : J.lo ≤ I.hi := by
      have : (J.lo : ℝ) / S ≤ (I.hi : ℝ) / S := by linarith [hx.1, hx.2, hy.1, hy.2]
      exact_mod_cast (div_le_div_iff_of_pos_right hS).1 this
    simp only [Mem]
    rw [abs_of_nonneg hxy, Nat.cast_sub h1, Nat.cast_sub h', sub_div, sub_div]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  · have hI : (I.hi : ℝ) / S ≤ (J.lo : ℝ) / S := by
      have : (I.hi : ℝ) ≤ J.lo := by exact_mod_cast h2
      gcongr
    have hxy : x - y ≤ 0 := by linarith [hx.2, hy.1]
    have h' : I.lo ≤ J.hi := by
      have : (I.lo : ℝ) / S ≤ (J.hi : ℝ) / S := by linarith [hx.1, hx.2, hy.1, hy.2]
      exact_mod_cast (div_le_div_iff_of_pos_right hS).1 this
    simp only [Mem]
    rw [abs_of_nonpos hxy, Nat.cast_sub h2, Nat.cast_sub h', sub_div, sub_div]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  · simp only [Mem, Nat.cast_zero, zero_div, abs_nonneg, true_and]
    have e1 : ((I.hi - J.lo : ℕ) : ℝ) / S ≥ (I.hi : ℝ) / S - (J.lo : ℝ) / S := by
      rw [← sub_div]; gcongr; exact sub_le_natCast_sub I.hi J.lo
    have e2 : ((J.hi - I.lo : ℕ) : ℝ) / S ≥ (J.hi : ℝ) / S - (I.lo : ℝ) / S := by
      rw [← sub_div]; gcongr; exact sub_le_natCast_sub J.hi I.lo
    rw [Nat.cast_max, ← max_div_div_right hS.le, abs_le]
    constructor
    · have := le_max_right (((I.hi - J.lo : ℕ) : ℝ) / S) (((J.hi - I.lo : ℕ) : ℝ) / S)
      linarith [hx.1, hy.2]
    · have := le_max_left (((I.hi - J.lo : ℕ) : ℝ) / S) (((J.hi - I.lo : ℕ) : ℝ) / S)
      linarith [hx.2, hy.1]

theorem mem_mul {x y : ℝ} {I J : IvO} (hx : Mem x I) (hy : Mem y J) : Mem (x * y) (mul I J) := by
  rcases I with _ | I <;> rcases J with _ | J <;> simp only [mul] <;> try trivial
  simp only [Mem] at hx hy ⊢
  have hS := S_pos
  have h0 : (0 : ℝ) ≤ (I.lo : ℝ) / S := by positivity
  have h0' : (0 : ℝ) ≤ (J.lo : ℝ) / S := by positivity
  constructor
  · refine (div_S_bound _).trans ?_
    have : ((I.lo * J.lo : ℕ) : ℝ) / S / S = ((I.lo : ℝ) / S) * ((J.lo : ℝ) / S) := by
      push_cast; field_simp
    rw [this]
    exact mul_le_mul hx.1 hy.1 h0' (h0.trans hx.1)
  · refine le_trans ?_ (cdiv_S_bound _)
    have : ((I.hi * J.hi : ℕ) : ℝ) / S / S = ((I.hi : ℝ) / S) * ((J.hi : ℝ) / S) := by
      push_cast; field_simp
    rw [this]
    exact mul_le_mul hx.2 hy.2 (h0'.trans hy.1) (h0.trans (hx.1.trans hx.2))

theorem mem_sq {x : ℝ} {I : IvO} (hx : Mem x I) : Mem (x ^ 2) (sq I) := by
  rw [pow_two]; exact mem_mul hx hx

theorem mem_div {x y : ℝ} {I J : IvO} (hx : Mem x I) (hy : Mem y J) : Mem (x / y) (div I J) := by
  rcases I with _ | I <;> rcases J with _ | J <;> simp only [div] <;> try trivial
  split_ifs with h
  · simp only [Mem] at hx hy ⊢
    have hS := S_pos
    have hJ : (0 : ℝ) < (J.lo : ℝ) / S := by
      have : (0 : ℝ) < J.lo := by exact_mod_cast h
      positivity
    have hy0 : 0 < y := hJ.trans_le hy.1
    have hJh : (0 : ℝ) < (J.hi : ℝ) / S := hy0.trans_le hy.2
    have hx0 : (0 : ℝ) ≤ (I.lo : ℝ) / S := by positivity
    constructor
    · have hJh' : (0 : ℝ) < J.hi := by
        have := hJh; rw [div_pos_iff] at this
        rcases this with h | h; · exact h.1
        · exact absurd h.2 (not_lt.2 hS.le)
      have : ((I.lo * S / J.hi : ℕ) : ℝ) ≤ ((I.lo : ℝ) * S) / J.hi := by
        have := natCast_div_le (I.lo * S) J.hi; push_cast at this; exact this
      calc ((I.lo * S / J.hi : ℕ) : ℝ) / S ≤ ((I.lo : ℝ) * S) / J.hi / S := by gcongr
        _ = ((I.lo : ℝ) / S) / ((J.hi : ℝ) / S) := by field_simp
        _ ≤ x / ((J.hi : ℝ) / S) := by gcongr; exact hx.1
        _ ≤ x / y := div_le_div_of_nonneg_left (hx0.trans hx.1) hy0 hy.2
    · refine le_trans ?_ (div_le_div_of_nonneg_right
        (le_natCast_cdiv (I.hi * S) J.lo h) hS.le)
      push_cast
      calc x / y ≤ x / ((J.lo : ℝ) / S) := div_le_div_of_nonneg_left (hx0.trans hx.1) hJ hy.1
        _ ≤ ((I.hi : ℝ) / S) / ((J.lo : ℝ) / S) := by gcongr; exact hx.2
        _ = (I.hi : ℝ) * S / J.lo / S := by field_simp
  · trivial

theorem mem_divNat {x : ℝ} {I : IvO} (hx : Mem x I) (k : ℕ) : Mem (x / k) (divNat I k) := by
  rcases I with _ | I <;> simp only [divNat] <;> try trivial
  split_ifs with h
  · simp only [Mem] at hx ⊢
    have hS := S_pos
    have hk : (0 : ℝ) < k := by exact_mod_cast h
    constructor
    · calc ((I.lo / k : ℕ) : ℝ) / S ≤ (I.lo : ℝ) / k / S := by
            gcongr; exact natCast_div_le _ _
        _ = (I.lo : ℝ) / S / k := by ring
        _ ≤ x / k := by gcongr; exact hx.1
    · calc x / k ≤ (I.hi : ℝ) / S / k := by gcongr; exact hx.2
        _ = (I.hi : ℝ) / k / S := by ring
        _ ≤ (cdiv I.hi k : ℝ) / S := by gcongr; exact le_natCast_cdiv _ _ h
  · trivial

theorem mem_frac (a b : ℕ) (hb : 0 < b) : Mem ((a : ℝ) / b) (frac a b) := by
  simp only [frac, Mem]
  have hS := S_pos
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  constructor
  · calc ((a * S / b : ℕ) : ℝ) / S ≤ ((a : ℝ) * S / b) / S := by
          gcongr; have := natCast_div_le (a * S) b; push_cast at this; exact this
      _ = (a : ℝ) / b := by field_simp
  · calc (a : ℝ) / b = ((a : ℝ) * S / b) / S := by field_simp
      _ ≤ (cdiv (a * S) b : ℝ) / S := by
          gcongr; have := le_natCast_cdiv (a * S) b hb; push_cast at this; exact this

theorem mem_one : Mem 1 one := by
  simp only [one, Mem, div_self S_pos.ne', le_refl, and_self]

theorem mem_nat (k : ℕ) : Mem (k : ℝ) (nat k) := by
  simp only [nat, Mem]; push_cast; rw [mul_div_assoc, div_self S_pos.ne', mul_one]
  exact ⟨le_rfl, le_rfl⟩

theorem mem_pt (a : ℕ) : Mem ((a : ℝ) / S) (pt a) := ⟨le_rfl, le_rfl⟩

theorem mem_hull {x y z : ℝ} {A B : IvO} (hy : Mem y A) (hz : Mem z B) (hyx : y ≤ x)
    (hxz : x ≤ z) : Mem x (hull A B) := by
  rcases A with _ | A <;> rcases B with _ | B <;> simp only [hull] <;> try trivial
  exact ⟨hy.1.trans hyx, hxz.trans hz.2⟩

theorem mem_zeroTo {x z : ℝ} {A : IvO} (hz : Mem z A) (hx : 0 ≤ x) (hxz : x ≤ z) :
    Mem x (zeroTo A) := by
  rcases A with _ | A <;> simp only [zeroTo] <;> try trivial
  exact ⟨by simpa using hx, hxz.trans hz.2⟩

theorem mem_imax {x y : ℝ} {I J : IvO} (hx : Mem x I) (hy : Mem y J) :
    Mem (max x y) (imax I J) := by
  rcases I with _ | I <;> rcases J with _ | J <;> simp only [imax] <;> try trivial
  simp only [Mem] at hx hy ⊢
  have hS := S_pos
  rw [Nat.cast_max, Nat.cast_max, ← max_div_div_right hS.le, ← max_div_div_right hS.le]
  exact ⟨max_le_max hx.1 hy.1, max_le_max hx.2 hy.2⟩

end Dockery.Internal.P9K
