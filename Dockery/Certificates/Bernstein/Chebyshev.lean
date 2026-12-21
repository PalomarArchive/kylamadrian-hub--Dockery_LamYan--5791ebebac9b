/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Certificates.Bernstein.Defs

/-!
# Recurrences for the Chebyshev values used in the correction of §4.5

`T_0 = 1`, `T_1 = x`, `T_{n+2} = 2x T_{n+1} - T_n`; the same for `U` with `U_1 = 2x`; and
`T_{n+1}' = (n + 1) U_n`. These let the correction `p` of (4.5.8) and its derivative be rebuilt
from ring operations only.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*
  (version of 21 December 2026), §4.5, (4.5.8).
-/

public section

namespace Dockery.Internal.CertB

open Polynomial Polynomial.Chebyshev

/-- `U_n(x)` for the real Chebyshev polynomial of the second kind. -/
@[expose] noncomputable def chebU (n : ℕ) (x : ℝ) : ℝ := (U ℝ (n : ℤ)).eval x

theorem chebT_zero (x : ℝ) : chebT 0 x = 1 := by simp [chebT]

theorem chebT_one (x : ℝ) : chebT 1 x = x := by simp [chebT]

theorem chebT_add_two (n : ℕ) (x : ℝ) :
    chebT (n + 2) x = 2 * x * chebT (n + 1) x - chebT n x := by
  simp only [chebT]
  rw [show ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 by push_cast; ring, T_add_two]
  simp

theorem chebU_zero (x : ℝ) : chebU 0 x = 1 := by simp [chebU]

theorem chebU_one (x : ℝ) : chebU 1 x = 2 * x := by simp [chebU]

theorem chebU_add_two (n : ℕ) (x : ℝ) :
    chebU (n + 2) x = 2 * x * chebU (n + 1) x - chebU n x := by
  simp only [chebU]
  rw [show ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 by push_cast; ring, U_add_two]
  simp

theorem chebT'_zero (x : ℝ) : chebT' 0 x = 0 := by simp [chebT']

theorem chebT'_succ (n : ℕ) (x : ℝ) : chebT' (n + 1) x = (n + 1) * chebU n x := by
  simp only [chebT', chebU]
  rw [T_derivative_eq_U]
  simp

end Dockery.Internal.CertB
