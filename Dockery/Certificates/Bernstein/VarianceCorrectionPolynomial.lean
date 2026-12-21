/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# The polynomial certificate behind the variance correction for `q ≤ 18` (Bernstein coefficients)

In the variance-correction lemma for rate excesses `q ≤ 18` with a nonnegative polynomial
correction (the joint paper proves a version with `q = 199/10` and a signed correction,
Lemma 4.5.1, with its own Bernstein check in §4.6 and Appendix D), with `v ∈ [0, 1]`, `z = v/2`,
`β = 1 - v/2`, `a = 1 - x`, `k = 1 - z a`, `p(x) = v x² (116 - 192 x + 159 x²) / 100` and
`A = 18 (1 - v/2)(1 - x) - x`, the determinant polynomial
`F = k (k - x p) + A {k [(1 - 3x) p + x a p'] - z x a (1 + p)²}`
becomes a polynomial `F*(x, v)` of degree 11 in `x` and 4 in `v`, and the claim is
`F* ≥ 1/1000` on `[0, 1]²`.

This file proves that claim with no cited input. On each of the four intervals
`x ∈ [e/4, (e+1)/4]` we write `F*((e + X)/4, v) - 1/1000` in the tensor Bernstein basis
`X^i (1-X)^(11-i) v^j (1-v)^(4-j)`; the identity is checked by `ring`, and every coefficient is
an explicit nonnegative rational, so `positivity` concludes. The coefficients are
`C(11,i) C(4,j) (c_ije - 1/1000)` with `c_ije` the Bernstein coefficients.

We also record the side facts used in that lemma: `0 ≤ p ≤ 83/100`, `k ≥ x`, `k ≥ 1/2`,
`k (k - x p) > 0`, that `p'` is the `x`-derivative of `p`, and the consequence that the
determinant test holds, with `F ≥ 1/1000`, for every `A` with `0 ≤ A ≤ 18 β (1 - x) - x` (it is
affine in `A`).

## Main statements

* `Dockery.Internal.Bernstein.fstar_eq_fDet`: `F*` is `F` at `A = 18(1 - v/2)(1 - x) - x`.
* `Dockery.Internal.Bernstein.one_div_thousand_le_fstar`: `1/1000 ≤ F*(x, v)` on `[0, 1]²`.
* `Dockery.Internal.Bernstein.one_div_thousand_le_fDet`: `1/1000 ≤ F` for
  `0 ≤ A ≤ 18 β (1 - x) - x`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, Lemma 4.5.1, §4.6 and Appendix D (the version with
  `q = 199/10` and a signed correction; the version here is not in that paper).
-/

public section

namespace Dockery.Internal.Bernstein

/-- The choice `p = v x² (116 - 192 x + 159 x²) / 100`. -/
@[expose] noncomputable def pPoly (x v : ℝ) : ℝ :=
  v * x ^ 2 * (116 - 192 * x + 159 * x ^ 2) / 100

/-- The `x`-derivative `p'` of `pPoly`. -/
@[expose] noncomputable def pDeriv (x v : ℝ) : ℝ :=
  v * (232 * x - 576 * x ^ 2 + 636 * x ^ 3) / 100

/-- `k = 1 - z a` with `z = v/2`, `a = 1 - x`. -/
@[expose] noncomputable def kOf (x v : ℝ) : ℝ := 1 - v / 2 * (1 - x)

/-- The upper endpoint `A = 18 β (1 - x) - x` with `β = 1 - v/2`. -/
@[expose] noncomputable def aMax (x v : ℝ) : ℝ := 18 * (1 - v / 2) * (1 - x) - x

/-- The determinant expression
`F = k (k - x p) + A {k [(1 - 3x) p + x a p'] - z x a (1 + p)²}`, with `z = v/2`, `a = 1 - x`. -/
@[expose] noncomputable def fDet (x v A : ℝ) : ℝ :=
  kOf x v * (kOf x v - x * pPoly x v) +
    A * (kOf x v * ((1 - 3 * x) * pPoly x v + x * (1 - x) * pDeriv x v) -
      v / 2 * x * (1 - x) * (1 + pPoly x v) ^ 2)

/-- The tensor monomial `X^a Y^b v^c w^d` (with `Y = 1 - X`, `w = 1 - v` this is, up to a
binomial factor, a Bernstein basis function). -/
@[expose] noncomputable def mon (a b c d : ℕ) (X Y v w : ℝ) : ℝ := X ^ a * Y ^ b * v ^ c * w ^ d

/-- The polynomial `F*(x, v)`, expanded. -/
@[expose] noncomputable def fstar (x v : ℝ) : ℝ :=
    1
    - v
    - 8 * x * v
    + (4057 / 50) * x ^ 2 * v
    - (15971 / 50) * x ^ 3 * v
    + (1217 / 2) * x ^ 4 * v
    - (28593 / 50) * x ^ 5 * v
    + (21147 / 100) * x ^ 6 * v
    + (1 / 4) * v ^ 2
    + 4 * x * v ^ 2
    - (7139 / 100) * x ^ 2 * v ^ 2
    + (16127 / 50) * x ^ 3 * v ^ 2
    - (16957 / 25) * x ^ 4 * v ^ 2
    + (18597 / 25) * x ^ 5 * v ^ 2
    - (15861 / 40) * x ^ 6 * v ^ 2
    + (3021 / 40) * x ^ 7 * v ^ 2
    + (783 / 50) * x ^ 2 * v ^ 3
    - (4077 / 50) * x ^ 3 * v ^ 3
    + (37287 / 200) * x ^ 4 * v ^ 3
    - (1193877 / 5000) * x ^ 5 * v ^ 3
    + (1034341 / 5000) * x ^ 6 * v ^ 3
    - (986707 / 5000) * x ^ 7 * v ^ 3
    + (584271 / 2500) * x ^ 8 * v ^ 3
    - (2057709 / 10000) * x ^ 9 * v ^ 3
    + (2095461 / 20000) * x ^ 10 * v ^ 3
    - (480339 / 20000) * x ^ 11 * v ^ 3
    + (7569 / 1250) * x ^ 5 * v ^ 4
    - (20097 / 625) * x ^ 6 * v ^ 4
    + (198333 / 2500) * x ^ 7 * v ^ 4
    - (142371 / 1250) * x ^ 8 * v ^ 4
    + (398061 / 4000) * x ^ 9 * v ^ 4
    - (502281 / 10000) * x ^ 10 * v ^ 4
    + (227529 / 20000) * x ^ 11 * v ^ 4

/-- `F*` is `F` with `A = 18 (1 - v/2)(1 - x) - x` substituted. -/
theorem fstar_eq_fDet (x v : ℝ) : fstar x v = fDet x v (aMax x v) := by
  unfold fstar fDet kOf pPoly pDeriv aMax
  ring

/-- `pDeriv` is the `x`-derivative of `pPoly`. -/
theorem hasDerivAt_pPoly (x v : ℝ) : HasDerivAt (fun y => pPoly y v) (pDeriv x v) x := by
  have h := HasDerivAt.div_const (HasDerivAt.add (HasDerivAt.sub
    ((hasDerivAt_pow 2 x).const_mul (116 * v)) ((hasDerivAt_pow 3 x).const_mul (192 * v)))
      ((hasDerivAt_pow 4 x).const_mul (159 * v))) 100
  convert h using 1
  · ext y; simp only [Pi.add_apply, Pi.sub_apply]; unfold pPoly; ring
  · unfold pDeriv; push_cast; ring

/-- Bernstein form of `F* - 1/1000` on `x ∈ [0/4, 1/4]`, `x = (0 + X)/4`. -/
theorem fstar_bernstein_0 (X Y v w : ℝ) (hY : Y = 1 - X) (hw : w = 1 - v) :
    fstar ((0 + X) / 4) v - 1 / 1000 =
      (999 / 1000 : ℝ) * mon 0 11 0 4 X Y v w
      + (10989 / 1000 : ℝ) * mon 1 10 0 4 X Y v w
      + (10989 / 200 : ℝ) * mon 2 9 0 4 X Y v w
      + (32967 / 200 : ℝ) * mon 3 8 0 4 X Y v w
      + (32967 / 100 : ℝ) * mon 4 7 0 4 X Y v w
      + (230769 / 500 : ℝ) * mon 5 6 0 4 X Y v w
      + (230769 / 500 : ℝ) * mon 6 5 0 4 X Y v w
      + (32967 / 100 : ℝ) * mon 7 4 0 4 X Y v w
      + (32967 / 200 : ℝ) * mon 8 3 0 4 X Y v w
      + (10989 / 200 : ℝ) * mon 9 2 0 4 X Y v w
      + (10989 / 1000 : ℝ) * mon 10 1 0 4 X Y v w
      + (999 / 1000 : ℝ) * mon 11 0 0 4 X Y v w
      + (749 / 250 : ℝ) * mon 0 11 1 3 X Y v w
      + (7739 / 250 : ℝ) * mon 1 10 1 3 X Y v w
      + (119881 / 800 : ℝ) * mon 2 9 1 3 X Y v w
      + (1423969 / 3200 : ℝ) * mon 3 8 1 3 X Y v w
      + (11439289 / 12800 : ℝ) * mon 4 7 1 3 X Y v w
      + (324216567 / 256000 : ℝ) * mon 5 6 1 3 X Y v w
      + (2634247991 / 2048000 : ℝ) * mon 6 5 1 3 X Y v w
      + (382306927 / 409600 : ℝ) * mon 7 4 1 3 X Y v w
      + (96946791 / 204800 : ℝ) * mon 8 3 1 3 X Y v w
      + (32697179 / 204800 : ℝ) * mon 9 2 1 3 X Y v w
      + (65978003 / 2048000 : ℝ) * mon 10 1 1 3 X Y v w
      + (6034303 / 2048000 : ℝ) * mon 11 0 1 3 X Y v w
      + (811 / 250 : ℝ) * mon 0 11 2 2 X Y v w
      + (7671 / 250 : ℝ) * mon 1 10 2 2 X Y v w
      + (8907 / 64 : ℝ) * mon 2 9 2 2 X Y v w
      + (12707 / 32 : ℝ) * mon 3 8 2 2 X Y v w
      + (10017329 / 12800 : ℝ) * mon 4 7 2 2 X Y v w
      + (282669663 / 256000 : ℝ) * mon 5 6 2 2 X Y v w
      + (4610792093 / 4096000 : ℝ) * mon 6 5 2 2 X Y v w
      + (539259761 / 655360 : ℝ) * mon 7 4 2 2 X Y v w
      + (68915967 / 163840 : ℝ) * mon 8 3 2 2 X Y v w
      + (234033047 / 1638400 : ℝ) * mon 9 2 2 2 X Y v w
      + (59331467 / 2048000 : ℝ) * mon 10 1 2 2 X Y v w
      + (43546041 / 16384000 : ℝ) * mon 11 0 2 2 X Y v w
      + (187 / 125 : ℝ) * mon 0 11 3 1 X Y v w
      + (1557 / 125 : ℝ) * mon 1 10 3 1 X Y v w
      + (39639 / 800 : ℝ) * mon 2 9 3 1 X Y v w
      + (100873 / 800 : ℝ) * mon 3 8 3 1 X Y v w
      + (11703043 / 51200 : ℝ) * mon 4 7 3 1 X Y v w
      + (1569288963 / 5120000 : ℝ) * mon 5 6 3 1 X Y v w
      + (6239714253 / 20480000 : ℝ) * mon 6 5 3 1 X Y v w
      + (18074886483 / 81920000 : ℝ) * mon 7 4 3 1 X Y v w
      + (3690786603 / 32768000 : ℝ) * mon 8 3 3 1 X Y v w
      + (4016260251 / 104857600 : ℝ) * mon 9 2 3 1 X Y v w
      + (163116519701 / 20971520000 : ℝ) * mon 10 1 3 1 X Y v w
      + (59850489249 / 83886080000 : ℝ) * mon 11 0 3 1 X Y v w
      + (249 / 1000 : ℝ) * mon 0 11 4 0 X Y v w
      + (1739 / 1000 : ℝ) * mon 1 10 4 0 X Y v w
      + (8453 / 1600 : ℝ) * mon 2 9 4 0 X Y v w
      + (29289 / 3200 : ℝ) * mon 3 8 4 0 X Y v w
      + (511779 / 51200 : ℝ) * mon 4 7 4 0 X Y v w
      + (37182759 / 5120000 : ℝ) * mon 5 6 4 0 X Y v w
      + (38250653 / 10240000 : ℝ) * mon 6 5 4 0 X Y v w
      + (15835343 / 10240000 : ℝ) * mon 7 4 4 0 X Y v w
      + (98235561 / 163840000 : ℝ) * mon 8 3 4 0 X Y v w
      + (1065430567 / 5242880000 : ℝ) * mon 9 2 4 0 X Y v w
      + (953667851 / 20971520000 : ℝ) * mon 10 1 4 0 X Y v w
      + (191786009 / 41943040000 : ℝ) * mon 11 0 4 0 X Y v w
    := by
  subst hY hw
  unfold fstar mon
  ring

theorem le_fstar_0 (X v : ℝ) (hX0 : 0 ≤ X) (hX1 : X ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    1 / 1000 ≤ fstar ((0 + X) / 4) v := by
  obtain ⟨Y, hY⟩ : ∃ Y, Y = 1 - X := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = 1 - v := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by linarith
  have hw0 : 0 ≤ w := by linarith
  rw [← sub_nonneg, fstar_bernstein_0 X Y v w hY hw]
  unfold mon
  positivity

/-- Bernstein form of `F* - 1/1000` on `x ∈ [1/4, 2/4]`, `x = (1 + X)/4`. -/
theorem fstar_bernstein_1 (X Y v w : ℝ) (hY : Y = 1 - X) (hw : w = 1 - v) :
    fstar ((1 + X) / 4) v - 1 / 1000 =
      (999 / 1000 : ℝ) * mon 0 11 0 4 X Y v w
      + (10989 / 1000 : ℝ) * mon 1 10 0 4 X Y v w
      + (10989 / 200 : ℝ) * mon 2 9 0 4 X Y v w
      + (32967 / 200 : ℝ) * mon 3 8 0 4 X Y v w
      + (32967 / 100 : ℝ) * mon 4 7 0 4 X Y v w
      + (230769 / 500 : ℝ) * mon 5 6 0 4 X Y v w
      + (230769 / 500 : ℝ) * mon 6 5 0 4 X Y v w
      + (32967 / 100 : ℝ) * mon 7 4 0 4 X Y v w
      + (32967 / 200 : ℝ) * mon 8 3 0 4 X Y v w
      + (10989 / 200 : ℝ) * mon 9 2 0 4 X Y v w
      + (10989 / 1000 : ℝ) * mon 10 1 0 4 X Y v w
      + (999 / 1000 : ℝ) * mon 11 0 0 4 X Y v w
      + (6034303 / 2048000 : ℝ) * mon 0 11 1 3 X Y v w
      + (66776663 / 2048000 : ℝ) * mon 1 10 1 3 X Y v w
      + (33495839 / 204800 : ℝ) * mon 2 9 1 3 X Y v w
      + (100526373 / 204800 : ℝ) * mon 3 8 1 3 X Y v w
      + (401244559 / 409600 : ℝ) * mon 4 7 1 3 X Y v w
      + (2796919331 / 2048000 : ℝ) * mon 5 6 1 3 X Y v w
      + (10862601 / 8000 : ℝ) * mon 6 5 1 3 X Y v w
      + (98632697 / 102400 : ℝ) * mon 7 4 1 3 X Y v w
      + (12234371 / 25600 : ℝ) * mon 8 3 1 3 X Y v w
      + (4044089 / 25600 : ℝ) * mon 9 2 1 3 X Y v w
      + (500951 / 16000 : ℝ) * mon 10 1 1 3 X Y v w
      + (90187 / 32000 : ℝ) * mon 11 0 1 3 X Y v w
      + (43546041 / 16384000 : ℝ) * mon 0 11 2 2 X Y v w
      + (241680583 / 8192000 : ℝ) * mon 1 10 2 2 X Y v w
      + (242742477 / 1638400 : ℝ) * mon 2 9 2 2 X Y v w
      + (36389067 / 81920 : ℝ) * mon 3 8 2 2 X Y v w
      + (579238577 / 655360 : ℝ) * mon 4 7 2 2 X Y v w
      + (10047915301 / 8192000 : ℝ) * mon 5 6 2 2 X Y v w
      + (4966745793 / 4096000 : ℝ) * mon 6 5 2 2 X Y v w
      + (350105473 / 409600 : ℝ) * mon 7 4 2 2 X Y v w
      + (3451007 / 8192 : ℝ) * mon 8 3 2 2 X Y v w
      + (2832063 / 20480 : ℝ) * mon 9 2 2 2 X Y v w
      + (6964699 / 256000 : ℝ) * mon 10 1 2 2 X Y v w
      + (310927 / 128000 : ℝ) * mon 11 0 2 2 X Y v w
      + (59850489249 / 83886080000 : ℝ) * mon 0 11 3 1 X Y v w
      + (332122342337 / 41943040000 : ℝ) * mon 1 10 3 1 X Y v w
      + (6661588519 / 167772160 : ℝ) * mon 2 9 3 1 X Y v w
      + (248612138367 / 2097152000 : ℝ) * mon 3 8 3 1 X Y v w
      + (614074781181 / 2621440000 : ℝ) * mon 4 7 3 1 X Y v w
      + (422288866269 / 1310720000 : ℝ) * mon 5 6 3 1 X Y v w
      + (8266947291 / 26214400 : ℝ) * mon 6 5 3 1 X Y v w
      + (2884937483 / 13107200 : ℝ) * mon 7 4 3 1 X Y v w
      + (7044209521 / 65536000 : ℝ) * mon 8 3 3 1 X Y v w
      + (5732765397 / 163840000 : ℝ) * mon 9 2 3 1 X Y v w
      + (559408479 / 81920000 : ℝ) * mon 10 1 3 1 X Y v w
      + (24754703 / 40960000 : ℝ) * mon 11 0 3 1 X Y v w
      + (191786009 / 41943040000 : ℝ) * mon 0 11 4 0 X Y v w
      + (144497281 / 2621440000 : ℝ) * mon 1 10 4 0 X Y v w
      + (3142413119 / 10485760000 : ℝ) * mon 2 9 4 0 X Y v w
      + (1190962611 / 1310720000 : ℝ) * mon 3 8 4 0 X Y v w
      + (2232892933 / 1310720000 : ℝ) * mon 4 7 4 0 X Y v w
      + (34862639 / 16384000 : ℝ) * mon 5 6 4 0 X Y v w
      + (622455447 / 327680000 : ℝ) * mon 6 5 4 0 X Y v w
      + (53122523 / 40960000 : ℝ) * mon 7 4 4 0 X Y v w
      + (113746829 / 163840000 : ℝ) * mon 8 3 4 0 X Y v w
      + (2785037 / 10240000 : ℝ) * mon 9 2 4 0 X Y v w
      + (2703331 / 40960000 : ℝ) * mon 10 1 4 0 X Y v w
      + (36559 / 5120000 : ℝ) * mon 11 0 4 0 X Y v w
    := by
  subst hY hw
  unfold fstar mon
  ring

theorem le_fstar_1 (X v : ℝ) (hX0 : 0 ≤ X) (hX1 : X ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    1 / 1000 ≤ fstar ((1 + X) / 4) v := by
  obtain ⟨Y, hY⟩ : ∃ Y, Y = 1 - X := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = 1 - v := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by linarith
  have hw0 : 0 ≤ w := by linarith
  rw [← sub_nonneg, fstar_bernstein_1 X Y v w hY hw]
  unfold mon
  positivity

/-- Bernstein form of `F* - 1/1000` on `x ∈ [2/4, 3/4]`, `x = (2 + X)/4`. -/
theorem fstar_bernstein_2 (X Y v w : ℝ) (hY : Y = 1 - X) (hw : w = 1 - v) :
    fstar ((2 + X) / 4) v - 1 / 1000 =
      (999 / 1000 : ℝ) * mon 0 11 0 4 X Y v w
      + (10989 / 1000 : ℝ) * mon 1 10 0 4 X Y v w
      + (10989 / 200 : ℝ) * mon 2 9 0 4 X Y v w
      + (32967 / 200 : ℝ) * mon 3 8 0 4 X Y v w
      + (32967 / 100 : ℝ) * mon 4 7 0 4 X Y v w
      + (230769 / 500 : ℝ) * mon 5 6 0 4 X Y v w
      + (230769 / 500 : ℝ) * mon 6 5 0 4 X Y v w
      + (32967 / 100 : ℝ) * mon 7 4 0 4 X Y v w
      + (32967 / 200 : ℝ) * mon 8 3 0 4 X Y v w
      + (10989 / 200 : ℝ) * mon 9 2 0 4 X Y v w
      + (10989 / 1000 : ℝ) * mon 10 1 0 4 X Y v w
      + (999 / 1000 : ℝ) * mon 11 0 0 4 X Y v w
      + (90187 / 32000 : ℝ) * mon 0 11 1 3 X Y v w
      + (245553 / 8000 : ℝ) * mon 1 10 1 3 X Y v w
      + (3886569 / 25600 : ℝ) * mon 2 9 1 3 X Y v w
      + (2304563 / 5120 : ℝ) * mon 3 8 1 3 X Y v w
      + (3639393 / 4096 : ℝ) * mon 4 7 1 3 X Y v w
      + (313794827 / 256000 : ℝ) * mon 5 6 1 3 X Y v w
      + (2468692531 / 2048000 : ℝ) * mon 6 5 1 3 X Y v w
      + (346026519 / 409600 : ℝ) * mon 7 4 1 3 X Y v w
      + (16937617 / 40960 : ℝ) * mon 8 3 1 3 X Y v w
      + (5518407 / 40960 : ℝ) * mon 9 2 1 3 X Y v w
      + (53938023 / 2048000 : ℝ) * mon 10 1 1 3 X Y v w
      + (4807063 / 2048000 : ℝ) * mon 11 0 1 3 X Y v w
      + (310927 / 128000 : ℝ) * mon 0 11 2 2 X Y v w
      + (6716089 / 256000 : ℝ) * mon 1 10 2 2 X Y v w
      + (526635 / 4096 : ℝ) * mon 2 9 2 2 X Y v w
      + (77257333 / 204800 : ℝ) * mon 3 8 2 2 X Y v w
      + (301286241 / 409600 : ℝ) * mon 4 7 2 2 X Y v w
      + (4094509963 / 4096000 : ℝ) * mon 5 6 2 2 X Y v w
      + (7904360861 / 8192000 : ℝ) * mon 6 5 2 2 X Y v w
      + (433044771 / 655360 : ℝ) * mon 7 4 2 2 X Y v w
      + (32209979 / 102400 : ℝ) * mon 8 3 2 2 X Y v w
      + (162673999 / 1638400 : ℝ) * mon 9 2 2 2 X Y v w
      + (153997523 / 8192000 : ℝ) * mon 10 1 2 2 X Y v w
      + (26786251 / 16384000 : ℝ) * mon 11 0 2 2 X Y v w
      + (24754703 / 40960000 : ℝ) * mon 0 11 3 1 X Y v w
      + (529798453 / 81920000 : ℝ) * mon 1 10 3 1 X Y v w
      + (5140564877 / 163840000 : ℝ) * mon 2 9 3 1 X Y v w
      + (29794065487 / 327680000 : ℝ) * mon 3 8 3 1 X Y v w
      + (57133205091 / 327680000 : ℝ) * mon 4 7 3 1 X Y v w
      + (151617830353 / 655360000 : ℝ) * mon 5 6 3 1 X Y v w
      + (282704634757 / 1310720000 : ℝ) * mon 6 5 3 1 X Y v w
      + (368567850423 / 2621440000 : ℝ) * mon 7 4 3 1 X Y v w
      + (656583568411 / 10485760000 : ℝ) * mon 8 3 3 1 X Y v w
      + (382026111481 / 20971520000 : ℝ) * mon 9 2 3 1 X Y v w
      + (133589179001 / 41943040000 : ℝ) * mon 10 1 3 1 X Y v w
      + (902323051 / 3355443200 : ℝ) * mon 11 0 3 1 X Y v w
      + (36559 / 5120000 : ℝ) * mon 0 11 4 0 X Y v w
      + (3731053 / 40960000 : ℝ) * mon 1 10 4 0 X Y v w
      + (2677171 / 5120000 : ℝ) * mon 2 9 4 0 X Y v w
      + (286197667 / 163840000 : ℝ) * mon 3 8 4 0 X Y v w
      + (151370919 / 40960000 : ℝ) * mon 4 7 4 0 X Y v w
      + (332624837 / 65536000 : ℝ) * mon 5 6 4 0 X Y v w
      + (182809791 / 40960000 : ℝ) * mon 6 5 4 0 X Y v w
      + (3100541259 / 1310720000 : ℝ) * mon 7 4 4 0 X Y v w
      + (847090059 / 1310720000 : ℝ) * mon 8 3 4 0 X Y v w
      + (619923601 / 10485760000 : ℝ) * mon 9 2 4 0 X Y v w
      + (13620581 / 1310720000 : ℝ) * mon 10 1 4 0 X Y v w
      + (310425879 / 41943040000 : ℝ) * mon 11 0 4 0 X Y v w
    := by
  subst hY hw
  unfold fstar mon
  ring

theorem le_fstar_2 (X v : ℝ) (hX0 : 0 ≤ X) (hX1 : X ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    1 / 1000 ≤ fstar ((2 + X) / 4) v := by
  obtain ⟨Y, hY⟩ : ∃ Y, Y = 1 - X := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = 1 - v := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by linarith
  have hw0 : 0 ≤ w := by linarith
  rw [← sub_nonneg, fstar_bernstein_2 X Y v w hY hw]
  unfold mon
  positivity

/-- Bernstein form of `F* - 1/1000` on `x ∈ [3/4, 4/4]`, `x = (3 + X)/4`. -/
theorem fstar_bernstein_3 (X Y v w : ℝ) (hY : Y = 1 - X) (hw : w = 1 - v) :
    fstar ((3 + X) / 4) v - 1 / 1000 =
      (999 / 1000 : ℝ) * mon 0 11 0 4 X Y v w
      + (10989 / 1000 : ℝ) * mon 1 10 0 4 X Y v w
      + (10989 / 200 : ℝ) * mon 2 9 0 4 X Y v w
      + (32967 / 200 : ℝ) * mon 3 8 0 4 X Y v w
      + (32967 / 100 : ℝ) * mon 4 7 0 4 X Y v w
      + (230769 / 500 : ℝ) * mon 5 6 0 4 X Y v w
      + (230769 / 500 : ℝ) * mon 6 5 0 4 X Y v w
      + (32967 / 100 : ℝ) * mon 7 4 0 4 X Y v w
      + (32967 / 200 : ℝ) * mon 8 3 0 4 X Y v w
      + (10989 / 200 : ℝ) * mon 9 2 0 4 X Y v w
      + (10989 / 1000 : ℝ) * mon 10 1 0 4 X Y v w
      + (999 / 1000 : ℝ) * mon 11 0 0 4 X Y v w
      + (4807063 / 2048000 : ℝ) * mon 0 11 1 3 X Y v w
      + (51817363 / 2048000 : ℝ) * mon 1 10 1 3 X Y v w
      + (1018855 / 8192 : ℝ) * mon 2 9 1 3 X Y v w
      + (75616447 / 204800 : ℝ) * mon 3 8 1 3 X Y v w
      + (302671991 / 409600 : ℝ) * mon 4 7 1 3 X Y v w
      + (2156845911 / 2048000 : ℝ) * mon 5 6 1 3 X Y v w
      + (140563271 / 128000 : ℝ) * mon 6 5 1 3 X Y v w
      + (4317689 / 5120 : ℝ) * mon 7 4 1 3 X Y v w
      + (1502613 / 3200 : ℝ) * mon 8 3 1 3 X Y v w
      + (289261 / 1600 : ℝ) * mon 9 2 1 3 X Y v w
      + (43201 / 1000 : ℝ) * mon 10 1 1 3 X Y v w
      + (2413 / 500 : ℝ) * mon 11 0 1 3 X Y v w
      + (26786251 / 16384000 : ℝ) * mon 0 11 2 2 X Y v w
      + (70325619 / 4096000 : ℝ) * mon 1 10 2 2 X Y v w
      + (135981429 / 1638400 : ℝ) * mon 2 9 2 2 X Y v w
      + (202323311 / 819200 : ℝ) * mon 3 8 2 2 X Y v w
      + (1675058543 / 3276800 : ℝ) * mon 4 7 2 2 X Y v w
      + (402124311 / 512000 : ℝ) * mon 5 6 2 2 X Y v w
      + (944233877 / 1024000 : ℝ) * mon 6 5 2 2 X Y v w
      + (21100421 / 25600 : ℝ) * mon 7 4 2 2 X Y v w
      + (6936129 / 12800 : ℝ) * mon 8 3 2 2 X Y v w
      + (392081 / 1600 : ℝ) * mon 9 2 2 2 X Y v w
      + (270031 / 4000 : ℝ) * mon 10 1 2 2 X Y v w
      + (2121 / 250 : ℝ) * mon 11 0 2 2 X Y v w
      + (902323051 / 3355443200 : ℝ) * mon 0 11 3 1 X Y v w
      + (14318707503 / 5242880000 : ℝ) * mon 1 10 3 1 X Y v w
      + (71707129149 / 5242880000 : ℝ) * mon 2 9 3 1 X Y v w
      + (3845476291 / 81920000 : ℝ) * mon 3 8 3 1 X Y v w
      + (20339714297 / 163840000 : ℝ) * mon 4 7 3 1 X Y v w
      + (1305659637 / 5120000 : ℝ) * mon 5 6 3 1 X Y v w
      + (4020297717 / 10240000 : ℝ) * mon 6 5 3 1 X Y v w
      + (278711151 / 640000 : ℝ) * mon 7 4 3 1 X Y v w
      + (427905507 / 1280000 : ℝ) * mon 8 3 3 1 X Y v w
      + (13423677 / 80000 : ℝ) * mon 9 2 3 1 X Y v w
      + (3956369 / 80000 : ℝ) * mon 10 1 3 1 X Y v w
      + (3243 / 500 : ℝ) * mon 11 0 3 1 X Y v w
      + (310425879 / 41943040000 : ℝ) * mon 0 11 4 0 X Y v w
      + (3196755373 / 20971520000 : ℝ) * mon 1 10 4 0 X Y v w
      + (7757026993 / 5242880000 : ℝ) * mon 2 9 4 0 X Y v w
      + (2725275243 / 327680000 : ℝ) * mon 3 8 4 0 X Y v w
      + (1214069919 / 40960000 : ℝ) * mon 4 7 4 0 X Y v w
      + (2887773879 / 40960000 : ℝ) * mon 5 6 4 0 X Y v w
      + (1176723053 / 10240000 : ℝ) * mon 6 5 4 0 X Y v w
      + (165273469 / 1280000 : ℝ) * mon 7 4 4 0 X Y v w
      + (63041397 / 640000 : ℝ) * mon 8 3 4 0 X Y v w
      + (15610309 / 320000 : ℝ) * mon 9 2 4 0 X Y v w
      + (1132709 / 80000 : ℝ) * mon 10 1 4 0 X Y v w
      + (1829 / 1000 : ℝ) * mon 11 0 4 0 X Y v w
    := by
  subst hY hw
  unfold fstar mon
  ring

theorem le_fstar_3 (X v : ℝ) (hX0 : 0 ≤ X) (hX1 : X ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    1 / 1000 ≤ fstar ((3 + X) / 4) v := by
  obtain ⟨Y, hY⟩ : ∃ Y, Y = 1 - X := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = 1 - v := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by linarith
  have hw0 : 0 ≤ w := by linarith
  rw [← sub_nonneg, fstar_bernstein_3 X Y v w hY hw]
  unfold mon
  positivity

/-- **Bernstein certificate.** `F*(x, v) ≥ 1/1000` on `[0, 1]²`. -/
theorem one_div_thousand_le_fstar (x v : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hv0 : 0 ≤ v)
    (hv1 : v ≤ 1) : 1 / 1000 ≤ fstar x v := by
  rcases le_or_gt x (1 / 4) with h1 | h1
  · have h := le_fstar_0 (4 * x) v (by linarith) (by linarith) hv0 hv1
    rwa [show ((0 : ℝ) + 4 * x) / 4 = x by ring] at h
  rcases le_or_gt x (1 / 2) with h2 | h2
  · have h := le_fstar_1 (4 * x - 1) v (by linarith) (by linarith) hv0 hv1
    rwa [show ((1 : ℝ) + (4 * x - 1)) / 4 = x by ring] at h
  rcases le_or_gt x (3 / 4) with h3 | h3
  · have h := le_fstar_2 (4 * x - 2) v (by linarith) (by linarith) hv0 hv1
    rwa [show ((2 : ℝ) + (4 * x - 2)) / 4 = x by ring] at h
  · have h := le_fstar_3 (4 * x - 3) v (by linarith) (by linarith) hv0 hv1
    rwa [show ((3 : ℝ) + (4 * x - 3)) / 4 = x by ring] at h

theorem quad_pos (x : ℝ) : 0 < 116 - 192 * x + 159 * x ^ 2 := by
  nlinarith [sq_nonneg (159 * x - 96)]

/-- `0 ≤ p`. -/
theorem pPoly_nonneg (x v : ℝ) (hv0 : 0 ≤ v) : 0 ≤ pPoly x v := by
  unfold pPoly
  have := quad_pos x
  positivity

/-- `p ≤ 83/100` on `[0, 1]²`. -/
theorem pPoly_le (x v : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    pPoly x v ≤ 83 / 100 := by
  have hq : 0 ≤ x ^ 2 * (116 - 192 * x + 159 * x ^ 2) := by
    have := quad_pos x
    positivity
  -- `83 - x²(116 - 192x + 159x²) = (1 - x)(83 + 83x - 33x² + 159x³)`
  have hc : 0 ≤ 83 + 83 * x - 33 * x ^ 2 + 159 * x ^ 3 := by
    nlinarith [mul_nonneg hx0 (sub_nonneg.2 hx1), pow_nonneg hx0 3]
  have hle : x ^ 2 * (116 - 192 * x + 159 * x ^ 2) ≤ 83 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hx1) hc]
  have : v * (x ^ 2 * (116 - 192 * x + 159 * x ^ 2)) ≤ 83 := by nlinarith
  have e : pPoly x v = v * (x ^ 2 * (116 - 192 * x + 159 * x ^ 2)) / 100 := by
    unfold pPoly; ring
  rw [e]
  linarith

theorem le_kOf (x v : ℝ) (hx1 : x ≤ 1) (hv1 : v ≤ 1) : (1 + x) / 2 ≤ kOf x v := by
  unfold kOf
  nlinarith [mul_nonneg (sub_nonneg.2 hv1) (sub_nonneg.2 hx1)]

/-- `k ≥ x`. -/
theorem x_le_kOf (x v : ℝ) (hx1 : x ≤ 1) (hv1 : v ≤ 1) : x ≤ kOf x v := by
  linarith [le_kOf x v hx1 hv1]

/-- `k ≥ 1/2`. -/
theorem half_le_kOf (x v : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hv1 : v ≤ 1) :
    1 / 2 ≤ kOf x v := by
  linarith [le_kOf x v hx1 hv1]

/-- The `A = 0` value `k (k - x p)` of `F` is at least `17/200`. -/
theorem fDet_zero_ge (x v : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    17 / 200 ≤ fDet x v 0 := by
  have hk := le_kOf x v hx1 hv1
  have hp := pPoly_le x v hx0 hx1 hv0 hv1
  have h1 : 17 / 100 ≤ kOf x v - x * pPoly x v := by nlinarith
  have h2 : 1 / 2 ≤ kOf x v := by linarith
  have e : fDet x v 0 = kOf x v * (kOf x v - x * pPoly x v) := by unfold fDet; ring
  rw [e]
  nlinarith

/-- The determinant test with `F ≥ 1/1000` for every `0 ≤ A ≤ 18 β (1 - x) - x`, `β = 1 - v/2`
(the expression is affine in `A`). -/
theorem one_div_thousand_le_fDet (x v A : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hv0 : 0 ≤ v)
    (hv1 : v ≤ 1) (hA0 : 0 ≤ A) (hA1 : A ≤ aMax x v) : 1 / 1000 ≤ fDet x v A := by
  have h0 := fDet_zero_ge x v hx0 hx1 hv0 hv1
  have h1 := one_div_thousand_le_fstar x v hx0 hx1 hv0 hv1
  rw [fstar_eq_fDet] at h1
  have hlin : ∀ B, fDet x v B = fDet x v 0 + B *
      (kOf x v * ((1 - 3 * x) * pPoly x v + x * (1 - x) * pDeriv x v) -
        v / 2 * x * (1 - x) * (1 + pPoly x v) ^ 2) := by
    intro B; unfold fDet; ring
  rw [hlin] at h1 ⊢
  rcases le_total 0 (kOf x v * ((1 - 3 * x) * pPoly x v + x * (1 - x) * pDeriv x v) -
      v / 2 * x * (1 - x) * (1 + pPoly x v) ^ 2) with hL | hL
  · nlinarith
  · nlinarith

end Dockery.Internal.Bernstein
