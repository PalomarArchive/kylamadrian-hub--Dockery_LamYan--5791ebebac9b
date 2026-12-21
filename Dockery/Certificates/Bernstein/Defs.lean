/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-!
# The variance correction of Section 4.5 and the expressions of Appendix D

Throughout `q = 199/10` and `(u, v) ∈ [0, 1]²`. We define the correction
`p = 10⁻⁶ ∑_{j ≤ 12, l ≤ 2} c_{jl} T_j(2u - 1) T_l(2v - 1)` of (4.5.8) with the integers `c_{jl}` of
Table D.1, its `u`-derivative, and the quantities `D = 2 + q(2 - v)`, `χ_max = q(2 - v)/D`,
`χ = u χ_max`, `κ = 1 - (v/2)(1 - χ)`, `β = 1 - v/2`, `A_max = q β (1 - u)` of Lemma 4.6.1 and
Appendix D, and the function `F_*` of Lemma 4.6.1.

We prove
* the bounds (4.5.9): `|p| ≤ 10⁻⁶ ∑ |c_{jl}| = 1.02501` and
  `|u ∂_u p| ≤ 10⁻⁶ ∑ 2 j² |c_{jl}| = 10.417264` on `[0, 1]²` (by `|T_j| ≤ 1` and Markov's
  inequality `|T_j'| ≤ j²` on `[-1, 1]`);
* that `∂_u p` is the `u`-derivative of `p`, and that `χ ∂_χ p = u ∂_u p` at fixed `v` (D.1);
* the identities (D.1) and the rewriting of the four left sides of (4.6.1) as polynomials.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*
  (version of 21 December 2026), §4.5 ((4.5.8), (4.5.9)), §4.6 (Lemma 4.6.1) and Appendix D
  ((D.1), Table D.1).
-/

public section

namespace Dockery.Internal.CertB

open Polynomial Polynomial.Chebyshev

/-- `q = 199/10` (Section 4). -/
@[expose] noncomputable def q : ℝ := 199 / 10

/-- The integers `c_{jl}` of Table D.1 (`j ≤ 12`, `l ≤ 2`). -/
@[expose] def cTab : Fin 13 → Fin 3 → ℤ :=
  ![![195462, 12085, 39672], ![143623, 139065, 123258], ![70212, 57817, 42160],
    ![20838, 24682, 48073], ![13705, 17624, 17616], ![6233, 11185, 8000],
    ![3437, 4625, 4849], ![5922, 2316, -1895], ![1140, 412, 1424],
    ![2321, 709, -1740], ![417, -616, 703], ![490, 19, -351], ![-3, -136, 175]]

/-- `T_n(x)` for the real Chebyshev polynomial of the first kind (`T_n(cos s) = cos(n s)`). -/
@[expose] noncomputable def chebT (n : ℕ) (x : ℝ) : ℝ := (T ℝ (n : ℤ)).eval x

/-- The derivative `T_n'(x)`. -/
@[expose] noncomputable def chebT' (n : ℕ) (x : ℝ) : ℝ := (derivative (T ℝ (n : ℤ))).eval x

/-- The correction (4.5.8): `p = 10⁻⁶ ∑_{j ≤ 12} ∑_{l ≤ 2} c_{jl} T_j(2u - 1) T_l(2v - 1)`. -/
@[expose] noncomputable def pCorr (u v : ℝ) : ℝ :=
  (∑ j : Fin 13, ∑ l : Fin 3,
      (cTab j l : ℝ) * chebT j (2 * u - 1) * chebT l (2 * v - 1)) / 10 ^ 6

/-- The `u`-derivative `∂_u p = 10⁻⁶ ∑ c_{jl} 2 T_j'(2u - 1) T_l(2v - 1)`. -/
@[expose] noncomputable def dpCorr (u v : ℝ) : ℝ :=
  (∑ j : Fin 13, ∑ l : Fin 3,
      (cTab j l : ℝ) * (2 * chebT' j (2 * u - 1)) * chebT l (2 * v - 1)) / 10 ^ 6

/-- `D = 2 + q(2 - v)` (Lemma 4.6.1). -/
@[expose] noncomputable def dD (v : ℝ) : ℝ := 2 + q * (2 - v)

/-- `β = 1 - v/2` (so `v = 2(1 - β)`). -/
@[expose] noncomputable def betaV (v : ℝ) : ℝ := 1 - v / 2

/-- `χ_max = q(2 - v)/D` (Lemma 4.6.1). -/
@[expose] noncomputable def chiMax (v : ℝ) : ℝ := q * (2 - v) / dD v

/-- `χ = u χ_max`. -/
@[expose] noncomputable def chi (u v : ℝ) : ℝ := u * chiMax v

/-- `κ = 1 - (v/2)(1 - χ)`. -/
@[expose] noncomputable def kappa (u v : ℝ) : ℝ := 1 - v / 2 * (1 - chi u v)

/-- `A_max = q β (1 - u)`. -/
@[expose] noncomputable def aMax (u v : ℝ) : ℝ := q * betaV v * (1 - u)

/-- `∂_χ p` at fixed `v`, at the point `χ = u χ_max`: `∂_u p / χ_max`. -/
@[expose] noncomputable def dpChi (u v : ℝ) : ℝ := dpCorr u v / chiMax v

/-- `F_* = κ(κ - χp) + A_max {κ[(1 - 3χ)p + χ(1 - χ)∂_χ p] - (v/2) χ(1 - χ)(1 + p)²}`
(Lemma 4.6.1). -/
@[expose] noncomputable def fStar (u v : ℝ) : ℝ :=
  kappa u v * (kappa u v - chi u v * pCorr u v) +
    aMax u v * (kappa u v * ((1 - 3 * chi u v) * pCorr u v +
        chi u v * (1 - chi u v) * dpChi u v) -
      v / 2 * chi u v * (1 - chi u v) * (1 + pCorr u v) ^ 2)

/-! ### The bounds (4.5.9) -/

theorem abs_chebT_le {n : ℕ} {x : ℝ} (hx : |x| ≤ 1) : |chebT n x| ≤ 1 :=
  abs_eval_T_real_le_one _ hx

/-- Markov's inequality for `T_n`: `|T_n'(x)| ≤ n²` on `[-1, 1]`. -/
theorem abs_chebT'_le {n : ℕ} {x : ℝ} (hx : |x| ≤ 1) : |chebT' n x| ≤ (n : ℝ) ^ 2 := by
  have h := abs_iterate_derivative_T_real_le (n : ℤ) 1 hx
  simp only [Function.iterate_one, derivative_T_eval_one] at h
  simpa [chebT'] using h

theorem abs_two_mul_sub_one_le {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : |2 * u - 1| ≤ 1 :=
  abs_le.mpr ⟨by linarith, by linarith⟩

/-- `∑_{j,l} |c_{jl}| = 1025010` (Table D.1). -/
theorem sum_abs_cTab : ∑ j : Fin 13, ∑ l : Fin 3, |cTab j l| = 1025010 := by decide

/-- `∑_{j,l} 2 j² |c_{jl}| = 10417264` (Table D.1). -/
theorem sum_two_sq_abs_cTab :
    ∑ j : Fin 13, ∑ l : Fin 3, 2 * ((j : ℕ) : ℤ) ^ 2 * |cTab j l| = 10417264 := by decide

/-- The first bound of (4.5.9): `|p| ≤ P = 10⁻⁶ ∑ |c_{jl}| = 1.02501` on `[0, 1]²`. -/
theorem abs_pCorr_le {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    |pCorr u v| ≤ 1025010 / 10 ^ 6 := by
  have hu := abs_two_mul_sub_one_le hu0 hu1
  have hv := abs_two_mul_sub_one_le hv0 hv1
  have key : |∑ j : Fin 13, ∑ l : Fin 3,
      (cTab j l : ℝ) * chebT j (2 * u - 1) * chebT l (2 * v - 1)| ≤ 1025010 := by
    calc _ ≤ ∑ j : Fin 13, |∑ l : Fin 3,
          (cTab j l : ℝ) * chebT j (2 * u - 1) * chebT l (2 * v - 1)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin 13, ∑ l : Fin 3, |(cTab j l : ℝ)| := by
          refine Finset.sum_le_sum fun j _ => ?_
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
          rw [abs_mul, abs_mul]
          have h1 := abs_chebT_le (n := j) hu
          have h2 := abs_chebT_le (n := l) hv
          calc |(cTab j l : ℝ)| * |chebT j (2 * u - 1)| * |chebT l (2 * v - 1)|
              ≤ |(cTab j l : ℝ)| * 1 * 1 := by gcongr
            _ = _ := by ring
      _ = 1025010 := by exact_mod_cast sum_abs_cTab
  rw [pCorr, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 10 ^ 6)]
  exact div_le_div_of_nonneg_right key (by norm_num)

/-- `|∂_u p| ≤ 10⁻⁶ ∑ 2 j² |c_{jl}|` on `[0, 1]²` (Markov's inequality). -/
theorem abs_dpCorr_le {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    |dpCorr u v| ≤ 10417264 / 10 ^ 6 := by
  have hu := abs_two_mul_sub_one_le hu0 hu1
  have hv := abs_two_mul_sub_one_le hv0 hv1
  have key : |∑ j : Fin 13, ∑ l : Fin 3,
      (cTab j l : ℝ) * (2 * chebT' j (2 * u - 1)) * chebT l (2 * v - 1)| ≤ 10417264 := by
    calc _ ≤ ∑ j : Fin 13, |∑ l : Fin 3,
          (cTab j l : ℝ) * (2 * chebT' j (2 * u - 1)) * chebT l (2 * v - 1)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin 13, ∑ l : Fin 3, 2 * (((j : ℕ) : ℤ) : ℝ) ^ 2 * |(cTab j l : ℝ)| := by
          refine Finset.sum_le_sum fun j _ => ?_
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
          rw [abs_mul, abs_mul, abs_mul, abs_two]
          have h1 := abs_chebT'_le (n := j) hu
          have h2 := abs_chebT_le (n := l) hv
          push_cast
          calc |(cTab j l : ℝ)| * (2 * |chebT' j (2 * u - 1)|) * |chebT l (2 * v - 1)|
              ≤ |(cTab j l : ℝ)| * (2 * ((j : ℕ) : ℝ) ^ 2) * 1 := by gcongr
            _ = _ := by ring
      _ = 10417264 := by exact_mod_cast sum_two_sq_abs_cTab
  rw [dpCorr, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 10 ^ 6)]
  exact div_le_div_of_nonneg_right key (by norm_num)

/-- The second bound of (4.5.9), in the variable `u`:
`|u ∂_u p| ≤ 10⁻⁶ ∑ 2 j² |c_{jl}| = 10.417264 < 10.42` on `[0, 1]²`. -/
theorem abs_u_mul_dpCorr_le {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v)
    (hv1 : v ≤ 1) : |u * dpCorr u v| ≤ 10417264 / 10 ^ 6 := by
  rw [abs_mul, abs_of_nonneg hu0]
  calc u * |dpCorr u v| ≤ 1 * (10417264 / 10 ^ 6) := by
        gcongr
        exact abs_dpCorr_le hu0 hu1 hv0 hv1
    _ = _ := one_mul _

/-! ### Derivatives -/

/-- `∂_u p` is the `u`-derivative of `p` at fixed `v`. -/
theorem hasDerivAt_pCorr (u v : ℝ) :
    HasDerivAt (fun u => pCorr u v) (dpCorr u v) u := by
  have hlin : HasDerivAt (fun u : ℝ => 2 * u - 1) 2 u := by
    simpa using HasDerivAt.sub_const 1 (HasDerivAt.const_mul 2 (hasDerivAt_id u))
  have hj : ∀ j : Fin 13, HasDerivAt (fun u => chebT j (2 * u - 1))
      (chebT' j (2 * u - 1) * 2) u := fun j => by
    have h := HasDerivAt.comp u (Polynomial.hasDerivAt (T ℝ ((j : ℕ) : ℤ)) (2 * u - 1)) hlin
    exact h
  unfold pCorr dpCorr
  refine HasDerivAt.div_const ?_ _
  refine HasDerivAt.fun_sum fun j _ => HasDerivAt.fun_sum fun l _ => ?_
  convert HasDerivAt.mul_const (HasDerivAt.const_mul (cTab j l : ℝ) (hj j))
    (chebT l (2 * v - 1)) using 1
  ring

theorem two_add_q_le_dD {v : ℝ} (hv1 : v ≤ 1) : 2 + q ≤ dD v := by
  unfold dD q; nlinarith

theorem dD_pos {v : ℝ} (hv1 : v ≤ 1) : 0 < dD v := by
  have := two_add_q_le_dD hv1; unfold q at this; linarith

theorem dD_le {v : ℝ} (hv0 : 0 ≤ v) : dD v ≤ 209 / 5 := by
  unfold dD q; nlinarith

theorem chiMax_pos {v : ℝ} (hv1 : v ≤ 1) : 0 < chiMax v := by
  unfold chiMax
  have := dD_pos hv1
  have : 0 < q * (2 - v) := by unfold q; nlinarith
  positivity

/-- At fixed `v`, `χ ↦ p(χ/χ_max, v)` has derivative `∂_χ p = ∂_u p / χ_max` (D.1). -/
theorem hasDerivAt_pCorr_chi (v χ : ℝ) :
    HasDerivAt (fun χ => pCorr (χ / chiMax v) v) (dpChi (χ / chiMax v) v) χ := by
  have hl : HasDerivAt (fun χ : ℝ => χ / chiMax v) (1 / chiMax v) χ := by
    simpa [div_eq_mul_inv] using HasDerivAt.mul_const (hasDerivAt_id χ) (chiMax v)⁻¹
  have h := HasDerivAt.comp χ (hasDerivAt_pCorr (χ / chiMax v) v) hl
  convert h using 1
  · rfl
  · change dpCorr (χ / chiMax v) v / chiMax v = dpCorr (χ / chiMax v) v * (1 / chiMax v)
    ring

/-! ### The identities (D.1) and the four polynomials -/

/-- (D.1): `D χ = u q (2 - v)`. -/
theorem dD_mul_chi {u v : ℝ} (hv1 : v ≤ 1) : dD v * chi u v = u * q * (2 - v) := by
  have := (dD_pos hv1).ne'
  unfold chi chiMax; field_simp

/-- From (D.1): `D (1 - χ) = D - u q (2 - v)`. -/
theorem dD_mul_one_sub_chi {u v : ℝ} (hv1 : v ≤ 1) :
    dD v * (1 - chi u v) = dD v - u * q * (2 - v) := by
  rw [mul_one_sub, dD_mul_chi hv1]

/-- (D.1): `D κ = D - (v/2) D(1 - χ)`. -/
theorem dD_mul_kappa (u v : ℝ) : dD v * kappa u v = dD v - v / 2 * (dD v * (1 - chi u v)) := by
  unfold kappa; ring

/-- Lemma 4.6.1 (`β = 1 - v/2`): `A_max = (q/2)(2 - v)(1 - u)`. -/
theorem aMax_eq (u v : ℝ) : aMax u v = q / 2 * (2 - v) * (1 - u) := by
  unfold aMax betaV; ring

/-- (D.1): `χ ∂_χ p = u ∂_u p`. -/
theorem chi_mul_dpChi {u v : ℝ} (hv1 : v ≤ 1) : chi u v * dpChi u v = u * dpCorr u v := by
  have := (chiMax_pos hv1).ne'
  unfold chi dpChi; field_simp

/-- Shorthand for the `D`-scaled quantities of (D.1), as polynomials in `u`, `v`. -/
@[expose] noncomputable def eDchi (u v : ℝ) : ℝ := u * q * (2 - v)

/-- `D(1 - χ) = D - u q (2 - v)`. -/
@[expose] noncomputable def eD1chi (u v : ℝ) : ℝ := dD v - eDchi u v

/-- `D κ = D - (v/2) D(1 - χ)`. -/
@[expose] noncomputable def eDkappa (u v : ℝ) : ℝ := dD v - v / 2 * eD1chi u v

/-- `A_max = (q/2)(2 - v)(1 - u)`. -/
@[expose] noncomputable def eAmax (u v : ℝ) : ℝ := q / 2 * (2 - v) * (1 - u)

/-- The first polynomial of Appendix D: `D² F_*`. -/
@[expose] noncomputable def e1 (u v : ℝ) : ℝ :=
  eDkappa u v * (eDkappa u v - eDchi u v * pCorr u v) +
    eAmax u v * (eDkappa u v * ((dD v - 3 * eDchi u v) * pCorr u v +
        u * eD1chi u v * dpCorr u v) -
      v / 2 * eDchi u v * eD1chi u v * (1 + pCorr u v) ^ 2)

/-- The second polynomial of Appendix D: `D(κ - χ p)`. -/
@[expose] noncomputable def e2 (u v : ℝ) : ℝ := eDkappa u v - eDchi u v * pCorr u v

/-- The third polynomial of Appendix D: `D(κ + p A_max)`. -/
@[expose] noncomputable def e3 (u v : ℝ) : ℝ := eDkappa u v + dD v * pCorr u v * eAmax u v

/-- The fourth polynomial of Appendix D: `D(1 + p(1 - χ)A_max)`. -/
@[expose] noncomputable def e4 (u v : ℝ) : ℝ := dD v + pCorr u v * eD1chi u v * eAmax u v

theorem eAmax_eq (u v : ℝ) : eAmax u v = aMax u v := (aMax_eq u v).symm

theorem eDchi_eq {u v : ℝ} (hv1 : v ≤ 1) : eDchi u v = dD v * chi u v :=
  (dD_mul_chi hv1).symm

theorem eD1chi_eq {u v : ℝ} (hv1 : v ≤ 1) : eD1chi u v = dD v * (1 - chi u v) := by
  rw [eD1chi, eDchi_eq hv1]; ring

theorem eDkappa_eq {u v : ℝ} (hv1 : v ≤ 1) : eDkappa u v = dD v * kappa u v := by
  rw [eDkappa, eD1chi_eq hv1, dD_mul_kappa]

/-- Appendix D, first polynomial: `D² F_*` equals the expression `e1`. -/
theorem sq_dD_mul_fStar {u v : ℝ} (hv1 : v ≤ 1) : dD v ^ 2 * fStar u v = e1 u v := by
  have hc := chi_mul_dpChi (u := u) hv1
  have hdu : u * eD1chi u v * dpCorr u v = dD v * (1 - chi u v) * (chi u v * dpChi u v) := by
    rw [hc, eD1chi_eq hv1]; ring
  rw [e1, hdu, eDkappa_eq hv1, eDchi_eq hv1, eD1chi_eq hv1, eAmax_eq, fStar]
  ring

/-- Appendix D: `D(κ - χ p)` equals `e2`. -/
theorem dD_mul_kappa_sub {u v : ℝ} (hv1 : v ≤ 1) :
    dD v * (kappa u v - chi u v * pCorr u v) = e2 u v := by
  rw [e2, eDkappa_eq hv1, eDchi_eq hv1]; ring

/-- Appendix D: `D(κ + p A_max)` equals `e3`. -/
theorem dD_mul_kappa_add {u v : ℝ} (hv1 : v ≤ 1) :
    dD v * (kappa u v + pCorr u v * aMax u v) = e3 u v := by
  rw [e3, eDkappa_eq hv1, eAmax_eq]; ring

/-- Appendix D: `D(1 + p(1 - χ)A_max)` equals `e4`. -/
theorem dD_mul_one_add {u v : ℝ} (hv1 : v ≤ 1) :
    dD v * (1 + pCorr u v * (1 - chi u v) * aMax u v) = e4 u v := by
  rw [e4, eD1chi_eq hv1, eAmax_eq]; ring

end Dockery.Internal.CertB
