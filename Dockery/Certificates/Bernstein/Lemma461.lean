/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Certificates.Bernstein.Checker
public import Dockery.Certificates.Bernstein.ChiBeta
public import Dockery.Certificates.Bernstein.Polys

/-!
# Lemma 4.6.1 (Bernstein bounds)

For `(u, v) ∈ [0, 1]²`, with `q = 199/10`, `D = 2 + q(2 - v)`, `χ = u q(2 - v)/D`,
`κ = 1 - (v/2)(1 - χ)`, `A_max = qβ(1 - u)` (`β = 1 - v/2`), `p` of (4.5.8) and `F_*` of
Lemma 4.6.1:
`D² F_* > 1/10`, `D(κ - χp) > 1/100`, `D(κ + pA_max) > 1/100`, `D(1 + p(1 - χ)A_max) > 1/100`.

Proof as in Appendix D: each left side is rewritten by (D.1) as a polynomial with rational
coefficients (`Dockery.Certificates.Bernstein.Polys`), and the verified Bernstein subdivision
checker `Dockery.Internal.CertA.check` (depth 14) certifies the bound; the checker runs in the
kernel (`decide +kernel`). We also give the form in the variables `(χ, β)` used in the proof of
Lemma 4.5.1.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*
  (version of 21 December 2026), §4.6 (Lemma 4.6.1, (4.6.1)) and Appendix D ((D.1), (D.2)).
-/

public section

namespace Dockery.Internal.CertB

open Dockery.Internal.CertA

theorem check_e1P : check e1P (1 / 10) 14 = true := by decide +kernel

theorem check_e2P : check e2P (1 / 100) 14 = true := by decide +kernel

theorem check_e3P : check e3P (1 / 100) 14 = true := by decide +kernel

theorem check_e4P : check e4P (1 / 100) 14 = true := by decide +kernel

/-- **Lemma 4.6.1** (Bernstein bounds), in the variables `(u, v) ∈ [0, 1]²` of §4.6. -/
theorem lemma461 {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    1 / 10 < dD v ^ 2 * fStar u v ∧
    1 / 100 < dD v * (kappa u v - chi u v * pCorr u v) ∧
    1 / 100 < dD v * (kappa u v + pCorr u v * aMax u v) ∧
    1 / 100 < dD v * (1 + pCorr u v * (1 - chi u v) * aMax u v) := by
  have h1 := check_sound check_e1P u v hu0 hu1 hv0 hv1
  have h2 := check_sound check_e2P u v hu0 hu1 hv0 hv1
  have h3 := check_sound check_e3P u v hu0 hu1 hv0 hv1
  have h4 := check_sound check_e4P u v hu0 hu1 hv0 hv1
  rw [evalR_e1P, ← sq_dD_mul_fStar hv1] at h1
  rw [evalR_e2P, ← dD_mul_kappa_sub hv1] at h2
  rw [evalR_e3P, ← dD_mul_kappa_add hv1] at h3
  rw [evalR_e4P, ← dD_mul_one_add hv1] at h4
  push_cast at h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

/-- Lemma 4.6.1 as the proposition `Ineq461`. -/
theorem lemma461_holds : Ineq461 := fun _ _ hu0 hu1 hv0 hv1 => lemma461 hu0 hu1 hv0 hv1

/-- **Lemma 4.6.1** in the variables `(χ, β)` of the proof of Lemma 4.5.1: for
`β ∈ [1/2, 1]` and `0 ≤ χ ≤ χ_max = qβ/(1 + qβ)`, with `κ = 1 - (1 - β)(1 - χ)`,
`A_max = qβ(1 - χ) - χ`, `D = 2 + 2qβ`, `p = pCB χ β`, `∂_χ p = dpCB χ β`:
`D² F_* > 1/10`, `D(κ - χp) > 1/100`, `D(κ + pA_max) > 1/100`, `D(1 + p(1 - χ)A_max) > 1/100`. -/
theorem lemma461_chiBeta {χ β : ℝ} (hβ0 : 1 / 2 ≤ β) (hβ1 : β ≤ 1) (hχ0 : 0 ≤ χ)
    (hχ1 : χ ≤ chiMaxB β) :
    1 / 10 < (2 + 2 * q * β) ^ 2 *
      ((1 - (1 - β) * (1 - χ)) * ((1 - (1 - β) * (1 - χ)) - χ * pCB χ β) +
        (q * β * (1 - χ) - χ) * ((1 - (1 - β) * (1 - χ)) *
            ((1 - 3 * χ) * pCB χ β + χ * (1 - χ) * dpCB χ β) -
          (1 - β) * χ * (1 - χ) * (1 + pCB χ β) ^ 2)) ∧
    1 / 100 < (2 + 2 * q * β) * ((1 - (1 - β) * (1 - χ)) - χ * pCB χ β) ∧
    1 / 100 < (2 + 2 * q * β) * ((1 - (1 - β) * (1 - χ)) + pCB χ β * (q * β * (1 - χ) - χ)) ∧
    1 / 100 < (2 + 2 * q * β) * (1 + pCB χ β * (1 - χ) * (q * β * (1 - χ) - χ)) :=
  lemma461_chiBeta_of lemma461_holds hβ0 hβ1 hχ0 hχ1

end Dockery.Internal.CertB
