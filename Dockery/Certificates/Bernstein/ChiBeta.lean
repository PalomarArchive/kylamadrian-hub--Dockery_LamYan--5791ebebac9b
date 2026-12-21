/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Certificates.Bernstein.Defs

/-!
# The correction and Lemma 4.6.1 in the variables `(χ, β)`

The proof of Lemma 4.5.1 works at a fixed point with `β ∈ [1/2, 1]` and uses `χ` as the variable
along `ψ`, with `0 ≤ χ ≤ χ_max = qβ/(1 + qβ)`. Here we transport the correction `p` of (4.5.8),
its `χ`-derivative, the bounds (4.5.9) and the four inequalities (4.6.1) from the variables
`(u, v) = (χ/χ_max, 2(1 - β))` of §4.6 to `(χ, β)`, with `κ = 1 - (1 - β)(1 - χ)`,
`A_max = qβ(1 - χ) - χ` (4.5.3) and `D = 2 + 2qβ`.

The transported form of (4.6.1), `lemma461_chiBeta_of`, takes the `(u, v)` form as a hypothesis;
the unconditional version is in `Dockery.Certificates.Bernstein.Lemma461`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*
  (version of 21 December 2026), §4.5 ((4.5.3), (4.5.8), (4.5.9)) and §4.6 (Lemma 4.6.1).
-/

public section

namespace Dockery.Internal.CertB

/-- `χ_max = qβ/(1 + qβ)` (§4.5, Step 1). -/
@[expose] noncomputable def chiMaxB (β : ℝ) : ℝ := q * β / (1 + q * β)

/-- The correction (4.5.8) as a function of `(χ, β)`: `p(χ/χ_max, 2(1 - β))`. -/
@[expose] noncomputable def pCB (χ β : ℝ) : ℝ := pCorr (χ / chiMaxB β) (2 * (1 - β))

/-- Its `χ`-derivative at fixed `β`. -/
@[expose] noncomputable def dpCB (χ β : ℝ) : ℝ := dpChi (χ / chiMaxB β) (2 * (1 - β))

theorem chiMax_eq_chiMaxB (β : ℝ) : chiMax (2 * (1 - β)) = chiMaxB β := by
  unfold chiMax chiMaxB dD
  have : 2 + q * (2 - 2 * (1 - β)) = 2 * (1 + q * β) := by ring
  rw [this, show q * (2 - 2 * (1 - β)) = 2 * (q * β) by ring, mul_div_mul_left _ _ two_ne_zero]

theorem chiMaxB_pos {β : ℝ} (hβ : 0 < β) : 0 < chiMaxB β := by
  unfold chiMaxB q; positivity

/-- `∂_χ p` is the `χ`-derivative of `p(χ, β)` at fixed `β`. -/
theorem hasDerivAt_pCB (β χ : ℝ) : HasDerivAt (fun χ => pCB χ β) (dpCB χ β) χ := by
  have h := hasDerivAt_pCorr_chi (2 * (1 - β)) χ
  rw [chiMax_eq_chiMaxB] at h
  exact h

theorem div_chiMaxB_mem {χ β : ℝ} (hβ : 0 < β) (hχ0 : 0 ≤ χ) (hχ1 : χ ≤ chiMaxB β) :
    0 ≤ χ / chiMaxB β ∧ χ / chiMaxB β ≤ 1 := by
  have h := chiMaxB_pos hβ
  exact ⟨div_nonneg hχ0 h.le, (div_le_one h).mpr hχ1⟩

/-- (4.5.9), first bound: `|p| ≤ P = 1.02501` for `β ∈ [1/2, 1]`, `0 ≤ χ ≤ χ_max`. -/
theorem abs_pCB_le {χ β : ℝ} (hβ0 : 1 / 2 ≤ β) (hβ1 : β ≤ 1) (hχ0 : 0 ≤ χ)
    (hχ1 : χ ≤ chiMaxB β) : |pCB χ β| ≤ 1025010 / 10 ^ 6 := by
  obtain ⟨h0, h1⟩ := div_chiMaxB_mem (by linarith) hχ0 hχ1
  exact abs_pCorr_le h0 h1 (by linarith) (by linarith)

/-- (4.5.9), second bound: `|χ ∂_χ p| ≤ 10.417264 < 10.42` for `β ∈ [1/2, 1]`,
`0 ≤ χ ≤ χ_max`. -/
theorem abs_chi_mul_dpCB_le {χ β : ℝ} (hβ0 : 1 / 2 ≤ β) (hβ1 : β ≤ 1) (hχ0 : 0 ≤ χ)
    (hχ1 : χ ≤ chiMaxB β) : |χ * dpCB χ β| ≤ 10417264 / 10 ^ 6 := by
  obtain ⟨h0, h1⟩ := div_chiMaxB_mem (by linarith) hχ0 hχ1
  have hv1 : 2 * (1 - β) ≤ 1 := by linarith
  have hc := chi_mul_dpChi (u := χ / chiMaxB β) hv1
  have hχ : chi (χ / chiMaxB β) (2 * (1 - β)) = χ := by
    rw [chi, chiMax_eq_chiMaxB, div_mul_cancel₀ _ (chiMaxB_pos (by linarith)).ne']
  rw [hχ] at hc
  rw [dpCB, hc]
  exact abs_u_mul_dpCorr_le h0 h1 (by linarith) hv1

/-- The four inequalities (4.6.1) in the variables `(u, v)` of §4.6. -/
@[expose] def Ineq461 : Prop :=
  ∀ u v : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 →
    1 / 10 < dD v ^ 2 * fStar u v ∧
    1 / 100 < dD v * (kappa u v - chi u v * pCorr u v) ∧
    1 / 100 < dD v * (kappa u v + pCorr u v * aMax u v) ∧
    1 / 100 < dD v * (1 + pCorr u v * (1 - chi u v) * aMax u v)

/-- Lemma 4.6.1 in the variables `(χ, β)`, conditional on its `(u, v)` form `Ineq461`.
With `κ = 1 - (1 - β)(1 - χ)`, `A_max = qβ(1 - χ) - χ`, `D = 2 + 2qβ`, `p = pCB χ β`,
`∂_χ p = dpCB χ β` and
`F_* = κ(κ - χp) + A_max {κ[(1 - 3χ)p + χ(1 - χ)∂_χ p] - (1 - β)χ(1 - χ)(1 + p)²}`:
`D² F_* > 1/10`, `D(κ - χp) > 1/100`, `D(κ + p A_max) > 1/100`,
`D(1 + p(1 - χ)A_max) > 1/100`. -/
theorem lemma461_chiBeta_of (H : Ineq461) {χ β : ℝ} (hβ0 : 1 / 2 ≤ β) (hβ1 : β ≤ 1)
    (hχ0 : 0 ≤ χ) (hχ1 : χ ≤ chiMaxB β) :
    1 / 10 < (2 + 2 * q * β) ^ 2 *
      ((1 - (1 - β) * (1 - χ)) * ((1 - (1 - β) * (1 - χ)) - χ * pCB χ β) +
        (q * β * (1 - χ) - χ) * ((1 - (1 - β) * (1 - χ)) *
            ((1 - 3 * χ) * pCB χ β + χ * (1 - χ) * dpCB χ β) -
          (1 - β) * χ * (1 - χ) * (1 + pCB χ β) ^ 2)) ∧
    1 / 100 < (2 + 2 * q * β) * ((1 - (1 - β) * (1 - χ)) - χ * pCB χ β) ∧
    1 / 100 < (2 + 2 * q * β) * ((1 - (1 - β) * (1 - χ)) + pCB χ β * (q * β * (1 - χ) - χ)) ∧
    1 / 100 < (2 + 2 * q * β) * (1 + pCB χ β * (1 - χ) * (q * β * (1 - χ) - χ)) := by
  obtain ⟨h0, h1⟩ := div_chiMaxB_mem (by linarith) hχ0 hχ1
  set u := χ / chiMaxB β with hu
  set v := 2 * (1 - β) with hv
  have hpos := chiMaxB_pos (β := β) (by linarith)
  have hχ : chi u v = χ := by
    rw [chi, hv, chiMax_eq_chiMaxB, hu, div_mul_cancel₀ _ hpos.ne']
  have hD : dD v = 2 + 2 * q * β := by rw [dD, hv]; ring
  have hk : kappa u v = 1 - (1 - β) * (1 - χ) := by rw [kappa, hχ, hv]; ring
  have hA : aMax u v = q * β * (1 - χ) - χ := by
    have hq : 0 < 1 + q * β := by unfold q; positivity
    have hq0 : q ≠ 0 := by unfold q; norm_num
    have hβ : β ≠ 0 := by intro h; rw [h] at hβ0; norm_num at hβ0
    rw [aMax, betaV, hv, hu, chiMaxB]
    field_simp
    ring
  have hF : fStar u v = (1 - (1 - β) * (1 - χ)) * ((1 - (1 - β) * (1 - χ)) - χ * pCB χ β) +
        (q * β * (1 - χ) - χ) * ((1 - (1 - β) * (1 - χ)) *
            ((1 - 3 * χ) * pCB χ β + χ * (1 - χ) * dpCB χ β) -
          (1 - β) * χ * (1 - χ) * (1 + pCB χ β) ^ 2) := by
    rw [fStar, hk, hA, hχ]
    simp only [pCB, dpCB, ← hu, ← hv]
    ring
  obtain ⟨i1, i2, i3, i4⟩ := H u v h0 h1 (by linarith) (by linarith)
  rw [hD, hF] at i1
  rw [hD, hk, hχ] at i2
  rw [hD, hk, hA] at i3
  rw [hD, hχ, hA] at i4
  exact ⟨i1, i2, i3, i4⟩

end Dockery.Internal.CertB
