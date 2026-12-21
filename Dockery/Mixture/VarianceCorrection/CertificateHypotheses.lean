/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Mixture.VarianceCorrection.Lemma451Pointwise
public import Dockery.Certificates.Bernstein.ChiBeta

/-!
# The correction (4.5.8) satisfies the hypotheses of Lemma 4.5.1

The correction `p` of (4.5.8) (`Dockery.Internal.CertB.pCB`, with `χ`-derivative `dpCB`)
satisfies `CorrHyp`, relative to the four inequalities (4.6.1) of Lemma 4.6.1 in `(u, v)` form
(`Dockery.Internal.CertB.Ineq461`, a hypothesis here until its certificate is available).

## Main statements

* `Dockery.Internal.MIX.corrHyp_pCB_of`: `Ineq461 → CorrHyp pCB dpCB`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §4.5 ((4.5.8), (4.5.9)) and §4.6 (Lemma 4.6.1).
-/

public section

namespace Dockery.Internal.MIX

open Dockery.Internal.CertB Dockery.Internal.ALG3

theorem qMix_eq : qMix = Dockery.Internal.CertB.q := by
  unfold qMix Dockery.Internal.CertB.q; rfl

/-- **The correction (4.5.8) satisfies the hypotheses of Lemma 4.5.1**, relative to the
inequalities (4.6.1) (`Ineq461`). -/
theorem corrHyp_pCB_of (H : Ineq461) : CorrHyp pCB dpCB where
  deriv χ β := hasDerivAt_pCB β χ
  bound χ β hβ0 hβ1 hχ0 hχ1 := by
    have hχ1' : χ ≤ chiMaxB β := by rw [chiMaxB, ← qMix_eq]; exact hχ1
    obtain ⟨i1, i2, i3, i4⟩ := lemma461_chiBeta_of H hβ0 hβ1 hχ0 hχ1'
    have hP := abs_pCB_le hβ0 hβ1 hχ0 hχ1'
    simp only [← qMix_eq] at i1 i2 i3 i4
    refine ⟨by norm_num at hP ⊢; exact hP, ?_, ?_, ?_, ?_⟩
    · refine lt_of_lt_of_eq i1 ?_
      unfold dMix fStarMix fGen kappaMix aMaxMix
      ring
    · exact i2
    · exact i3
    · exact i4

end Dockery.Internal.MIX
