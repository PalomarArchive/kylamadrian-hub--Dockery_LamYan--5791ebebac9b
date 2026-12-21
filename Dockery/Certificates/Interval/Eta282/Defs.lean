/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.NestedGroups.Composition.EndpointReduction
public import Dockery.Frozen.Inputs.InputP9_eta282

/-!
# Lemma 3.3.3 (`η = 0.282`): the functions that depend on `η`

Only `A₁ = A - 2ηe^rC̄`, `B₀ = 1 - 2ηθ` and `B_*` of (3.3.10) depend on the reserve `η`. Here they
are defined with `η = 0.282`; all other functions are those of `Dockery.Internal.ALG5`.
`lemma41e` is Lemma 3.3.3 with these functions, and `lemma41e_iff` identifies it with the frozen
`Dockery.InputP9_eta282` (definitionally).

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, (3.3.5),
  (3.3.10) and Lemma 3.3.3.
-/

@[expose] public section

namespace Dockery.Internal.P9K2

open Set Dockery.Internal.ALG5

/-- `η = .282`. -/
noncomputable def cη2 : ℝ := 0.282

/-- `A₁ = A - 2ηe^r C̄` with `η = .282`. -/
noncomputable def A₁e (ω l : ℝ) : ℝ := Af ω l - 2 * cη2 * Real.exp (rω ω) * Cbarf ω l

/-- `B₀ = 1 - 2ηθ` with `η = .282`. -/
noncomputable def B₀e (ω : ℝ) : ℝ := 1 - 2 * cη2 * θω ω

/-- `B_*` of (3.3.10) with `η = .282`. -/
noncomputable def Bste (ω : ℝ) : ℝ := μf ω ^ 2 / (2 * B₀e ω) +
  (Real.exp (rω ω) - 1) ^ 2 * ∫ l in (0 : ℝ)..1, ω * Cbarf ω l ^ 2 / (2 * A₁e ω l)

/-- **Lemma 3.3.3 (`η = .282`)**, in the form of `ALG5.lemma41`. -/
def lemma41e : Prop :=
  (∀ ω ∈ Icc (0 : ℝ) 0.56, ∀ l ∈ Icc (0 : ℝ) 1, 0 < A₁e ω l ∧ 0 < B₀e ω) ∧
    ∀ ω ∈ Icc (0 : ℝ) 0.56, ∀ L ∈ Icc (0 : ℝ) 1, ∀ l ∈ Icc L 1,
      1 / 10000 ≤ pω ω + Gf ω L - ω * Cbarf ω l ^ 2 / (2 * Af ω l) -
        max (ℓ₀f ω L) (ℓ₁f ω L + 2 * (1 - L) * Bste ω)

/-- `lemma41e` is the frozen `Dockery.InputP9_eta282`. -/
theorem lemma41e_iff : lemma41e ↔ Dockery.InputP9_eta282 := Iff.rfl

end Dockery.Internal.P9K2
