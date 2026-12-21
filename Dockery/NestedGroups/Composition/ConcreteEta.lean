/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.NestedGroups.Composition.ConcreteForms
public import Dockery.Frozen.Inputs.InputP9
public import Dockery.Frozen.Inputs.InputP9_eta282
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-!
# The computer step and the cost `B_*` with the reserve `η` as a parameter

Only `A₁ = A - 2ηe^rC̄`, `B₀ = 1 - 2ηθ` and `B_*` (joint paper (3.3.5), (3.3.10)) depend on the
reserve `η` (the joint paper's Lemma 3.3.3 uses `η = .282`; its Appendix B.4 also records the
computation at `η = .141`). Here they are defined for every `η`; all other coefficient functions
are those of `Dockery.Internal.ALG5`. `lemma41p η` is the computer step (`A₁ > 0`, `B₀ > 0` and
the scalar inequality (3.3.13)) with these functions:
`lemma41p ALG5.cη` is `ALG5.lemma41` (`η = .141`) and `lemma41p 0.282` is the frozen
`Dockery.InputP9_eta282`, both definitionally.

The concrete bounds `densityRemainder_ge_concrete`, `lemma41_kSup`, `reduction_kSup` of
`Dockery.Internal.ALG8.ConcreteForms` are restated for general `η` (same proofs).

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, (3.3.5),
  (3.3.8)–(3.3.13), Lemma 3.3.3 and Appendix B.4.
-/

public section

namespace Dockery.Internal.Port3

open Set MeasureTheory Real
open Dockery.Internal.ALG1 Dockery.Internal.ALG5 Dockery.Internal.ALG8

/-- `A₁ = A - 2ηe^r C̄` with reserve `η`. -/
@[expose] noncomputable def A₁p (η ω l : ℝ) : ℝ :=
  Af ω l - 2 * η * Real.exp (rω ω) * Cbarf ω l

/-- `B₀ = 1 - 2ηθ` with reserve `η`. -/
@[expose] noncomputable def B₀p (η ω : ℝ) : ℝ := 1 - 2 * η * θω ω

/-- `B_*` of (3.3.10) with reserve `η`. -/
@[expose] noncomputable def Bstp (η ω : ℝ) : ℝ := μf ω ^ 2 / (2 * B₀p η ω) +
  (Real.exp (rω ω) - 1) ^ 2 * ∫ l in (0 : ℝ)..1, ω * Cbarf ω l ^ 2 / (2 * A₁p η ω l)

/-- **The computer step with reserve `η`**, in the form of `ALG5.lemma41`. -/
@[expose] def lemma41p (η : ℝ) : Prop :=
  (∀ ω ∈ Icc (0 : ℝ) 0.56, ∀ l ∈ Icc (0 : ℝ) 1, 0 < A₁p η ω l ∧ 0 < B₀p η ω) ∧
    ∀ ω ∈ Icc (0 : ℝ) 0.56, ∀ L ∈ Icc (0 : ℝ) 1, ∀ l ∈ Icc L 1,
      1 / 10000 ≤ pω ω + Gf ω L - ω * Cbarf ω l ^ 2 / (2 * Af ω l) -
        max (ℓ₀f ω L) (ℓ₁f ω L + 2 * (1 - L) * Bstp η ω)

/-- At `η = .141` this is `ALG5.lemma41`, i.e. the frozen `Dockery.InputP9`. -/
theorem lemma41p_cη_iff : lemma41p cη ↔ lemma41 := Iff.rfl

/-- At `η = .141` this is the frozen `Dockery.InputP9`. -/
theorem lemma41p_cη_iff_inputP9 : lemma41p cη ↔ Dockery.InputP9 := Iff.rfl

/-- At `η = .282` this is the frozen `Dockery.InputP9_eta282`. -/
theorem lemma41p_eta282_iff : lemma41p 0.282 ↔ Dockery.InputP9_eta282 := Iff.rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {N : ℕ} {lam : ℕ → ℝ}

/-- The cost density `ωC̄²/(2A₁)` of `B_*` is continuous on `[0, 1]` where `A₁ > 0`. -/
theorem continuousOn_costDensityp {η ω : ℝ} (hA₁ : ∀ l ∈ Icc (0 : ℝ) 1, 0 < A₁p η ω l) :
    ContinuousOn (fun l => ω * Cbarf ω l ^ 2 / (2 * A₁p η ω l)) (Icc 0 1) := by
  have hC := continuous_Cbarf ω
  have hA := continuous_Af ω
  have hA₁c : Continuous fun l => A₁p η ω l := by unfold A₁p; fun_prop
  exact (by fun_prop : Continuous fun l => ω * Cbarf ω l ^ 2).continuousOn.div
    (by fun_prop : Continuous fun l => 2 * A₁p η ω l).continuousOn
    fun l hl => by have := hA₁ l hl; positivity

/-- **The bound by `B_*`** for the concrete coefficients and reserve `η`, from `A₁ > 0`. -/
theorem densityRemainder_ge_concretep {η : ℝ} (h41 : lemma41p η) {ω κ P : ℝ}
    (hω : ω ∈ Icc (0 : ℝ) 0.56) (X : ℕ → ℝ) (W : ℕ → E) (h : E)
    (hlam0 : lam 0 = 1) (hlamN : lam (N + 1) = 0) (hanti : ∀ i ≤ N, lam (i + 1) ≤ lam i)
    (hX0 : ∀ i ≤ N, 0 ≤ X i) (hX1 : ∀ i ≤ N, X i ≤ 1) (hκ0 : 0 ≤ κ)
    (hκ : κ ≤ (exp (rω ω) - 1) * P) :
    -((exp (rω ω) - 1) ^ 2 * P ^ 2 *
        (∫ l in (0 : ℝ)..1, ω * Cbarf ω l ^ 2 / (2 * A₁p η ω l)) * ‖h‖ ^ 2) ≤
      ∫ l in (0 : ℝ)..1, ((ω * Af ω l * stepFn N lam X l / 2 -
          η * exp (rω ω) * (ω * Cbarf ω l) * stepFn N lam X l) * ‖stepFn N lam W l‖ ^ 2 -
        ω * Cbarf ω l * stepFn N lam X l * κ * inner ℝ h (stepFn N lam W l)) := by
  have hA := continuous_Af ω
  have hC := continuous_Cbarf ω
  have hA₁ : ∀ l ∈ Icc (0 : ℝ) 1, 0 < A₁p η ω l := fun l hl => (h41.1 ω hω l hl).1
  exact densityRemainder_ge (A := Af ω) (Cb := Cbarf ω) (η := η) (r := rω ω) X W h hlam0
    hlamN hanti hω.1 hA₁ hX0 hX1 hκ0 hκ
    ((by fun_prop : Continuous fun l => ω * Af ω l).intervalIntegrable 0 1)
    ((by fun_prop : Continuous fun l => ω * Cbarf ω l).intervalIntegrable 0 1)
    ((continuousOn_costDensityp hA₁).intervalIntegrable_of_Icc zero_le_one)

/-- The computer step with reserve `η` (required at every `λ ∈ [L, 1]`) gives the endpoint
inequality with the supremum `K(L) = −Î_3` of (3.3.10). -/
theorem lemma41p_kSup {η : ℝ} (h41 : lemma41p η) {ω L : ℝ} (hω : ω ∈ Icc (0 : ℝ) 0.56)
    (hL : L ∈ Icc (0 : ℝ) 1) :
    1 / 10000 ≤ pω ω + Gf ω L - kSup (fun l => ω * Cbarf ω l ^ 2 / (2 * Af ω l)) L -
      max (ℓ₀f ω L) (ℓ₁f ω L + 2 * (1 - L) * Bstp η ω) := by
  have hK : kSup (fun l => ω * Cbarf ω l ^ 2 / (2 * Af ω l)) L ≤
      pω ω + Gf ω L - max (ℓ₀f ω L) (ℓ₁f ω L + 2 * (1 - L) * Bstp η ω) - 1 / 10000 := by
    refine csSup_le ⟨_, mem_image_of_mem _ (right_mem_Icc.2 hL.2)⟩ ?_
    rintro _ ⟨l, hl, rfl⟩
    linarith [h41.2 ω hω L hL l hl]
  linarith

/-- **Reduction to the two endpoints `M ∈ {0, 1 − L}`** (joint paper (3.3.13)), with reserve `η` and
the paper's `K(L)`. -/
theorem reduction_kSupp {η : ℝ} (h41 : lemma41p η) {ω L M : ℝ} (hω : ω ∈ Icc (0 : ℝ) 0.56)
    (hL : L ∈ Icc (0 : ℝ) 1) (hM : M ∈ Icc 0 (1 - L)) :
    1 / 10000 ≤ pω ω + Gf ω L - kSup (fun l => ω * Cbarf ω l ^ 2 / (2 * Af ω l)) L -
      ell (Hf ω L) (dRate ω L) (pω ω) L M - 2 * M * Bstp η ω := by
  rw [dRate_eq hω hL.1]
  exact reduction_abstract (Hf_nonneg hω hL.1) hL.1 hL.2 (lemma41p_kSup h41 hω hL) hM

end Dockery.Internal.Port3
