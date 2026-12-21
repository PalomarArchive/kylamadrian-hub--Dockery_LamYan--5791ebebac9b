/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Mixture.Dissipation.GradientsBasic
public import Dockery.Mixture.Normalisation
public import Dockery.Mixture.VarianceCorrection.Lemma451Algebra

/-!
# The rates of Section 4

The rate excesses `ρᵢ = dᵢ/d₁ − 1` of Definition 4.1.1 under (4.0): `ρ₁ = 0 < ρᵢ ≤ q = 199/10`
(4.1.2), with a uniform positive lower bound on the nonzero rates. `RateDataQ` is
`Dockery.Proof.RateData` with the bound `18` replaced by `q = 199/10`.

## Main statements

* `Dockery.Internal.MIX.RateDataQ`, `RateDataQ.tiltData`.
* `Dockery.Internal.MIX.rateK_le_q`: `ρᵢ ≤ 199/10` from `d_N ≤ 20.9 d₁`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §4 ((4.0)) and §4.1 (Definition 4.1.1, (4.1.2)).
-/

public section

namespace Dockery.Internal.MIX

open Finset Dockery.Proof

variable {N : ℕ}

/-- The rates of Section 4: `ρ_{i₀} = 0 < ρᵢ` (`i ≠ i₀`), `ρᵢ ≤ q = 199/10`, with a uniform
positive lower bound `κ` on the nonzero rates and at least two species. -/
structure RateDataQ (k : Fin N → ℝ) (κ : ℝ) (i₀ : Fin N) : Prop where
  zero : k i₀ = 0
  pos : ∀ i, i ≠ i₀ → 0 < k i
  le : ∀ i, k i ≤ qMix
  kappa_pos : 0 < κ
  kappa_le : ∀ i, i ≠ i₀ → κ ≤ k i
  two : ∃ i, i ≠ i₀

namespace RateDataQ

variable {k : Fin N → ℝ} {κ : ℝ} {i₀ : Fin N}

theorem nonneg (hk : RateDataQ k κ i₀) : ∀ i, 0 ≤ k i := nonneg_of_rates hk.zero hk.pos

theorem tiltData (hk : RateDataQ k κ i₀) {v : Fin N → ℝ} (hv : ∀ i, 0 < v i) :
    TiltData univ k v qMix κ i₀ where
  pos i _ := hv i
  nonneg i _ := hk.nonneg i
  le_q i _ := hk.le i
  mem := mem_univ _
  zero := hk.zero
  kappa_pos := hk.kappa_pos
  kappa_le i _ hi := hk.kappa_le i fun h ↦ hi (h ▸ hk.zero)

theorem exists_pos (hk : RateDataQ k κ i₀) : ∃ i ∈ (univ : Finset (Fin N)), 0 < k i := by
  obtain ⟨i, hi⟩ := hk.two
  exact ⟨i, mem_univ _, hk.pos i hi⟩

end RateDataQ

/-- `ρᵢ ≤ 199/10` from `d_N ≤ 20.9 d₁` ((4.0), (4.1.2)). -/
theorem rateK_le_q {N : ℕ} (hN : 0 < N) {d : Fin N → ℝ} (hd : 0 < d ⟨0, hN⟩)
    (hmono : StrictMono d) (h209 : d ⟨N - 1, by omega⟩ ≤ 20.9 * d ⟨0, hN⟩) (i : Fin N) :
    rateK hN d i ≤ qMix := by
  have hi : d i ≤ d ⟨N - 1, by omega⟩ :=
    hmono.monotone (by rw [Fin.le_def]; have := i.isLt; simp only; omega)
  rw [rateK, sub_le_iff_le_add, div_le_iff₀ hd, qMix]; norm_num at h209 ⊢; linarith

end Dockery.Internal.MIX
