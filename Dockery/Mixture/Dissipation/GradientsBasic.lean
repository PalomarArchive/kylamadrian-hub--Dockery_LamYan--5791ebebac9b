/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Mixture.Dissipation.GradCalc
public import Dockery.Mixture.Entropy.PsiGradient

/-!
# Spatial gradients of the tilted mean and of `φ(β, n)`

Ingredients of the combination of the spatial terms in `−ℋ'` (cf. joint paper, §C.4):

* `∇M(s) = ∑ᵢ ∂_{vᵢ}M(s) ∇vᵢ` (`= varVec`), in particular `∇n = ∇M(0)`;
* `∇φ(β, n) = (φ_y/β)∇β + φ'(n)∇n` (`φ_y = β∂_βφ`);
* `∑ cᵢΨᵢ = ∂_vΨ[c]` (linearity of the derivative of `Ψ`).

The standing hypotheses on the rates `kᵢ = dᵢ/d₁ − 1` are bundled in `RateData`.

## Main statements

* `Dockery.Proof.RateData`, `Dockery.Proof.RateData.tiltData`.
* `Dockery.Proof.hasFDerivAt_tiltMean_comp`, `Dockery.Proof.hasFDerivAt_phi_comp`.
* `Dockery.Proof.psiI`, `Dockery.Proof.sum_mul_psiI`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, Appendix C,
  §§C.3–C.4.
-/

public section

namespace Dockery.Proof

open Finset Real InnerProductSpace Dockery.Internal.ALG2 Dockery.Internal.ALG7
open scoped Gradient RealInnerProductSpace

variable {N : ℕ}

/-- The rate excesses `kᵢ = dᵢ/d₁ − 1` (joint paper, (4.1.2)): `k_{i₀} = 0 < kᵢ` (`i ≠ i₀`),
`kᵢ ≤ 18`, with a uniform positive lower bound `κ` on the nonzero rates and at least two species. -/
structure RateData (k : Fin N → ℝ) (κ : ℝ) (i₀ : Fin N) : Prop where
  zero : k i₀ = 0
  pos : ∀ i, i ≠ i₀ → 0 < k i
  le : ∀ i, k i ≤ 18
  kappa_pos : 0 < κ
  kappa_le : ∀ i, i ≠ i₀ → κ ≤ k i
  two : ∃ i, i ≠ i₀

namespace RateData

variable {k : Fin N → ℝ} {κ : ℝ} {i₀ : Fin N}

theorem nonneg (hk : RateData k κ i₀) : ∀ i, 0 ≤ k i := nonneg_of_rates hk.zero hk.pos

theorem tiltData (hk : RateData k κ i₀) {v : Fin N → ℝ} (hv : ∀ i, 0 < v i) :
    TiltData univ k v 18 κ i₀ where
  pos i _ := hv i
  nonneg i _ := hk.nonneg i
  le_q i _ := hk.le i
  mem := mem_univ _
  zero := hk.zero
  kappa_pos := hk.kappa_pos
  kappa_le i _ hi := hk.kappa_le i fun h ↦ hi (h ▸ hk.zero)

theorem exists_pos (hk : RateData k κ i₀) : ∃ i ∈ (univ : Finset (Fin N)), 0 < k i := by
  obtain ⟨i, hi⟩ := hk.two
  exact ⟨i, mem_univ _, hk.pos i hi⟩

end RateData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- `∇M(s) = varVec` when `∇vᵢ = gᵢ`. -/
theorem hasFDerivAt_tiltMean_comp (k : Fin N → ℝ) {v : E → Fin N → ℝ} {g : Fin N → E} {x : E}
    (hv : ∀ i, HasFDerivAt (fun y ↦ v y i) (toDual ℝ E (g i)) x) {s : ℝ}
    (hU : tiltU univ k (v x) s ≠ 0) :
    HasFDerivAt (fun y ↦ Internal.ALG2.tiltMean univ k (v y) s)
      (toDual ℝ E (varVec univ k (v x) s g)) x := by
  have hZ : HasFDerivAt (fun y ↦ tiltZ univ k (v y) 1 s)
      (toDual ℝ E (∑ i, (exp (-s * k i) * k i) • g i)) x := by
    have e : (fun y ↦ tiltZ univ k (v y) 1 s) =
        fun y ↦ ∑ i, exp (-s * k i) * k i * v y i := by
      funext y; simp only [tiltZ, pow_one]; exact sum_congr rfl fun i _ ↦ by ring
    rw [e]
    exact HasFDerivAt.toDual_sum _ fun i _ ↦ HasFDerivAt.toDual_const_mul (hv i) _
  have hUd : HasFDerivAt (fun y ↦ tiltU univ k (v y) s)
      (toDual ℝ E (∑ i, exp (-s * k i) • g i)) x := by
    exact HasFDerivAt.toDual_sum _ fun i _ ↦ HasFDerivAt.toDual_const_mul (hv i) _
  refine (HasFDerivAt.toDual_div hZ hUd hU).congr_fderiv ?_
  congr 1
  simp only [varVec, dMean, Internal.ALG2.tiltMean, smul_sum, smul_smul, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← sub_smul]
  congr 1
  field_simp

/-- `∇φ(b, m) = (φ_y/b)∇b + φ'∇m`. -/
theorem hasFDerivAt_phi_comp {b m : E → ℝ} {A B x : E}
    (hb : HasFDerivAt b (toDual ℝ E A) x) (hm : HasFDerivAt m (toDual ℝ E B) x)
    (hb0 : b x ≠ 0) (hl : 1 + b x * m x ≠ 0) :
    HasFDerivAt (fun y ↦ phi (b y) (m y))
      (toDual ℝ E ((phiY (b x) (m x) / b x) • A + phi1 (b x) (m x) • B)) x := by
  have hP := HasFDerivAt.toDual_mul hb hm
  have h1 : HasFDerivAt (fun y ↦ 1 + b y * m y) (toDual ℝ E (0 + (b x • B + m x • A))) x :=
    HasFDerivAt.toDual_add (hasFDerivAt_toDual_const 1 x) hP
  have hlog := HasFDerivAt.toDual_log h1 hl
  have hnum := HasFDerivAt.toDual_sub hP hlog
  have hden := HasFDerivAt.toDual_mul hb hb
  have hq := HasFDerivAt.toDual_div hnum hden (mul_ne_zero hb0 hb0)
  have e : (fun y ↦ phi (b y) (m y)) =
      fun y ↦ (b y * m y - Real.log (1 + b y * m y)) / (b y * b y) := by
    funext y; simp only [phi, sq]
  rw [e]
  refine hq.congr_fderiv ?_
  congr 1
  simp only [phiY, phi, phi1, zero_add]
  match_scalars <;> field_simp <;> ring

/-- `Ψᵢ(q) = ∂_{vᵢ}Ψ(q) = DΨ(q)[(0, eᵢ)]`. -/
@[expose] noncomputable def psiI (k : Fin N → ℝ) (q : ℝ × (Fin N → ℝ)) (i : Fin N) : ℝ :=
  fderiv ℝ (psiFun k) q ((0 : ℝ), Pi.single i 1)

/-- `∑ cᵢΨᵢ = DΨ[(0, c)]`. -/
theorem sum_mul_psiI (k : Fin N → ℝ) (q : ℝ × (Fin N → ℝ)) (c : Fin N → ℝ) :
    ∑ i, c i * psiI k q i = fderiv ℝ (psiFun k) q ((0 : ℝ), c) := by
  have e : ((0 : ℝ), c) = ∑ i, c i • ((0 : ℝ), (Pi.single i 1 : Fin N → ℝ)) := by
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum]
    · ext j; simp [Prod.snd_sum, Pi.single_apply]
  rw [e, map_sum]
  simp only [map_smul, smul_eq_mul, psiI]

end Dockery.Proof
