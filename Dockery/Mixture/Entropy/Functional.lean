/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Mixture.Entropy.InputE2
public import Dockery.Frozen.Inputs.InputE3
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Dockery.NestedGroups.Entropy.ParametricIntegral
public import Dockery.Mixture.Entropy.PsiGradient

/-!
# The entropy `ℋ` of the exponential-mixture functional

`ℋ(t) = ⟨θ² F⟩` with `F(y, v) = μ(ρ - 1 - log ρ) + Ψ(β, v)` (joint paper, (4.2.2)), `μ = c₀/β`,
`β = θ/m₊`,
`vᵢ = uᵢ/θ`, `ρ = ∑ vᵢ`. Since `θ²μ = c₀m₊θ`, we write `ℋ = ℋ_μ + ℋ_Ψ` with
`ℋ_μ = ∫_Ω c₀m₊θ(ρ - 1 - log ρ)` and `ℋ_Ψ = ∫_Ω θ² Ψ(θ/m₊, u/θ)` (the factor `|Ω|⁻¹` of the
average `⟨·⟩` is a positive constant and is omitted). Both parts are nonnegative, and `ℋ_Ψ` is
differentiable in `t` by Input E3.

## Main statements

* `Dockery.Proof.rhoOf`, `Dockery.Proof.entropyMu`, `Dockery.Proof.entropyPsi`.
* `Dockery.Proof.entropyMu_nonneg`, `Dockery.Proof.entropyPsi_nonneg`.
* `Dockery.Proof.hasDerivAt_entropyPsi`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §4.2, (4.2.1)–(4.2.2);
  Appendix C, (C.3).
-/

public section

namespace Dockery.Proof

open Set Filter Topology MeasureTheory

variable {n N : ℕ}

/-- `ρ = ∑ᵢ uᵢ/θ`. -/
@[expose] noncomputable def rhoOf (θ : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : Fin N → ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i, u i t x / θ x

/-- `ℋ_μ(t) = ∫_Ω c₀m₊θ(ρ - 1 - log ρ)` (the `μ`-part of `⟨θ²F⟩`, `θ²μ = c₀m₊θ`). -/
@[expose] noncomputable def entropyMu (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) (c₀ mp : ℝ)
    (u : Fin N → ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) : ℝ :=
  ∫ x in Ω, c₀ * mp * θ x * (rhoOf θ u t x - 1 - Real.log (rhoOf θ u t x))

/-- `ℋ_Ψ(t) = ∫_Ω θ² Ψ(θ/m₊, u/θ)` (the `Ψ`-part of `⟨θ²F⟩`). -/
@[expose] noncomputable def entropyPsi (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) (mp : ℝ) (k : Fin N → ℝ)
    (u : Fin N → ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) : ℝ :=
  ∫ x in Ω, θ x ^ 2 * Dockery.sEntropy k (θ x / mp) (fun i ↦ u i t x / θ x)

theorem sub_one_sub_log_nonneg {ρ : ℝ} (hρ : 0 < ρ) : 0 ≤ ρ - 1 - Real.log ρ := by
  have := Real.log_le_sub_one_of_pos hρ; linarith

theorem sEntropy_nonneg {k : Fin N → ℝ} (hk : ∀ i, 0 ≤ k i) {β : ℝ} (hβ : 0 < β)
    {v : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i) : 0 ≤ Dockery.sEntropy k β v :=
  setIntegral_nonneg measurableSet_Ioi fun s _ ↦
    Internal.ELEM.phiDens_nonneg hβ (Internal.ELEM.tiltMean_nonneg hk hv s)

theorem entropyMu_nonneg {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθ : ∀ x ∈ Ω, 0 < θ x) {c₀ mp : ℝ} (hc₀ : 0 ≤ c₀)
    (hmp : 0 ≤ mp) {u : Fin N → ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {t : ℝ}
    (hρ : ∀ x ∈ Ω, 0 < rhoOf θ u t x) : 0 ≤ entropyMu Ω θ c₀ mp u t :=
  setIntegral_nonneg hΩo.measurableSet fun x hx ↦
    mul_nonneg (mul_nonneg (mul_nonneg hc₀ hmp) (hθ x hx).le) (sub_one_sub_log_nonneg (hρ x hx))

theorem entropyPsi_nonneg {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθ : ∀ x ∈ Ω, 0 < θ x) {mp : ℝ} (hmp : 0 < mp)
    {k : Fin N → ℝ} (hk : ∀ i, 0 ≤ k i) {u : Fin N → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {t : ℝ} (hu : ∀ i, ∀ x ∈ Ω, 0 ≤ u i t x) : 0 ≤ entropyPsi Ω θ mp k u t :=
  setIntegral_nonneg hΩo.measurableSet fun x hx ↦ mul_nonneg (sq_nonneg _)
    (sEntropy_nonneg hk (div_pos (hθ x hx) hmp) fun i ↦ div_nonneg (hu i x hx) (hθ x hx).le)

/-- **`ℋ_Ψ'` by Input E3**: `d/dt ∫_Ω θ²Ψ(θ/m₊, u/θ) = ∫_Ω θ² ∂_vΨ(θ/m₊, u/θ)[uₜ/θ]`. -/
theorem hasDerivAt_entropyPsi (hE3 : Dockery.InputE3) {k : Fin N → ℝ} {i₀ : Fin N}
    (hk0 : k i₀ = 0) (hkpos : ∀ i, i ≠ i₀ → 0 < k i) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {θ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hθc : ContinuousOn θ (closure Ω)) (hθ : ∀ x ∈ closure Ω, 0 < θ x) {mp : ℝ} (hmp : 0 < mp)
    {u ut : Fin N → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ∀ i, ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ u i q.1 q.2)
      (Ioi 0 ×ˢ closure Ω))
    (hut : ∀ i, ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ ut i q.1 q.2)
      (Ioi 0 ×ˢ closure Ω))
    (hu_pos : ∀ i, ∀ t > (0 : ℝ), ∀ x ∈ closure Ω, 0 < u i t x)
    (hderiv : ∀ i, ∀ t > (0 : ℝ), ∀ x ∈ Ω, HasDerivAt (fun τ ↦ u i τ x) (ut i t x) t)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (entropyPsi Ω θ mp k u)
      (∫ x in Ω, θ x ^ 2 * fderiv ℝ (fun y : Fin N → ℝ ↦ Dockery.sEntropy k (θ x / mp) y)
        (fun i ↦ u i t x / θ x) (fun i ↦ ut i t x / θ x)) t := by
  have hθc' : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ θ q.2)
      (Ioi 0 ×ˢ closure Ω) :=
    hθc.comp continuousOn_snd fun q hq ↦ (mem_prod.1 hq).2
  have hθne : ∀ q ∈ Ioi (0 : ℝ) ×ˢ closure Ω, θ q.2 ≠ 0 := fun q hq ↦
    (hθ q.2 (mem_prod.1 hq).2).ne'
  exact hE3 k i₀ hk0 hkpos hΩo hΩb (fun x ↦ θ x / mp) (fun x ↦ θ x ^ 2)
    (hθc.div_const mp) (fun x hx ↦ div_pos (hθ x hx) hmp) (hθc.pow 2)
    (fun τ x i ↦ u i τ x / θ x) (fun τ x i ↦ ut i τ x / θ x)
    (continuousOn_pi.2 fun i ↦ (hu i).div hθc' hθne)
    (continuousOn_pi.2 fun i ↦ (hut i).div hθc' hθne)
    (fun τ hτ x hx i ↦ div_pos (hu_pos i τ hτ x hx) (hθ x hx))
    (fun τ hτ x hx ↦ hasDerivAt_pi.2 fun i ↦ (hderiv i τ hτ x hx).div_const (θ x)) t ht

/-- **`ℋ_μ'`**: `d/dt ∫_Ω c₀m₊θ(ρ - 1 - log ρ) = ∫_Ω c₀m₊θ(1 - ρ⁻¹) ∑ uₜᵢ/θ`. -/
theorem hasDerivAt_entropyMu {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {θ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hθc : ContinuousOn θ (closure Ω)) (hθ : ∀ x ∈ closure Ω, 0 < θ x) (c₀ mp : ℝ)
    {u ut : Fin N → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ∀ i, ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ u i q.1 q.2)
      (Ioi 0 ×ˢ closure Ω))
    (hut : ∀ i, ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ ut i q.1 q.2)
      (Ioi 0 ×ˢ closure Ω))
    (hρ : ∀ t > (0 : ℝ), ∀ x ∈ closure Ω, 0 < rhoOf θ u t x)
    (hderiv : ∀ i, ∀ t > (0 : ℝ), ∀ x ∈ Ω, HasDerivAt (fun τ ↦ u i τ x) (ut i t x) t)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (entropyMu Ω θ c₀ mp u)
      (∫ x in Ω, c₀ * mp * θ x * (1 - (rhoOf θ u t x)⁻¹) * ∑ i, ut i t x / θ x) t := by
  have hθc' : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ θ q.2)
      (Ioi 0 ×ˢ closure Ω) :=
    hθc.comp continuousOn_snd fun q hq ↦ (mem_prod.1 hq).2
  have hθne : ∀ q ∈ Ioi (0 : ℝ) ×ˢ closure Ω, θ q.2 ≠ 0 := fun q hq ↦
    (hθ q.2 (mem_prod.1 hq).2).ne'
  have hρc : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ rhoOf θ u q.1 q.2)
      (Ioi 0 ×ˢ closure Ω) :=
    continuousOn_finsetSum _ fun i _ ↦ (hu i).div hθc' hθne
  have hρne : ∀ q ∈ Ioi (0 : ℝ) ×ˢ closure Ω, rhoOf θ u q.1 q.2 ≠ 0 := fun q hq ↦
    (hρ q.1 (mem_prod.1 hq).1 q.2 (mem_prod.1 hq).2).ne'
  have hG : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ c₀ * mp * θ q.2 *
      (rhoOf θ u q.1 q.2 - 1 - Real.log (rhoOf θ u q.1 q.2))) (Ioi 0 ×ˢ closure Ω) :=
    (continuousOn_const.mul hθc').mul ((hρc.sub continuousOn_const).sub (hρc.log hρne))
  have hGt : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ c₀ * mp * θ q.2 *
      (1 - (rhoOf θ u q.1 q.2)⁻¹) * ∑ i, ut i q.1 q.2 / θ q.2) (Ioi 0 ×ˢ closure Ω) :=
    ((continuousOn_const.mul hθc').mul (continuousOn_const.sub (hρc.inv₀ hρne))).mul
      (continuousOn_finsetSum _ fun i _ ↦ (hut i).div hθc' hθne)
  refine Dockery.Proof.hasDerivAt_setIntegral_of_continuousOn_prod hΩo hΩb isOpen_Ioi
    (G := fun τ x ↦ c₀ * mp * θ x * (rhoOf θ u τ x - 1 - Real.log (rhoOf θ u τ x)))
    (Gt := fun τ x ↦ c₀ * mp * θ x * (1 - (rhoOf θ u τ x)⁻¹) * ∑ i, ut i τ x / θ x)
    (fun τ hτ ↦ Dockery.Proof.continuousOn_slice_of_continuousOn_prod
      (G := fun τ x ↦ c₀ * mp * θ x * (rhoOf θ u τ x - 1 - Real.log (rhoOf θ u τ x))) hG hτ)
    hGt
    (fun τ hτ x hx ↦ ?_) ht
  have hx' : x ∈ closure Ω := subset_closure hx
  have hρd : HasDerivAt (fun τ ↦ rhoOf θ u τ x) (∑ i, ut i τ x / θ x) τ :=
    HasDerivAt.fun_sum fun i _ ↦ (hderiv i τ hτ x hx).div_const (θ x)
  have hpos := hρ τ hτ x hx'
  have h := ((hρd.sub_const 1).sub (hρd.log hpos.ne')).const_mul (c₀ * mp * θ x)
  refine h.congr_deriv ?_
  field_simp

/-- `∂_vΨ(β, ·)` at `v` is `DΨ(β, v)[(0, ·)]` (Input E1: `Ψ` is differentiable). -/
theorem fderiv_sEntropy_slice (hE1 : Dockery.InputE1) {k : Fin N → ℝ} {i₀ : Fin N}
    (hk0 : k i₀ = 0) (hkpos : ∀ i, i ≠ i₀ → 0 < k i) {β : ℝ} {v : Fin N → ℝ}
    (hq : (β, v) ∈ posDom N) (z : Fin N → ℝ) :
    fderiv ℝ (fun y : Fin N → ℝ ↦ Dockery.sEntropy k β y) v z =
      fderiv ℝ (psiFun k) (β, v) ((0 : ℝ), z) := by
  have hd := (contDiffAt_psiFun hE1 hk0 hkpos hq).differentiableAt (by norm_num)
  have hline : HasFDerivAt (fun y : Fin N → ℝ ↦ ((β, y) : ℝ × (Fin N → ℝ)))
      ((0 : (Fin N → ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ _)) v :=
    (hasFDerivAt_const β v).prodMk (hasFDerivAt_id v)
  have h := hd.hasFDerivAt.comp v hline
  have e : (fun y : Fin N → ℝ ↦ Dockery.sEntropy k β y) =
      psiFun k ∘ fun y ↦ ((β, y) : ℝ × (Fin N → ℝ)) := rfl
  rw [e, h.fderiv]
  simp

end Dockery.Proof
