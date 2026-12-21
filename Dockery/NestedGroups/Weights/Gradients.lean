/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.NestedGroups.Weights.Spatial
public import Dockery.DensityEstimate.IntegratedBasics

/-!
# Spatial gradients of the nested-group weights and coefficients

Joint paper §3.1: a dot denotes differentiation with respect to `ω` (equivalently `log θ`), so for
a coefficient `c(ω(x))`, `ω = log((1 + T)θ)`, `∇c = ċ ∇ω = ċ h` with `h = ∇ log θ`; in
particular `∇wᵢ = ẇᵢ h = pτᵢwᵢ h` and `∇Fₖ = Ḟₖ h` (`Ḟ₁ = θ` since `F₁ = θ`). Here these are
proved as Fréchet derivatives at interior points, together with `C¹` regularity in `Ω` and
boundedness of the derivatives.

## Main statements

* `Dockery.Internal.KEY.coefBigFd`: the coefficients `Ḟₖ` as functions of `x`.
* `Dockery.Internal.KEY.hasFDerivAt_weightW`, `hasFDerivAt_coefBigF`: `∇wᵢ = pτᵢwᵢ h`,
  `∇Fₖ = Ḟₖ h` (as derivatives `(θ x)⁻¹ • Dθ(x)` of `ω`).
* `Dockery.Internal.KEY.contDiffOn_weightW`, `contDiffOn_coefBigF`: `C¹` in `Ω`.
* `Dockery.Internal.KEY.continuousOn_coefBigFd`: `Ḟₖ` is continuous on `Ω̄`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §3.1 and
  Appendix A.
-/

public section

namespace Dockery.Internal.KEY

open Set Filter Topology Dockery.Internal.ALG1 Dockery.Proof

variable {n N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- `r` is `C¹` on `ω < 1 + T`. -/
theorem contDiffOn_rOf : ContDiffOn ℝ 1 rOf (Iio (1 + tConst)) := by
  have hT : 0 < 1 + tConst := by unfold tConst; norm_num
  have hs : ∀ ω ∈ Iio (1 + tConst), (1 + (tConst - ω)) ≠ 0 := fun ω hω ↦ by
    have : ω < 1 + tConst := hω
    linarith
  change ContDiffOn ℝ 1 (fun ω ↦ ω - Real.log ((1 + tConst) / (1 + (tConst - ω)))) _
  refine contDiffOn_id.sub (ContDiffOn.log ?_ fun ω hω ↦ div_ne_zero hT.ne' (hs ω hω))
  exact contDiffOn_const.div (contDiffOn_const.add (contDiffOn_const.sub contDiffOn_id)) hs

/-- `F(λ)` in closed form (for `λ ≠ 0`), from `B = 1 + Te^x − (e^x − 1)/λ`. -/
theorem bigF_eq_closed (ω : ℝ) {l : ℝ} (hl : l ≠ 0) :
    bigF ω l = l * (Real.exp (rOf ω * l) *
      (1 + tConst * Real.exp (l * ω) - (Real.exp (l * ω) - 1) / l) / (1 + (tConst - ω))) /
      (1 + l) := by
  rw [bigF, bigH, bigB_closed ω hl, sOf]

/-- `ω ↦ F(ω, λ)` is `C¹` on `ω < 1 + T` (`λ ≠ 0`). -/
theorem contDiffOn_bigF_omega {l : ℝ} (hl : l ≠ 0) :
    ContDiffOn ℝ 1 (fun ω ↦ bigF ω l) (Iio (1 + tConst)) := by
  have hs : ∀ ω ∈ Iio (1 + tConst), (1 + (tConst - ω)) ≠ 0 := fun ω hω ↦ by
    have : ω < 1 + tConst := hω
    linarith
  have heq : (fun ω ↦ bigF ω l) = fun ω ↦ l * (Real.exp (rOf ω * l) *
      (1 + tConst * Real.exp (l * ω) - (Real.exp (l * ω) - 1) / l) / (1 + (tConst - ω))) /
      (1 + l) := funext fun ω ↦ bigF_eq_closed ω hl
  rw [heq]
  refine ContDiffOn.div_const (contDiffOn_const.mul (ContDiffOn.div ?_ ?_ hs)) _
  · refine ((contDiffOn_rOf.mul contDiffOn_const).exp).mul ?_
    refine (contDiffOn_const.add (contDiffOn_const.mul ?_)).sub (ContDiffOn.div_const ?_ _)
    · exact (contDiffOn_const.mul contDiffOn_id).exp
    · exact (contDiffOn_const.mul contDiffOn_id).exp.sub contDiffOn_const
  · exact contDiffOn_const.add (contDiffOn_const.sub contDiffOn_id)

/-- `Ḟₖ` as a function of `x`: `Ḟ₁ = θ`, `Ḟₖ = ∂_ω F(ω, λₖ)` (`1 < k ≤ N`), `0` beyond. -/
@[expose] noncomputable def coefBigFd (d₁ : ℝ) (d : Fin N → ℝ) (θ : E → ℝ) (k : ℕ) (x : E) :
    ℝ :=
  if k = 0 then θ x else
    if h : k < N then deriv (fun ω' ↦ bigF ω' (d₁ / d ⟨k, h⟩)) (omegaOf θ x) else 0

theorem one_add_tConst_pos : 0 < 1 + tConst := by unfold tConst; norm_num

/-- `∇ω = θ⁻¹ ∇θ`. -/
theorem hasFDerivAt_omegaOf {θ : E → ℝ} {θ' : E →L[ℝ] ℝ} {x : E} (hθd : HasFDerivAt θ θ' x)
    (hθx : 0 < θ x) : HasFDerivAt (omegaOf θ) ((θ x)⁻¹ • θ') x := by
  have hT := one_add_tConst_pos
  have h := (hθd.const_mul (1 + tConst)).log (mul_pos hT hθx).ne'
  refine h.congr_fderiv ?_
  rw [smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hT.ne', mul_one]

theorem omegaOf_lt {θ : E → ℝ} {x : E} (hω : omegaOf θ x ≤ 14 / 25) :
    omegaOf θ x < 1 + tConst := by
  unfold tConst; linarith

/-- `∇wᵢ = pτᵢwᵢ ∇ω` (`ẇᵢ = pτᵢwᵢ`; joint paper, Appendix A). -/
theorem hasFDerivAt_weightW {θ : E → ℝ} {θ' : E →L[ℝ] ℝ} {x : E} (hθd : HasFDerivAt θ θ' x)
    (hθx : 0 < θ x) (hω : omegaOf θ x ≤ 14 / 25) (d₁ : ℝ) (d : Fin N → ℝ) (i : Fin N) :
    HasFDerivAt (weightW d₁ d θ i)
      ((pOf (omegaOf θ x) * (1 - d₁ / d i) * weightW d₁ d θ i x) • ((θ x)⁻¹ • θ')) x := by
  have h := (((hasDerivAt_rOf (omegaOf_lt hω)).comp_hasFDerivAt x
    (hasFDerivAt_omegaOf hθd hθx)).mul_const (1 - d₁ / d i)).exp
  refine h.congr_fderiv ?_
  simp only [smul_smul]
  congr 1
  simp only [weightW, Function.comp_apply]
  ring

/-- `∇Fₖ = Ḟₖ ∇ω` (`Ḟ₁ = θ`). -/
theorem hasFDerivAt_coefBigF {θ : E → ℝ} {θ' : E →L[ℝ] ℝ} {x : E} (hθd : HasFDerivAt θ θ' x)
    (hθx : 0 < θ x) (hω : omegaOf θ x ≤ 14 / 25) {d₁ : ℝ} (hd₁ : d₁ ≠ 0) {d : Fin N → ℝ}
    (hd_pos : ∀ i, 0 < d i) (k : ℕ) :
    HasFDerivAt (coefBigF d₁ d θ k) (coefBigFd d₁ d θ k x • ((θ x)⁻¹ • θ')) x := by
  by_cases hk0 : k = 0
  · have he : coefBigF d₁ d θ k = θ := funext fun y ↦ by simp [coefBigF, hk0]
    rw [he]
    refine hθd.congr_fderiv ?_
    simp only [coefBigFd, hk0, ↓reduceIte, smul_smul, mul_inv_cancel₀ hθx.ne', one_smul]
  by_cases hkN : k < N
  · have he : coefBigF d₁ d θ k = fun y ↦ bigF (omegaOf θ y) (d₁ / d ⟨k, hkN⟩) :=
      funext fun y ↦ by simp [coefBigF, hk0, hkN]
    rw [he]
    have hl : d₁ / d ⟨k, hkN⟩ ≠ 0 := div_ne_zero hd₁ (hd_pos _).ne'
    have hD : DifferentiableAt ℝ (fun ω' ↦ bigF ω' (d₁ / d ⟨k, hkN⟩)) (omegaOf θ x) :=
      ((contDiffOn_bigF_omega hl).contDiffAt (Iio_mem_nhds (omegaOf_lt hω))).differentiableAt
        one_ne_zero
    have h := hD.hasDerivAt.comp_hasFDerivAt x (hasFDerivAt_omegaOf hθd hθx)
    have hc : coefBigFd d₁ d θ k x = deriv (fun ω' ↦ bigF ω' (d₁ / d ⟨k, hkN⟩)) (omegaOf θ x) :=
      by simp [coefBigFd, hk0, hkN]
    rw [hc]
    exact h
  · have he : coefBigF d₁ d θ k = fun _ ↦ 0 := funext fun y ↦ by simp [coefBigF, hk0, hkN]
    rw [he]
    simpa [coefBigFd, hk0, hkN] using hasFDerivAt_const (0 : ℝ) x

/-- `ω` is `C¹` on `Ω` when `θ > 0` is `C¹` there. -/
theorem contDiffOn_omegaOf {Ω : Set E} {θ : E → ℝ} (hθ : ContDiffOn ℝ 1 θ Ω)
    (hpos : ∀ x ∈ Ω, 0 < θ x) : ContDiffOn ℝ 1 (omegaOf θ) Ω :=
  (contDiffOn_const.mul hθ).log fun x hx ↦ (mul_pos one_add_tConst_pos (hpos x hx)).ne'

theorem mapsTo_omegaOf {Ω : Set E} {θ : E → ℝ} (hω : ∀ x ∈ Ω, omegaOf θ x ≤ 14 / 25) :
    MapsTo (omegaOf θ) Ω (Iio (1 + tConst)) := fun x hx ↦ omegaOf_lt (hω x hx)

theorem contDiffOn_weightW {Ω : Set E} {θ : E → ℝ} (hθ : ContDiffOn ℝ 1 θ Ω)
    (hpos : ∀ x ∈ Ω, 0 < θ x) (hω : ∀ x ∈ Ω, omegaOf θ x ≤ 14 / 25) (d₁ : ℝ)
    (d : Fin N → ℝ) (i : Fin N) : ContDiffOn ℝ 1 (weightW d₁ d θ i) Ω :=
  ((contDiffOn_rOf.comp (contDiffOn_omegaOf hθ hpos) (mapsTo_omegaOf hω)).mul
    contDiffOn_const).exp

theorem contDiffOn_coefBigF {Ω : Set E} {θ : E → ℝ} (hθ : ContDiffOn ℝ 1 θ Ω)
    (hpos : ∀ x ∈ Ω, 0 < θ x) (hω : ∀ x ∈ Ω, omegaOf θ x ≤ 14 / 25) {d₁ : ℝ} (hd₁ : d₁ ≠ 0)
    {d : Fin N → ℝ} (hd_pos : ∀ i, 0 < d i) (k : ℕ) :
    ContDiffOn ℝ 1 (coefBigF d₁ d θ k) Ω := by
  by_cases hk0 : k = 0
  · have he : coefBigF d₁ d θ k = θ := funext fun y ↦ by simp [coefBigF, hk0]
    rw [he]; exact hθ
  by_cases hkN : k < N
  · have he : coefBigF d₁ d θ k = fun y ↦ bigF (omegaOf θ y) (d₁ / d ⟨k, hkN⟩) :=
      funext fun y ↦ by simp [coefBigF, hk0, hkN]
    rw [he]
    exact (contDiffOn_bigF_omega (div_ne_zero hd₁ (hd_pos _).ne')).comp
      (contDiffOn_omegaOf hθ hpos) (mapsTo_omegaOf hω)
  · have he : coefBigF d₁ d θ k = fun _ ↦ 0 := funext fun y ↦ by simp [coefBigF, hk0, hkN]
    rw [he]; exact contDiffOn_const

theorem contDiffOn_coefF {Ω : Set E} {θ : E → ℝ} (hθ : ContDiffOn ℝ 1 θ Ω)
    (hpos : ∀ x ∈ Ω, 0 < θ x) (hω : ∀ x ∈ Ω, omegaOf θ x ≤ 14 / 25) {d₁ : ℝ} (hd₁ : d₁ ≠ 0)
    {d : Fin N → ℝ} (hd_pos : ∀ i, 0 < d i) (i : Fin N) :
    ContDiffOn ℝ 1 (coefF d₁ d θ i) Ω :=
  (contDiffOn_coefBigF hθ hpos hω hd₁ hd_pos _).sub (contDiffOn_coefBigF hθ hpos hω hd₁ hd_pos _)

/-- `Ḟₖ` is continuous on a set where `θ > 0` is continuous and `ω ≤ 0.56`. -/
theorem continuousOn_coefBigFd {s : Set E} {θ : E → ℝ} (hθ : ContinuousOn θ s)
    (hpos : ∀ x ∈ s, 0 < θ x) (hω : ∀ x ∈ s, omegaOf θ x ≤ 14 / 25) {d₁ : ℝ} (hd₁ : d₁ ≠ 0)
    {d : Fin N → ℝ} (hd_pos : ∀ i, 0 < d i) (k : ℕ) :
    ContinuousOn (coefBigFd d₁ d θ k) s := by
  unfold coefBigFd
  by_cases hk0 : k = 0
  · simpa [hk0] using hθ
  by_cases hkN : k < N
  · simp only [hk0, hkN, ↓reduceIte, ↓reduceDIte]
    have hc := (contDiffOn_bigF_omega (div_ne_zero hd₁ (hd_pos ⟨k, hkN⟩).ne'))
      |>.continuousOn_deriv_of_isOpen isOpen_Iio le_rfl
    exact hc.comp (continuousOn_omegaOf hθ hpos) (mapsTo_omegaOf hω)
  · simp only [hk0, hkN, ↓reduceIte, ↓reduceDIte]
    exact continuousOn_const

end Dockery.Internal.KEY
