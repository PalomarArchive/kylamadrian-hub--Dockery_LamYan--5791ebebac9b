/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Mixture.Tilt.Decay
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Pointwise algebra of `−ℋ'`

Two finite-dimensional identities behind `-ℋ'` (cf. joint paper, (C.3)–(C.6)).

* `hessSum_eq_qInt_add`: at one value of `s`, the Hessian of `φ(β, M)` contracted with the
  spatial gradients, `∑ᵢ aᵢ D²[φ(β, M)][(∇β·∇vᵢ, (∇vₗ·∇vᵢ)ₗ), (0, eᵢ)]` with `∇β = βh`, equals
  `qInt + h·jInt` (the integrands of `Q` and `h·J`; joint paper, (C.4)).
* `ibp_combination`: after the integrations by parts, the integrand
  `∑ᵢ aᵢ ∇(θGᵢ)·∇(θvᵢ) - c₀m₊∇R·∇θ` equals `θ²[Q + h·J + |h|²𝒢 + h·∇𝒢]`, given the
  identity `∑ aᵢvᵢGᵢ = μR + 𝒢` and its gradient (the contribution of the scalar Laplacian
  after integration by parts; cf. joint paper, §C.4).

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, Appendix C,
  (C.2)–(C.6).
-/

public section

namespace Dockery.Proof

open Finset Real Dockery.Internal.ALG2 Dockery.Internal.ALG7
open scoped RealInnerProductSpace

variable {ι : Type*} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem phi1Y_eq (β m : ℝ) : phi1Y β m = -(β * (m ^ 2 * phi2 β m)) := by
  simp only [phi1Y, phi1, phi2]
  field_simp
  ring

theorem d2Mean_comm (S : Finset ι) (k v : ι → ℝ) (s : ℝ) (i j : ι) :
    d2Mean S k v s i j = d2Mean S k v s j i := by
  simp only [d2Mean]; ring

theorem varMean_single [DecidableEq ι] (S : Finset ι) (k v : ι → ℝ) (s : ℝ) {i : ι} (hi : i ∈ S) :
    varMean S k v s (Pi.single i 1) = dMean S k v s i := by
  simp only [varMean, Pi.single_apply]
  rw [sum_eq_single i (fun j _ hj ↦ by simp [hj]) (fun h ↦ absurd hi h)]
  simp

/-- **The Hessian contraction is `qInt + h·jInt`** (one value of `s`). -/
theorem hessSum_eq_qInt_add [Fintype ι] [DecidableEq ι] (k v : ι → ℝ) (g : ι → E) (h : E)
    {β s : ℝ} {Yss : E}
    (hU : ∀ s, tiltU univ k v s ≠ 0)
    (hYs : HasDerivAt (fun s ↦ -varVec univ k v s g) Yss s) :
    ∑ i, (1 + k i) * ((phi2 β (tiltMean univ k v s) *
        varMean univ k v s (fun l ↦ ⟪g l, g i⟫) - β * ⟪h, g i⟫ *
          (tiltMean univ k v s ^ 2 * phi2 β (tiltMean univ k v s))) *
        varMean univ k v s (Pi.single i 1) + phi1 β (tiltMean univ k v s) *
          ∑ j, (Pi.single i (1 : ℝ) : ι → ℝ) j * ∑ l, ⟪g l, g i⟫ * d2Mean univ k v s j l) =
      qInt β (tiltMean univ k v s) (tiltVar univ k v s) (tiltVec univ k v g s)
          (-varVec univ k v s g) Yss +
        ⟪h, jInt β (tiltMean univ k v s) (tiltVar univ k v s) (tiltVec univ k v g s)
          (-varVec univ k v s g) Yss⟫ := by
  rw [← qRaw_eq_qInt univ k v g hU hYs, jInt, ← tVecS_eq univ k v g hU hYs, phi1Y_eq,
    sum_comm]
  set M := tiltMean univ k v s
  have hvv : ⟪h, -(-(β * (M ^ 2 * phi2 β M))) • -varVec univ k v s (fun j ↦ (1 + k j) • g j)⟫ =
      ∑ i, -(β * (M ^ 2 * phi2 β M)) * (dMean univ k v s i * ((1 + k i) * ⟪h, g i⟫)) := by
    simp only [varVec, neg_neg, inner_neg_right, inner_smul_right, inner_sum,
      mul_neg, mul_sum, neg_mul, sum_neg_distrib]
  rw [hvv, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [varMean_single univ k v s (mem_univ i), Pi.single_apply, ite_mul, one_mul,
    zero_mul, sum_ite_eq', mem_univ, ite_true]
  have hA : ∑ l, (phi2 β M * dMean univ k v s l * dMean univ k v s i +
      phi1 β M * d2Mean univ k v s l i) * ⟪g l, (1 + k i) • g i⟫ =
      (1 + k i) * phi2 β M * dMean univ k v s i * varMean univ k v s (fun l ↦ ⟪g l, g i⟫) +
        (1 + k i) * phi1 β M * ∑ l, ⟪g l, g i⟫ * d2Mean univ k v s i l := by
    simp only [varMean, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun l _ ↦ ?_
    rw [d2Mean_comm univ k v s l i, real_inner_smul_right]
    ring
  rw [hA]
  ring

/-- **After the integrations by parts** (cf. joint paper, §C.4): if `∑ aᵢvᵢGᵢ = μR + 𝒢` and the
gradient identity `∑ aᵢ(Gᵢ∇vᵢ + vᵢ∇Gᵢ) = ∇(μR) + ∇𝒢` holds with `∇(μR) = -μR h + μ∑∇vᵢ`
(`h = ∇θ/θ`, `∇μ = -μh`, `∇R = ∑∇vᵢ`), then
`∑ aᵢ ∇(θGᵢ)·∇(θvᵢ) - θμ∑∇vᵢ·∇θ = θ²[∑ aᵢ∇Gᵢ·∇vᵢ + |h|²𝒢 + h·∇𝒢]`. -/
theorem ibp_combination [Fintype ι] (a v G : ι → ℝ) (g DG : ι → E) {θ : ℝ} (μ R 𝒢 : ℝ)
    (gθ D𝒢 : E) (hθ : θ ≠ 0) (hS1 : ∑ i, a i * v i * G i = μ * R + 𝒢)
    (hS2 : ∑ i, a i • (G i • g i + v i • DG i) =
      (-(μ * R)) • (θ⁻¹ • gθ) + μ • ∑ i, g i + D𝒢) :
    ∑ i, a i * ⟪G i • gθ + θ • DG i, v i • gθ + θ • g i⟫ - ⟪(θ * μ) • ∑ i, g i, gθ⟫ =
      θ ^ 2 * (∑ i, a i * ⟪DG i, g i⟫ + ‖θ⁻¹ • gθ‖ ^ 2 * 𝒢 + ⟪θ⁻¹ • gθ, D𝒢⟫) := by
  have e : ∀ i, a i * ⟪G i • gθ + θ • DG i, v i • gθ + θ • g i⟫ =
      a i * v i * G i * ‖gθ‖ ^ 2 + θ * ⟪a i • (G i • g i + v i • DG i), gθ⟫ +
        θ ^ 2 * (a i * ⟪DG i, g i⟫) := fun i ↦ by
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_comm gθ]
    ring
  have hX : ∑ i, ⟪a i • (G i • g i + v i • DG i), gθ⟫ =
      -(μ * R) * θ⁻¹ * ‖gθ‖ ^ 2 + μ * ⟪∑ i, g i, gθ⟫ + ⟪D𝒢, gθ⟫ := by
    rw [← sum_inner, hS2]
    simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    ring
  rw [sum_congr rfl fun i _ ↦ e i, sum_add_distrib, sum_add_distrib, ← sum_mul, ← mul_sum,
    ← mul_sum, hS1, hX]
  simp only [norm_smul, Real.norm_eq_abs, real_inner_smul_left, mul_pow, sq_abs,
    real_inner_comm gθ D𝒢]
  field_simp
  ring

/-- **The `μ`-parts and the scalar Laplacian** (cf. joint paper, §C.4). With `W = ρ⁻¹∑∇vᵢ`,
`T₀ = ρ⁻¹∑aᵢ∇vᵢ`, the gradient `-μ(1 - ρ⁻¹)h + (μ/ρ²)∑∇vⱼ` of `μ(1 - 1/ρ)` and
`∇𝒢 = -μnR h + μ(R∇n + n∑∇vᵢ) + φ_y h + φ'∇n` (`𝒢 = μnR + φ(β, n)`, `R = ρ - 1`):
`∑ aᵢ(μ-part of ∇Gᵢ)·∇vᵢ + |h|²𝒢 + h·∇𝒢 =
 μW·T₀ - μR h·T₀ + μh·(nρW + R∇n) + (φ + φ_y)|h|² + φ'h·∇n`. -/
theorem muPart_laplacian [Fintype ι] (a : ι → ℝ) (g : ι → E) (h gn : E) {ρ : ℝ} (μ n φ φy φ1 : ℝ)
    (hρ : ρ ≠ 0) :
    ∑ i, a i * ⟪(-(μ * (1 - ρ⁻¹))) • h + (μ / ρ ^ 2) • ∑ j, g j, g i⟫ +
        ‖h‖ ^ 2 * (μ * n * (ρ - 1) + φ) +
        ⟪h, (-(μ * n * (ρ - 1))) • h + μ • ((ρ - 1) • gn + n • ∑ j, g j) + φy • h + φ1 • gn⟫ =
      μ * ⟪ρ⁻¹ • ∑ j, g j, ρ⁻¹ • ∑ i, a i • g i⟫ +
        ⟪h, (-μ * (ρ - 1)) • (ρ⁻¹ • ∑ i, a i • g i)⟫ +
        μ * ⟪h, (n * ρ) • (ρ⁻¹ • ∑ j, g j) + (ρ - 1) • gn⟫ + (φ + φy) * ‖h‖ ^ 2 +
        φ1 * ⟪h, gn⟫ := by
  have e : ∑ i, a i * ⟪(-(μ * (1 - ρ⁻¹))) • h + (μ / ρ ^ 2) • ∑ j, g j, g i⟫ =
      -(μ * (1 - ρ⁻¹)) * ⟪h, ∑ i, a i • g i⟫ + μ / ρ ^ 2 * ⟪∑ j, g j, ∑ i, a i • g i⟫ := by
    simp only [inner_sum, real_inner_smul_right, mul_sum, ← sum_add_distrib, inner_add_left,
      real_inner_smul_left]
    exact sum_congr rfl fun i _ ↦ by ring
  rw [e]
  simp only [inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  field_simp
  ring

end Dockery.Proof
