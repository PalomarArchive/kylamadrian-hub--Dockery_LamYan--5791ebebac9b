/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Mixture.Dissipation.PointwiseAlgebra

/-!
# The pointwise integrand of `−ℋ'` after the integrations by parts

Pure algebra at one point of `Ω` (combining the spatial terms; cf. joint paper, §C.4). With
`Gᵢ = μ(1 − 1/ρ) + Ψᵢ`, `θGᵢ = c₀m₊(1 − 1/ρ) + θΨᵢ` (`θμ = c₀m₊`), the two sum identities
`∑ aᵢvᵢΨᵢ = φ(β, n)` and its gradient, `∑ kᵢvᵢ = nρ` and `∑ kᵢ∇vᵢ = ρ∇n + n∑∇vᵢ`, the
integrand `∑ aᵢ ∇(θGᵢ)·∇uᵢ − c₀m₊∇R·∇θ` equals `θ²` times the left side of the pointwise
exact identity for `−ℋ'`.

## Main statements

* `Dockery.Proof.ibp_integrand_eq`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, Appendix C,
  §C.4.
-/

public section

namespace Dockery.Proof

open Finset
open scoped RealInnerProductSpace

variable {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The integrand after the integrations by parts** (joint paper, §C.4). Here `gᵢ = ∇vᵢ`,
`gθ = ∇θ`, `h = θ⁻¹∇θ`, `∇uᵢ = vᵢ∇θ + θgᵢ`, `∇(θGᵢ) = c₀m₊ρ⁻²∑∇vⱼ + Ψᵢ∇θ + θ∇Ψᵢ`, `∇R = ∑∇vⱼ`,
`μ = c₀m₊/θ`, and `X = ∑ aᵢ ∇Ψᵢ·∇vᵢ`. -/
theorem ibp_integrand_eq (a k v Ψ : ι → ℝ) (g DΨ : ι → E) {θ ρ : ℝ} (cm n φ φy φ1 X : ℝ)
    (gθ gn : E) (hθ : θ ≠ 0) (hρ : ρ ≠ 0) (ha : ∀ i, a i = 1 + k i) (hρs : ∑ i, v i = ρ)
    (hkv : ∑ i, k i * v i = n * ρ) (hkg : ∑ i, k i • g i = ρ • gn + n • ∑ i, g i)
    (hS1 : ∑ i, a i * v i * Ψ i = φ)
    (hS2 : ∑ i, a i • (Ψ i • g i + v i • DΨ i) = φy • (θ⁻¹ • gθ) + φ1 • gn)
    (hX : ∑ i, a i * ⟪DΨ i, g i⟫ = X) :
    ∑ i, a i * ⟪(cm / ρ ^ 2) • ∑ j, g j + Ψ i • gθ + θ • DΨ i, v i • gθ + θ • g i⟫ -
        cm * ⟪∑ i, g i, gθ⟫ =
      θ ^ 2 * (cm / θ * ⟪ρ⁻¹ • ∑ j, g j, ρ⁻¹ • ∑ i, a i • g i⟫ + X +
        ⟪θ⁻¹ • gθ, (-(cm / θ) * (ρ - 1)) • (ρ⁻¹ • ∑ i, a i • g i)⟫ +
        cm / θ * ⟪θ⁻¹ • gθ, (n * ρ) • (ρ⁻¹ • ∑ j, g j) + (ρ - 1) • gn⟫ +
        (φ + φy) * ‖θ⁻¹ • gθ‖ ^ 2 + φ1 * ⟪θ⁻¹ • gθ, gn⟫) := by
  set μ : ℝ := cm / θ with hμ
  set h : E := θ⁻¹ • gθ with hh
  set Sg : E := ∑ j, g j with hSg
  have hcm : cm = θ * μ := by rw [hμ]; field_simp
  -- `Gᵢ` and `∇Gᵢ`
  set G : ι → ℝ := fun i ↦ μ * (1 - ρ⁻¹) + Ψ i with hG
  set DG : ι → E := fun i ↦ (-(μ * (1 - ρ⁻¹))) • h + (μ / ρ ^ 2) • Sg + DΨ i with hDG
  set 𝒢 : ℝ := μ * n * (ρ - 1) + φ with h𝒢
  set D𝒢 : E := (-(μ * n * (ρ - 1))) • h + μ • ((ρ - 1) • gn + n • Sg) + φy • h + φ1 • gn
    with hD𝒢
  have hθh : θ • h = gθ := by rw [hh, smul_smul, mul_inv_cancel₀ hθ, one_smul]
  have hterm : ∀ i, (cm / ρ ^ 2) • Sg + Ψ i • gθ + θ • DΨ i = G i • gθ + θ • DG i := by
    intro i
    simp only [hG, hDG, smul_add, smul_smul, ← hθh]
    rw [hcm]
    match_scalars <;> ring
  have hav : ∑ i, a i * v i = ρ + n * ρ := by
    simp only [ha, add_mul, one_mul, sum_add_distrib, hρs, hkv]
  have hag : ∑ i, a i • g i = Sg + (ρ • gn + n • Sg) := by
    simp only [ha, add_smul, one_smul, sum_add_distrib, hkg, hSg]
  have hS1' : ∑ i, a i * v i * G i = μ * (ρ - 1) + 𝒢 := by
    have e : ∑ i, a i * v i * G i = μ * (1 - ρ⁻¹) * ∑ i, a i * v i + ∑ i, a i * v i * Ψ i := by
      simp only [hG, mul_add, sum_add_distrib, mul_sum]
      congr 1
      exact sum_congr rfl fun i _ ↦ by ring
    rw [e, hav, hS1, h𝒢]
    field_simp
    ring
  have hS2' : ∑ i, a i • (G i • g i + v i • DG i) =
      (-(μ * (ρ - 1))) • h + μ • ∑ i, g i + D𝒢 := by
    have e : ∑ i, a i • (G i • g i + v i • DG i) =
        (μ * (1 - ρ⁻¹)) • ∑ i, a i • g i +
          (∑ i, a i * v i) • ((-(μ * (1 - ρ⁻¹))) • h + (μ / ρ ^ 2) • Sg) +
          ∑ i, a i • (Ψ i • g i + v i • DΨ i) := by
      rw [smul_sum, sum_smul, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun i _ ↦ ?_
      simp only [hG, hDG]
      module
    rw [e, hav, hag, hS2, hD𝒢, ← hSg]
    match_scalars <;> field_simp <;> ring
  have hI := ibp_combination a v G g DG μ (ρ - 1) 𝒢 gθ D𝒢 hθ hS1' hS2'
  have hL := muPart_laplacian a g h gn μ n φ φy φ1 hρ
  have hsplit : ∑ i, a i * ⟪DG i, g i⟫ =
      ∑ i, a i * ⟪(-(μ * (1 - ρ⁻¹))) • h + (μ / ρ ^ 2) • ∑ j, g j, g i⟫ + X := by
    rw [← hX, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [hDG, inner_add_left, hSg]
    ring
  rw [show ∑ i, a i * ⟪(cm / ρ ^ 2) • ∑ j, g j + Ψ i • gθ + θ • DΨ i, v i • gθ + θ • g i⟫ =
      ∑ i, a i * ⟪G i • gθ + θ • DG i, v i • gθ + θ • g i⟫ from
      sum_congr rfl fun i _ ↦ by rw [← hterm i],
    show cm * ⟪∑ i, g i, gθ⟫ = ⟪(θ * μ) • ∑ i, g i, gθ⟫ by rw [real_inner_smul_left, hcm],
    hI, hsplit, ← hh]
  have hL' := hL
  simp only [← hSg] at hL' ⊢
  rw [h𝒢, hD𝒢] at *
  linear_combination θ ^ 2 * hL'

end Dockery.Proof
