/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Frozen.Defs.IsParabolicC21On
public import Dockery.WellPosedness.MaxPrinciple.StrongBarrier
import TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.LocalExtr

/-!
# One step of positivity propagation for `∂ₜz = δΔz + cz`, `z ≥ 0`

Let `z ≥ 0` be a `C^{2,1}` solution of `∂ₜz = δ Δz + c z` on `ℝ × Ω` with `|c| ≤ C`. If
`z(s, ·) ≥ η > 0` on the ball `B(y, ρ)` and `B̄(y, R) ⊆ Ω` (`0 < ρ ≤ R`), then
`z(s + h, ·) > 0` on `B̄(y, R/2)` for every small `h > 0`; the smallness condition on `h`
depends only on `C`, `δ`, `n`, `ρ`, `R` (not on `η`, `s`, `y`).

Proof: comparison on the cylinder `[s, s + h] × B̄(y, R)` with the Gaussian barrier
`Ψ(τ, x) = η (exp (−μτ − ‖x − y‖² / (4δ(τ + τ₀))) − κ)`, `τ₀ = ρ²h/R²`, `μ = C + n/(2τ₀)`,
`κ = exp (−R² / (4δ(h + τ₀)))`, through the perturbation form of the weak parabolic maximum
principle (`TauCeti.le_of_deriv_nonpos_of_isLocalMax_le_parabolicBoundary`). At a positive
spatial maximum of `Ψ − z` one has `Δ(Ψ − z) ≤ 0` and `z < Ψ`, which gives `∂ₜ(Ψ − z) ≤ 0`.
This is the role of Lieberman's barrier Lemma 2.6 (an `a priori` positivity estimate from a
small ball to a larger ball at a later time); the barrier here is a Gaussian one.

## References

* G. M. Lieberman, *Second Order Parabolic Differential Equations*, World Scientific, 1996,
  Chapter II, Lemma 2.3 (weak maximum principle) and Lemma 2.6.
-/

public section

namespace Dockery.Internal.SMP

open Set Real Metric
open scoped Laplacian

variable {n : ℕ}

/-- **One propagation step.** -/
theorem pos_of_le_on_ball {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) {δ C : ℝ}
    (hδ : 0 < δ) (hC : 0 ≤ C) {c z : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hcb : ∀ t : ℝ, ∀ x ∈ Ω, |c t x| ≤ C) (hz : IsParabolicC21On univ Ω z)
    (hnn : ∀ t : ℝ, ∀ x ∈ Ω, 0 ≤ z t x)
    (heq : ∀ t : ℝ, ∀ x ∈ Ω, deriv (fun s ↦ z s x) t = δ * Δ (z t) x + c t x * z t x)
    {y : EuclideanSpace ℝ (Fin n)} {R ρ : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R)
    (hball : closedBall y R ⊆ Ω) {s η h : ℝ} (hη : 0 < η) (hlow : ∀ x ∈ ball y ρ, η ≤ z s x)
    (hh : 0 < h) (hsmall : C * h + n * R ^ 2 / (2 * ρ ^ 2) < 3 * R ^ 2 / (32 * δ * h)) :
    ∀ x ∈ closedBall y (R / 2), 0 < z (s + h) x := by
  have hR : 0 < R := hρ.trans_le hρR
  set τ₀ : ℝ := ρ ^ 2 * h / R ^ 2 with hτ₀def
  have hτ₀ : 0 < τ₀ := by positivity
  have hRτ : R ^ 2 * τ₀ = ρ ^ 2 * h := by rw [hτ₀def]; field_simp
  have hτ₀h : τ₀ ≤ h := by
    have : ρ ^ 2 * h ≤ R ^ 2 * h := by gcongr
    exact le_of_mul_le_mul_left (by linarith) (pow_pos hR 2)
  set μ : ℝ := C + n / (2 * τ₀) with hμdef
  have hμ : 0 ≤ μ := by positivity
  set κ : ℝ := Real.exp (-(R ^ 2) / (4 * δ * (h + τ₀))) with hκdef
  have hκ : 0 < κ := Real.exp_pos _
  set Ψ := gaussBarrier η μ δ τ₀ κ y with hΨdef
  set u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun τ x ↦ Ψ τ x - z (s + τ) x with hudef
  have hq : ∀ τ : ℝ, 0 ≤ τ → 0 < 4 * δ * (τ + τ₀) := fun τ hτ ↦ by positivity
  have hzc := hz.2.2.1
  -- the comparison
  have key : ∀ ⦃τ⦄, τ ∈ Icc 0 h → ∀ ⦃x⦄, x ∈ closedBall y R → u τ x ≤ 0 := by
    refine TauCeti.le_of_deriv_nonpos_of_isLocalMax_le_parabolicBoundary
      (isCompact_closedBall y R) ?_ ?_ ?_ ?_ ?_
    · -- continuity
      have h1 := continuousOn_gaussBarrier η μ δ τ₀ κ y
        (S := Icc 0 h) (fun τ hτ ↦ (hq τ hτ.1).ne')
      have h2 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ z (s + p.1) p.2)
          (Icc 0 h ×ˢ closedBall y R) :=
        hzc.comp (Continuous.continuousOn (by fun_prop))
          (show MapsTo (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ (s + p.1, p.2))
            (Icc 0 h ×ˢ closedBall y R) (univ ×ˢ Ω) from fun p hp ↦ ⟨mem_univ _, hball hp.2⟩)
      exact (h1.mono (prod_mono le_rfl (subset_univ _))).sub h2
    · intro τ hτ x hx
      have hxΩ : x ∈ Ω := hball (interior_subset hx)
      exact (hasDerivAt_gaussBarrier η μ δ τ₀ κ τ y x (hq τ hτ.1.le).ne').differentiableAt.sub
        ((hz.1 (s + τ) (mem_univ _) x hxΩ).hasDerivAt.comp_const_add s τ).differentiableAt
    · intro τ hτ x hx hmax hpos
      have hxΩ : x ∈ Ω := hball (interior_subset hx)
      have hzc2 : ContDiffAt ℝ 2 (z (s + τ)) x :=
        (hz.2.1 (s + τ) (mem_univ _)).contDiffAt (hΩ.mem_nhds hxΩ)
      have hΨc2 : ContDiffAt ℝ 2 (Ψ τ) x := (contDiff_gaussBarrier η μ δ τ₀ κ τ y).contDiffAt
      have hlap : Δ (Ψ τ - z (s + τ)) x ≤ 0 :=
        TauCeti.laplacian_nonpos_of_isLocalMax (hΨc2.sub hzc2) hmax
      rw [hΨc2.laplacian_sub hzc2, hΨdef, laplacian_gaussBarrier] at hlap
      have hd := (hasDerivAt_gaussBarrier η μ δ τ₀ κ τ y x (hq τ hτ.1.le).ne').sub
        ((hz.1 (s + τ) (mem_univ _) x hxΩ).hasDerivAt.comp_const_add s τ)
      have hderiv : deriv (fun σ ↦ u σ x) τ = _ := hd.deriv
      rw [hderiv, heq (s + τ) x hxΩ]
      have hpos' : z (s + τ) x < Ψ τ x := by simp only [hudef] at hpos; linarith
      set D := ‖x - y‖ ^ 2
      set q := 4 * δ * (τ + τ₀) with hqdef
      have hq0 : 0 < q := hq τ hτ.1.le
      set P := η * Real.exp (-μ * τ - D / q) with hPdef
      have hP : 0 < P := by positivity
      have hΨx : Ψ τ x = P - η * κ := by
        simp only [hΨdef, gaussBarrier, hPdef]; ring
      have hzx := hnn (s + τ) x hxΩ
      have hcx := abs_le.mp (hcb (s + τ) x hxΩ)
      have hA : -μ + D * (4 * δ) / q ^ 2 - δ * (4 * D / q ^ 2 - 2 * n / q) + C ≤ 0 := by
        have e : -μ + D * (4 * δ) / q ^ 2 - δ * (4 * D / q ^ 2 - 2 * n / q) + C =
            n / (2 * (τ + τ₀)) - n / (2 * τ₀) := by
          have h1 : τ + τ₀ ≠ 0 := by linarith [hτ.1]
          have h2 : τ₀ ≠ 0 := hτ₀.ne'
          have h3 : δ ≠ 0 := hδ.ne'
          rw [hμdef, hqdef]; field_simp; ring
        rw [e, sub_nonpos]
        gcongr
        linarith [hτ.1]
      have hPA := mul_nonpos_of_nonneg_of_nonpos hP.le hA
      have hcz : -(C * z (s + τ) x) ≤ c (s + τ) x * z (s + τ) x := by nlinarith
      have hCz : C * z (s + τ) x ≤ C * Ψ τ x := mul_le_mul_of_nonneg_left hpos'.le hC
      have hηκ : 0 ≤ C * (η * κ) := by positivity
      nlinarith
    · intro x hx
      simp only [hudef, add_zero, sub_nonpos, hΨdef, gaussBarrier, mul_zero, zero_sub, zero_add]
      by_cases hxρ : x ∈ ball y ρ
      · have h1 : Real.exp (-(‖x - y‖ ^ 2 / (4 * δ * τ₀))) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by
            have : 0 ≤ ‖x - y‖ ^ 2 / (4 * δ * τ₀) := by positivity
            linarith)
        have := hlow x hxρ
        nlinarith
      · have hd : ρ ≤ ‖x - y‖ := by
          rw [mem_ball, dist_eq_norm, not_lt] at hxρ; exact hxρ
        have hle : Real.exp (-(‖x - y‖ ^ 2 / (4 * δ * τ₀))) ≤ κ := by
          rw [hκdef, Real.exp_le_exp, neg_div, neg_le_neg_iff,
            div_le_div_iff₀ (by positivity) (by positivity)]
          have hρ2 : ρ ^ 2 ≤ ‖x - y‖ ^ 2 := by gcongr
          have : R ^ 2 * (4 * δ * τ₀) = 4 * δ * (ρ ^ 2 * h) := by rw [← hRτ]; ring
          rw [this]
          have : ρ ^ 2 * h ≤ ‖x - y‖ ^ 2 * (h + τ₀) := by nlinarith
          nlinarith
        have := hnn s x (hball hx)
        have : 0 ≤ η * (κ - Real.exp (-(‖x - y‖ ^ 2 / (4 * δ * τ₀)))) :=
          mul_nonneg hη.le (by linarith)
        linarith
    · intro τ hτ x hx
      have hxsph := frontier_closedBall_subset_sphere hx
      have hxs : ‖x - y‖ = R := by rw [← dist_eq_norm]; exact mem_sphere.mp hxsph
      have hz0 := hnn (s + τ) x (hball (sphere_subset_closedBall hxsph))
      simp only [hudef, sub_nonpos, hΨdef, gaussBarrier]
      have hle : Real.exp (-μ * τ - ‖x - y‖ ^ 2 / (4 * δ * (τ + τ₀))) ≤ κ := by
        rw [hκdef, Real.exp_le_exp, hxs]
        have h1 : R ^ 2 / (4 * δ * (h + τ₀)) ≤ R ^ 2 / (4 * δ * (τ + τ₀)) := by
          have := hq τ hτ.1
          gcongr
          exact hτ.2
        have h2 : 0 ≤ μ * τ := mul_nonneg hμ hτ.1
        rw [neg_div]
        linarith
      nlinarith [mul_nonneg hη.le (sub_nonneg.mpr hle)]
  intro x hx
  have hxK : x ∈ closedBall y R := closedBall_subset_closedBall (by linarith) hx
  have hk := key ⟨hh.le, le_rfl⟩ hxK
  simp only [hudef, sub_nonpos] at hk
  refine lt_of_lt_of_le ?_ hk
  simp only [hΨdef, gaussBarrier]
  apply mul_pos hη
  rw [sub_pos, hκdef, Real.exp_lt_exp]
  have hD : ‖x - y‖ ^ 2 ≤ R ^ 2 / 4 := by
    have h1 : ‖x - y‖ ≤ R / 2 := by rw [← dist_eq_norm]; exact mem_closedBall.mp hx
    have h0 : 0 ≤ ‖x - y‖ := norm_nonneg _
    nlinarith
  have hμh : μ * h = C * h + n * R ^ 2 / (2 * ρ ^ 2) := by
    have : ρ ≠ 0 := hρ.ne'
    have : R ≠ 0 := hR.ne'
    have : h ≠ 0 := hh.ne'
    rw [hμdef, hτ₀def]; field_simp
  set q' := 4 * δ * (h + τ₀) with hq'
  have hq'0 : 0 < q' := hq h hh.le
  have hq'le : q' ≤ 8 * δ * h := by rw [hq']; nlinarith
  have h3 : 3 * R ^ 2 / (32 * δ * h) ≤ (R ^ 2 - ‖x - y‖ ^ 2) / q' := by
    calc 3 * R ^ 2 / (32 * δ * h) = (3 * R ^ 2 / 4) / (8 * δ * h) := by
          field_simp; ring
      _ ≤ (3 * R ^ 2 / 4) / q' := by gcongr
      _ ≤ (R ^ 2 - ‖x - y‖ ^ 2) / q' := by gcongr; linarith
  rw [sub_div] at h3
  rw [neg_div]
  nlinarith

end Dockery.Internal.SMP
