/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Mixture.Dissipation.TestFunctionRegularity
public import Dockery.Mixture.Entropy.Functional
public import Dockery.DensityEstimate.IntegratedBasics

/-!
# `−ℋ'` after the integrations by parts, at a fixed time

At a fixed positive time, with densities `w = u(t, ·)` and their time derivatives `wt`, the
derivative of `ℋ = ℋ_μ + ℋ_Ψ` computed in `EntropyTwo` is (cf. joint paper, (C.3))

`ℋ' = ∫_Ω ∑ᵢ θGᵢ ∂ₜuᵢ = ∑ᵢ dᵢ∫_Ω θGᵢ Δuᵢ + ∫_Ω (m − S) ∑ᵢ θGᵢ uᵢ`,

with `∑ᵢ θGᵢuᵢ = c₀m₊θR` (`∑ vᵢΨᵢ = 0`). Integrating each Laplacian by parts (Neumann condition)
and using `dΔθ = θ(θ − m)` against `R` gives

`−ℋ' = ∫_Ω (c₀m₊θ²R² + d[∑ᵢ aᵢ ∇(θGᵢ)·∇uᵢ − c₀m₊∇R·∇θ])`, `dᵢ = d aᵢ`, `n ≥ 2`.

## Main statements

* `Dockery.Proof.entropyRate_integrand_eq`, `Dockery.Proof.neg_deriv_entropy_eq`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, Appendix C,
  §§C.1–C.2, (C.1)–(C.3).
-/

public section

namespace Dockery.Proof

open Set Finset Filter Topology MeasureTheory TauCeti.PDE InnerProductSpace
open scoped NNReal Gradient Laplacian RealInnerProductSpace

variable {n N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- The integrand of `ℋ'` is `∑ᵢ θGᵢ ∂ₜuᵢ` at points where `θ, w > 0`. -/
theorem entropyRate_integrand_eq (hE1 : Dockery.InputE1) {k : Fin N → ℝ} {κ : ℝ}
    {i₀ : Fin N} (hk : RateData k κ i₀) {c₀ mp : ℝ} (hmp : 0 < mp) {θ : E → ℝ}
    {w wt : Fin N → E → ℝ} {x : E} (hθx : 0 < θ x) (hwx : ∀ i, 0 < w i x) :
    c₀ * mp * θ x * (1 - (rhoMap θ w x)⁻¹) * ∑ i, wt i x / θ x +
        θ x ^ 2 * fderiv ℝ (fun y : Fin N → ℝ ↦ Dockery.sEntropy k (θ x / mp) y)
          (fun i ↦ w i x / θ x) (fun i ↦ wt i x / θ x) =
      ∑ i, gTil (c₀ * mp) mp k θ w i x * wt i x := by
  have hq : (θ x / mp, fun i ↦ w i x / θ x) ∈ posDom N :=
    ⟨div_pos hθx hmp, fun i ↦ div_pos (hwx i) hθx⟩
  rw [fderiv_sEntropy_slice hE1 hk.zero hk.pos hq, ← sum_mul_psiI, mul_sum, mul_sum,
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [gTil, qMap]
  field_simp

/-- `∑ᵢ θGᵢ uᵢ = c₀m₊θR` (scale invariance `∑ vᵢΨᵢ = 0`). -/
theorem sum_gTil_mul (hE1 : Dockery.InputE1) {k : Fin N → ℝ} {κ : ℝ} {i₀ : Fin N}
    (hk : RateData k κ i₀) {c₀ mp : ℝ} (hmp : 0 < mp) {θ : E → ℝ} {w : Fin N → E → ℝ} {x : E}
    (hθx : 0 < θ x) (hwx : ∀ i, 0 < w i x) :
    ∑ i, gTil (c₀ * mp) mp k θ w i x * w i x =
      c₀ * mp * (θ x * (rhoMap θ w x - 1)) := by
  have hq : (θ x / mp, fun i ↦ w i x / θ x) ∈ posDom N :=
    ⟨div_pos hθx hmp, fun i ↦ div_pos (hwx i) hθx⟩
  have hNe : Nonempty (Fin N) := ⟨i₀⟩
  have hρ : 0 < rhoMap θ w x := sum_pos (fun i _ ↦ div_pos (hwx i) hθx) univ_nonempty
  have h0 := fderiv_psiFun_apply_self hE1 hk.zero hk.pos hq
  rw [← sum_mul_psiI] at h0
  simp only at h0
  have e : ∑ i, gTil (c₀ * mp) mp k θ w i x * w i x =
      c₀ * mp * (1 - (rhoMap θ w x)⁻¹) * (θ x * rhoMap θ w x) +
        θ x ^ 2 * ∑ i, w i x / θ x * psiI k (θ x / mp, fun i ↦ w i x / θ x) i := by
    simp only [gTil, qMap, rhoMap, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    field_simp
  rw [e, h0, mul_zero, add_zero]
  field_simp

/-- **`−ℋ'` after the integrations by parts** (cf. joint paper, (C.3); `n ≥ 2`). -/
theorem neg_deriv_entropy_eq (hE1 : Dockery.InputE1) {k : Fin N → ℝ} {κ : ℝ} {i₀ : Fin N}
    (hk : RateData k κ i₀) {hn : 0 < n} (hn2 : 2 ≤ n) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {Ω : Set E} (hΩ : IsC2AlphaDomain hn Ω α) {m : E → ℝ} (hmc : ContinuousOn m (closure Ω))
    {d : ℝ} (hd : 0 < d) {θ : E → ℝ} (hθ : Dockery.IsPositiveSteadyState Ω m d θ)
    {c₀ mp : ℝ} (hmp : 0 < mp) {dd : Fin N → ℝ} (hdd : ∀ i, dd i = d * (1 + k i))
    {w wt : Fin N → E → ℝ} (hw2 : ∀ i, ContDiffOn ℝ 2 (w i) Ω)
    (hwc : ∀ i, ContinuousOn (w i) (closure Ω)) (hwpos : ∀ i, ∀ x ∈ closure Ω, 0 < w i x)
    (hDw : ∀ i, ∃ Dw : E → E →L[ℝ] ℝ, ContinuousOn Dw (closure Ω) ∧
      EqOn Dw (fderiv ℝ (w i)) Ω ∧ ∀ x ∈ frontier Ω, Dw x (inwardUnitNormal Ω x) = 0)
    (hwtc : ∀ i, ContinuousOn (wt i) (closure Ω))
    (hwt : ∀ i, ∀ x ∈ Ω, wt i x = dd i * Δ (w i) x + (m x - ∑ j, w j x) * w i x) :
    IntegrableOn (fun x ↦ c₀ * mp * (θ x ^ 2 * (rhoMap θ w x - 1) ^ 2) +
        d * (∑ i, (1 + k i) * ⟪∇ (gTil (c₀ * mp) mp k θ w i) x, ∇ (w i) x⟫ -
          c₀ * mp * ⟪∇ (fun y ↦ rhoMap θ w y - 1) x, ∇ θ x⟫)) Ω ∧
      -((∫ x in Ω, c₀ * mp * θ x * (1 - (rhoMap θ w x)⁻¹) * ∑ i, wt i x / θ x) +
        ∫ x in Ω, θ x ^ 2 * fderiv ℝ (fun y : Fin N → ℝ ↦ Dockery.sEntropy k (θ x / mp) y)
          (fun i ↦ w i x / θ x) (fun i ↦ wt i x / θ x)) =
      ∫ x in Ω, (c₀ * mp * (θ x ^ 2 * (rhoMap θ w x - 1) ^ 2) +
        d * (∑ i, (1 + k i) * ⟪∇ (gTil (c₀ * mp) mp k θ w i) x, ∇ (w i) x⟫ -
          c₀ * mp * ⟪∇ (fun y ↦ rhoMap θ w y - 1) x, ∇ θ x⟫)) := by
  classical
  have hNe : Nonempty (Fin N) := ⟨i₀⟩
  have hΩo : IsOpen Ω := hΩ.isOpen
  have hΩb : Bornology.IsBounded Ω := hΩ.isBounded
  have hcpt : IsCompact (closure Ω) := hΩb.isCompact_closure
  have hms : MeasurableSet Ω := hΩo.measurableSet
  obtain ⟨⟨hθC2, hθc, Dθ, hDθc, hDθeq, -, -⟩, hθpos⟩ := id hθ
  have hθ0 : ∀ x ∈ closure Ω, θ x ≠ 0 := fun x hx ↦ (hθpos x hx).ne'
  -- the slice data
  have hDbound : ∀ {f : E → ℝ} {Df : E → E →L[ℝ] ℝ}, ContinuousOn Df (closure Ω) →
      EqOn Df (fderiv ℝ f) Ω → ∃ B, ∀ x ∈ Ω, ‖fderiv ℝ f x‖ ≤ B := by
    intro f Df hc he
    obtain ⟨B, hB⟩ := hcpt.exists_bound_of_continuousOn hc
    exact ⟨B, fun x hx ↦ by rw [← he hx]; exact hB x (subset_closure hx)⟩
  have hSD : SliceData Ω θ w :=
    { θ_cd := hθC2.of_le (by norm_num)
      θ_c := hθc
      θ_pos := hθpos
      θ_D := hDbound hDθc hDθeq
      w_cd := fun i ↦ (hw2 i).of_le (by norm_num)
      w_c := hwc
      w_pos := hwpos
      w_D := fun i ↦ by
        obtain ⟨Dw, h1, h2, -⟩ := hDw i
        exact hDbound h1 h2 }
  have hρc : ContinuousOn (rhoMap θ w) (closure Ω) :=
    continuousOn_finsetSum _ fun i _ ↦ (hwc i).div hθc hθ0
  have hρpos : ∀ x ∈ closure Ω, 0 < rhoMap θ w x := fun x hx ↦
    sum_pos (fun i _ ↦ div_pos (hwpos i x hx) (hθpos x hx)) univ_nonempty
  have hSc : ContinuousOn (fun x ↦ ∑ j, w j x) (closure Ω) :=
    continuousOn_finsetSum _ fun j _ ↦ hwc j
  -- regularity of the test functions
  have hG := fun i ↦ hSD.regular_gTil hΩo hcpt hE1 hk hmp (c₀ * mp) i
  have hRr := hSD.regular_rho hΩo hcpt
  -- Step 1: `ℋ' = ∑ᵢ ∫ θGᵢ wtᵢ`
  have hAB : EqOn (fun x ↦ c₀ * mp * θ x * (1 - (rhoMap θ w x)⁻¹) * ∑ i, wt i x / θ x +
      θ x ^ 2 * fderiv ℝ (fun y : Fin N → ℝ ↦ Dockery.sEntropy k (θ x / mp) y)
        (fun i ↦ w i x / θ x) (fun i ↦ wt i x / θ x))
      (fun x ↦ ∑ i, gTil (c₀ * mp) mp k θ w i x * wt i x) Ω :=
    fun x hx ↦ entropyRate_integrand_eq hE1 hk hmp (hθpos x (subset_closure hx))
      fun i ↦ hwpos i x (subset_closure hx)
  have hGwt : ∀ i, IntegrableOn (fun x ↦ gTil (c₀ * mp) mp k θ w i x * wt i x) Ω := fun i ↦
    integrableOn_of_continuousOn_closure hΩb ((hG i).2.1.mul (hwtc i))
  have hAi : IntegrableOn
      (fun x ↦ c₀ * mp * θ x * (1 - (rhoMap θ w x)⁻¹) * ∑ i, wt i x / θ x) Ω :=
    integrableOn_of_continuousOn_closure hΩb
      (((continuousOn_const.mul hθc).mul (continuousOn_const.sub
        (hρc.inv₀ fun x hx ↦ (hρpos x hx).ne'))).mul
        (continuousOn_finsetSum _ fun i _ ↦ (hwtc i).div hθc hθ0))
  have hsumI : IntegrableOn (fun x ↦ ∑ i, gTil (c₀ * mp) mp k θ w i x * wt i x) Ω :=
    integrable_finsetSum _ fun i _ ↦ hGwt i
  have hBi : IntegrableOn (fun x ↦ θ x ^ 2 * fderiv ℝ
      (fun y : Fin N → ℝ ↦ Dockery.sEntropy k (θ x / mp) y)
      (fun i ↦ w i x / θ x) (fun i ↦ wt i x / θ x)) Ω :=
    (hsumI.sub hAi).congr_fun (fun x hx ↦ by
      have := hAB hx; simp only [Pi.sub_apply] at this ⊢; linarith) hms
  have hstep1 : (∫ x in Ω, c₀ * mp * θ x * (1 - (rhoMap θ w x)⁻¹) * ∑ i, wt i x / θ x) +
      (∫ x in Ω, θ x ^ 2 * fderiv ℝ (fun y : Fin N → ℝ ↦ Dockery.sEntropy k (θ x / mp) y)
        (fun i ↦ w i x / θ x) (fun i ↦ wt i x / θ x)) =
      ∑ i, ∫ x in Ω, gTil (c₀ * mp) mp k θ w i x * wt i x := by
    rw [← integral_add hAi hBi, setIntegral_congr_fun hms hAB,
      integral_finsetSum _ fun i _ ↦ hGwt i]
  -- Step 2: each `∫ θGᵢ wtᵢ` (Green for `wᵢ`)
  have hddpos : ∀ i, 0 < dd i := fun i ↦ by
    rw [hdd]; exact mul_pos hd (by linarith [hk.nonneg i])
  have hIBP : ∀ i, IntegrableOn (fun x ↦ gTil (c₀ * mp) mp k θ w i x * Δ (w i) x) Ω ∧
      IntegrableOn (fun x ↦ ⟪∇ (gTil (c₀ * mp) mp k θ w i) x, ∇ (w i) x⟫) Ω ∧
      ∫ x in Ω, gTil (c₀ * mp) mp k θ w i x * Δ (w i) x =
        -∫ x in Ω, ⟪∇ (gTil (c₀ * mp) mp k θ w i) x, ∇ (w i) x⟫ := by
    intro i
    obtain ⟨Dw, hDwc, hDweq, hDwb⟩ := hDw i
    obtain ⟨C, hC⟩ := hcpt.exists_bound_of_continuousOn (f := fun x ↦
      (wt i x - (m x - ∑ j, w j x) * w i x) / dd i)
      (((hwtc i).sub ((hmc.sub hSc).mul (hwc i))).div_const _)
    have hΔ : ∀ x ∈ Ω, |Δ (w i) x| ≤ C := fun x hx ↦ by
      have h1 := hC x (subset_closure hx)
      rw [hwt i x hx, Real.norm_eq_abs] at h1
      rwa [show (dd i * Δ (w i) x + (m x - ∑ j, w j x) * w i x - (m x - ∑ j, w j x) * w i x) /
        dd i = Δ (w i) x by field_simp [(hddpos i).ne']; ring] at h1
    obtain ⟨hGcd, hGc, CG, hCG⟩ := hG i
    exact integral_mul_laplacian_eq_neg_inner hn2 hα₀ hα₁ hΩ (hw2 i) hDwc hDweq hDwb hΔ hGcd hGc
      hCG
  have hrest : ∀ i, IntegrableOn
      (fun x ↦ gTil (c₀ * mp) mp k θ w i x * ((m x - ∑ j, w j x) * w i x)) Ω := fun i ↦
    integrableOn_of_continuousOn_closure hΩb ((hG i).2.1.mul ((hmc.sub hSc).mul (hwc i)))
  have hstep2 : ∀ i, ∫ x in Ω, gTil (c₀ * mp) mp k θ w i x * wt i x =
      -(dd i * ∫ x in Ω, ⟪∇ (gTil (c₀ * mp) mp k θ w i) x, ∇ (w i) x⟫) +
        ∫ x in Ω, gTil (c₀ * mp) mp k θ w i x * ((m x - ∑ j, w j x) * w i x) := by
    intro i
    obtain ⟨hI1, -, hEq⟩ := hIBP i
    have hI1' : IntegrableOn (fun x ↦ dd i * (gTil (c₀ * mp) mp k θ w i x * Δ (w i) x)) Ω :=
      hI1.const_mul _
    rw [setIntegral_congr_fun hms (g := fun x ↦ dd i * (gTil (c₀ * mp) mp k θ w i x *
        Δ (w i) x) + gTil (c₀ * mp) mp k θ w i x * ((m x - ∑ j, w j x) * w i x))
        (fun x hx ↦ by simp only; rw [hwt i x hx]; ring),
      integral_add hI1' (hrest i), integral_const_mul, hEq]
    ring
  -- Step 3: the reaction part, `∑ᵢ θGᵢuᵢ = c₀m₊θR`, and Green for `θ` against `R`
  have hreact : ∑ i, ∫ x in Ω, gTil (c₀ * mp) mp k θ w i x * ((m x - ∑ j, w j x) * w i x) =
      ∫ x in Ω, c₀ * mp * ((m x - ∑ j, w j x) * (θ x * (rhoMap θ w x - 1))) := by
    rw [← integral_finsetSum _ fun i _ ↦ hrest i]
    refine setIntegral_congr_fun hms fun x hx ↦ ?_
    have := sum_gTil_mul (c₀ := c₀) hE1 hk hmp (hθpos x (subset_closure hx))
      fun i ↦ hwpos i x (subset_closure hx)
    calc ∑ i, gTil (c₀ * mp) mp k θ w i x * ((m x - ∑ j, w j x) * w i x) =
        (m x - ∑ j, w j x) * ∑ i, gTil (c₀ * mp) mp k θ w i x * w i x := by
          rw [mul_sum]; exact sum_congr rfl fun i _ ↦ by ring
      _ = c₀ * mp * ((m x - ∑ j, w j x) * (θ x * (rhoMap θ w x - 1))) := by rw [this]; ring
  obtain ⟨hGreenI, hGreen⟩ := Dockery.Internal.KEY.integral_green_steadyState hn2 hα₀ hα₁ hΩ hd
    hθ hmc hRr.1 hRr.2.1 hRr.2.2.choose_spec
  have hRc : ContinuousOn (fun y ↦ rhoMap θ w y - 1) (closure Ω) := hRr.2.1
  have hRθI : IntegrableOn (fun x ↦ (rhoMap θ w x - 1) * (θ x * (θ x - m x))) Ω :=
    integrableOn_of_continuousOn_closure hΩb (hRc.mul (hθc.mul (hθc.sub hmc)))
  have hinnerR : ∀ x, ⟪∇ (fun y ↦ rhoMap θ w y - 1) x, ∇ θ x⟫ =
      fderiv ℝ (fun y ↦ rhoMap θ w y - 1) x (∇ θ x) := fun x ↦ inner_gradient_eq_fderiv _ _ _
  have hRI : IntegrableOn (fun x ↦ ⟪∇ (fun y ↦ rhoMap θ w y - 1) x, ∇ θ x⟫) Ω := by
    have h : IntegrableOn (fun x ↦ d⁻¹ * (((rhoMap θ w x - 1) * (θ x * (θ x - m x)) +
        d * fderiv ℝ (fun y ↦ rhoMap θ w y - 1) x (∇ θ x)) -
        (rhoMap θ w x - 1) * (θ x * (θ x - m x)))) Ω := (hGreenI.sub hRθI).const_mul d⁻¹
    refine IntegrableOn.congr_fun h (fun x _ ↦ ?_) hms
    simp only [hinnerR]
    field_simp
    ring
  have hθR2 : IntegrableOn (fun x ↦ θ x ^ 2 * (rhoMap θ w x - 1) ^ 2) Ω :=
    integrableOn_of_continuousOn_closure hΩb ((hθc.pow 2).mul (hRc.pow 2))
  have hreact2 : ∫ x in Ω, c₀ * mp * ((m x - ∑ j, w j x) * (θ x * (rhoMap θ w x - 1))) =
      c₀ * mp * (d * ∫ x in Ω, ⟪∇ (fun y ↦ rhoMap θ w y - 1) x, ∇ θ x⟫) -
        c₀ * mp * ∫ x in Ω, θ x ^ 2 * (rhoMap θ w x - 1) ^ 2 := by
    have hF1 : IntegrableOn (fun x ↦ c₀ * mp * d * ⟪∇ (fun y ↦ rhoMap θ w y - 1) x, ∇ θ x⟫ -
        c₀ * mp * (θ x ^ 2 * (rhoMap θ w x - 1) ^ 2)) Ω :=
      (hRI.const_mul _).sub (hθR2.const_mul _)
    have hF3 : IntegrableOn (fun x ↦ c₀ * mp * ((rhoMap θ w x - 1) * (θ x * (θ x - m x)) +
        d * fderiv ℝ (fun y ↦ rhoMap θ w y - 1) x (∇ θ x))) Ω := hGreenI.const_mul _
    have hpt : EqOn (fun x ↦ c₀ * mp * ((m x - ∑ j, w j x) * (θ x * (rhoMap θ w x - 1))))
        (fun x ↦ (c₀ * mp * d * ⟪∇ (fun y ↦ rhoMap θ w y - 1) x, ∇ θ x⟫ -
          c₀ * mp * (θ x ^ 2 * (rhoMap θ w x - 1) ^ 2)) -
          c₀ * mp * ((rhoMap θ w x - 1) * (θ x * (θ x - m x)) +
            d * fderiv ℝ (fun y ↦ rhoMap θ w y - 1) x (∇ θ x))) Ω := fun x hx ↦ by
      have hS : ∑ j, w j x = θ x * rhoMap θ w x := by
        simp only [rhoMap, mul_sum]
        exact sum_congr rfl fun j _ ↦ by field_simp [hθ0 x (subset_closure hx)]
      simp only
      rw [hS, hinnerR]
      ring
    rw [setIntegral_congr_fun hms hpt, integral_sub hF1 hF3, integral_const_mul, hGreen,
      integral_sub (hRI.const_mul _) (hθR2.const_mul _), integral_const_mul, integral_const_mul]
    ring
  -- Step 4: assemble `−ℋ' = ∫ P`
  have hII : ∀ i, IntegrableOn (fun x ↦ ⟪∇ (gTil (c₀ * mp) mp k θ w i) x, ∇ (w i) x⟫) Ω :=
    fun i ↦ (hIBP i).2.1
  have hPI1 : IntegrableOn (fun x ↦ ∑ i, (1 + k i) *
      ⟪∇ (gTil (c₀ * mp) mp k θ w i) x, ∇ (w i) x⟫) Ω :=
    integrable_finsetSum _ fun i _ ↦ (hII i).const_mul _
  have hPI2 : IntegrableOn (fun x ↦ d * (∑ i, (1 + k i) *
      ⟪∇ (gTil (c₀ * mp) mp k θ w i) x, ∇ (w i) x⟫ -
        c₀ * mp * ⟪∇ (fun y ↦ rhoMap θ w y - 1) x, ∇ θ x⟫)) Ω :=
    (hPI1.sub (hRI.const_mul _)).const_mul _
  have hPI0 : IntegrableOn (fun x ↦ c₀ * mp * (θ x ^ 2 * (rhoMap θ w x - 1) ^ 2)) Ω :=
    hθR2.const_mul _
  have hPint : ∫ x in Ω, (c₀ * mp * (θ x ^ 2 * (rhoMap θ w x - 1) ^ 2) +
      d * (∑ i, (1 + k i) * ⟪∇ (gTil (c₀ * mp) mp k θ w i) x, ∇ (w i) x⟫ -
        c₀ * mp * ⟪∇ (fun y ↦ rhoMap θ w y - 1) x, ∇ θ x⟫)) =
      c₀ * mp * (∫ x in Ω, θ x ^ 2 * (rhoMap θ w x - 1) ^ 2) +
        d * (∑ i, (1 + k i) * (∫ x in Ω, ⟪∇ (gTil (c₀ * mp) mp k θ w i) x, ∇ (w i) x⟫) -
          c₀ * mp * ∫ x in Ω, ⟪∇ (fun y ↦ rhoMap θ w y - 1) x, ∇ θ x⟫) := by
    rw [integral_add hPI0 hPI2, integral_const_mul, integral_const_mul,
      integral_sub hPI1 (hRI.const_mul _), integral_const_mul,
      integral_finsetSum _ fun i _ ↦ (hII i).const_mul _]
    simp only [integral_const_mul]
  have hsumdd : ∑ i, -(dd i * ∫ x in Ω, ⟪∇ (gTil (c₀ * mp) mp k θ w i) x, ∇ (w i) x⟫) =
      -(d * ∑ i, (1 + k i) * ∫ x in Ω, ⟪∇ (gTil (c₀ * mp) mp k θ w i) x, ∇ (w i) x⟫) := by
    rw [sum_neg_distrib, mul_sum]
    simp only [hdd, mul_assoc]
  refine ⟨hPI0.add hPI2, ?_⟩
  rw [hstep1, sum_congr rfl fun i _ ↦ hstep2 i, sum_add_distrib, hsumdd, hreact, hreact2,
    hPint]
  ring

end Dockery.Proof
