/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Mixture.Dissipation.PartsQ
public import Dockery.Mixture.Lemma441
public import Dockery.Mixture.Assembly.IdentitiesAllDims

/-!
# Lemma 4.3.1 with Lemmas 4.4.1 and 4.5.1: the lower bound for `−ℋ'` at a fixed time

Copies of `Dockery.Proof.entropyRate_integrand_eq`, `Dockery.Proof.sum_gTil_mul`,
`Dockery.Internal.N1.neg_deriv_entropy_eq_all` and `Dockery.Internal.N1.dissipation_lower_bound_all`
(the `q = 18` version, every `n ≥ 1`) for rates in `[0, q]`, `q = 199/10`
(`RateDataQ`), with the density step from Lemma 4.4.1 (`densityEstimate_mix`, relative to
Lemma 3.6.1, `Lemma361Hyp`) and the `σ`-integral from Lemma 4.5.1 (`sIntegrated_lower_bound_q`,
for a correction with `CorrHyp`). The conclusion keeps the shape (and the smaller constants
`cOneSix ≤ 3/16000` and `1/4000000 ≤ 1/2400000`) of the sealed lemma, so that the convergence
argument of the sealed development applies unchanged: this is (4.7.2).

## Main statements

* `Dockery.Internal.MIX.neg_deriv_entropy_eqQ`, `Dockery.Internal.MIX.dissipation_lower_boundQ`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §4.3 (Lemma 4.3.1), §4.4 (Lemma 4.4.1), §4.5
  (Lemma 4.5.1), §4.7 ((4.7.2)) and Appendix C.
-/

public section

namespace Dockery.Internal.MIX

open Set Finset Filter Topology MeasureTheory TauCeti.PDE InnerProductSpace
open scoped NNReal Gradient Laplacian RealInnerProductSpace
open Dockery.Proof Dockery.Internal.N1 Dockery.Internal.ALG2 Dockery.Internal.ALG7

variable {n N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- The integrand of `ℋ'` is `∑ᵢ θGᵢ ∂ₜuᵢ` at points where `θ, w > 0`. -/
theorem entropyRate_integrand_eqQ (hE1 : Dockery.InputE1) {k : Fin N → ℝ} {κ : ℝ}
    {i₀ : Fin N} (hk : RateDataQ k κ i₀) {c₀ mp : ℝ} (hmp : 0 < mp) {θ : E → ℝ}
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
theorem sum_gTil_mulQ (hE1 : Dockery.InputE1) {k : Fin N → ℝ} {κ : ℝ} {i₀ : Fin N}
    (hk : RateDataQ k κ i₀) {c₀ mp : ℝ} (hmp : 0 < mp) {θ : E → ℝ} {w : Fin N → E → ℝ} {x : E}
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

/-- **`−ℋ'` after the integrations by parts** (Lemma 4.3.1 and Appendix C; `n ≥ 1`). -/
theorem neg_deriv_entropy_eqQ (hE1 : Dockery.InputE1) {k : Fin N → ℝ} {κ : ℝ} {i₀ : Fin N}
    (hk : RateDataQ k κ i₀) {hn : 0 < n} {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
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
  have hG := fun i ↦ regular_gTilQ hSD hΩo hcpt hE1 hk hmp (c₀ * mp) i
  have hRr := hSD.regular_rho hΩo hcpt
  -- Step 1: `ℋ' = ∑ᵢ ∫ θGᵢ wtᵢ`
  have hAB : EqOn (fun x ↦ c₀ * mp * θ x * (1 - (rhoMap θ w x)⁻¹) * ∑ i, wt i x / θ x +
      θ x ^ 2 * fderiv ℝ (fun y : Fin N → ℝ ↦ Dockery.sEntropy k (θ x / mp) y)
        (fun i ↦ w i x / θ x) (fun i ↦ wt i x / θ x))
      (fun x ↦ ∑ i, gTil (c₀ * mp) mp k θ w i x * wt i x) Ω :=
    fun x hx ↦ entropyRate_integrand_eqQ hE1 hk hmp (hθpos x (subset_closure hx))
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
    exact integral_mul_laplacian_eq_neg_inner_all hα₀ hα₁ hΩ (hw2 i) hDwc hDweq hDwb hΔ hGcd hGc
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
    have := sum_gTil_mulQ (c₀ := c₀) hE1 hk hmp (hθpos x (subset_closure hx))
      fun i ↦ hwpos i x (subset_closure hx)
    calc ∑ i, gTil (c₀ * mp) mp k θ w i x * ((m x - ∑ j, w j x) * w i x) =
        (m x - ∑ j, w j x) * ∑ i, gTil (c₀ * mp) mp k θ w i x * w i x := by
          rw [mul_sum]; exact sum_congr rfl fun i _ ↦ by ring
      _ = c₀ * mp * ((m x - ∑ j, w j x) * (θ x * (rhoMap θ w x - 1))) := by rw [this]; ring
  obtain ⟨hGreenI, hGreen⟩ := integral_green_steadyState_all hα₀ hα₁ hΩ hd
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

/-- **The lower bound for `−ℋ'` at a fixed time** ((4.7.2); `n ≥ 1`, `c₀ = 199/200`). -/
theorem dissipation_lower_boundQ (hE1 : Dockery.InputE1) (hL : Lemma361Hyp)
    {p p' : ℝ → ℝ → ℝ} (hp : CorrHyp p p') {k : Fin N → ℝ} {κ : ℝ} {i₀ : Fin N}
    (hk : RateDataQ k κ i₀) {hn : 0 < n} {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {Ω : Set E} (hΩ : IsC2AlphaDomain hn Ω α) {m : E → ℝ}
    (hmc : ContinuousOn m (closure Ω)) {d : ℝ} (hd : 0 < d) {θ : E → ℝ}
    (hθ : Dockery.IsPositiveSteadyState Ω m d θ) {mp : ℝ} (hmp : 0 < mp)
    (hβ : ∀ x ∈ closure Ω, 1 / 2 ≤ θ x / mp ∧ θ x / mp ≤ 1)
    (hr : ∀ x ∈ closure Ω, 1 / 2 ≤ m x / θ x ∧ m x / θ x ≤ 1 / (θ x / mp))
    {dd : Fin N → ℝ} (hdd : ∀ i, dd i = d * (1 + k i))
    {w wt : Fin N → E → ℝ} (hw2 : ∀ i, ContDiffOn ℝ 2 (w i) Ω)
    (hwc : ∀ i, ContinuousOn (w i) (closure Ω)) (hwpos : ∀ i, ∀ x ∈ closure Ω, 0 < w i x)
    (hDw : ∀ i, ∃ Dw : E → E →L[ℝ] ℝ, ContinuousOn Dw (closure Ω) ∧
      EqOn Dw (fderiv ℝ (w i)) Ω ∧ ∀ x ∈ frontier Ω, Dw x (inwardUnitNormal Ω x) = 0)
    (hwtc : ∀ i, ContinuousOn (wt i) (closure Ω))
    (hwt : ∀ i, ∀ x ∈ Ω, wt i x = dd i * Δ (w i) x + (m x - ∑ j, w j x) * w i x) :
    ∃ D : E → ℝ, IntegrableOn D Ω ∧
      (∀ x ∈ Ω, θ x ^ 2 * (rhoMap θ w x - 1) ^ 2 +
        θ x ^ 2 * qLow k (θ x / mp) Internal.ALG6.cZero (fun i ↦ w i x / θ x) (gradV θ w x)
          ((θ x)⁻¹ • ∇ θ x) ≤ D x) ∧
      min (Internal.ALG6.cZero * mp * cOneSix) d * ∫ x in Ω, D x ≤
        -((∫ x in Ω, Internal.ALG6.cZero * mp * θ x * (1 - (rhoMap θ w x)⁻¹) *
            ∑ i, wt i x / θ x) +
          ∫ x in Ω, θ x ^ 2 * fderiv ℝ (fun y : Fin N → ℝ ↦
            Dockery.sEntropy k (θ x / mp) y) (fun i ↦ w i x / θ x) (fun i ↦ wt i x / θ x)) := by
  classical
  set c₀ : ℝ := Internal.ALG6.cZero with hc₀def
  have hc₀ : 0 < c₀ := by rw [hc₀def, Internal.ALG6.cZero]; norm_num
  have hNe : Nonempty (Fin N) := ⟨i₀⟩
  have hΩo : IsOpen Ω := hΩ.isOpen
  have hΩb : Bornology.IsBounded Ω := hΩ.isBounded
  have hcpt : IsCompact (closure Ω) := hΩb.isCompact_closure
  have hms : MeasurableSet Ω := hΩo.measurableSet
  obtain ⟨hPI, hEq⟩ := neg_deriv_entropy_eqQ (c₀ := c₀) hE1 hk hα₀ hα₁ hΩ hmc hd hθ hmp
    hdd hw2 hwc hwpos hDw hwtc hwt
  obtain ⟨⟨hθC2, hθc, Dθ, hDθc, hDθeq, -, -⟩, hθpos⟩ := id hθ
  have hθ0 : ∀ x ∈ closure Ω, θ x ≠ 0 := fun x hx ↦ (hθpos x hx).ne'
  -- the total density `S = ∑ wᵢ`
  set S : E → ℝ := fun x ↦ ∑ j, w j x with hSdef
  have hSc : ContinuousOn S (closure Ω) := continuousOn_finsetSum _ fun j _ ↦ hwc j
  have hSpos : ∀ x ∈ closure Ω, 0 < S x := fun x hx ↦
    sum_pos (fun j _ ↦ hwpos j x hx) univ_nonempty
  have hS1 : ContDiffOn ℝ 1 S Ω := ContDiffOn.sum fun j _ ↦ (hw2 j).of_le (by norm_num)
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
  have hDS : ∃ B, ∀ x ∈ Ω, ‖fderiv ℝ S x‖ ≤ B := by
    obtain ⟨B, hB⟩ := hSD.pMap_D hΩo
    have hΦ : ContDiffOn ℝ 1 (fun z : ℝ × (Fin N → ℝ) ↦ ∑ j, z.2 j) (posDom N) :=
      ContDiffOn.sum fun j _ ↦ (by fun_prop : ContDiff ℝ 1
        (fun z : ℝ × (Fin N → ℝ) ↦ z.2 j)).contDiffOn
    exact (regular_comp hΩo hcpt isOpen_posDom hΦ hSD.pMap_cd hSD.pMap_c hSD.pMap_mapsTo
      hB).2.2
  -- the mean `n = M(0)` as a function of `x`
  set nf : E → ℝ := fun x ↦ Internal.ALG2.tiltMean univ k (fun i ↦ w i x / θ x) 0 with hnf
  have hvpos : ∀ x ∈ closure Ω, ∀ i, 0 < w i x / θ x := fun x hx i ↦
    div_pos (hwpos i x hx) (hθpos x hx)
  have hnc : ContinuousOn nf Ω := by
    have hvc : ∀ i, ContinuousOn (fun x ↦ w i x / θ x) (closure Ω) := fun i ↦
      (hwc i).div hθc hθ0
    refine (ContinuousOn.div (continuousOn_finsetSum _ fun i _ ↦
      ((continuousOn_const.mul (hvc i)).mul continuousOn_const))
      (continuousOn_finsetSum _ fun i _ ↦ continuousOn_const.mul (hvc i))
      fun x hx ↦ ?_).mono subset_closure
    exact ((hk.tiltData (hvpos x hx)).tiltU_pos 0).ne'
  have hnb : ∀ x ∈ Ω, 0 ≤ nf x ∧ nf x ≤ qMix := fun x hx ↦
    ((hk.tiltData (hvpos x (subset_closure hx))).bounds 0).1
  obtain ⟨hbcI, hYI, hdens0⟩ := densityEstimate_mix hL hn hα₀ hα₁ hΩ hmc hd
    hθ hmp hβ (fun x hx ↦ (hr x hx).2) hS1 hSc hSpos hDS hnc hnb
  -- the pointwise inequality
  set P : E → ℝ := fun x ↦ c₀ * mp * (θ x ^ 2 * (rhoMap θ w x - 1) ^ 2) +
    d * (∑ i, (1 + k i) * ⟪∇ (gTil (c₀ * mp) mp k θ w i) x, ∇ (w i) x⟫ -
      c₀ * mp * ⟪∇ (fun y ↦ rhoMap θ w y - 1) x, ∇ θ x⟫) with hP
  set bc : E → ℝ := fun x ↦ Internal.ALG1.bcIntegrand (θ x) (S x / θ x - 1) d
    (Internal.ALG6.cCoef (θ x / mp) (nf x)) ((S x)⁻¹ • ∇ S x - (θ x)⁻¹ • ∇ θ x) (∇ θ x)
    with hbc
  set Y : E → ℝ := fun x ↦ θ x ^ 2 * (S x / θ x - 1) ^ 2 +
    d * θ x * ‖(S x)⁻¹ • ∇ S x - (θ x)⁻¹ • ∇ θ x‖ ^ 2 with hY
  set q : E → ℝ := fun x ↦ qLow k (θ x / mp) c₀ (fun i ↦ w i x / θ x) (gradV θ w x)
    ((θ x)⁻¹ • ∇ θ x) with hq
  have hR : ∀ x ∈ Ω, S x / θ x - 1 = rhoMap θ w x - 1 := fun x _ ↦ by
    simp only [hSdef, rhoMap, sum_div]
  have hpt : ∀ x ∈ Ω, d * (θ x ^ 2 * q x) ≤ P x - c₀ * mp * bc x := by
    intro x hx
    have hx' := subset_closure hx
    have hθx := hθpos x hx'
    have hnhds : Ω ∈ 𝓝 x := hΩo.mem_nhds hx
    have hθd : DifferentiableAt ℝ θ x :=
      (hθC2.contDiffAt hnhds).differentiableAt (by norm_num)
    have hwd : ∀ i, DifferentiableAt ℝ (w i) x := fun i ↦
      ((hw2 i).contDiffAt hnhds).differentiableAt (by norm_num)
    have hI := pointwise_ibpQ hE1 hk hmp hc₀.ne' hΩo (fun y hy ↦ hθpos y (subset_closure hy))
      (fun i y hy ↦ hwpos i y (subset_closure hy)) hx hθd hwd (hβ x hx').1 (hβ x hx').2
    have hT := hk.tiltData (hvpos x hx')
    have hL := sIntegrated_lower_bound_q hp (gradV θ w x) ((θ x)⁻¹ • ∇ θ x) hT hk.exists_pos
      (hβ x hx').1 (hβ x hx').2 hc₀.ne' (ρ := rhoMap θ w x)
    -- identify the density-lemma quantities
    set v : Fin N → ℝ := fun i ↦ w i x / θ x with hv
    set g : Fin N → E := gradV θ w x with hg
    have hU0 : tiltU univ k v 0 = rhoMap θ w x := by
      simp only [tiltU, neg_zero, zero_mul, Real.exp_zero, one_mul, rhoMap, hv]
    have hρpos : 0 < rhoMap θ w x := by rw [← hU0]; exact hT.tiltU_pos 0
    have hgS : ∇ S x = ∑ j, ∇ (w j) x := by
      refine gradient_eq_of_hasFDerivAt ?_
      exact HasFDerivAt.toDual_sum _ fun j _ ↦ hasFDerivAt_toDual_gradient (hwd j)
    have hW : (S x)⁻¹ • ∇ S x - (θ x)⁻¹ • ∇ θ x = tiltVec univ k v g 0 := by
      have hSx : S x = θ x * rhoMap θ w x := by
        simp only [hSdef, rhoMap, mul_sum]
        exact sum_congr rfl fun j _ ↦ by field_simp
      simp only [tiltVec, hU0, neg_zero, zero_mul, Real.exp_zero, one_smul, hg, gradV,
        sum_sub_distrib, ← smul_sum, ← sum_smul, hgS, hSx]
      have e : ∑ j, w j x / θ x ^ 2 = rhoMap θ w x / θ x := by
        simp only [rhoMap, sum_div]; exact sum_congr rfl fun j _ ↦ by field_simp
      rw [e]
      match_scalars <;> field_simp
    have hcc : Internal.ALG6.cCoef (θ x / mp) (nf x) = cOf (θ x / mp) c₀ (nf x) := by
      simp only [Internal.ALG6.cCoef, cOf, hc₀def]
    have hbcx : bc x = θ x ^ 2 * (rhoMap θ w x - 1) ^ 2 +
        d * θ x * cOf (θ x / mp) c₀ (nf x) * ‖tiltVec univ k v g 0‖ ^ 2 -
        d * (rhoMap θ w x - 1) * ⟪∇ θ x, tiltVec univ k v g 0⟫ := by
      simp only [hbc, Internal.ALG1.bcIntegrand, hR x hx, hW, hcc]
    have hA : d * θ x ^ 2 * (c₀ / (θ x / mp) * (cOf (θ x / mp) c₀ (nf x) *
        ‖tiltVec univ k v g 0‖ ^ 2 - (rhoMap θ w x - 1) *
          ⟪(θ x)⁻¹ • ∇ θ x, tiltVec univ k v g 0⟫)) =
        c₀ * mp * (d * θ x * cOf (θ x / mp) c₀ (nf x) * ‖tiltVec univ k v g 0‖ ^ 2 -
          d * (rhoMap θ w x - 1) * ⟪∇ θ x, tiltVec univ k v g 0⟫) := by
      rw [real_inner_smul_left]
      field_simp
    have hPx : P x = c₀ * mp * (θ x ^ 2 * (rhoMap θ w x - 1) ^ 2) +
        d * (θ x ^ 2 * lhs64 k (θ x / mp) c₀ (rhoMap θ w x) v g ((θ x)⁻¹ • ∇ θ x)) := by
      simp only [hP, hI]
    have hqx : q x = qLow k (θ x / mp) c₀ v g ((θ x)⁻¹ • ∇ θ x) := rfl
    have hL' : c₀ / (θ x / mp) * (cOf (θ x / mp) c₀ (nf x) * ‖tiltVec univ k v g 0‖ ^ 2 -
        (rhoMap θ w x - 1) * ⟪(θ x)⁻¹ • ∇ θ x, tiltVec univ k v g 0⟫) +
        qLow k (θ x / mp) c₀ v g ((θ x)⁻¹ • ∇ θ x) ≤
        lhs64 k (θ x / mp) c₀ (rhoMap θ w x) v g ((θ x)⁻¹ • ∇ θ x) := by
      have e : qLow k (θ x / mp) c₀ v g ((θ x)⁻¹ • ∇ θ x) =
          phi2 (θ x / mp) (nf x) / 2 * ‖varVec univ k v 0 g + nf x • ((θ x)⁻¹ • ∇ θ x) +
            ((c₀ / (θ x / mp) - phi1 (θ x / mp) (nf x)) / phi2 (θ x / mp) (nf x)) •
              tiltVec univ k v g 0‖ ^ 2 +
          (∫ s in Ioi 0, ‖varVec univ k v s g‖ ^ 2) / 4000000 / (θ x / mp) ^ 2 := rfl
      have hc : (∫ s in Ioi 0, ‖varVec univ k v s g‖ ^ 2) / 4000000 / (θ x / mp) ^ 2 ≤
          (∫ s in Ioi 0, ‖varVec univ k v s g‖ ^ 2) / 2400000 / (θ x / mp) ^ 2 := by
        have h0 : 0 ≤ ∫ s in Ioi 0, ‖varVec univ k v s g‖ ^ 2 :=
          setIntegral_nonneg measurableSet_Ioi fun s _ ↦ sq_nonneg _
        gcongr
        norm_num
      rw [e]
      unfold lhs64
      linarith [hL]
    rw [hPx, hbcx, hqx]
    have h2 := mul_le_mul_of_nonneg_left hL' (by positivity : (0 : ℝ) ≤ d * θ x ^ 2)
    nlinarith [hA, h2]
  -- the function `D`
  set D : E → ℝ := fun x ↦ (P x - c₀ * mp * bc x) / d + Y x with hD
  have hPbI : IntegrableOn (fun x ↦ P x - c₀ * mp * bc x) Ω := hPI.sub (hbcI.const_mul _)
  have hDI : IntegrableOn D Ω := (hPbI.div_const d).add hYI
  refine ⟨D, hDI, fun x hx ↦ ?_, ?_⟩
  · have h1 := hpt x hx
    have h2 : θ x ^ 2 * q x ≤ (P x - c₀ * mp * bc x) / d := by
      rw [le_div_iff₀ hd]; linarith
    have h3 : θ x ^ 2 * (rhoMap θ w x - 1) ^ 2 ≤ Y x := by
      simp only [hY, hR x hx]
      have : 0 ≤ d * θ x * ‖(S x)⁻¹ • ∇ S x - (θ x)⁻¹ • ∇ θ x‖ ^ 2 := by
        have := hθpos x (subset_closure hx); positivity
      linarith
    simp only [hD]
    linarith
  · have hX : 0 ≤ ∫ x in Ω, (P x - c₀ * mp * bc x) :=
      setIntegral_nonneg hms fun x hx ↦ by
        have h1 := hpt x hx
        have : 0 ≤ q x := qLow_nonneg hk.nonneg (div_pos (hθpos x (subset_closure hx)) hmp) _
          (fun i ↦ (hvpos x (subset_closure hx) i).le) _ _
        have : 0 ≤ d * (θ x ^ 2 * q x) := by positivity
        linarith
    have hYn : 0 ≤ ∫ x in Ω, Y x := setIntegral_nonneg hms fun x hx ↦ by
      have := hθpos x (subset_closure hx); simp only [hY]; positivity
    have hint : ∫ x in Ω, D x = (∫ x in Ω, (P x - c₀ * mp * bc x)) / d + ∫ x in Ω, Y x := by
      rw [integral_add (hPbI.div_const d) hYI, integral_div]
    have hsub : ∫ x in Ω, (P x - c₀ * mp * bc x) = (∫ x in Ω, P x) - c₀ * mp * ∫ x in Ω, bc x := by
      rw [integral_sub hPI (hbcI.const_mul _), integral_const_mul]
    rw [hEq, hint]
    set X := ∫ x in Ω, (P x - c₀ * mp * bc x)
    set κ' := min (c₀ * mp * cOneSix) d
    have hκ1 : κ' ≤ c₀ * mp * cOneSix := min_le_left _ _
    have hκ2 : κ' ≤ d := min_le_right _ _
    have hκ0 : 0 ≤ κ' := le_min (by have := cOneSix_pos; positivity) hd.le
    have e1 : κ' * (X / d) ≤ X := by
      rw [mul_div_assoc', div_le_iff₀ hd]; nlinarith
    have e2 : κ' * ∫ x in Ω, Y x ≤ c₀ * mp * (cOneSix * ∫ x in Ω, Y x) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hκ1 hYn
    have hdens : cOneSix * ∫ x in Ω, Y x ≤ ∫ x in Ω, bc x := by
      refine le_trans ?_ hdens0
      refine mul_le_mul_of_nonneg_right ?_ hYn
      unfold cOneSix; norm_num
    have e3 : c₀ * mp * (cOneSix * ∫ x in Ω, Y x) ≤ c₀ * mp * ∫ x in Ω, bc x :=
      mul_le_mul_of_nonneg_left hdens (by positivity)
    change κ' * (X / d + ∫ x in Ω, Y x) ≤ ∫ x in Ω, P x
    nlinarith

end Dockery.Internal.MIX
