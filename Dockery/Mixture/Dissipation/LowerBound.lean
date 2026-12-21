/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Mixture.Dissipation.AfterParts
public import Dockery.DensityEstimate.RateRatio

/-!
# The lower bound for `−ℋ'`

At a fixed positive time, combine the identity `−ℋ' = ∫_Ω P` (`DissipationTwo`), the pointwise
exact identity for `−ℋ'` with the variance correction (`sIntegrated_lower_bound`) and the
integrated density estimate (`densityEstimate_integrated_secSix`), with `c₀ = 199/200`
(cf. joint paper, (4.3.5) and Lemma 4.7.1). The result is a function `D`, integrable on `Ω`, with

* `D ≥ θ²R² + θ²[(f/2)|B + (L/f)W|² + c∗β⁻²∫₀^∞|Y_s|² ds]` pointwise on `Ω`, and
* `min(c₀m₊c₁, d) ∫_Ω D ≤ −ℋ'`.

The constant `min(c₀m₊c₁, d)` does not depend on the time.

## Main statements

* `Dockery.Proof.qLow`, `Dockery.Proof.dissipation_lower_bound`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §4.3,
  (4.3.5); §4.7, (4.7.2); Appendix C, (C.6), (C.12)–(C.13).
-/

public section

namespace Dockery.Proof

open Set Finset Filter Topology MeasureTheory TauCeti.PDE InnerProductSpace
  Dockery.Internal.ALG2 Dockery.Internal.ALG7
open scoped NNReal Gradient Laplacian RealInnerProductSpace

variable {n N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- The dissipated pointwise quantity `(f/2)|B + (L/f)W|² + c∗β⁻²∫₀^∞|Y_s|² ds`
(`c∗ = 1/4000000`, `B = ∇n + nh`, `L = c₀/β − φ'(n)`, `f = φ''(n)`). -/
@[expose] noncomputable def qLow {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (k : Fin N → ℝ) (β c₀ : ℝ) (v : Fin N → ℝ) (g : Fin N → F) (h : F) : ℝ :=
  phi2 β (Internal.ALG2.tiltMean univ k v 0) / 2 *
      ‖varVec univ k v 0 g + Internal.ALG2.tiltMean univ k v 0 • h +
        ((c₀ / β - phi1 β (Internal.ALG2.tiltMean univ k v 0)) /
          phi2 β (Internal.ALG2.tiltMean univ k v 0)) • tiltVec univ k v g 0‖ ^ 2 +
    (∫ s in Ioi 0, ‖varVec univ k v s g‖ ^ 2) / 4000000 / β ^ 2

theorem phi2_pos {β m : ℝ} (hβ : 0 ≤ β) (hm : 0 ≤ m) : 0 < phi2 β m := by
  unfold phi2
  have : 0 < 1 + β * m := by nlinarith [mul_nonneg hβ hm]
  positivity

theorem qLow_nonneg {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {k : Fin N → ℝ} (hk : ∀ i, 0 ≤ k i) {β : ℝ} (hβ : 0 < β) (c₀ : ℝ) {v : Fin N → ℝ}
    (hv : ∀ i, 0 ≤ v i) (g : Fin N → F) (h : F) : 0 ≤ qLow k β c₀ v g h := by
  have hf := phi2_pos hβ.le (tiltMean_nonneg_of_pos hk hv 0)
  have hI : 0 ≤ ∫ s in Ioi 0, ‖varVec univ k v s g‖ ^ 2 :=
    setIntegral_nonneg measurableSet_Ioi fun s _ ↦ sq_nonneg _
  unfold qLow
  positivity

/-- **The lower bound for `−ℋ'` at a fixed time** (`n ≥ 2`, `c₀ = 199/200`). -/
theorem dissipation_lower_bound (hE1 : Dockery.InputE1) {k : Fin N → ℝ} {κ : ℝ} {i₀ : Fin N}
    (hk : RateData k κ i₀) {hn : 0 < n} (hn2 : 2 ≤ n) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {Ω : Set E} (hΩ : IsC2AlphaDomain hn Ω α) (hΩc : IsConnected Ω) {m : E → ℝ}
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
  obtain ⟨hPI, hEq⟩ := neg_deriv_entropy_eq (c₀ := c₀) hE1 hk hn2 hα₀ hα₁ hΩ hmc hd hθ hmp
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
  have hnb : ∀ x ∈ Ω, 0 ≤ nf x ∧ nf x ≤ 18 := fun x hx ↦
    ((hk.tiltData (hvpos x (subset_closure hx))).bounds 0).1
  obtain ⟨hbcI, hYI, hdens⟩ := densityEstimate_integrated_secSix hn hn2 hα₀ hα₁ hΩ hΩc hmc hd
    hθ hmp hβ hr hS1 hSc hSpos hDS hnc hnb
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
    have hI := pointwise_ibp hE1 hk hmp hc₀.ne' hΩo (fun y hy ↦ hθpos y (subset_closure hy))
      (fun i y hy ↦ hwpos i y (subset_closure hy)) hx hθd hwd (hβ x hx').1 (hβ x hx').2
    have hT := hk.tiltData (hvpos x hx')
    have hL := sIntegrated_lower_bound (gradV θ w x) ((θ x)⁻¹ • ∇ θ x) hT hk.exists_pos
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
    have e3 : c₀ * mp * (cOneSix * ∫ x in Ω, Y x) ≤ c₀ * mp * ∫ x in Ω, bc x :=
      mul_le_mul_of_nonneg_left hdens (by positivity)
    change κ' * (X / d + ∫ x in Ω, Y x) ≤ ∫ x in Ω, P x
    nlinarith

end Dockery.Proof
