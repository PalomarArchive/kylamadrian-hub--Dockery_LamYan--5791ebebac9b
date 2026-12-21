/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.WellPosedness.Neumann.DivergenceAllDims
public import Dockery.DensityEstimate.ScalarProfile
public import Dockery.NestedGroups.Dissipation.IdentityIBP

/-!
# The integrated density estimate and the dissipation identity for every `n ≥ 1`

Mirrors of three lemmas of `Dockery.NestedGroups` whose only use of `2 ≤ n` is Green's formula
`Dockery.Proof.integral_mul_laplacian_eq_neg_inner`; here they call
`Dockery.Internal.N1.integral_mul_laplacian_eq_neg_inner_all` (any `n ≥ 1`) instead. The proofs are
verbatim copies of the originals with `hn2` removed.

* `integral_green_steadyState_all` (from `Dockery.Internal.KEY.integral_green_steadyState`).
* `densityEstimate_integrated_all` (from `Dockery.Internal.KEY.densityEstimate_integrated`).
* `neg_integral_entropyRate_eq_all` (from `Dockery.Internal.KEY.neg_integral_entropyRate_eq`).

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, (2.1)–(2.2), (3.2.1) and
  Appendix A.
-/

public section

namespace Dockery.Internal.N1

section Mirror_integral_green_steadyState

open Set MeasureTheory TauCeti.PDE InnerProductSpace ReactionDiffusionLib.LamLou
open scoped NNReal RealInnerProductSpace Laplacian Gradient
variable {X : Type*} [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F]
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
open Dockery.Internal.KEY
open Dockery.Internal.N1

/-- **Green's formula against `θ`** (`n ≥ 1`): for `G` that is `C¹` on `Ω`, continuous on `Ω̄`,
with bounded derivative, `∫_Ω (G θ(θ − m) + d DG(∇θ)) = 0`; the integrand is integrable. -/
theorem integral_green_steadyState_all {hn : 0 < n} {α : ℝ≥0} (hα₀ : 0 < α)
    (hα₁ : α < 1) {Ω : Set E} (hΩ : IsC2AlphaDomain hn Ω α) {m θ : E → ℝ} {d : ℝ}
    (hd : 0 < d) (hθ : Dockery.IsPositiveSteadyState Ω m d θ)
    (hmc : ContinuousOn m (closure Ω)) {G : E → ℝ} (hG : ContDiffOn ℝ 1 G Ω)
    (hGc : ContinuousOn G (closure Ω)) {B : ℝ} (hDG : ∀ x ∈ Ω, ‖fderiv ℝ G x‖ ≤ B) :
    IntegrableOn (fun x ↦ G x * (θ x * (θ x - m x)) + d * fderiv ℝ G x (∇ θ x)) Ω ∧
      ∫ x in Ω, (G x * (θ x * (θ x - m x)) + d * fderiv ℝ G x (∇ θ x)) = 0 := by
  have hΩo : IsOpen Ω := hΩ.isOpen
  have hcpt : IsCompact (closure Ω) := hΩ.isBounded.isCompact_closure
  obtain ⟨⟨hC2, hθc, Dθ, hDθc, hDθeq, -, hbdry⟩, -⟩ := id hθ
  -- `Δθ` bounded on `Ω`
  obtain ⟨C, hC⟩ := hcpt.exists_bound_of_continuousOn (f := fun x ↦ θ x * (θ x - m x))
    (hθc.mul (hθc.sub hmc))
  have hΔ : ∀ x ∈ Ω, |Δ θ x| ≤ C / d := fun x hx ↦ by
    have h1 := mul_laplacian_eq_of_steadyState hθ hx
    have h2 := hC x (subset_closure hx)
    rw [Real.norm_eq_abs, ← h1, abs_mul, abs_of_pos hd] at h2
    rw [le_div_iff₀ hd]; linarith
  have hbd : ∀ x ∈ frontier Ω, Dθ x (inwardUnitNormal Ω x) = 0 := fun x hx ↦ by
    have := hbdry x hx
    simp only [zero_mul, add_zero, map_neg] at this
    simpa using this
  obtain ⟨hI1, hI2, hEq⟩ := integral_mul_laplacian_eq_neg_inner_all hα₀ hα₁ hΩ
    hC2 hDθc hDθeq hbd hΔ hG hGc hDG
  have hpt : EqOn (fun x ↦ G x * (θ x * (θ x - m x)) + d * fderiv ℝ G x (∇ θ x))
      (fun x ↦ d * (G x * Δ θ x) + d * ⟪∇ G x, ∇ θ x⟫) Ω := fun x hx ↦ by
    simp only [inner_gradient_left, ← mul_laplacian_eq_of_steadyState hθ hx]
    ring
  have hJ1 := hI1.const_mul d
  have hJ2 := hI2.const_mul d
  refine ⟨IntegrableOn.congr_fun (Integrable.add hJ1 hJ2) hpt.symm hΩo.measurableSet, ?_⟩
  rw [setIntegral_congr_fun hΩo.measurableSet hpt, integral_add hJ1 hJ2, integral_const_mul,
    integral_const_mul, hEq]
  ring

end Mirror_integral_green_steadyState

section Mirror_densityEstimate_integrated

open Set MeasureTheory TauCeti.PDE InnerProductSpace Dockery.Internal.ALG1
  Dockery.Internal.ALG6
open scoped NNReal RealInnerProductSpace Laplacian Gradient ContDiff
open Dockery.Internal.KEY
open Dockery.Internal.N1

/-- **The density estimate, integrated** (`η = 0.141`, `t∗ = ω/0.56`; `n ≥ 1`). -/
theorem densityEstimate_integrated_all {n : ℕ} (hn : 0 < n) {α : ℝ≥0}
    (hα₀ : 0 < α) (hα₁ : α < 1) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn Ω α) (hΩc : IsConnected Ω) {m : EuclideanSpace ℝ (Fin n) → ℝ}
    (hm : ∃ K : ℝ≥0, HolderOnWith K α m (closure Ω)) {d : ℝ} (hd : 0 < d)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθ : Dockery.IsPositiveSteadyState Ω m d θ)
    (hnorm : ∀ x ∈ closure Ω, 20 / 33 ≤ θ x ∧ θ x ≤ Real.exp 0.56 * (20 / 33))
    (h24b : ∀ x ∈ closure Ω, m x < 2 * θ x) :
    ∃ c₁ > 0, ∀ S : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ 1 S Ω →
      ContinuousOn S (closure Ω) → (∀ x ∈ closure Ω, 0 < S x) →
      (∃ B, ∀ x ∈ Ω, ‖fderiv ℝ S x‖ ≤ B) →
      IntegrableOn (fun x ↦ (S x - θ x) ^ 2 + d * (0.141 * θ x *
          ‖(S x)⁻¹ • gradient S x - (θ x)⁻¹ • gradient θ x‖ ^ 2 -
          (S x - θ x) * inner ℝ ((θ x)⁻¹ • gradient θ x)
            ((S x)⁻¹ • gradient S x - (θ x)⁻¹ • gradient θ x))) Ω ∧
      c₁ * ∫ x in Ω, (S x - θ x) ^ 2 ≤ ∫ x in Ω, ((S x - θ x) ^ 2 + d * (0.141 * θ x *
          ‖(S x)⁻¹ • gradient S x - (θ x)⁻¹ • gradient θ x‖ ^ 2 -
          (S x - θ x) * inner ℝ ((θ x)⁻¹ • gradient θ x)
            ((S x)⁻¹ • gradient S x - (θ x)⁻¹ • gradient θ x))) := by
  have hΩo : IsOpen Ω := hΩ.isOpen
  have hΩb : Bornology.IsBounded Ω := hΩ.isBounded
  have hcpt : IsCompact (closure Ω) := hΩb.isCompact_closure
  obtain ⟨⟨hC2, hθc, Dθ, hDθc, hDθeq, -, -⟩, hθpos⟩ := id hθ
  obtain ⟨K, hK⟩ := hm
  have hmc : ContinuousOn m (closure Ω) := hK.continuousOn hα₀
  have hne : (closure Ω).Nonempty := hΩc.nonempty.closure
  have hθne : ∀ x ∈ closure Ω, θ x ≠ 0 := fun x hx ↦ (hθpos x hx).ne'
  -- `r_max = max_{Ω̄} m/θ < 2`
  obtain ⟨x₀, hx₀, hmax⟩ := hcpt.exists_isMaxOn hne (hmc.div hθc hθne)
  set rmax := m x₀ / θ x₀ with hrmax
  have hr2 : rmax < 2 := by
    rw [hrmax, div_lt_iff₀ (hθpos x₀ hx₀)]; linarith [h24b x₀ hx₀]
  have hr : ∀ x ∈ closure Ω, m x / θ x ≤ rmax := fun x hx ↦ hmax hx
  set ε₀ : ℝ := min (1 / 140) (2 - rmax) with hε₀
  have hε : 0 < ε₀ := lt_min (by norm_num) (by linarith)
  refine ⟨min (min (1 / 2) ε₀) (ε₀ / (2 * (1 + ε₀)) * min (141 / 1000) (25 / 14)),
    lt_min (lt_min (by norm_num) hε) (by positivity), fun S hS hSc hSpos hDS ↦ ?_⟩
  set c₁ := min (min (1 / 2) ε₀) (ε₀ / (2 * (1 + ε₀)) * min (141 / 1000) (25 / 14)) with hc₁
  have hc₁0 : 0 < c₁ := lt_min (lt_min (by norm_num) hε) (by positivity)
  obtain ⟨B, hB⟩ := hDS
  -- bounds on `Ω`
  obtain ⟨y₀, hy₀, hSmin⟩ := hcpt.exists_isMinOn hne hSc
  have hσ : 0 < S y₀ := hSpos y₀ hy₀
  have hSne : ∀ x ∈ closure Ω, S x ≠ 0 := fun x hx ↦ (hSpos x hx).ne'
  have bS : BCOn Ω S := (BCOn.of_compact hcpt hSc).mono subset_closure
  have bθ : BCOn Ω θ := (BCOn.of_compact hcpt hθc).mono subset_closure
  have bm : BCOn Ω m := (BCOn.of_compact hcpt hmc).mono subset_closure
  have bSinv : BCOn Ω (fun x ↦ (S x)⁻¹) :=
    (BCOn.inv hSc hσ fun x hx ↦ hSmin hx).mono subset_closure
  have bθinv : BCOn Ω (fun x ↦ (θ x)⁻¹) :=
    (BCOn.inv hθc (by norm_num : (0 : ℝ) < 20 / 33) fun x hx ↦ (hnorm x hx).1).mono
      subset_closure
  have bDS : BCOn Ω (fderiv ℝ S) :=
    BCOn.of_bound (hS.continuousOn_fderiv_of_isOpen hΩo le_rfl) B hB
  obtain ⟨Cθ, hCθ⟩ := hcpt.exists_bound_of_continuousOn hDθc
  have bDθ : BCOn Ω (fderiv ℝ θ) :=
    BCOn.of_bound (hC2.continuousOn_fderiv_of_isOpen hΩo (by norm_num)) Cθ fun x hx ↦ by
      rw [← hDθeq hx]; exact hCθ x (subset_closure hx)
  have bgS := bDS.gradient
  have bgθ := bDθ.gradient
  -- derivatives at interior points
  have hSd : ∀ x ∈ Ω, HasFDerivAt S (fderiv ℝ S x) x := fun x hx ↦
    ((hS.differentiableOn one_ne_zero x hx).differentiableAt (hΩo.mem_nhds hx)).hasFDerivAt
  have hθd : ∀ x ∈ Ω, HasFDerivAt θ (fderiv ℝ θ x) x := fun x hx ↦
    ((hC2.differentiableOn (by norm_num) x hx).differentiableAt (hΩo.mem_nhds hx)).hasFDerivAt
  -- `R = S/θ − 1`, its derivative and `W`
  set R := fun x ↦ S x / θ x - 1 with hRdef
  set W := fun x ↦ (S x)⁻¹ • ∇ S x - (θ x)⁻¹ • ∇ θ x with hWdef
  set R' := fun x ↦ (θ x)⁻¹ • fderiv ℝ S x - (S x / θ x ^ 2) • fderiv ℝ θ x
    with hR'def
  have hRd : ∀ x ∈ Ω, HasFDerivAt R (R' x) x := fun x hx ↦ by
    have hθx := hθne x (subset_closure hx)
    have hinv := (hasDerivAt_inv hθx).comp_hasFDerivAt x (hθd x hx)
    have h := ((hSd x hx).fun_mul hinv).sub_const 1
    refine (h.congr_fderiv ?_).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp [hRdef, div_eq_mul_inv])
    ext v
    simp only [hR'def, add_apply, smul_apply, sub_apply, smul_eq_mul, Function.comp_apply]
    field_simp
    ring
  have hR'eq : ∀ x ∈ Ω, ∀ v, R' x v = (1 + R x) * ⟪W x, v⟫ := fun x hx v ↦ by
    have hθx := hθne x (subset_closure hx)
    have hSx := hSne x (subset_closure hx)
    simp only [hR'def, hRdef, hWdef, sub_apply, smul_apply, smul_eq_mul, inner_sub_left,
      real_inner_smul_left, inner_gradient_left]
    field_simp
    ring
  have bR' : BCOn Ω R' := by
    refine ((bθinv.smul bDS).sub ((bS.mul (bθinv.pow 2)).smul bDθ)).congr fun x hx ↦ ?_
    simp only [hR'def, div_eq_mul_inv, inv_pow]
  obtain ⟨CR, hCR0, hCR⟩ := bR'.exists_nonneg
  have hRc : ContinuousOn R (closure Ω) := (hSc.div hθc hθne).sub continuousOn_const
  have hRgt : ∀ x ∈ closure Ω, -1 < R x := fun x hx ↦ by
    have := div_pos (hSpos x hx) (hθpos x hx)
    simp only [hRdef]; linarith
  have hRC1 : ContDiffOn ℝ 1 R Ω :=
    (hS.div (hC2.of_le (by norm_num)) fun x hx ↦ hθne x (subset_closure hx)).sub
      contDiffOn_const
  have hR1 : ∀ x ∈ Ω, 1 + R x ≠ 0 := fun x hx ↦ by linarith [hRgt x (subset_closure hx)]
  -- (I1): `G = J₊ ∘ R`
  have hG1 : ContDiffOn ℝ 1 (fun x ↦ jPlus (R x)) Ω :=
    contDiffOn_jPlus.comp hRC1 fun x hx ↦ hRgt x (subset_closure hx)
  have hG1c : ContinuousOn (fun x ↦ jPlus (R x)) (closure Ω) :=
    contDiffOn_jPlus.continuousOn.comp hRc fun x hx ↦ hRgt x hx
  have hG1d : ∀ x ∈ Ω, HasFDerivAt (fun y ↦ jPlus (R y))
      ((max (R x) 0 / (1 + R x)) • R' x) x := fun x hx ↦
    (hasDerivAt_jPlus (hRgt x (subset_closure hx))).comp_hasFDerivAt x (hRd x hx)
  have hG1b : ∀ x ∈ Ω, ‖fderiv ℝ (fun y ↦ jPlus (R y)) x‖ ≤ CR := fun x hx ↦ by
    rw [(hG1d x hx).fderiv, norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (abs_max_div_le_one (hRgt x (subset_closure hx)))).trans (hCR x hx)
  have green1 := integral_green_steadyState_all hα₀ hα₁ hΩ hd hθ hmc hG1 hG1c hG1b
  set Plus := fun x ↦ ibpTermPlus (θ x) (m x) (R x) d (W x) (∇ θ x) with hPlus
  have hP_eq : EqOn (fun x ↦ jPlus (R x) * (θ x * (θ x - m x)) +
      d * fderiv ℝ (fun y ↦ jPlus (R y)) x (∇ θ x)) Plus Ω := fun x hx ↦ by
    have h1 := hR1 x hx
    simp only [hPlus, (hG1d x hx).fderiv, smul_apply, smul_eq_mul,
      hR'eq x hx, ibpTermPlus, real_inner_comm (W x)]
    field_simp
    ring
  have hPint : IntegrableOn Plus Ω := green1.1.congr_fun hP_eq hΩo.measurableSet
  have hP0 : ∫ x in Ω, Plus x = 0 := by
    rw [← setIntegral_congr_fun hΩo.measurableSet hP_eq]; exact green1.2
  -- (I2): `G = t∗ min{R, 0}²`, `t∗ = ω/0.56`
  have hT : 0 < 1 + tConst := by unfold tConst; norm_num
  have hTθ : ∀ x ∈ closure Ω, (1 + tConst) * θ x ≠ 0 := fun x hx ↦
    (mul_pos hT (hθpos x hx)).ne'
  have hω : ∀ x ∈ Ω, HasFDerivAt (Dockery.Proof.omegaOf θ)
      (((1 + tConst) * θ x)⁻¹ • ((1 + tConst) • fderiv ℝ θ x)) x := fun x hx ↦
    ((hθd x hx).const_mul (1 + tConst)).log (hTθ x (subset_closure hx))
  have hωC1 : ContDiffOn ℝ 1 (Dockery.Proof.omegaOf θ) Ω :=
    (contDiffOn_const.mul (hC2.of_le (by norm_num))).log fun x hx ↦ hTθ x (subset_closure hx)
  have hωc : ContinuousOn (Dockery.Proof.omegaOf θ) (closure Ω) :=
    Dockery.Proof.continuousOn_omegaOf hθc hθpos
  have htC1 : ContDiff ℝ 1 tStarOne := by unfold tStarOne; fun_prop
  set G₂ := fun x ↦ tStarOne (Dockery.Proof.omegaOf θ x) * (min (R x) 0) ^ 2 with hG₂
  have hG2 : ContDiffOn ℝ 1 G₂ Ω :=
    (htC1.comp_contDiffOn hωC1).mul (contDiff_min_zero_sq.comp_contDiffOn hRC1)
  have hG2c : ContinuousOn G₂ (closure Ω) :=
    (htC1.continuous.comp_continuousOn hωc).mul
      (contDiff_min_zero_sq.continuous.comp_continuousOn hRc)
  have hG2d : ∀ x ∈ Ω, HasFDerivAt G₂
      (tStarOne (Dockery.Proof.omegaOf θ x) • ((2 * min (R x) 0) • R' x) +
        (min (R x) 0) ^ 2 • ((25 / 14 : ℝ) •
          (((1 + tConst) * θ x)⁻¹ • ((1 + tConst) • fderiv ℝ θ x)))) x := fun x hx ↦
    ((hasDerivAt_tStarOne _).comp_hasFDerivAt x (hω x hx)).fun_mul
      ((hasDerivAt_min_zero_sq (R x)).comp_hasFDerivAt x (hRd x hx))
  have bt : BCOn Ω (fun x ↦ tStarOne (Dockery.Proof.omegaOf θ x)) :=
    (BCOn.of_compact hcpt (htC1.continuous.comp_continuousOn hωc)).mono subset_closure
  have bmin : BCOn Ω (fun x ↦ min (R x) 0) :=
    (BCOn.of_compact hcpt ((continuous_id.min continuous_const).comp_continuousOn hRc)).mono
      subset_closure
  have bTi : BCOn Ω (fun x ↦ ((1 + tConst) * θ x)⁻¹) :=
    (BCOn.of_compact hcpt ((continuousOn_const.mul hθc).inv₀ hTθ)).mono subset_closure
  have bD2 := (bt.smul (((BCOn.const Ω (2 : ℝ)).mul bmin).smul bR')).add
    ((bmin.pow 2).smul ((BCOn.const Ω (25 / 14 : ℝ)).smul
      (bTi.smul ((BCOn.const Ω (1 + tConst)).smul bDθ))))
  obtain ⟨C2, -, hC2b⟩ := bD2.exists_nonneg
  have hG2b : ∀ x ∈ Ω, ‖fderiv ℝ G₂ x‖ ≤ C2 := fun x hx ↦ by
    rw [(hG2d x hx).fderiv]; exact hC2b x hx
  have green2 := integral_green_steadyState_all hα₀ hα₁ hΩ hd hθ hmc hG2 hG2c hG2b
  set Minus := fun x ↦ ibpTermMinus (θ x) (m x) (R x) d (tStarOne (Dockery.Proof.omegaOf θ x))
    (25 / 14) (W x) (∇ θ x) with hMinus
  have hM_eq : EqOn (fun x ↦ G₂ x * (θ x * (θ x - m x)) + d * fderiv ℝ G₂ x (∇ θ x)) Minus Ω :=
    fun x hx ↦ by
    have h1 := hR1 x hx
    have hθx := hθne x (subset_closure hx)
    have hTx := hTθ x (subset_closure hx)
    have hgg : fderiv ℝ θ x (∇ θ x) = ‖∇ θ x‖ ^ 2 := by
      rw [← inner_gradient_left, real_inner_self_eq_norm_sq]
    dsimp only
    rw [(hG2d x hx).fderiv]
    simp only [hMinus, hG₂, add_apply, smul_apply, smul_eq_mul, hR'eq x hx, hgg, ibpTermMinus]
    field_simp
    ring
  have hMint : IntegrableOn Minus Ω := green2.1.congr_fun hM_eq hΩo.measurableSet
  have hM0 : ∫ x in Ω, Minus x = 0 := by
    rw [← setIntegral_congr_fun hΩo.measurableSet hM_eq]; exact green2.2
  -- the `B_η` integrand, its integrability, and the pointwise bound
  set tgt := fun x ↦ (S x - θ x) ^ 2 + d * (0.141 * θ x *
      ‖(S x)⁻¹ • gradient S x - (θ x)⁻¹ • gradient θ x‖ ^ 2 -
      (S x - θ x) * inner ℝ ((θ x)⁻¹ • gradient θ x)
        ((S x)⁻¹ • gradient S x - (θ x)⁻¹ • gradient θ x)) with htgt
  have bsq : BCOn Ω (fun x ↦ (S x - θ x) ^ 2) := (bS.sub bθ).pow 2
  have bW : BCOn Ω W := (bSinv.smul bgS).sub (bθinv.smul bgθ)
  have btgt : BCOn Ω tgt := bsq.add ((BCOn.const Ω d).mul
    ((((BCOn.const Ω (0.141 : ℝ)).mul bθ).mul (bW.norm.pow 2)).sub
      ((bS.sub bθ).mul ((bθinv.smul bgθ).inner bW))))
  have hInt : IntegrableOn tgt Ω := btgt.integrableOn hΩo hΩb
  set ibpF := fun x ↦ ibpIntegrand (θ x) (m x) (R x) d (141 / 1000)
    (tStarOne (Dockery.Proof.omegaOf θ x)) (25 / 14) (W x) (∇ θ x) with hibpF
  have heq : EqOn ibpF (fun x ↦ tgt x + Plus x + Minus x) Ω := fun x hx ↦ by
    have hθx := hθne x (subset_closure hx)
    simp only [hibpF, ibpIntegrand_eq, hPlus, hMinus, htgt, bcIntegrand, hRdef, hWdef,
      real_inner_smul_left]
    field_simp
    norm_num
    ring
  have hIbp : IntegrableOn ibpF Ω :=
    IntegrableOn.congr_fun (Integrable.add (Integrable.add hInt hPint) hMint) heq.symm
      hΩo.measurableSet
  refine ⟨hInt, ?_⟩
  have hpt : ∀ x ∈ Ω, c₁ * (S x - θ x) ^ 2 ≤ ibpF x := fun x hx ↦ by
    have hxc : x ∈ closure Ω := subset_closure hx
    have hθx := hθpos x hxc
    obtain ⟨hω0, hω1⟩ := Dockery.Proof.omegaOf_mem (hnorm x hxc)
    have h := proofI_ibpIntegrand_lower_bound (W x) (∇ θ x) hθx hd (hRgt x hxc) hω0 hω1
      (hr x hxc) hr2
    have e : (S x - θ x) ^ 2 = θ x ^ 2 * R x ^ 2 := by
      simp only [hRdef]; field_simp
    have h0 : 0 ≤ d * θ x * ‖W x‖ ^ 2 := by positivity
    calc c₁ * (S x - θ x) ^ 2 ≤ c₁ * (θ x ^ 2 * R x ^ 2 + d * θ x * ‖W x‖ ^ 2) := by
          rw [e]; exact mul_le_mul_of_nonneg_left (by linarith) hc₁0.le
      _ ≤ ibpF x := h
  calc c₁ * ∫ x in Ω, (S x - θ x) ^ 2 = ∫ x in Ω, c₁ * (S x - θ x) ^ 2 :=
        (integral_const_mul _ _).symm
    _ ≤ ∫ x in Ω, ibpF x :=
        setIntegral_mono_on ((bsq.integrableOn hΩo hΩb).const_mul c₁) hIbp
          hΩo.measurableSet hpt
    _ = (∫ x in Ω, tgt x) + (∫ x in Ω, Plus x) + ∫ x in Ω, Minus x := by
        rw [setIntegral_congr_fun hΩo.measurableSet heq,
          integral_add (f := fun x ↦ tgt x + Plus x) (hInt.add hPint) hMint,
          integral_add (f := tgt) (g := Plus) hInt hPint]
    _ = ∫ x in Ω, tgt x := by rw [hP0, hM0]; ring

end Mirror_densityEstimate_integrated

section Mirror_neg_integral_entropyRate_eq

open Set MeasureTheory TauCeti.PDE InnerProductSpace Dockery.Proof
open scoped NNReal RealInnerProductSpace Laplacian Gradient
variable {n N : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
open Dockery.Internal.KEY
open Dockery.Internal.N1

/-- **The integrations by parts of the dissipation identity** (`n ≥ 1`). At a fixed time: densities
`vⱼ > 0`, `C²` in `Ω`, continuous on `Ω̄`, with gradient extensions `Dvⱼ` continuous on `Ω̄`
satisfying the Neumann condition; `vtⱼ` continuous on `Ω̄` with `vtⱼ = dⱼΔvⱼ + (m − S)vⱼ` in `Ω`;
weights `wⱼ > 0` and coefficients `fᵢ` that are `C¹` in `Ω`, continuous on `Ω̄`, with bounded
derivatives, and `∑ᵢ fᵢ = θ`. Then
`−∫ rate = ∫_Ω ((S − θ)² − d D(S/θ − 1)(∇θ) − ∑ᵢ ∑_{j ≤ i} dⱼ D(fᵢwⱼ/Uᵢ)(∇vⱼ))`, and the right-hand
integrand is integrable. -/
theorem neg_integral_entropyRate_eq_all {hn : 0 < n} {α : ℝ≥0} (hα₀ : 0 < α)
    (hα₁ : α < 1) {Ω : Set E} (hΩ : IsC2AlphaDomain hn Ω α) {m θ : E → ℝ} {d₀ : ℝ}
    (hd₀ : 0 < d₀) (hθ : Dockery.IsPositiveSteadyState Ω m d₀ θ)
    (hmc : ContinuousOn m (closure Ω)) {d : Fin N → ℝ} (hd : ∀ j, 0 < d j)
    {v vt : Fin N → E → ℝ} (hv2 : ∀ j, ContDiffOn ℝ 2 (v j) Ω)
    (hvc : ∀ j, ContinuousOn (v j) (closure Ω)) (hvpos : ∀ j, ∀ x ∈ closure Ω, 0 < v j x)
    {Dv : Fin N → E → E →L[ℝ] ℝ} (hDvc : ∀ j, ContinuousOn (Dv j) (closure Ω))
    (hDveq : ∀ j, EqOn (Dv j) (fderiv ℝ (v j)) Ω)
    (hDvb : ∀ j, ∀ x ∈ frontier Ω, Dv j x (inwardUnitNormal Ω x) = 0)
    (hvtc : ∀ j, ContinuousOn (vt j) (closure Ω))
    (hvt : ∀ j, ∀ x ∈ Ω, vt j x = d j * Δ (v j) x + (m x - ∑ k, v k x) * v j x)
    {w f : Fin N → E → ℝ} (hw1 : ∀ j, ContDiffOn ℝ 1 (w j) Ω)
    (hwc : ∀ j, ContinuousOn (w j) (closure Ω)) (hwpos : ∀ j, ∀ x ∈ closure Ω, 0 < w j x)
    (hDw : ∀ j, BCOn Ω (fderiv ℝ (w j))) (hf1 : ∀ i, ContDiffOn ℝ 1 (f i) Ω)
    (hfc : ∀ i, ContinuousOn (f i) (closure Ω)) (hDf : ∀ i, BCOn Ω (fderiv ℝ (f i)))
    (hfsum : ∀ x ∈ Ω, ∑ i, f i x = θ x) :
    IntegrableOn (fun x ↦ (∑ k, v k x - θ x) ^ 2 -
        d₀ * fderiv ℝ (fun y ↦ (∑ k, v k y) / θ y - 1) x (∇ θ x) -
        ∑ i, ∑ j ∈ Finset.Iic i, d j *
          fderiv ℝ (fun y ↦ f i y * w j y / cumMassFn w v i y) x (∇ (v j) x)) Ω ∧
    -∫ x in Ω, entropyRate w f v vt x = ∫ x in Ω, ((∑ k, v k x - θ x) ^ 2 -
        d₀ * fderiv ℝ (fun y ↦ (∑ k, v k y) / θ y - 1) x (∇ θ x) -
        ∑ i, ∑ j ∈ Finset.Iic i, d j *
          fderiv ℝ (fun y ↦ f i y * w j y / cumMassFn w v i y) x (∇ (v j) x)) := by
  have hΩo : IsOpen Ω := hΩ.isOpen
  have hΩb : Bornology.IsBounded Ω := hΩ.isBounded
  have hcpt : IsCompact (closure Ω) := hΩb.isCompact_closure
  have hms : MeasurableSet Ω := hΩo.measurableSet
  obtain ⟨⟨hC2, hθc, Dθ, hDθc, hDθeq, -, -⟩, hθpos⟩ := id hθ
  have hθne : ∀ x ∈ closure Ω, θ x ≠ 0 := fun x hx ↦ (hθpos x hx).ne'
  have hUc : ∀ i, ContinuousOn (cumMassFn w v i) (closure Ω) := fun i ↦
    continuousOn_finsetSum _ fun k _ ↦ (hwc k).mul (hvc k)
  have hUpos : ∀ i, ∀ x ∈ closure Ω, 0 < cumMassFn w v i x := fun i x hx ↦
    cumMassFn_pos (fun j ↦ hwpos j x hx) (fun j ↦ hvpos j x hx) i
  have hUne : ∀ i, ∀ x ∈ closure Ω, cumMassFn w v i x ≠ 0 := fun i x hx ↦ (hUpos i x hx).ne'
  -- bounded continuous pieces on `Ω`
  have bc : ∀ {g : E → ℝ}, ContinuousOn g (closure Ω) → BCOn Ω g := fun hg ↦
    (BCOn.of_compact hcpt hg).mono subset_closure
  have bDv : ∀ j, BCOn Ω (fderiv ℝ (v j)) := fun j ↦
    ((BCOn.of_compact hcpt (hDvc j)).mono subset_closure).congr fun x hx ↦ (hDveq j hx).symm
  obtain ⟨Cθ, hCθ⟩ := hcpt.exists_bound_of_continuousOn hDθc
  have bDθ : BCOn Ω (fderiv ℝ θ) :=
    BCOn.of_bound (hC2.continuousOn_fderiv_of_isOpen hΩo (by norm_num)) Cθ fun x hx ↦ by
      rw [← hDθeq hx]; exact hCθ x (subset_closure hx)
  have bUinv : ∀ i, BCOn Ω (fun x ↦ (cumMassFn w v i x)⁻¹) := fun i ↦
    bc ((hUc i).inv₀ (hUne i))
  have bθinv : BCOn Ω (fun x ↦ (θ x)⁻¹) := bc (hθc.inv₀ hθne)
  -- derivatives at interior points
  have hvd : ∀ j, ∀ x ∈ Ω, HasFDerivAt (v j) (fderiv ℝ (v j) x) x := fun j x hx ↦
    (((hv2 j).differentiableOn (by norm_num) x hx).differentiableAt
      (hΩo.mem_nhds hx)).hasFDerivAt
  have hwd : ∀ j, ∀ x ∈ Ω, HasFDerivAt (w j) (fderiv ℝ (w j) x) x := fun j x hx ↦
    (((hw1 j).differentiableOn one_ne_zero x hx).differentiableAt (hΩo.mem_nhds hx)).hasFDerivAt
  have hfd : ∀ i, ∀ x ∈ Ω, HasFDerivAt (f i) (fderiv ℝ (f i) x) x := fun i x hx ↦
    (((hf1 i).differentiableOn one_ne_zero x hx).differentiableAt (hΩo.mem_nhds hx)).hasFDerivAt
  have hθd : ∀ x ∈ Ω, HasFDerivAt θ (fderiv ℝ θ x) x := fun x hx ↦
    ((hC2.differentiableOn (by norm_num) x hx).differentiableAt (hΩo.mem_nhds hx)).hasFDerivAt
  have hUd : ∀ i, ∀ x ∈ Ω, HasFDerivAt (cumMassFn w v i)
      (∑ k ∈ Finset.Iic i, (w k x • fderiv ℝ (v k) x + v k x • fderiv ℝ (w k) x)) x :=
    fun i x hx ↦ HasFDerivAt.fun_sum fun k _ ↦ (hwd k x hx).fun_mul (hvd k x hx)
  have bU' : ∀ i, BCOn Ω (fun x ↦
      ∑ k ∈ Finset.Iic i, (w k x • fderiv ℝ (v k) x + v k x • fderiv ℝ (w k) x)) := fun i ↦
    BCOn.finset_sum _ fun k _ ↦ ((bc (hwc k)).smul (bDv k)).add ((bc (hvc k)).smul (hDw k))
  have hU1 : ∀ i, ContDiffOn ℝ 1 (cumMassFn w v i) Ω := fun i ↦
    ContDiffOn.sum fun k _ ↦ (hw1 k).mul ((hv2 k).of_le (by norm_num))
  -- the ratios `gᵢⱼ = fᵢwⱼ/Uᵢ`
  have hg1 : ∀ i j, ContDiffOn ℝ 1 (fun y ↦ f i y * w j y / cumMassFn w v i y) Ω :=
    fun i j ↦ ((hf1 i).mul (hw1 j)).div (hU1 i) fun x hx ↦ hUne i x (subset_closure hx)
  have hgc : ∀ i j, ContinuousOn (fun y ↦ f i y * w j y / cumMassFn w v i y) (closure Ω) :=
    fun i j ↦ ((hfc i).mul (hwc j)).div (hUc i) (hUne i)
  have hgb : ∀ i j, BCOn Ω (fderiv ℝ (fun y ↦ f i y * w j y / cumMassFn w v i y)) := by
    intro i j
    have b := ((bUinv i).smul (((bc (hwc j)).smul (hDf i)).add ((bc (hfc i)).smul (hDw j)))).sub
      ((((bc (hfc i)).mul (bc (hwc j))).mul ((bUinv i).pow 2)).smul (bU' i))
    refine b.congr fun x hx ↦ ?_
    rw [(hasFDerivAt_ratio (hfd i x hx) (hwd j x hx) (hUd i x hx)
      (hUne i x (subset_closure hx))).fderiv]
    simp only [div_eq_mul_inv, inv_pow]
  -- bounded Laplacians
  have hΔ : ∀ j, ∃ B, ∀ x ∈ Ω, |Δ (v j) x| ≤ B := by
    intro j
    obtain ⟨B, hB⟩ := hcpt.exists_bound_of_continuousOn
      (f := fun x ↦ (vt j x - (m x - ∑ k, v k x) * v j x) / d j)
      (((hvtc j).sub ((hmc.sub (continuousOn_finsetSum _ fun k _ ↦ hvc k)).mul (hvc j))).div_const
        _)
    refine ⟨B, fun x hx ↦ ?_⟩
    have h := hB x (subset_closure hx)
    rw [Real.norm_eq_abs] at h
    have e : Δ (v j) x = (vt j x - (m x - ∑ k, v k x) * v j x) / d j := by
      rw [hvt j x hx]; field_simp [(hd j).ne']; ring
    rw [e]; exact h
  choose BΔ hBΔ using hΔ
  -- (T3) `∫ (gᵢⱼ Δvⱼ + Dgᵢⱼ(∇vⱼ)) = 0`
  have T3 : ∀ i j, IntegrableOn (fun x ↦ f i x * w j x / cumMassFn w v i x * Δ (v j) x +
      fderiv ℝ (fun y ↦ f i y * w j y / cumMassFn w v i y) x (∇ (v j) x)) Ω ∧
      ∫ x in Ω, (f i x * w j x / cumMassFn w v i x * Δ (v j) x +
        fderiv ℝ (fun y ↦ f i y * w j y / cumMassFn w v i y) x (∇ (v j) x)) = 0 := by
    intro i j
    obtain ⟨C, -, hC⟩ := (hgb i j).exists_nonneg
    obtain ⟨h1, h2, h3⟩ := integral_mul_laplacian_eq_neg_inner_all hα₀ hα₁ hΩ (hv2 j) (hDvc j)
      (hDveq j) (hDvb j) (hBΔ j) (hg1 i j) (hgc i j) hC
    simp only [inner_gradient_left] at h2 h3
    exact ⟨h1.add h2, by rw [integral_add h1 h2, h3]; ring⟩
  -- (T2) `∫ Δvⱼ = 0`
  have T2 : ∀ j, IntegrableOn (fun x ↦ Δ (v j) x) Ω ∧ ∫ x in Ω, Δ (v j) x = 0 := by
    intro j
    obtain ⟨h1, -, h3⟩ := integral_mul_laplacian_eq_neg_inner_all (g := fun _ ↦ (1 : ℝ)) hα₀
      hα₁ hΩ (hv2 j) (hDvc j) (hDveq j) (hDvb j) (hBΔ j) contDiffOn_const continuousOn_const
      (B₂ := 0) fun x _ ↦ by simp
    simp only [one_mul, inner_gradient_left, fderiv_fun_const, Pi.zero_apply,
      zero_apply, integral_zero, neg_zero] at h1 h3
    exact ⟨h1, h3⟩
  -- (T1) Green's formula with `G = S/θ − 1`
  set S : E → ℝ := fun y ↦ ∑ k, v k y with hS
  have hSd : ∀ x ∈ Ω, HasFDerivAt S (∑ k, fderiv ℝ (v k) x) x := fun x hx ↦
    HasFDerivAt.fun_sum fun k _ ↦ hvd k x hx
  have hGd : ∀ x ∈ Ω, HasFDerivAt (fun y ↦ S y / θ y - 1)
      ((θ x)⁻¹ • ∑ k, fderiv ℝ (v k) x - (S x / θ x ^ 2) • fderiv ℝ θ x) x := by
    intro x hx
    have hθx := hθne x (subset_closure hx)
    have hinv := (hasDerivAt_inv hθx).comp_hasFDerivAt x (hθd x hx)
    have h := ((hSd x hx).fun_mul hinv).sub_const 1
    refine (h.congr_fderiv ?_).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp [div_eq_mul_inv])
    ext u
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, Function.comp_apply]
    field_simp
    ring
  have hG1 : ContDiffOn ℝ 1 (fun y ↦ S y / θ y - 1) Ω :=
    ((ContDiffOn.sum fun k _ ↦ (hv2 k).of_le (by norm_num)).div (hC2.of_le (by norm_num))
      fun x hx ↦ hθne x (subset_closure hx)).sub contDiffOn_const
  have hGc : ContinuousOn (fun y ↦ S y / θ y - 1) (closure Ω) :=
    ((continuousOn_finsetSum _ fun k _ ↦ hvc k).div hθc hθne).sub continuousOn_const
  have bG' : BCOn Ω (fderiv ℝ (fun y ↦ S y / θ y - 1)) := by
    have b := (bθinv.smul (BCOn.finset_sum Finset.univ fun k _ ↦ bDv k)).sub
      (((bc (continuousOn_finsetSum Finset.univ fun k _ ↦ hvc k)).mul (bθinv.pow 2)).smul bDθ)
    refine b.congr fun x hx ↦ ?_
    rw [(hGd x hx).fderiv]
    simp only [hS, div_eq_mul_inv, inv_pow]
  obtain ⟨CG, -, hCG⟩ := bG'.exists_nonneg
  obtain ⟨T1i, T1z⟩ := integral_green_steadyState_all hα₀ hα₁ hΩ hd₀ hθ hmc hG1 hGc hCG
  -- the entropy rate is integrable
  have hERi : IntegrableOn (entropyRate w f v vt) Ω := by
    refine integrableOn_of_continuousOn_closure hΩb ?_
    unfold entropyRate
    refine (continuousOn_finsetSum _ fun j _ ↦ hvtc j).sub
      (continuousOn_finsetSum _ fun i _ ↦ (hfc i).mul ((continuousOn_finsetSum _ fun k _ ↦
        (hwc k).mul (hvtc k)).div (hUc i) (hUne i)))
  -- the pointwise identity
  set Y : E → ℝ := fun x ↦ (∑ k, v k x - θ x) ^ 2 -
        d₀ * fderiv ℝ (fun y ↦ (∑ k, v k y) / θ y - 1) x (∇ θ x) -
        ∑ i, ∑ j ∈ Finset.Iic i, d j *
          fderiv ℝ (fun y ↦ f i y * w j y / cumMassFn w v i y) x (∇ (v j) x) with hY
  set t1 : E → ℝ := fun x ↦ (S x / θ x - 1) * (θ x * (θ x - m x)) +
    d₀ * fderiv ℝ (fun y ↦ S y / θ y - 1) x (∇ θ x) with ht1
  set t2 : E → ℝ := fun x ↦ ∑ j, d j * Δ (v j) x with ht2
  set t3 : E → ℝ := fun x ↦ ∑ i, ∑ j ∈ Finset.Iic i, d j *
    (f i x * w j x / cumMassFn w v i x * Δ (v j) x +
      fderiv ℝ (fun y ↦ f i y * w j y / cumMassFn w v i y) x (∇ (v j) x)) with ht3
  have hpt : EqOn (fun x ↦ -entropyRate w f v vt x) (fun x ↦ Y x + t1 x - t2 x + t3 x) Ω := by
    intro x hx
    have hθx := hθne x (subset_closure hx)
    change -entropyRate w f v vt x = Y x + t1 x - t2 x + t3 x
    rw [entropyRate_eq_lap (d := d) (L := fun j ↦ Δ (v j) x) (mx := m x) (θx := θ x)
      (fun j ↦ hvt j x hx) (fun i ↦ hUne i x (subset_closure hx)) (hfsum x hx)]
    have hsplit : t3 x = ∑ i, ∑ j ∈ Finset.Iic i, d j *
        (f i x * w j x / cumMassFn w v i x * Δ (v j) x) +
        ∑ i, ∑ j ∈ Finset.Iic i, d j *
          fderiv ℝ (fun y ↦ f i y * w j y / cumMassFn w v i y) x (∇ (v j) x) := by
      simp only [ht3, mul_add, Finset.sum_add_distrib]
    have eG : (S x / θ x - 1) * (θ x * (θ x - m x)) = (S x - θ x) * (θ x - m x) := by
      field_simp
    simp only [hY, ht1, ht2]
    rw [hsplit, eG]
    simp only [hS]
    ring
  -- integrability of the pieces and conclusion
  have T1i' : IntegrableOn t1 Ω := T1i
  have T1z' : ∫ x in Ω, t1 x = 0 := T1z
  have ht2i : IntegrableOn t2 Ω := integrable_finsetSum _ fun j _ ↦ (T2 j).1.const_mul (d j)
  have ht3i : IntegrableOn t3 Ω := integrable_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ (T3 i j).1.const_mul (d j)
  have ht2z : ∫ x in Ω, t2 x = 0 := by
    rw [ht2, integral_finsetSum _ fun j _ ↦ (T2 j).1.const_mul (d j)]
    simp [integral_const_mul, (T2 _).2]
  have ht3z : ∫ x in Ω, t3 x = 0 := by
    rw [ht3, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      (T3 i j).1.const_mul (d j)]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ (T3 i j).1.const_mul (d j)]
    simp [integral_const_mul, (T3 _ _).2]
  have hYeq : EqOn Y (fun x ↦ -entropyRate w f v vt x - t1 x + t2 x - t3 x) Ω := fun x hx ↦ by
    have := hpt hx
    simp only at this ⊢
    linarith
  have hYi : IntegrableOn Y Ω :=
    (((hERi.neg.sub T1i').add ht2i).sub ht3i).congr_fun hYeq.symm hms
  refine ⟨hYi, ?_⟩
  have h1 := setIntegral_congr_fun (μ := volume) hms hpt
  rw [integral_neg] at h1
  have e1 := integral_add ((hYi.add T1i').sub ht2i) ht3i
  have e2 := integral_sub (hYi.add T1i') ht2i
  have e3 := integral_add hYi T1i'
  simp only [Pi.add_apply, Pi.sub_apply] at e1 e2 e3
  rw [h1]
  linarith

end Mirror_neg_integral_entropyRate_eq

end Dockery.Internal.N1
