/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.DensityEstimate.IntegratedBasics
public import Dockery.DensityEstimate.TruncationApplications
public import Dockery.NestedGroups.Weights.Spatial

/-!
# The density estimate, integrated, for the scalar-profile criterion

The density estimate obtained with an auxiliary function `t∗` of `y = log(θ/θ∗)` (a lower bound
for `B_c`, joint paper (2.1), under `m/θ ≤ 2`), with the choices `c = η = 0.141`,
`y = ω = log((1 + T)θ)`, `t∗ = ω/0.56`. For every positive `S ∈ C¹(Ω) ∩ C(Ω̄)` with bounded
gradient, with `R = S/θ − 1`, `h = ∇ log θ`, `W = ∇ log(S/θ)`,
`∫_Ω ((S − θ)² + d(η θ |W|² − (S − θ) h · W)) ≥ c₁ ∫_Ω (S − θ)²`,
with `c₁ > 0` independent of `S`. The integrand is `B_η`'s integrand (joint paper (2.1))
(`θ²R² = (S − θ)²`, `dR∇θ · W = d(S − θ)h · W`). The joint paper proves the density inequality
(2.2) by a different route (Lemma 3.6.1).

Route: the pointwise bound `Dockery.Internal.ALG6.proofI_ibpIntegrand_lower_bound`, and the two
vanishing integrals "(I1)" `∫_Ω (dR₊∇θ · W + θ(θ − m)J₊(R)) = 0` and "(I2)"
`∫_Ω d div(t∗ min{R, 0}² ∇θ) = 0`, both from `integral_green_steadyState` (`n ≥ 2`) with
`G = J₊ ∘ R`, resp. `G = t∗ min{R, 0}²`.

## Main statements

* `Dockery.Internal.KEY.densityEstimate_integrated`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, (2.1)–(2.2) and
  Lemma 3.6.1.
-/

public section

namespace Dockery.Internal.KEY

open Set MeasureTheory TauCeti.PDE InnerProductSpace Dockery.Internal.ALG1
  Dockery.Internal.ALG6
open scoped NNReal RealInnerProductSpace Laplacian Gradient ContDiff

/-- `J₊` is `C¹` on `R > -1`. -/
theorem contDiffOn_jPlus : ContDiffOn ℝ 1 jPlus (Ioi (-1)) := by
  rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun R hR ↦ (hasDerivAt_jPlus hR).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  rw [contDiffOn_zero]
  exact continuousOn_deriv_jPlus.congr fun R hR ↦ (hasDerivAt_jPlus hR).deriv

/-- `R ↦ min{R, 0}²` is `C¹`. -/
theorem contDiff_min_zero_sq : ContDiff ℝ 1 (fun R : ℝ ↦ (min R 0) ^ 2) := by
  refine contDiff_one_iff_deriv.2 ⟨fun R ↦ (hasDerivAt_min_zero_sq R).differentiableAt, ?_⟩
  have : deriv (fun R : ℝ ↦ (min R 0) ^ 2) = fun R ↦ 2 * min R 0 :=
    funext fun R ↦ (hasDerivAt_min_zero_sq R).deriv
  rw [this]
  exact continuous_deriv_min_zero_sq

theorem abs_max_div_le_one {R : ℝ} (hR : -1 < R) : |max R 0 / (1 + R)| ≤ 1 := by
  have h1 : 0 < 1 + R := by linarith
  rw [abs_of_nonneg (div_nonneg (le_max_right _ _) h1.le), div_le_one h1]
  exact max_le (by linarith) (by linarith)

/-- **The density estimate, integrated** (`η = 0.141`, `t∗ = ω/0.56`; `n ≥ 2`). -/
theorem densityEstimate_integrated {n : ℕ} (hn : 0 < n) (hn2 : 2 ≤ n) {α : ℝ≥0}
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
  have green1 := integral_green_steadyState hn2 hα₀ hα₁ hΩ hd hθ hmc hG1 hG1c hG1b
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
  have green2 := integral_green_steadyState hn2 hα₀ hα₁ hΩ hd hθ hmc hG2 hG2c hG2b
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

end Dockery.Internal.KEY
