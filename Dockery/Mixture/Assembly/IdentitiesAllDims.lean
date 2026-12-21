/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.NestedGroups.Dissipation.AllDims
public import Dockery.Mixture.Dissipation.LowerBound

/-!
# Integral identities of the exponential-mixture argument for every `n ≥ 1`

Mirrors of `Dockery.Proof.densityEstimate_integrated_secSix`, `Dockery.Proof.neg_deriv_entropy_eq`
and `Dockery.Proof.dissipation_lower_bound` with `hn2 : 2 ≤ n` removed (it was only passed on to
Green's formula, now `Dockery.Internal.N1.integral_mul_laplacian_eq_neg_inner_all`, and to
`integral_green_steadyState`, now `Dockery.Internal.N1.integral_green_steadyState_all`).

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §§4.1–4.3 and
  Appendix C.
-/

public section

namespace Dockery.Internal.N1

section Mirror_densityEstimate_integrated_secSix

open Set MeasureTheory TauCeti.PDE InnerProductSpace Dockery.Internal.ALG1
  Dockery.Internal.ALG6 Dockery.Internal.KEY
open scoped NNReal RealInnerProductSpace Laplacian Gradient ContDiff
open Dockery.Proof
open Dockery.Internal.N1

/-- **The density estimate, integrated, for the exponential-mixture argument** (`n ≥ 1`). With
`β = θ/m₊ ∈ [1/2, 1]`, `1/2 ≤ m/θ ≤ 1/β` on `Ω̄`, any continuous `n(x) ∈ [0, 18]` and `c = c(β, n)`
(`c₀ = 199/200`): for every positive `S ∈ C¹(Ω) ∩ C(Ω̄)` with bounded gradient, `R = S/θ - 1`,
`W = ∇S/S - ∇θ/θ`, the `B_c` integrand `θ²R² + dθc|W|² - dR∇θ·W` and `θ²R² + dθ|W|²` are integrable
and `c₁ ∫(θ²R² + dθ|W|²) ≤ ∫(θ²R² + dθc|W|² - dR∇θ·W)`, `c₁ = cOneSix`. -/
theorem densityEstimate_integrated_secSix_all {n : ℕ} (hn : 0 < n) {α : ℝ≥0}
    (hα₀ : 0 < α) (hα₁ : α < 1) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn Ω α) (hΩc : IsConnected Ω) {m : EuclideanSpace ℝ (Fin n) → ℝ}
    (hmc : ContinuousOn m (closure Ω)) {d : ℝ} (hd : 0 < d)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθ : Dockery.IsPositiveSteadyState Ω m d θ)
    {mp : ℝ} (hmp : 0 < mp) (hβ : ∀ x ∈ closure Ω, 1 / 2 ≤ θ x / mp ∧ θ x / mp ≤ 1)
    (hr : ∀ x ∈ closure Ω, 1 / 2 ≤ m x / θ x ∧ m x / θ x ≤ 1 / (θ x / mp))
    {S : EuclideanSpace ℝ (Fin n) → ℝ} (hS : ContDiffOn ℝ 1 S Ω)
    (hSc : ContinuousOn S (closure Ω)) (hSpos : ∀ x ∈ closure Ω, 0 < S x)
    (hDS : ∃ B, ∀ x ∈ Ω, ‖fderiv ℝ S x‖ ≤ B)
    {nf : EuclideanSpace ℝ (Fin n) → ℝ} (hnc : ContinuousOn nf Ω)
    (hnb : ∀ x ∈ Ω, 0 ≤ nf x ∧ nf x ≤ 18) :
    IntegrableOn (fun x ↦ bcIntegrand (θ x) (S x / θ x - 1) d (cCoef (θ x / mp) (nf x))
        ((S x)⁻¹ • ∇ S x - (θ x)⁻¹ • ∇ θ x) (∇ θ x)) Ω ∧
      IntegrableOn (fun x ↦ θ x ^ 2 * (S x / θ x - 1) ^ 2 +
        d * θ x * ‖(S x)⁻¹ • ∇ S x - (θ x)⁻¹ • ∇ θ x‖ ^ 2) Ω ∧
      cOneSix * ∫ x in Ω, (θ x ^ 2 * (S x / θ x - 1) ^ 2 +
          d * θ x * ‖(S x)⁻¹ • ∇ S x - (θ x)⁻¹ • ∇ θ x‖ ^ 2) ≤
        ∫ x in Ω, bcIntegrand (θ x) (S x / θ x - 1) d (cCoef (θ x / mp) (nf x))
          ((S x)⁻¹ • ∇ S x - (θ x)⁻¹ • ∇ θ x) (∇ θ x) := by
  have hΩo : IsOpen Ω := hΩ.isOpen
  have hΩb : Bornology.IsBounded Ω := hΩ.isBounded
  have hcpt : IsCompact (closure Ω) := hΩb.isCompact_closure
  obtain ⟨⟨hC2, hθc, Dθ, hDθc, hDθeq, -, -⟩, hθpos⟩ := id hθ
  have hne : (closure Ω).Nonempty := hΩc.nonempty.closure
  have hθne : ∀ x ∈ closure Ω, θ x ≠ 0 := fun x hx ↦ (hθpos x hx).ne'
  have hθlow : ∀ x ∈ closure Ω, mp / 2 ≤ θ x := fun x hx ↦ by
    have := (hβ x hx).1
    rw [le_div_iff₀ hmp] at this; linarith
  obtain ⟨B, hB⟩ := hDS
  -- bounds on `Ω`
  obtain ⟨y₀, hy₀, hSmin⟩ := hcpt.exists_isMinOn hne hSc
  have hσ : 0 < S y₀ := hSpos y₀ hy₀
  have hSne : ∀ x ∈ closure Ω, S x ≠ 0 := fun x hx ↦ (hSpos x hx).ne'
  have bS : BCOn Ω S := (BCOn.of_compact hcpt hSc).mono subset_closure
  have bθ : BCOn Ω θ := (BCOn.of_compact hcpt hθc).mono subset_closure
  have bSinv : BCOn Ω (fun x ↦ (S x)⁻¹) :=
    (BCOn.inv hSc hσ fun x hx ↦ hSmin hx).mono subset_closure
  have bθinv : BCOn Ω (fun x ↦ (θ x)⁻¹) :=
    (BCOn.inv hθc (by positivity : (0 : ℝ) < mp / 2) hθlow).mono subset_closure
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
    simp only [hR'def, add_apply, smul_apply,
      sub_apply, smul_eq_mul, Function.comp_apply]
    field_simp
    ring
  have hR'eq : ∀ x ∈ Ω, ∀ v, R' x v = (1 + R x) * ⟪W x, v⟫ := fun x hx v ↦ by
    have hθx := hθne x (subset_closure hx)
    have hSx := hSne x (subset_closure hx)
    simp only [hR'def, hRdef, hWdef, sub_apply,
      smul_apply, smul_eq_mul, inner_sub_left, real_inner_smul_left,
      Internal.KEY.inner_gradient_left]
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
  -- (I2): `G = t∗(log(θ/m₊)) min{R, 0}²`
  set tf := fun x ↦ tStarTwo (Real.log (θ x / mp)) with htf
  set ef := fun x ↦ max 1 ((2 * tStarTwo (Real.log (θ x / mp)) - 1) ^ 2) *
    zetaDeriv (θ x / mp) with hef
  have hlogβ : ∀ x ∈ closure Ω, Real.exp (Real.log (θ x / mp)) = θ x / mp := fun x hx ↦
    Real.exp_log (div_pos (hθpos x hx) hmp)
  have htd : ∀ x ∈ Ω, HasFDerivAt tf (ef x • ((θ x)⁻¹ • fderiv ℝ θ x)) x := fun x hx ↦
    hasFDerivAt_tStarTwo_comp (hθd x hx) (hθpos x (subset_closure hx)) hmp
      (hβ x (subset_closure hx)).1 (hβ x (subset_closure hx)).2
  have hyc : ContinuousOn (fun x ↦ Real.log (θ x / mp)) (closure Ω) :=
    (hθc.div_const mp).log fun x hx ↦ (div_pos (hθpos x hx) hmp).ne'
  have hyS : MapsTo (fun x ↦ Real.log (θ x / mp)) (closure Ω)
      {y | 1 / 2 ≤ Real.exp y ∧ Real.exp y ≤ 1} := fun x hx ↦ by
    change 1 / 2 ≤ Real.exp _ ∧ Real.exp _ ≤ 1
    rw [hlogβ x hx]; exact hβ x hx
  have hec : ContinuousOn ef (closure Ω) := by
    refine (continuousOn_deriv_tStarTwo.comp hyc hyS).congr fun x hx ↦ ?_
    simp only [hef, Function.comp_apply, hlogβ x hx]
  have htc : ContinuousOn tf (closure Ω) := fun x hx ↦
    ContinuousAt.comp_continuousWithinAt (g := tStarTwo)
      (f := fun x ↦ Real.log (θ x / mp)) (hasDerivAt_tStarTwo (hyS hx).1 (hyS hx).2).continuousAt
      (hyc x hx)
  have htC1 : ContDiffOn ℝ 1 tf Ω := by
    rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen hΩo]
    refine ⟨fun x hx ↦ (htd x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    refine ContinuousOn.congr (f := fun x ↦ ef x • ((θ x)⁻¹ • fderiv ℝ θ x)) ?_
      fun x hx ↦ (htd x hx).fderiv
    exact (hec.mono subset_closure).smul
      (((hθc.mono subset_closure).inv₀ fun x hx ↦ hθne x (subset_closure hx)).smul
        (hC2.continuousOn_fderiv_of_isOpen hΩo (by norm_num)))
  set G₂ := fun x ↦ tf x * (min (R x) 0) ^ 2 with hG₂
  have hG2 : ContDiffOn ℝ 1 G₂ Ω := htC1.mul (contDiff_min_zero_sq.comp_contDiffOn hRC1)
  have hG2c : ContinuousOn G₂ (closure Ω) :=
    htc.mul (contDiff_min_zero_sq.continuous.comp_continuousOn hRc)
  have hG2d : ∀ x ∈ Ω, HasFDerivAt G₂
      (tf x • ((2 * min (R x) 0) • R' x) +
        (min (R x) 0) ^ 2 • (ef x • ((θ x)⁻¹ • fderiv ℝ θ x))) x := fun x hx ↦
    (htd x hx).fun_mul ((hasDerivAt_min_zero_sq (R x)).comp_hasFDerivAt x (hRd x hx))
  have bt : BCOn Ω tf := (BCOn.of_compact hcpt htc).mono subset_closure
  have be : BCOn Ω ef := (BCOn.of_compact hcpt hec).mono subset_closure
  have bmin : BCOn Ω (fun x ↦ min (R x) 0) :=
    (BCOn.of_compact hcpt ((continuous_id.min continuous_const).comp_continuousOn hRc)).mono
      subset_closure
  have bD2 := (bt.smul (((BCOn.const Ω (2 : ℝ)).mul bmin).smul bR')).add
    ((bmin.pow 2).smul (be.smul (bθinv.smul bDθ)))
  obtain ⟨C2, -, hC2b⟩ := bD2.exists_nonneg
  have hG2b : ∀ x ∈ Ω, ‖fderiv ℝ G₂ x‖ ≤ C2 := fun x hx ↦ by
    rw [(hG2d x hx).fderiv]; exact hC2b x hx
  have green2 := integral_green_steadyState_all hα₀ hα₁ hΩ hd hθ hmc hG2 hG2c hG2b
  set Minus := fun x ↦ ibpTermMinus (θ x) (m x) (R x) d (tf x) (ef x) (W x) (∇ θ x)
    with hMinus
  have hM_eq : EqOn (fun x ↦ G₂ x * (θ x * (θ x - m x)) + d * fderiv ℝ G₂ x (∇ θ x)) Minus Ω :=
    fun x hx ↦ by
    have h1 := hR1 x hx
    have hθx := hθne x (subset_closure hx)
    have hgg : fderiv ℝ θ x (∇ θ x) = ‖∇ θ x‖ ^ 2 := by
      rw [← Internal.KEY.inner_gradient_left, real_inner_self_eq_norm_sq]
    dsimp only
    rw [(hG2d x hx).fderiv]
    simp only [hMinus, hG₂, add_apply, smul_apply,
      smul_eq_mul, hR'eq x hx, hgg, ibpTermMinus]
    field_simp
    ring
  have hMint : IntegrableOn Minus Ω := green2.1.congr_fun hM_eq hΩo.measurableSet
  have hM0 : ∫ x in Ω, Minus x = 0 := by
    rw [← setIntegral_congr_fun hΩo.measurableSet hM_eq]; exact green2.2
  -- the `B_c` integrand, its integrability, and the pointwise bound
  set cf := fun x ↦ cCoef (θ x / mp) (nf x) with hcf
  have bc : BCOn Ω cf := by
    refine BCOn.of_bound ?_ 1 fun x hx ↦ ?_
    · have hβc : ContinuousOn (fun x ↦ θ x / mp) Ω := (hθc.mono subset_closure).div_const mp
      have hβne : ∀ x ∈ Ω, θ x / mp ≠ 0 := fun x hx ↦
        (div_pos (hθpos x (subset_closure hx)) hmp).ne'
      simp only [hcf, cCoef]
      exact (continuousOn_const.sub (continuousOn_const.div (continuousOn_const.mul hβc)
        fun x hx ↦ mul_ne_zero two_ne_zero (hβne x hx))).sub
        (((continuousOn_const.mul hnc).mul (continuousOn_const.add (hβc.mul hnc))).div_const _)
    · rw [Real.norm_eq_abs]
      exact abs_cCoef_le (hβ x (subset_closure hx)).1 (hβ x (subset_closure hx)).2
        (hnb x hx).1 (hnb x hx).2
  have bR : BCOn Ω R := ((bS.mul bθinv).sub (BCOn.const Ω (1 : ℝ))).congr fun x _ ↦ by
    simp only [hRdef, div_eq_mul_inv]
  have bW : BCOn Ω W := (bSinv.smul bgS).sub (bθinv.smul bgθ)
  set tgt := fun x ↦ bcIntegrand (θ x) (R x) d (cf x) (W x) (∇ θ x) with htgt
  have btgt : BCOn Ω tgt := by
    refine ((((bθ.pow 2).mul (bR.pow 2)).add ((((BCOn.const Ω d).mul bθ).mul bc).mul
      (bW.norm.pow 2))).sub (((BCOn.const Ω d).mul bR).mul (bgθ.inner bW))).congr
      fun x _ ↦ ?_
    simp only [htgt, bcIntegrand]
  have hInt : IntegrableOn tgt Ω := btgt.integrableOn hΩo hΩb
  set lhs := fun x ↦ θ x ^ 2 * R x ^ 2 + d * θ x * ‖W x‖ ^ 2 with hlhs
  have blhs : BCOn Ω lhs :=
    ((bθ.pow 2).mul (bR.pow 2)).add (((BCOn.const Ω d).mul bθ).mul (bW.norm.pow 2))
  have hIl : IntegrableOn lhs Ω := blhs.integrableOn hΩo hΩb
  set ibpF := fun x ↦ ibpIntegrand (θ x) (m x) (R x) d (cf x) (tf x) (ef x) (W x) (∇ θ x)
    with hibpF
  have heq : EqOn ibpF (fun x ↦ tgt x + Plus x + Minus x) Ω := fun x _ ↦ by
    simp only [hibpF, htgt, hPlus, hMinus]
    exact ibpIntegrand_eq _ _ _ _ _ _ _ _ _
  have hIbp : IntegrableOn ibpF Ω :=
    IntegrableOn.congr_fun (Integrable.add (Integrable.add hInt hPint) hMint) heq.symm
      hΩo.measurableSet
  refine ⟨hInt, hIl, ?_⟩
  have hpt : ∀ x ∈ Ω, cOneSix * lhs x ≤ ibpF x := fun x hx ↦ by
    have hxc : x ∈ closure Ω := subset_closure hx
    have h := secSixOne_ibpIntegrand_lower_bound (W x) (∇ θ x) (hθpos x hxc) hd (hRgt x hxc)
      (hβ x hxc).1 (hβ x hxc).2 (hnb x hx).1 (hnb x hx).2 (hr x hxc).1 (hr x hxc).2
    exact h
  calc cOneSix * ∫ x in Ω, lhs x = ∫ x in Ω, cOneSix * lhs x :=
        (integral_const_mul _ _).symm
    _ ≤ ∫ x in Ω, ibpF x :=
        setIntegral_mono_on (hIl.const_mul cOneSix) hIbp hΩo.measurableSet hpt
    _ = (∫ x in Ω, tgt x) + (∫ x in Ω, Plus x) + ∫ x in Ω, Minus x := by
        rw [setIntegral_congr_fun hΩo.measurableSet heq,
          integral_add (f := fun x ↦ tgt x + Plus x) (hInt.add hPint) hMint,
          integral_add (f := tgt) (g := Plus) hInt hPint]
    _ = ∫ x in Ω, tgt x := by rw [hP0, hM0]; ring

end Mirror_densityEstimate_integrated_secSix

section Mirror_neg_deriv_entropy_eq

open Set Finset Filter Topology MeasureTheory TauCeti.PDE InnerProductSpace
open scoped NNReal Gradient Laplacian RealInnerProductSpace
variable {n N : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
open Dockery.Proof
open Dockery.Internal.N1

/-- **`−ℋ'` after the integrations by parts** (compare joint paper (C.3); `n ≥ 1`). -/
theorem neg_deriv_entropy_eq_all (hE1 : Dockery.InputE1) {k : Fin N → ℝ} {κ : ℝ} {i₀ : Fin N}
    (hk : RateData k κ i₀) {hn : 0 < n} {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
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
    have := sum_gTil_mul (c₀ := c₀) hE1 hk hmp (hθpos x (subset_closure hx))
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

end Mirror_neg_deriv_entropy_eq

section Mirror_dissipation_lower_bound

open Set Finset Filter Topology MeasureTheory TauCeti.PDE InnerProductSpace
  Dockery.Internal.ALG2 Dockery.Internal.ALG7
open scoped NNReal Gradient Laplacian RealInnerProductSpace
variable {n N : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
open Dockery.Proof
open Dockery.Internal.N1

/-- **The lower bound for `−ℋ'` at a fixed time** (compare joint Lemma 4.3.1; `n ≥ 1`,
`c₀ = 199/200`). -/
theorem dissipation_lower_bound_all (hE1 : Dockery.InputE1) {k : Fin N → ℝ} {κ : ℝ} {i₀ : Fin N}
    (hk : RateData k κ i₀) {hn : 0 < n} {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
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
  obtain ⟨hPI, hEq⟩ := neg_deriv_entropy_eq_all (c₀ := c₀) hE1 hk hα₀ hα₁ hΩ hmc hd hθ hmp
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
  obtain ⟨hbcI, hYI, hdens⟩ := densityEstimate_integrated_secSix_all hn hα₀ hα₁ hΩ hΩc hmc hd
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

end Mirror_dissipation_lower_bound

end Dockery.Internal.N1
