/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.DensityEstimate.ScalarProfile

/-!
# The common density estimate, integrated, for the rate-ratio criterion

The common density estimate (truncation `J₊`, weight `t∗`) with the choices of the
rate-ratio criterion: `β = θ/m₊`, `y = log β`, `c = c(β, n)` with `c₀ = 199/200` (`n` any
function with `0 ≤ n ≤ 18`; `c` as in (4.3.4) of the joint paper), and the piecewise
weight `t∗ = t∗(y)` of `Dockery.ALG6`. For every positive `S ∈ C¹(Ω) ∩ C(Ω̄)` with bounded gradient,
`R = S/θ - 1`, `W = ∇ log(S/θ)`:

`∫_Ω (θ²R² + dθc|W|² - dR∇θ·W) ≥ c₁ ∫_Ω (θ²R² + dθ|W|²)`,

with the explicit `c₁ = cOneSix` of `Dockery.ALG6` (`c♭ = 1/800`, `e♭ = 1/4`, `ε₀ = 0.0296`).

Route: as `Dockery.Internal.KEY.densityEstimate_integrated` (the scalar-profile criterion): the
pointwise bound `Dockery.Internal.ALG6.secSixOne_ibpIntegrand_lower_bound`, and the vanishing
integrals (I1) with `G = J₊ ∘ R` and (I2) with `G = t∗(log(θ/m₊)) min{R, 0}²`, both from
`integral_green_steadyState` (`n ≥ 2`).

## Main statements

* `Dockery.Proof.cOneSix`, `Dockery.Proof.densityEstimate_integrated_secSix`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §2.1,
  (2.1)–(2.2) (the density inequality); §4.3, (4.3.4) (the coefficient `c`).
-/

public section

namespace Dockery.Proof

open Set MeasureTheory TauCeti.PDE InnerProductSpace Dockery.Internal.ALG1
  Dockery.Internal.ALG6 Dockery.Internal.KEY
open scoped NNReal RealInnerProductSpace Laplacian Gradient ContDiff

/-- The constant `c₁` of the density estimate for the rate-ratio criterion. -/
@[expose] noncomputable def cOneSix : ℝ :=
  min (min (1 / 2) (37 / 1250)) (37 / 1250 / (2 * (1 + 37 / 1250)) * min (1 / 800) (1 / 4))

theorem cOneSix_pos : 0 < cOneSix := by
  unfold cOneSix
  refine lt_min (lt_min (by norm_num) (by norm_num)) (by norm_num)

/-- `x ↦ t∗(log(θ x/m₊))` is `C¹` on `Ω` with derivative `e(x) · Dθ/θ`, `e = dt∗/dy`. -/
theorem hasFDerivAt_tStarTwo_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {θ : E → ℝ} {θ' : E →L[ℝ] ℝ} {x : E} {mp : ℝ} (hθ : HasFDerivAt θ θ' x)
    (hθx : 0 < θ x) (hmp : 0 < mp) (hβ1 : 1 / 2 ≤ θ x / mp) (hβ2 : θ x / mp ≤ 1) :
    HasFDerivAt (fun y ↦ tStarTwo (Real.log (θ y / mp)))
      ((max 1 ((2 * tStarTwo (Real.log (θ x / mp)) - 1) ^ 2) * zetaDeriv (θ x / mp)) •
        ((θ x)⁻¹ • θ')) x := by
  have hlog : HasFDerivAt (fun y ↦ Real.log (θ y / mp)) ((θ x)⁻¹ • θ') x := by
    have h := (hθ.const_mul mp⁻¹).log (by positivity : mp⁻¹ * θ x ≠ 0)
    have e : (fun y ↦ Real.log (θ y / mp)) = fun y ↦ Real.log (mp⁻¹ * θ y) :=
      funext fun y ↦ by rw [div_eq_inv_mul]
    rw [e]
    convert h using 1
    ext v
    simp only [smul_apply, smul_eq_mul]
    field_simp
  have h := (hasDerivAt_tStarTwo_log hβ1 hβ2).comp_hasFDerivAt
    (f := fun y ↦ Real.log (θ y / mp)) x hlog
  exact h

/-- `1/800 ≤ c ≤ 1` for `1/2 ≤ β ≤ 1`, `0 ≤ n ≤ 18`. -/
theorem abs_cCoef_le {β n : ℝ} (hβ1 : 1 / 2 ≤ β) (hβ2 : β ≤ 1) (hn0 : 0 ≤ n) (hn : n ≤ 18) :
    |cCoef β n| ≤ 1 := by
  have hlo := cCoef_ge hβ1 hβ2 hn0 hn
  have hβ : 0 < β := by linarith
  have hhi : cCoef β n ≤ 1 := by
    unfold cCoef cZero
    have h1 : 0 ≤ (199 / 200 : ℝ) / (2 * β) := by positivity
    have h2 : 0 ≤ (1 - 199 / 200 : ℝ) ^ 2 * n * (2 + β * n) / (2 * (199 / 200)) := by
      positivity
    linarith
  rw [abs_le]; constructor <;> linarith

/-- **The density estimate, integrated, for the rate-ratio criterion** (`n ≥ 2`).
With `β = θ/m₊ ∈ [1/2, 1]`, `1/2 ≤ m/θ ≤ 1/β` on `Ω̄`, any continuous `n(x) ∈ [0, 18]` and
`c = c(β, n)` (`c₀ = 199/200`): for every positive `S ∈ C¹(Ω) ∩ C(Ω̄)` with bounded gradient,
`R = S/θ - 1`, `W = ∇S/S - ∇θ/θ`, the `B_c` integrand `θ²R² + dθc|W|² - dR∇θ·W` and
`θ²R² + dθ|W|²` are integrable and `c₁ ∫(θ²R² + dθ|W|²) ≤ ∫(θ²R² + dθc|W|² - dR∇θ·W)`,
`c₁ = cOneSix`. -/
theorem densityEstimate_integrated_secSix {n : ℕ} (hn : 0 < n) (hn2 : 2 ≤ n) {α : ℝ≥0}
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
  have green2 := integral_green_steadyState hn2 hα₀ hα₁ hΩ hd hθ hmc hG2 hG2c hG2b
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

end Dockery.Proof
