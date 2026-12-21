/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Dockery.NestedGroups.Dissipation.AllDims
public import Dockery.DensityEstimate.HamiltonJacobi
public import Dockery.DensityEstimate.Pointwise

/-!
# Lemma 3.6.1 (density estimate, every `M`) and Corollary 3.6.2 of the joint paper

"Let `η : [0, Θ] → [η♭, ∞)` be measurable, with `η♭ > 0`, and put
`𝒢(ω) = ∫₀^ω dω'/(4η(ω'))`, `κ_η = sup_{x∈Ω} 𝒢(ω(x))(m(x)/θ(x) − 1)⁺ < 1` (3.6.1). Let `ε > 0`
with `(1 + ε)κ_η < 1`. Then for every `S ∈ C¹(Ω̄)`, `S > 0`,
`𝓑_η := ⟨(S − θ)² + dη(ω)θ|W|² − d(S − θ)h·W⟩ ≥ c₁⟨(S − θ)² + dθ|W|²⟩` (3.6.2)
with `c₁ = min{1 − (1 + ε)κ_η, εη♭/(1 + ε)}`. No lower bound on `m` and no bound on `M` are
needed."

"Corollary 3.6.2. If `η > 0` is constant and `(M − 1)Θ < 4η`, then […] (3.6.5) with `c₁ > 0`
depending only on `η` and `(M − 1)Θ`."

Proof (as in the paper): the field `V = Φ(R, τ(ω))∇θ`, `τ = (1 + ε)𝒢`, has `⟨div V⟩ = 0`
(`Dockery.Internal.N1.integral_green_steadyState_all` with `G = Φ(R, τ(ω))`), and the integrand
of `𝓑_η` plus `d div V` is bounded below pointwise (`Dockery.Internal.L361.pointwise_bound`).
`Φ` is the Hamilton–Jacobi function of §3.6 (`Dockery.Internal.L361.phiHJ`), used in the
variables `s = log(S/θ)`, `y = log(1 + R̃)`.

## Deviations

* `η` is continuous on `[0, Θ]` (the paper allows measurable `η`); then `V` is `C¹`, as the
  Green identity used here requires. Both uses in the paper (`η` constant in §3.6, `η` continuous
  and increasing in §4.4) are covered. Internally `η` is extended to `ℝ` by clamping.
* `θ♭` is any positive lower bound of `θ` with `θ ≤ e^Θ θ♭` on `Ω̄` (the paper: `θ♭ = min θ`);
  `κ` is any upper bound of `𝒢(ω(x))(m/θ − 1)⁺` on `Ω` (the paper: the supremum). The constant
  `c₁` is decreasing in `κ`, so the paper's statement is the special case.
* Averages `⟨·⟩` are replaced by integrals over `Ω` (the same inequality times `|Ω|`).
* `S ∈ C¹(Ω̄)`, `S > 0` is encoded as: `C¹` on `Ω`, continuous and positive on `Ω̄`, bounded
  derivative on `Ω`.
* Corollary 3.6.2: `M` and `Θ` are upper bounds as in Theorem B (`m ≤ Mθ`, `θ(x) ≤ e^Θ θ(y)`),
  and `c₁ = cor362Const η ((M − 1)Θ)` is explicit.

## Main statements

* `Dockery.Internal.L361.calG`, `Dockery.Internal.L361.lemma361_integrated` (Lemma 3.6.1).
* `Dockery.Internal.L361.cor362Const`, `Dockery.Internal.L361.cor362_integrated`,
  `Dockery.Internal.L361.densityEstimate_integrated_cor362` (Corollary 3.6.2).

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §3.6 (Lemma 3.6.1, (3.6.1)–(3.6.5),
  Corollary 3.6.2).
-/

public section

namespace Dockery.Internal.L361

open Set MeasureTheory TauCeti.PDE InnerProductSpace Filter Topology
open scoped NNReal RealInnerProductSpace Gradient
open Dockery.Internal.KEY Dockery.Internal.N1

/-- `𝒢(ω) = ∫₀^ω dω'/(4η(ω'))` (3.6.1). -/
@[expose] noncomputable def calG (η : ℝ → ℝ) (ω : ℝ) : ℝ := ∫ t in (0 : ℝ)..ω, 1 / (4 * η t)

/-! ### The reserve clamped to `[0, Θ]` -/

/-- `η` extended from `[0, Θ]` to `ℝ` by clamping. -/
@[expose] noncomputable def etaHat (η : ℝ → ℝ) (Θ t : ℝ) : ℝ := η (max 0 (min t Θ))

/-- `𝒢` for the clamped reserve; equal to `𝒢` on `[0, Θ]`. -/
@[expose] noncomputable def calGhat (η : ℝ → ℝ) (Θ ω : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..ω, 1 / (4 * etaHat η Θ t)

section Clamp

variable {η : ℝ → ℝ} {Θ ηb : ℝ}

theorem clamp_mem {Θ : ℝ} (hΘ : 0 ≤ Θ) (t : ℝ) : max 0 (min t Θ) ∈ Icc 0 Θ :=
  ⟨le_max_left _ _, max_le hΘ (min_le_right _ _)⟩

theorem etaHat_eq {t : ℝ} (ht : t ∈ Icc 0 Θ) : etaHat η Θ t = η t := by
  simp [etaHat, min_eq_left ht.2, max_eq_right ht.1]

theorem continuous_etaHat (hΘ : 0 ≤ Θ) (hηc : ContinuousOn η (Icc 0 Θ)) :
    Continuous (etaHat η Θ) :=
  hηc.comp_continuous (by fun_prop) (clamp_mem hΘ)

theorem etaHat_ge (hΘ : 0 ≤ Θ) (hηge : ∀ ω ∈ Icc 0 Θ, ηb ≤ η ω) (t : ℝ) :
    ηb ≤ etaHat η Θ t :=
  hηge _ (clamp_mem hΘ t)

variable (hΘ : 0 ≤ Θ) (hηc : ContinuousOn η (Icc 0 Θ)) (hηb : 0 < ηb)
  (hηge : ∀ ω ∈ Icc 0 Θ, ηb ≤ η ω)
include hΘ hηc hηb hηge

theorem continuous_inv_four_etaHat : Continuous fun t ↦ 1 / (4 * etaHat η Θ t) :=
  continuous_const.div (continuous_const.mul (continuous_etaHat hΘ hηc)) fun t ↦ by
    have := etaHat_ge hΘ hηge t
    exact (mul_pos four_pos (by linarith)).ne'

theorem hasDerivAt_calGhat (ω : ℝ) :
    HasDerivAt (calGhat η Θ) (1 / (4 * etaHat η Θ ω)) ω :=
  ((continuous_inv_four_etaHat hΘ hηc hηb hηge).integral_hasStrictDerivAt 0 ω).hasDerivAt

theorem contDiff_calGhat : ContDiff ℝ 1 (calGhat η Θ) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun ω ↦ (hasDerivAt_calGhat hΘ hηc hηb hηge ω).differentiableAt, ?_⟩
  have : deriv (calGhat η Θ) = fun ω ↦ 1 / (4 * etaHat η Θ ω) :=
    funext fun ω ↦ (hasDerivAt_calGhat hΘ hηc hηb hηge ω).deriv
  rw [this]
  exact continuous_inv_four_etaHat hΘ hηc hηb hηge

omit hηc in
theorem calGhat_nonneg {ω : ℝ} (hω : 0 ≤ ω) : 0 ≤ calGhat η Θ ω :=
  intervalIntegral.integral_nonneg hω fun t _ ↦ by
    have := etaHat_ge hΘ hηge t
    exact (one_div_pos.2 (mul_pos four_pos (by linarith))).le

end Clamp

theorem calGhat_eq {η : ℝ → ℝ} {Θ ω : ℝ} (hω : ω ∈ Icc 0 Θ) : calGhat η Θ ω = calG η ω := by
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le hω.1] at ht
  simp only [etaHat_eq ⟨ht.1, ht.2.trans hω.2⟩]

/-! ### Lemma 3.6.1 -/

/-- **Lemma 3.6.1** (joint paper, §3.6), integrated over `Ω`: for continuous `η ≥ η♭ > 0` on
`[0, Θ]`, `κ ≥ 𝒢(ω(x))(m(x)/θ(x) − 1)⁺` on `Ω`, `ε > 0`, `(1 + ε)κ < 1`, and every positive
`S ∈ C¹(Ω̄)`:
`c₁ ∫_Ω ((S − θ)² + dθ|W|²) ≤ ∫_Ω ((S − θ)² + d(η(ω)θ|W|² − (S − θ)h·W))`,
`c₁ = min{1 − (1 + ε)κ, εη♭/(1 + ε)}`, `W = ∇log S − ∇log θ`, `h = ∇log θ`,
`ω = log(θ/θ♭)`; both integrands are integrable. No sign or bound on `m` is needed.
The hypothesis `(1 + ε)κ < 1` is the paper's; it is used only for `c₁ > 0`
(`lemma361Const_pos`). -/
theorem lemma361_integrated {n : ℕ} (hn : 0 < n) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2AlphaDomain hn Ω α)
    {m : EuclideanSpace ℝ (Fin n) → ℝ} (hmc : ContinuousOn m (closure Ω)) {d : ℝ} (hd : 0 < d)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθ : Dockery.IsPositiveSteadyState Ω m d θ)
    {θb Θ : ℝ} (hθb : 0 < θb) (hlow : ∀ x ∈ closure Ω, θb ≤ θ x)
    (hup : ∀ x ∈ closure Ω, θ x ≤ Real.exp Θ * θb)
    {η : ℝ → ℝ} {ηb : ℝ} (hηb : 0 < ηb) (hηc : ContinuousOn η (Set.Icc 0 Θ))
    (hηge : ∀ ω ∈ Set.Icc 0 Θ, ηb ≤ η ω)
    {κ ε : ℝ} (hκ : ∀ x ∈ Ω, calG η (Real.log (θ x / θb)) * max (m x / θ x - 1) 0 ≤ κ)
    (hε : 0 < ε) (_hεκ : (1 + ε) * κ < 1)
    {S : EuclideanSpace ℝ (Fin n) → ℝ} (hS : ContDiffOn ℝ 1 S Ω)
    (hSc : ContinuousOn S (closure Ω)) (hSpos : ∀ x ∈ closure Ω, 0 < S x)
    (hDS : ∃ B, ∀ x ∈ Ω, ‖fderiv ℝ S x‖ ≤ B) :
    IntegrableOn (fun x ↦ (S x - θ x) ^ 2 + d * (η (Real.log (θ x / θb)) * θ x *
        ‖(S x)⁻¹ • gradient S x - (θ x)⁻¹ • gradient θ x‖ ^ 2 -
        (S x - θ x) * inner ℝ ((θ x)⁻¹ • gradient θ x)
          ((S x)⁻¹ • gradient S x - (θ x)⁻¹ • gradient θ x))) Ω ∧
    IntegrableOn (fun x ↦ (S x - θ x) ^ 2 +
        d * θ x * ‖(S x)⁻¹ • gradient S x - (θ x)⁻¹ • gradient θ x‖ ^ 2) Ω ∧
    min (1 - (1 + ε) * κ) (ε * ηb / (1 + ε)) * ∫ x in Ω, ((S x - θ x) ^ 2 +
        d * θ x * ‖(S x)⁻¹ • gradient S x - (θ x)⁻¹ • gradient θ x‖ ^ 2) ≤
      ∫ x in Ω, ((S x - θ x) ^ 2 + d * (η (Real.log (θ x / θb)) * θ x *
        ‖(S x)⁻¹ • gradient S x - (θ x)⁻¹ • gradient θ x‖ ^ 2 -
        (S x - θ x) * inner ℝ ((θ x)⁻¹ • gradient θ x)
          ((S x)⁻¹ • gradient S x - (θ x)⁻¹ • gradient θ x))) := by
  rcases Ω.eq_empty_or_nonempty with hΩe | ⟨x₀, hx₀⟩
  · subst hΩe; simp
  have hΩo : IsOpen Ω := hΩ.isOpen
  have hΩb : Bornology.IsBounded Ω := hΩ.isBounded
  have hcpt : IsCompact (closure Ω) := hΩb.isCompact_closure
  have hms : MeasurableSet Ω := hΩo.measurableSet
  obtain ⟨⟨hC2, hθc, Dθ, hDθc, hDθeq, -, -⟩, hθpos⟩ := id hθ
  have hθne : ∀ x ∈ closure Ω, θ x ≠ 0 := fun x hx ↦ (hθpos x hx).ne'
  have hSne : ∀ x ∈ closure Ω, S x ≠ 0 := fun x hx ↦ (hSpos x hx).ne'
  have hΘ : 0 ≤ Θ := by
    have h1 := hlow x₀ (subset_closure hx₀)
    have h2 := hup x₀ (subset_closure hx₀)
    by_contra h
    have := Real.exp_lt_one_iff.2 (not_le.1 h)
    nlinarith
  obtain ⟨B, hB⟩ := hDS
  -- bounds on `Ω`
  have bS : BCOn Ω S := (BCOn.of_compact hcpt hSc).mono subset_closure
  have bθ : BCOn Ω θ := (BCOn.of_compact hcpt hθc).mono subset_closure
  have bSinv : BCOn Ω (fun x ↦ (S x)⁻¹) :=
    (BCOn.of_compact hcpt (hSc.inv₀ hSne)).mono subset_closure
  have bθinv : BCOn Ω (fun x ↦ (θ x)⁻¹) :=
    (BCOn.of_compact hcpt (hθc.inv₀ hθne)).mono subset_closure
  have bDS : BCOn Ω (fderiv ℝ S) :=
    BCOn.of_bound (hS.continuousOn_fderiv_of_isOpen hΩo le_rfl) B hB
  obtain ⟨Cθ, hCθ⟩ := hcpt.exists_bound_of_continuousOn hDθc
  have bDθ : BCOn Ω (fderiv ℝ θ) :=
    BCOn.of_bound (hC2.continuousOn_fderiv_of_isOpen hΩo (by norm_num)) Cθ fun x hx ↦ by
      rw [← hDθeq hx]; exact hCθ x (subset_closure hx)
  have bgS := bDS.gradient
  have bgθ := bDθ.gradient
  have hθ1 : ContDiffOn ℝ 1 θ Ω := hC2.of_le (by norm_num)
  have hSd : ∀ x ∈ Ω, HasFDerivAt S (fderiv ℝ S x) x := fun x hx ↦
    ((hS.differentiableOn one_ne_zero x hx).differentiableAt (hΩo.mem_nhds hx)).hasFDerivAt
  have hθd : ∀ x ∈ Ω, HasFDerivAt θ (fderiv ℝ θ x) x := fun x hx ↦
    ((hθ1.differentiableOn one_ne_zero x hx).differentiableAt (hΩo.mem_nhds hx)).hasFDerivAt
  -- the log-height `ω = log(θ/θ♭) ∈ [0, Θ]`
  set ωf := fun x ↦ Real.log (θ x / θb) with hωf
  have hθθb : ∀ x ∈ closure Ω, θ x / θb ≠ 0 := fun x hx ↦
    (div_pos (hθpos x hx) hθb).ne'
  have hωmem : ∀ x ∈ closure Ω, ωf x ∈ Icc 0 Θ := fun x hx ↦ by
    have hpos : 0 < θ x / θb := div_pos (hθpos x hx) hθb
    refine ⟨Real.log_nonneg ((one_le_div hθb).2 (hlow x hx)), ?_⟩
    rw [hωf, Real.log_le_iff_le_exp hpos, div_le_iff₀ hθb]
    exact hup x hx
  have hωc : ContinuousOn ωf (closure Ω) := (hθc.div_const θb).log hθθb
  have hωev : ∀ x ∈ Ω, ωf =ᶠ[𝓝 x] fun z ↦ Real.log (θ z) - Real.log θb := fun x hx ↦ by
    filter_upwards [hΩo.mem_nhds hx] with z hz
    simp only [hωf, Real.log_div (hθne z (subset_closure hz)) hθb.ne']
  have hωd : ∀ x ∈ Ω, HasFDerivAt ωf ((θ x)⁻¹ • fderiv ℝ θ x) x := fun x hx ↦
    (((hθd x hx).log (hθne x (subset_closure hx))).sub_const (Real.log θb)).congr_of_eventuallyEq
      (hωev x hx)
  have hωC : ∀ x ∈ Ω, ContDiffAt ℝ 1 ωf x := fun x hx ↦
    (((hθ1.contDiffAt (hΩo.mem_nhds hx)).log (hθne x (subset_closure hx))).sub
      contDiffAt_const).congr_of_eventuallyEq (hωev x hx)
  -- `τ = (1 + ε)𝒢(ω)` (with the clamped reserve)
  set ηh := etaHat η Θ with hηh
  have hηhc : Continuous ηh := continuous_etaHat hΘ hηc
  have hηhge : ∀ t, ηb ≤ ηh t := etaHat_ge hΘ hηge
  have hηhω : ∀ x ∈ closure Ω, ηh (ωf x) = η (ωf x) := fun x hx ↦ etaHat_eq (hωmem x hx)
  set τf := fun x ↦ (1 + ε) * calGhat η Θ (ωf x) with hτf
  have hτ0 : ∀ x ∈ closure Ω, 0 ≤ τf x := fun x hx ↦
    mul_nonneg (by linarith) (calGhat_nonneg hΘ hηb hηge (hωmem x hx).1)
  have hτc : ContinuousOn τf (closure Ω) :=
    continuousOn_const.mul
      ((contDiff_calGhat hΘ hηc hηb hηge).continuous.comp_continuousOn hωc)
  set τc := fun x ↦ (1 + ε) * (1 / (4 * ηh (ωf x))) with hτcdef
  have hτd : ∀ x ∈ Ω, HasFDerivAt τf (τc x • ((θ x)⁻¹ • fderiv ℝ θ x)) x := fun x hx ↦ by
    have h := ((hasDerivAt_calGhat hΘ hηc hηb hηge (ωf x)).comp_hasFDerivAt x
      (hωd x hx)).const_mul (1 + ε)
    refine h.congr_fderiv ?_
    simp only [hτcdef, smul_smul, hηh, mul_assoc]
  have hτC : ∀ x ∈ Ω, ContDiffAt ℝ 1 τf x := fun x hx ↦
    contDiffAt_const.mul ((contDiff_calGhat hΘ hηc hηb hηge).contDiffAt.comp x (hωC x hx))
  -- `s = log S − log θ = log(1 + R)`
  set sf := fun x ↦ Real.log (S x) - Real.log (θ x) with hsf
  have hsc : ContinuousOn sf (closure Ω) := (hSc.log hSne).sub (hθc.log hθne)
  have hsd : ∀ x ∈ Ω, HasFDerivAt sf ((S x)⁻¹ • fderiv ℝ S x - (θ x)⁻¹ • fderiv ℝ θ x) x :=
    fun x hx ↦ ((hSd x hx).log (hSne x (subset_closure hx))).sub
      ((hθd x hx).log (hθne x (subset_closure hx)))
  have hsC : ∀ x ∈ Ω, ContDiffAt ℝ 1 sf x := fun x hx ↦
    ((hS.contDiffAt (hΩo.mem_nhds hx)).log (hSne x (subset_closure hx))).sub
      ((hθ1.contDiffAt (hΩo.mem_nhds hx)).log (hθne x (subset_closure hx)))
  have hexps : ∀ x ∈ closure Ω, Real.exp (sf x) = S x / θ x := fun x hx ↦ by
    simp only [hsf, Real.exp_sub, Real.exp_log (hSpos x hx), Real.exp_log (hθpos x hx)]
  -- `y = log(1 + R̃)`
  set yf := fun x ↦ hjY (sf x) (τf x) with hyf
  have hyc : ContinuousOn yf (closure Ω) := continuousOn_comp_hjY hsc hτc hτ0
  have hyC : ∀ x ∈ Ω, ContDiffAt ℝ 1 yf x := fun x hx ↦
    contDiffAt_comp_hjY (hsC x hx) (hτC x hx) (by
      filter_upwards [hΩo.mem_nhds hx] with z hz using hτ0 z (subset_closure hz))
  -- `G = Φ(R, τ(ω))`
  set G := fun x ↦ Real.exp (sf x) - Real.exp (yf x) - τf x * (Real.exp (yf x) ^ 2 - 1)
    with hG
  set T := fun x ↦ (Real.exp (sf x) - Real.exp (yf x)) •
      ((S x)⁻¹ • fderiv ℝ S x - (θ x)⁻¹ • fderiv ℝ θ x) +
    (Real.exp (yf x) - 1) ^ 2 • (τc x • ((θ x)⁻¹ • fderiv ℝ θ x)) with hT
  have hGd : ∀ x ∈ Ω, HasFDerivAt G (T x) x := fun x hx ↦
    hasFDerivAt_phi_comp (hsd x hx) (hτd x hx)
      (((hyC x hx).differentiableAt one_ne_zero).hasFDerivAt) (by
        filter_upwards [hΩo.mem_nhds hx] with z hz using hjEq_hjY (hτ0 z (subset_closure hz)))
  have hGC : ContDiffOn ℝ 1 G Ω := fun x hx ↦
    (((hsC x hx).exp.sub (hyC x hx).exp).sub
      ((hτC x hx).mul (((hyC x hx).exp.pow 2).sub contDiffAt_const))).contDiffWithinAt
  have hGc : ContinuousOn G (closure Ω) :=
    (hsc.rexp.sub hyc.rexp).sub (hτc.mul ((hyc.rexp.pow 2).sub continuousOn_const))
  have bes : BCOn Ω (fun x ↦ Real.exp (sf x)) :=
    (BCOn.of_compact hcpt hsc.rexp).mono subset_closure
  have bey : BCOn Ω (fun x ↦ Real.exp (yf x)) :=
    (BCOn.of_compact hcpt hyc.rexp).mono subset_closure
  have hτcc : ContinuousOn τc (closure Ω) :=
    continuousOn_const.mul (continuousOn_const.div
      (continuousOn_const.mul (hηhc.comp_continuousOn hωc)) fun x _ ↦ by
        have := hηhge (ωf x)
        exact (mul_pos four_pos (by linarith)).ne')
  have bτc : BCOn Ω τc := (BCOn.of_compact hcpt hτcc).mono subset_closure
  have bT : BCOn Ω T := ((bes.sub bey).smul ((bSinv.smul bDS).sub (bθinv.smul bDθ))).add
    (((bey.sub (BCOn.const Ω (1 : ℝ))).pow 2).smul (bτc.smul (bθinv.smul bDθ)))
  obtain ⟨CT, -, hCT⟩ := bT.exists_nonneg
  have hGb : ∀ x ∈ Ω, ‖fderiv ℝ G x‖ ≤ CT := fun x hx ↦ by
    rw [(hGd x hx).fderiv]; exact hCT x hx
  have green := integral_green_steadyState_all hα₀ hα₁ hΩ hd hθ hmc hGC hGc hGb
  set Gr := fun x ↦ G x * (θ x * (θ x - m x)) + d * fderiv ℝ G x (∇ θ x) with hGr
  -- the integrands
  set W := fun x ↦ (S x)⁻¹ • ∇ S x - (θ x)⁻¹ • ∇ θ x with hWdef
  set tgt := fun x ↦ (S x - θ x) ^ 2 + d * (η (ωf x) * θ x * ‖W x‖ ^ 2 -
      (S x - θ x) * inner ℝ ((θ x)⁻¹ • ∇ θ x) (W x)) with htgt
  have bW : BCOn Ω W := (bSinv.smul bgS).sub (bθinv.smul bgθ)
  have bηω : BCOn Ω (fun x ↦ η (ωf x)) :=
    (BCOn.of_compact hcpt (hηc.comp hωc fun x hx ↦ hωmem x hx)).mono subset_closure
  have bsq : BCOn Ω (fun x ↦ (S x - θ x) ^ 2) := (bS.sub bθ).pow 2
  have bsum : BCOn Ω (fun x ↦ (S x - θ x) ^ 2 + d * θ x * ‖W x‖ ^ 2) :=
    bsq.add (((BCOn.const Ω d).mul bθ).mul (bW.norm.pow 2))
  have btgt : BCOn Ω tgt := bsq.add ((BCOn.const Ω d).mul
    (((bηω.mul bθ).mul (bW.norm.pow 2)).sub ((bS.sub bθ).mul ((bθinv.smul bgθ).inner bW))))
  have hInt : IntegrableOn tgt Ω := btgt.integrableOn hΩo hΩb
  have hsumI : IntegrableOn (fun x ↦ (S x - θ x) ^ 2 + d * θ x * ‖W x‖ ^ 2) Ω :=
    bsum.integrableOn hΩo hΩb
  refine ⟨hInt, hsumI, ?_⟩
  set c₁ := min (1 - (1 + ε) * κ) (ε * ηb / (1 + ε)) with hc₁
  -- the pointwise bound
  have hpt : ∀ x ∈ Ω, c₁ * ((S x - θ x) ^ 2 + d * θ x * ‖W x‖ ^ 2) ≤ tgt x + Gr x := by
    intro x hx
    have hxc : x ∈ closure Ω := subset_closure hx
    have hθx := hθpos x hxc
    have hSx := hSpos x hxc
    have hτx := hτ0 x hxc
    have hGeq : calGhat η Θ (ωf x) = calG η (ωf x) := calGhat_eq (hωmem x hxc)
    have hκx := hκ x hx
    have hG0 : 0 ≤ calG η (ωf x) := hGeq ▸ calGhat_nonneg hΘ hηb hηge (hωmem x hxc).1
    have hκ0 : 0 ≤ κ := le_trans (mul_nonneg hG0 (le_max_right _ _)) hκx
    have hτκ : τf x * max (m x / θ x - 1) 0 ≤ (1 + ε) * κ := by
      simp only [hτf, hGeq, mul_assoc]
      exact mul_le_mul_of_nonneg_left hκx (by linarith)
    obtain ⟨hΦ0, hΦ1⟩ := phiHJ_bounds (sf x) hτx
    have hΦ0' : 0 ≤ G x := le_trans (mul_nonneg hτx (sq_nonneg _)) hΦ0
    have hΦ1' : G x ≤ τf x * (S x / θ x - 1) ^ 2 := by
      rw [← hexps x hxc]; exact hΦ1
    have hηx : ηb ≤ η (ωf x) := hηge _ (hωmem x hxc)
    have key := pointwise_bound (Rt := Real.exp (yf x) - 1) ((θ x)⁻¹ • ∇ θ x) (W x) hθx hd
      hΦ0' hΦ1' hτκ hκ0 hε hηb hηx
    -- identify the right-hand side with `tgt + Gr`
    have e1 : (S x - θ x) ^ 2 = θ x ^ 2 * (S x / θ x - 1) ^ 2 := by field_simp
    set P := fderiv ℝ S x (∇ θ x) with hP
    set Q := fderiv ℝ θ x (∇ θ x) with hQdef
    have hQ : ‖∇ θ x‖ ^ 2 = Q := by
      rw [← real_inner_self_eq_norm_sq, _root_.inner_gradient_left]
    have hhW : inner ℝ ((θ x)⁻¹ • ∇ θ x) (W x) = (θ x)⁻¹ * ((S x)⁻¹ * P - (θ x)⁻¹ * Q) := by
      simp only [hWdef, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
      rw [real_inner_comm, _root_.inner_gradient_left, _root_.inner_gradient_left, ← hP, ← hQdef]
      ring
    have hh2 : ‖(θ x)⁻¹ • ∇ θ x‖ ^ 2 = (θ x)⁻¹ ^ 2 * Q := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hQ]
    have hTv : fderiv ℝ G x (∇ θ x) = (S x / θ x - Real.exp (yf x)) *
        ((S x)⁻¹ * P - (θ x)⁻¹ * Q) + (Real.exp (yf x) - 1) ^ 2 * (τc x * ((θ x)⁻¹ * Q)) := by
      rw [(hGd x hx).fderiv, hT]
      simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, hexps x hxc]
      rfl
    have hτcx : τc x = (1 + ε) / (4 * η (ωf x)) := by
      simp only [hτcdef, hηhω x hxc]; ring
    rw [e1]
    refine key.trans (le_of_eq ?_)
    simp only [htgt, hGr, hhW, hh2, hTv, hτcx, e1]
    have hηpos : 0 < η (ωf x) := lt_of_lt_of_le hηb hηx
    field_simp
    ring
  calc c₁ * ∫ x in Ω, ((S x - θ x) ^ 2 + d * θ x * ‖W x‖ ^ 2)
        = ∫ x in Ω, c₁ * ((S x - θ x) ^ 2 + d * θ x * ‖W x‖ ^ 2) :=
        (integral_const_mul _ _).symm
    _ ≤ ∫ x in Ω, (tgt x + Gr x) :=
        setIntegral_mono_on (hsumI.const_mul c₁) (hInt.add green.1) hms hpt
    _ = ∫ x in Ω, tgt x := by
        rw [integral_add hInt green.1, green.2, add_zero]

/-- `c₁ = min{1 − (1 + ε)κ, εη♭/(1 + ε)} > 0` under the hypotheses of Lemma 3.6.1. -/
theorem lemma361Const_pos {κ ε ηb : ℝ} (hηb : 0 < ηb) (hε : 0 < ε) (hεκ : (1 + ε) * κ < 1) :
    0 < min (1 - (1 + ε) * κ) (ε * ηb / (1 + ε)) :=
  lt_min (by linarith) (by positivity)

/-! ### Corollary 3.6.2 -/

/-- The constant of Corollary 3.6.2: with `κ₀ = max(MΘ, 0)/(4η)` (`MΘ = (M − 1)Θ`),
`c₁ = (1 − κ₀) min{1/(1 + κ₀), η/2}` (Lemma 3.6.1 with `ε = (1 − κ₀)/(1 + κ₀)`). -/
@[expose] noncomputable def cor362Const (η MΘ : ℝ) : ℝ :=
  (1 - max MΘ 0 / (4 * η)) * min (1 / (1 + max MΘ 0 / (4 * η))) (η / 2)

theorem cor362Const_pos {η MΘ : ℝ} (hη : 0 < η) (h : MΘ < 4 * η) : 0 < cor362Const η MΘ := by
  unfold cor362Const
  have hk0 : 0 ≤ max MΘ 0 / (4 * η) := by positivity
  have hk1 : max MΘ 0 / (4 * η) < 1 := by
    rw [div_lt_one (by positivity)]; exact max_lt h (by positivity)
  exact mul_pos (by linarith) (lt_min (by positivity) (by positivity))

/-- For constant `η`, `𝒢(ω) = ω/(4η)`. -/
theorem calG_const (η ω : ℝ) : calG (fun _ ↦ η) ω = ω / (4 * η) := by
  simp only [calG, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  ring

/-- **Corollary 3.6.2** (joint paper, §3.6), integrated over `Ω`: for constant `η > 0` and
`(M − 1)Θ < 4η`, with `m ≤ Mθ` and `θ(x) ≤ e^Θ θ(y)` on `Ω̄` (as in Theorem B), and every
positive `S ∈ C¹(Ω̄)`:
`c₁ ∫_Ω ((S − θ)² + dθ|W|²) ≤ ∫_Ω ((S − θ)² + d(ηθ|W|² − (S − θ)h·W))`,
`c₁ = cor362Const η ((M − 1)Θ) > 0` (`cor362Const_pos`). -/
theorem cor362_integrated {n : ℕ} (hn : 0 < n) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2AlphaDomain hn Ω α)
    {m : EuclideanSpace ℝ (Fin n) → ℝ} (hmc : ContinuousOn m (closure Ω)) {d : ℝ} (hd : 0 < d)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθ : Dockery.IsPositiveSteadyState Ω m d θ)
    {M Θ : ℝ} (hM : ∀ x ∈ closure Ω, m x ≤ M * θ x)
    (hΘ : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, θ x ≤ Real.exp Θ * θ y)
    {η : ℝ} (hη : 0 < η) (hMΘ : (M - 1) * Θ < 4 * η)
    {S : EuclideanSpace ℝ (Fin n) → ℝ} (hS : ContDiffOn ℝ 1 S Ω)
    (hSc : ContinuousOn S (closure Ω)) (hSpos : ∀ x ∈ closure Ω, 0 < S x)
    (hDS : ∃ B, ∀ x ∈ Ω, ‖fderiv ℝ S x‖ ≤ B) :
    IntegrableOn (fun x ↦ (S x - θ x) ^ 2 + d * (η * θ x *
        ‖(S x)⁻¹ • gradient S x - (θ x)⁻¹ • gradient θ x‖ ^ 2 -
        (S x - θ x) * inner ℝ ((θ x)⁻¹ • gradient θ x)
          ((S x)⁻¹ • gradient S x - (θ x)⁻¹ • gradient θ x))) Ω ∧
    IntegrableOn (fun x ↦ (S x - θ x) ^ 2 +
        d * θ x * ‖(S x)⁻¹ • gradient S x - (θ x)⁻¹ • gradient θ x‖ ^ 2) Ω ∧
    cor362Const η ((M - 1) * Θ) * ∫ x in Ω, ((S x - θ x) ^ 2 +
        d * θ x * ‖(S x)⁻¹ • gradient S x - (θ x)⁻¹ • gradient θ x‖ ^ 2) ≤
      ∫ x in Ω, ((S x - θ x) ^ 2 + d * (η * θ x *
        ‖(S x)⁻¹ • gradient S x - (θ x)⁻¹ • gradient θ x‖ ^ 2 -
        (S x - θ x) * inner ℝ ((θ x)⁻¹ • gradient θ x)
          ((S x)⁻¹ • gradient S x - (θ x)⁻¹ • gradient θ x))) := by
  rcases Ω.eq_empty_or_nonempty with hΩe | hne
  · subst hΩe; simp
  have hcpt : IsCompact (closure Ω) := hΩ.isBounded.isCompact_closure
  have hms : MeasurableSet Ω := hΩ.isOpen.measurableSet
  obtain ⟨⟨-, hθc, -⟩, hθpos⟩ := id hθ
  obtain ⟨x₀, hx₀, hmin⟩ := hcpt.exists_isMinOn hne.closure hθc
  set θb := θ x₀ with hθbdef
  have hθb : 0 < θb := hθpos x₀ hx₀
  have hlow : ∀ x ∈ closure Ω, θb ≤ θ x := fun x hx ↦ hmin hx
  have hup : ∀ x ∈ closure Ω, θ x ≤ Real.exp Θ * θb := fun x hx ↦ hΘ x hx x₀ hx₀
  have hΘ0 : 0 ≤ Θ := by
    have h := hΘ x₀ hx₀ x₀ hx₀
    by_contra hc
    have := Real.exp_lt_one_iff.2 (not_le.1 hc)
    nlinarith
  set κ := max ((M - 1) * Θ) 0 / (4 * η) with hκdef
  have hk0 : 0 ≤ κ := by positivity
  have hk1 : κ < 1 := by
    rw [hκdef, div_lt_one (by positivity)]; exact max_lt hMΘ (by positivity)
  set ε := (1 - κ) / (1 + κ) with hεdef
  have hε : 0 < ε := div_pos (by linarith) (by linarith)
  have h1ε : 1 + ε = 2 / (1 + κ) := by rw [hεdef]; field_simp; ring
  have hεκ : (1 + ε) * κ < 1 := by
    rw [h1ε, div_mul_eq_mul_div, div_lt_one (by linarith)]; linarith
  have hκ : ∀ x ∈ Ω, calG (fun _ ↦ η) (Real.log (θ x / θb)) * max (m x / θ x - 1) 0 ≤ κ := by
    intro x hx
    have hxc := subset_closure hx
    have hθx := hθpos x hxc
    rw [calG_const]
    have hω0 : 0 ≤ Real.log (θ x / θb) :=
      Real.log_nonneg ((one_le_div hθb).2 (hlow x hxc))
    have hω1 : Real.log (θ x / θb) ≤ Θ := by
      rw [Real.log_le_iff_le_exp (div_pos hθx hθb), div_le_iff₀ hθb]; exact hup x hxc
    have hq : m x / θ x - 1 ≤ M - 1 := by
      have : m x / θ x ≤ M := by rw [div_le_iff₀ hθx]; exact hM x hxc
      linarith
    rw [div_mul_eq_mul_div, hκdef, div_le_div_iff_of_pos_right (by positivity)]
    rcases le_total (m x / θ x - 1) 0 with h | h
    · rw [max_eq_right h, mul_zero]; exact le_max_right _ _
    · rw [max_eq_left h]
      have : (m x / θ x - 1) * Real.log (θ x / θb) ≤ (M - 1) * Θ :=
        mul_le_mul hq hω1 hω0 (by linarith)
      exact le_trans (by linarith) (le_max_left _ _)
  obtain ⟨h1, h2, h3⟩ := lemma361_integrated hn hα₀ hα₁ hΩ hmc hd hθ hθb hlow hup
    (η := fun _ ↦ η) hη continuousOn_const (fun _ _ ↦ le_rfl) hκ hε hεκ hS hSc hSpos hDS
  refine ⟨h1, h2, le_trans (le_of_eq ?_) h3⟩
  congr 1
  have e1 : 1 - (1 + ε) * κ = (1 - κ) * (1 / (1 + κ)) := by
    rw [h1ε]; field_simp; ring
  have e2 : ε * η / (1 + ε) = (1 - κ) * (η / 2) := by
    rw [h1ε, hεdef]; field_simp
  rw [e1, e2, ← mul_min_of_nonneg _ _ (by linarith)]
  rfl

/-- **Corollary 3.6.2** in the shape of `Dockery.Internal.ThmC.densityEstimate_integrated_one`:
there is `c₁ > 0` (namely `cor362Const η ((M − 1)Θ)`) such that for every positive
`S ∈ C¹(Ω̄)`, `c₁ ∫_Ω (S − θ)² ≤ ∫_Ω ((S − θ)² + d(ηθ|W|² − (S − θ)h·W))`. -/
theorem densityEstimate_integrated_cor362 {n : ℕ} (hn : 0 < n) {α : ℝ≥0} (hα₀ : 0 < α)
    (hα₁ : α < 1) {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2AlphaDomain hn Ω α)
    {m : EuclideanSpace ℝ (Fin n) → ℝ} (hmc : ContinuousOn m (closure Ω)) {d : ℝ} (hd : 0 < d)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθ : Dockery.IsPositiveSteadyState Ω m d θ)
    {M Θ : ℝ} (hM : ∀ x ∈ closure Ω, m x ≤ M * θ x)
    (hΘ : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, θ x ≤ Real.exp Θ * θ y)
    {η : ℝ} (hη : 0 < η) (hMΘ : (M - 1) * Θ < 4 * η) :
    ∃ c₁ > 0, ∀ S : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ 1 S Ω →
      ContinuousOn S (closure Ω) → (∀ x ∈ closure Ω, 0 < S x) →
      (∃ B, ∀ x ∈ Ω, ‖fderiv ℝ S x‖ ≤ B) →
      IntegrableOn (fun x ↦ (S x - θ x) ^ 2 + d * (η * θ x *
          ‖(S x)⁻¹ • gradient S x - (θ x)⁻¹ • gradient θ x‖ ^ 2 -
          (S x - θ x) * inner ℝ ((θ x)⁻¹ • gradient θ x)
            ((S x)⁻¹ • gradient S x - (θ x)⁻¹ • gradient θ x))) Ω ∧
      c₁ * ∫ x in Ω, (S x - θ x) ^ 2 ≤ ∫ x in Ω, ((S x - θ x) ^ 2 + d * (η * θ x *
          ‖(S x)⁻¹ • gradient S x - (θ x)⁻¹ • gradient θ x‖ ^ 2 -
          (S x - θ x) * inner ℝ ((θ x)⁻¹ • gradient θ x)
            ((S x)⁻¹ • gradient S x - (θ x)⁻¹ • gradient θ x))) := by
  have hc := cor362Const_pos hη hMΘ
  refine ⟨cor362Const η ((M - 1) * Θ), hc, fun S hS hSc hSpos hDS ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ :=
    cor362_integrated hn hα₀ hα₁ hΩ hmc hd hθ hM hΘ hη hMΘ hS hSc hSpos hDS
  refine ⟨h1, le_trans (mul_le_mul_of_nonneg_left ?_ hc.le) h3⟩
  have hms : MeasurableSet Ω := hΩ.isOpen.measurableSet
  refine integral_mono_of_nonneg (ae_of_all _ fun x ↦ sq_nonneg _) h2 ?_
  refine ae_restrict_of_forall_mem hms fun x hx ↦ ?_
  have hθx := hθ.2 x (subset_closure hx)
  exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg hd.le hθx.le) (sq_nonneg _))

end Dockery.Internal.L361
