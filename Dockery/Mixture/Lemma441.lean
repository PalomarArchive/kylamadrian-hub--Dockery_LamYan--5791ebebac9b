/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Mixture.Lemma441Arith
public import Dockery.DensityEstimate.TruncationPointwise
public import Dockery.Frozen.Defs.IsPositiveSteadyState
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Lemma 4.4.1: the density inequality for Theorem A(ii)

Lemma 4.4.1 in integrated form, relative to Lemma 3.6.1 (the density estimate with a variable
reserve `η(ω)`), which is a hypothesis here (`Lemma361Hyp`, the exact statement of
`Dockery.Internal.L361.lemma361_integrated` with `𝒢` unfolded). Under (4.0) (`β = θ/m♯ ∈
[1/2, 1]`, `m/θ ≤ 1/β`) and for any `n(x) ∈ [0, q]`, `c = c(β, n)` of (4.3.4):

`(3/16000) ∫ (θ²R² + dθ|W|²) ≤ ∫ (θ²R² + dθc|W|² − dR ∇θ·W)`,

`R = S/θ − 1`, `W = ∇S/S − ∇θ/θ`, the integrand being `ALG1.bcIntegrand`, as in the
consumer `Dockery.Proof.densityEstimate_integrated_secSix` of the `q = 18` version.

## Main statements

* `Dockery.Internal.MIX.Lemma361Hyp`: the statement of Lemma 3.6.1 (integrated form).
* `Dockery.Internal.MIX.densityEstimate_mix`: (4.4.1) with `c₁ = 3/16000`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §4.4 (Lemma 4.4.1) and §3.6 (Lemma 3.6.1).
-/

public section

namespace Dockery.Internal.MIX

open Set MeasureTheory TauCeti.PDE InnerProductSpace Dockery.Internal.ALG1
  Dockery.Internal.ALG6
open scoped NNReal RealInnerProductSpace Gradient

/-- **Lemma 3.6.1** (integrated form, `η` continuous on `[0, Θ]`), stated as in
`Dockery.Internal.L361.lemma361_integrated` (`𝒢(ω) = ∫₀^ω dω'/(4η(ω'))` unfolded). -/
@[expose] def Lemma361Hyp : Prop :=
  ∀ {n : ℕ} (hn : 0 < n) {α : ℝ≥0}, 0 < α → α < 1 →
    ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))}, IsC2AlphaDomain hn Ω α →
    ∀ {m : EuclideanSpace ℝ (Fin n) → ℝ}, ContinuousOn m (closure Ω) → ∀ {d : ℝ}, 0 < d →
    ∀ {θ : EuclideanSpace ℝ (Fin n) → ℝ}, Dockery.IsPositiveSteadyState Ω m d θ →
    ∀ {θb Θ : ℝ}, 0 < θb → (∀ x ∈ closure Ω, θb ≤ θ x) →
    (∀ x ∈ closure Ω, θ x ≤ Real.exp Θ * θb) →
    ∀ {η : ℝ → ℝ} {ηb : ℝ}, 0 < ηb → ContinuousOn η (Set.Icc 0 Θ) →
    (∀ ω ∈ Set.Icc 0 Θ, ηb ≤ η ω) →
    ∀ {κ ε : ℝ}, (∀ x ∈ Ω, (∫ t in (0 : ℝ)..Real.log (θ x / θb), 1 / (4 * η t)) *
        max (m x / θ x - 1) 0 ≤ κ) →
    0 < ε → (1 + ε) * κ < 1 →
    ∀ {S : EuclideanSpace ℝ (Fin n) → ℝ}, ContDiffOn ℝ 1 S Ω →
    ContinuousOn S (closure Ω) → (∀ x ∈ closure Ω, 0 < S x) →
    (∃ B, ∀ x ∈ Ω, ‖fderiv ℝ S x‖ ≤ B) →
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
          ((S x)⁻¹ • gradient S x - (θ x)⁻¹ • gradient θ x)))

/-- `|c(β, n)| ≤ 1` for `1/2 ≤ β ≤ 1`, `0 ≤ n ≤ q`. -/
theorem abs_cCoef_le_one {β n : ℝ} (hβ1 : 1 / 2 ≤ β) (hβ2 : β ≤ 1) (hn0 : 0 ≤ n)
    (hn : n ≤ qMix) : |cCoef β n| ≤ 1 := by
  have hβ : 0 < β := by linarith
  have hlo := aZeroMix_div_le hβ1 hβ2 hn0 hn
  have hA : 0 ≤ aZeroMix β / (2 * β) := by unfold aZeroMix; apply div_nonneg <;> linarith
  have hhi : cCoef β n ≤ 1 := by
    unfold cCoef cZero
    have h1 : 0 ≤ (199 / 200 : ℝ) / (2 * β) := by positivity
    have h2 : 0 ≤ (1 - 199 / 200 : ℝ) ^ 2 * n * (2 + β * n) / (2 * (199 / 200)) := by
      positivity
    linarith
  rw [abs_le]; constructor <;> linarith

/-- **Lemma 4.4.1** (integrated, relative to Lemma 3.6.1). With `β = θ/m♯ ∈ [1/2, 1]`,
`m/θ ≤ 1/β` on `Ω̄`, any `n(x) ∈ [0, q]` continuous on `Ω` and `c = c(β, n)` (`c₀ = 199/200`):
for every positive `S ∈ C¹(Ω) ∩ C(Ω̄)` with bounded gradient, the `ℬ_c` integrand and
`θ²R² + dθ|W|²` are integrable and `(3/16000) ∫(θ²R² + dθ|W|²) ≤ ∫ ℬ_c`. -/
theorem densityEstimate_mix (hL : Lemma361Hyp) {n : ℕ} (hn : 0 < n) {α : ℝ≥0}
    (hα₀ : 0 < α) (hα₁ : α < 1) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn Ω α) {m : EuclideanSpace ℝ (Fin n) → ℝ}
    (hmc : ContinuousOn m (closure Ω)) {d : ℝ} (hd : 0 < d)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθ : Dockery.IsPositiveSteadyState Ω m d θ)
    {mp : ℝ} (hmp : 0 < mp) (hβ : ∀ x ∈ closure Ω, 1 / 2 ≤ θ x / mp ∧ θ x / mp ≤ 1)
    (hr : ∀ x ∈ closure Ω, m x / θ x ≤ 1 / (θ x / mp))
    {S : EuclideanSpace ℝ (Fin n) → ℝ} (hS : ContDiffOn ℝ 1 S Ω)
    (hSc : ContinuousOn S (closure Ω)) (hSpos : ∀ x ∈ closure Ω, 0 < S x)
    (hDS : ∃ B, ∀ x ∈ Ω, ‖fderiv ℝ S x‖ ≤ B)
    {nf : EuclideanSpace ℝ (Fin n) → ℝ} (hnc : ContinuousOn nf Ω)
    (hnb : ∀ x ∈ Ω, 0 ≤ nf x ∧ nf x ≤ qMix) :
    IntegrableOn (fun x ↦ bcIntegrand (θ x) (S x / θ x - 1) d (cCoef (θ x / mp) (nf x))
        ((S x)⁻¹ • ∇ S x - (θ x)⁻¹ • ∇ θ x) (∇ θ x)) Ω ∧
      IntegrableOn (fun x ↦ θ x ^ 2 * (S x / θ x - 1) ^ 2 +
        d * θ x * ‖(S x)⁻¹ • ∇ S x - (θ x)⁻¹ • ∇ θ x‖ ^ 2) Ω ∧
      3 / 16000 * ∫ x in Ω, (θ x ^ 2 * (S x / θ x - 1) ^ 2 +
          d * θ x * ‖(S x)⁻¹ • ∇ S x - (θ x)⁻¹ • ∇ θ x‖ ^ 2) ≤
        ∫ x in Ω, bcIntegrand (θ x) (S x / θ x - 1) d (cCoef (θ x / mp) (nf x))
          ((S x)⁻¹ • ∇ S x - (θ x)⁻¹ • ∇ θ x) (∇ θ x) := by
  have hΩo : IsOpen Ω := hΩ.isOpen
  have hΩm : MeasurableSet Ω := hΩo.measurableSet
  obtain ⟨⟨-, hθc, -⟩, hθpos⟩ := id hθ
  have hθΩ : ∀ x ∈ Ω, 0 < θ x := fun x hx ↦ hθpos x (subset_closure hx)
  have hβΩ : ∀ x ∈ Ω, 1 / 2 ≤ θ x / mp ∧ θ x / mp ≤ 1 := fun x hx ↦ hβ x (subset_closure hx)
  -- the variable reserve
  have hω : ∀ x ∈ Ω, Real.log (θ x / (mp / 2)) = Real.log (2 * (θ x / mp)) := fun x _ ↦ by
    congr 1; field_simp
  obtain ⟨I1, I2, hineq⟩ := hL hn hα₀ hα₁ hΩ hmc hd hθ (θb := mp / 2) (Θ := Real.log 2)
    (by positivity)
    (fun x hx ↦ by have := (hβ x hx).1; rw [le_div_iff₀ hmp] at this; linarith)
    (fun x hx ↦ by
      have := (hβ x hx).2; rw [div_le_one hmp] at this
      rw [Real.exp_log (by norm_num)]; linarith)
    (η := etaMix) (ηb := 3 / 2000) (by norm_num) continuous_etaMix.continuousOn
    (fun ω hω ↦ etaMix_ge hω.1) (κ := 873 / 1000) (ε := 1 / 7)
    (fun x hx ↦ by
      rw [hω x hx]
      exact calG_mul_le (hβΩ x hx).1 (hβΩ x hx).2 (hr x (subset_closure hx)))
    (by norm_num) (by norm_num) hS hSc hSpos hDS
  rw [c441_eq] at hineq
  set W : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ (S x)⁻¹ • ∇ S x - (θ x)⁻¹ • ∇ θ x with hW
  -- the comparison `c ≥ η(ω)` and the identities on `Ω`
  set Bη : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (S x - θ x) ^ 2 +
    d * (etaMix (Real.log (θ x / (mp / 2))) * θ x * ‖W x‖ ^ 2 -
      (S x - θ x) * ⟪(θ x)⁻¹ • ∇ θ x, W x⟫) with hBη
  set gW : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ d * θ x * ‖W x‖ ^ 2 with hgW
  set cη : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    cCoef (θ x / mp) (nf x) - etaMix (Real.log (θ x / (mp / 2))) with hcη
  have hbc : EqOn (fun x ↦ bcIntegrand (θ x) (S x / θ x - 1) d (cCoef (θ x / mp) (nf x))
      (W x) (∇ θ x)) (fun x ↦ Bη x + cη x * gW x) Ω := fun x hx ↦ by
    have h0 := (hθΩ x hx).ne'
    simp only [bcIntegrand, hBη, hcη, hgW, inner_smul_left, RCLike.conj_to_real]
    rw [real_inner_comm (W x)]
    field_simp
    ring
  have hcη0 : ∀ x ∈ Ω, 0 ≤ cη x := fun x hx ↦ by
    have hb := hβΩ x hx
    simp only [hcη, hω x hx, etaMix_eq (by linarith : 0 < θ x / mp)]
    linarith [aZeroMix_div_le hb.1 hb.2 (hnb x hx).1 (hnb x hx).2]
  have hcηb : ∀ x ∈ Ω, ‖cη x‖ ≤ 2 := fun x hx ↦ by
    have hb := hβΩ x hx
    have h1 := abs_cCoef_le_one hb.1 hb.2 (hnb x hx).1 (hnb x hx).2
    have h2 : etaMix (Real.log (θ x / (mp / 2))) ≤ 1 := by
      unfold etaMix; have := Real.exp_pos (-Real.log (θ x / (mp / 2))); linarith
    have h3 := etaMix_ge (ω := Real.log (θ x / (mp / 2))) (by
      rw [hω x hx]; exact Real.log_nonneg (by linarith))
    rw [abs_le] at h1
    rw [Real.norm_eq_abs, abs_le]
    simp only [hcη]
    constructor <;> linarith [h1.1, h1.2]
  -- integrability
  have hSθ : IntegrableOn (fun x ↦ (S x - θ x) ^ 2) Ω := by
    have hcpt : IsCompact (closure Ω) := hΩ.isBounded.isCompact_closure
    exact (((hSc.sub hθc).pow 2).integrableOn_compact hcpt).mono_set subset_closure
  have IgW : IntegrableOn gW Ω := by
    have := I2.sub hSθ
    refine this.congr_fun (fun x _ ↦ ?_) hΩm
    simp only [hgW, hW, Pi.sub_apply]; ring
  have hcηm : AEStronglyMeasurable cη (volume.restrict Ω) := by
    refine ContinuousOn.aestronglyMeasurable ?_ hΩm
    have hθc' : ContinuousOn θ Ω := hθc.mono subset_closure
    have hβc : ContinuousOn (fun x ↦ θ x / mp) Ω := hθc'.div_const mp
    refine ContinuousOn.sub ?_ (continuous_etaMix.comp_continuousOn
      ((hθc'.div_const (mp / 2)).log fun x hx ↦ (div_pos (hθΩ x hx) (by positivity)).ne'))
    unfold cCoef
    refine ContinuousOn.sub (ContinuousOn.sub continuousOn_const
      (continuousOn_const.div (continuousOn_const.mul hβc) fun x hx ↦ ?_)) ?_
    · have := (hβΩ x hx).1; positivity
    · exact ((continuousOn_const.mul hnc).mul (continuousOn_const.add (hβc.mul hnc))).div_const _
  have Iextra : IntegrableOn (fun x ↦ cη x * gW x) Ω :=
    Integrable.bdd_mul (c := 2) IgW hcηm
      ((ae_restrict_iff' hΩm).2 (Filter.Eventually.of_forall hcηb))
  have IB : IntegrableOn (fun x ↦ bcIntegrand (θ x) (S x / θ x - 1) d
      (cCoef (θ x / mp) (nf x)) (W x) (∇ θ x)) Ω :=
    (I1.add Iextra).congr_fun hbc.symm hΩm
  have hform : EqOn (fun x ↦ θ x ^ 2 * (S x / θ x - 1) ^ 2 + d * θ x * ‖W x‖ ^ 2)
      (fun x ↦ (S x - θ x) ^ 2 + d * θ x * ‖W x‖ ^ 2) Ω := fun x hx ↦ by
    have h0 := (hθΩ x hx).ne'
    simp only
    field_simp
  refine ⟨IB, I2.congr_fun hform.symm hΩm, ?_⟩
  rw [setIntegral_congr_fun hΩm hform]
  refine hineq.trans (setIntegral_mono_on I1 IB hΩm fun x hx ↦ ?_)
  change Bη x ≤ bcIntegrand (θ x) (S x / θ x - 1) d (cCoef (θ x / mp) (nf x)) (W x) (∇ θ x)
  rw [show bcIntegrand (θ x) (S x / θ x - 1) d (cCoef (θ x / mp) (nf x)) (W x) (∇ θ x) =
    Bη x + cη x * gW x from hbc hx]
  have hθ0 := (hθΩ x hx).le
  have : 0 ≤ cη x * gW x := mul_nonneg (hcη0 x hx)
    (mul_nonneg (mul_nonneg hd.le hθ0) (sq_nonneg _))
  linarith

end Dockery.Internal.MIX
