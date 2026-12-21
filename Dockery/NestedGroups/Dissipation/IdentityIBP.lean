/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.DensityEstimate.IntegratedBasics
public import Dockery.NestedGroups.Entropy.Derivative

/-!
# The integrations by parts in the proof of the dissipation identity

Joint paper, Appendix A. At a fixed positive time, substitute the equation
`∂ₜuⱼ = dⱼΔuⱼ + (m − S)uⱼ` in the time derivative of the nested-group functional. The common
reaction contributes `ξ(S − m) = ξ² + (S/θ − 1) d Δθ` (`ξ = S − θ`, using `∑ᵢ fᵢ = θ`); each
Laplacian is integrated by parts using the Neumann condition: `∫ dⱼ Δuⱼ = 0`,
`∫ (fᵢwⱼ/Uᵢ) Δuⱼ = −∫ ∇(fᵢwⱼ/Uᵢ) · ∇uⱼ` and `∫ (S/θ − 1) d Δθ = −d ∫ ∇(S/θ) · ∇θ`.
Here weights `w` and coefficients `f` are arbitrary (`C¹` in `Ω`, continuous on `Ω̄`, with
bounded derivatives, `∑ᵢ fᵢ = θ`); `n ≥ 2` (Green's formula on a `C^{2,α}` domain).

## Main statements

* `Dockery.Internal.KEY.hasFDerivAt_ratio`: the derivative of `f w / U`.
* `Dockery.Internal.KEY.entropyRate_eq_lap`: the entropy rate after substituting the equation.
* `Dockery.Internal.KEY.neg_integral_entropyRate_eq`:
  `−ℰ' = ∫_Ω (ξ² − d D(S/θ − 1)(∇θ) − ∑ᵢ ∑_{j ≤ i} dⱼ D(fᵢwⱼ/Uᵢ)(∇uⱼ))`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, Appendix A,
  (A.2)–(A.4).
-/

public section

namespace Dockery.Internal.KEY

open Set MeasureTheory TauCeti.PDE InnerProductSpace Dockery.Proof
open scoped NNReal RealInnerProductSpace Laplacian Gradient

/-- Finite sums of bounded continuous functions are bounded continuous. -/
theorem BCOn.finset_sum {X F ι : Type*} [TopologicalSpace X] [NormedAddCommGroup F]
    (s : Finset ι) {S : Set X} {f : ι → X → F} (hf : ∀ i ∈ s, BCOn S (f i)) :
    BCOn S (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using BCOn.const S (0 : F)
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

variable {n N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- The derivative of `f w / U`: `U⁻¹ (w Df + f Dw) − (f w / U²) DU`. -/
theorem hasFDerivAt_ratio {f w U : E → ℝ} {f' w' U' : E →L[ℝ] ℝ} {x : E}
    (hf : HasFDerivAt f f' x) (hw : HasFDerivAt w w' x) (hU : HasFDerivAt U U' x)
    (hUx : U x ≠ 0) :
    HasFDerivAt (fun y ↦ f y * w y / U y)
      ((U x)⁻¹ • (w x • f' + f x • w') - (f x * w x / U x ^ 2) • U') x := by
  have h := (hf.fun_mul hw).fun_mul ((hasDerivAt_inv hUx).comp_hasFDerivAt x hU)
  have he : (fun y ↦ f y * w y / U y) = fun y ↦ f y * w y * (fun z ↦ z⁻¹) (U y) :=
    funext fun y ↦ by simp [div_eq_mul_inv]
  rw [he]
  refine h.congr_fderiv ?_
  ext v
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, Function.comp_apply]
  field_simp
  ring

/-- **The entropy rate after substituting the equation** (joint paper (A.2)): if
`vtⱼ = dⱼ Lⱼ + (m − S) vⱼ`, `Uᵢ ≠ 0` and `∑ᵢ fᵢ = θ`, then the rate is
`∑ⱼ dⱼLⱼ + (m − S)(S − θ) − ∑ᵢ ∑_{j ≤ i} dⱼ (fᵢwⱼ/Uᵢ) Lⱼ`. -/
theorem entropyRate_eq_lap {w f v vt : Fin N → E → ℝ} {x : E} {d L : Fin N → ℝ} {mx θx : ℝ}
    (hvt : ∀ j, vt j x = d j * L j + (mx - ∑ k, v k x) * v j x)
    (hU : ∀ i, cumMassFn w v i x ≠ 0) (hfsum : ∑ i, f i x = θx) :
    entropyRate w f v vt x = ∑ j, d j * L j + (mx - ∑ k, v k x) * (∑ k, v k x - θx) -
      ∑ i, ∑ j ∈ Finset.Iic i, d j * (f i x * w j x / cumMassFn w v i x * L j) := by
  unfold entropyRate
  have h1 : ∑ j, vt j x = ∑ j, d j * L j + (mx - ∑ k, v k x) * ∑ k, v k x := by
    simp only [hvt, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h2 : ∀ i, f i x * (cumMassFn w vt i x / cumMassFn w v i x) =
      ∑ j ∈ Finset.Iic i, d j * (f i x * w j x / cumMassFn w v i x * L j) +
        (mx - ∑ k, v k x) * f i x := by
    intro i
    have e : cumMassFn w vt i x = ∑ j ∈ Finset.Iic i, w j x * (d j * L j) +
        (mx - ∑ k, v k x) * cumMassFn w v i x := by
      unfold cumMassFn
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hvt]; ring
    have e2 : ∑ j ∈ Finset.Iic i, d j * (f i x * w j x / cumMassFn w v i x * L j) =
        f i x * ((∑ j ∈ Finset.Iic i, w j x * (d j * L j)) / cumMassFn w v i x) := by
      rw [Finset.sum_div, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [e2, e]
    have := hU i
    field_simp
  rw [h1, Finset.sum_congr rfl fun i _ ↦ h2 i, Finset.sum_add_distrib, ← Finset.mul_sum, hfsum]
  ring

/-- **The integrations by parts of the dissipation identity** (`n ≥ 2`). At a fixed time: densities
`vⱼ > 0`, `C²` in `Ω`, continuous on `Ω̄`, with gradient extensions `Dvⱼ` continuous on `Ω̄`
satisfying the Neumann condition; `vtⱼ` continuous on `Ω̄` with `vtⱼ = dⱼΔvⱼ + (m − S)vⱼ` in `Ω`;
weights `wⱼ > 0` and coefficients `fᵢ` that are `C¹` in `Ω`, continuous on `Ω̄`, with bounded
derivatives, and `∑ᵢ fᵢ = θ`. Then
`−∫ rate = ∫_Ω ((S − θ)² − d D(S/θ − 1)(∇θ) − ∑ᵢ ∑_{j ≤ i} dⱼ D(fᵢwⱼ/Uᵢ)(∇vⱼ))`, and the right-hand
integrand is integrable. -/
theorem neg_integral_entropyRate_eq {hn : 0 < n} (hn2 : 2 ≤ n) {α : ℝ≥0} (hα₀ : 0 < α)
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
    obtain ⟨h1, h2, h3⟩ := integral_mul_laplacian_eq_neg_inner hn2 hα₀ hα₁ hΩ (hv2 j) (hDvc j)
      (hDveq j) (hDvb j) (hBΔ j) (hg1 i j) (hgc i j) hC
    simp only [inner_gradient_left] at h2 h3
    exact ⟨h1.add h2, by rw [integral_add h1 h2, h3]; ring⟩
  -- (T2) `∫ Δvⱼ = 0`
  have T2 : ∀ j, IntegrableOn (fun x ↦ Δ (v j) x) Ω ∧ ∫ x in Ω, Δ (v j) x = 0 := by
    intro j
    obtain ⟨h1, -, h3⟩ := integral_mul_laplacian_eq_neg_inner (g := fun _ ↦ (1 : ℝ)) hn2 hα₀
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
  obtain ⟨T1i, T1z⟩ := integral_green_steadyState hn2 hα₀ hα₁ hΩ hd₀ hθ hmc hG1 hGc hCG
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

end Dockery.Internal.KEY
