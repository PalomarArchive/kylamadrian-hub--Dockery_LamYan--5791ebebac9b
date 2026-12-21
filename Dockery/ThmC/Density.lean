/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.NestedGroups.Dissipation.AllDims
public import Dockery.ThmC.SlopeBound

/-!
# The density estimate in one space dimension (Lemma 3.5.2 of the joint paper)

"Assume (H) with `Ω ⊂ ℝ` a bounded open interval and `m ≥ 0`, and let `d = d₁`. Let `η` be a
constant with `η > (1/6)(1 − e^{−3Θ})` […]. Then for every `S ∈ C¹(Ω)`, `S > 0`, at every point
of `Ω`, `(S − θ)² + dηθW² − d(S − θ)hW ≥ c₁((S − θ)² + dθW²)`."

We prove the pointwise bound with the (non-optimal) constant `1/2` on the first term, which is
all that the proof of Theorem C uses: with `k² = d|h|²/θ ≤ (2/3)(1 − e^{−3Θ}) ≤ 2η`
(Lemma 3.5.1, `Θ ≤ 0.56`, `η ≥ 0.282`),
`d|X||h||W| ≤ (k²/(4η)) X² + ηdθ|W|² ≤ X²/2 + ηdθ|W|²`. The integrated form
`densityEstimate_integrated_one` is the form consumed by the dissipation inequality of
Theorem C.

## Main statements

* `Dockery.Internal.ThmC.exp_056_lt`: `e^{0.56} < 9/5`.
* `Dockery.Internal.ThmC.slope_sq_le`: `d ‖Dθ‖² ≤ 2ηθ³` for the normalized `θ`.
* `Dockery.Internal.ThmC.densityEstimate_integrated_one`.

## References

* A. Yan and K.-Y. Lam, joint paper on the Dockery conjecture (manuscript,
  revised version of 21 December 2026), §3.5, Lemmas 3.5.1 and 3.5.2 and the proof of Theorem C.
-/

public section

namespace Dockery.Internal.ThmC

open Set MeasureTheory TauCeti.PDE InnerProductSpace
open scoped NNReal RealInnerProductSpace Gradient
open Dockery.Internal.KEY

/-- `e^{0.56} < 9/5`, from `e^{0.07} < 1/(1 − 0.07)`. -/
theorem exp_056_lt : Real.exp 0.56 < 9 / 5 := by
  have h1 := Real.exp_bound_div_one_sub_of_interval' (x := 0.07) (by norm_num) (by norm_num)
  have h0 : (0.56 : ℝ) = (8 : ℕ) * 0.07 := by norm_num
  rw [h0, Real.exp_nat_mul]
  calc Real.exp 0.07 ^ 8 < (1 / (1 - 0.07)) ^ 8 := by
        gcongr
    _ < 9 / 5 := by norm_num

/-- **The slope bound for the normalized profile** (`n = 1`, `m ≥ 0`,
`20/33 ≤ θ ≤ e^{0.56}·20/33`, `η ≥ 0.282`): `d ‖Dθ(x)‖² ≤ 2ηθ(x)³`, i.e. `k² = d|h|²/θ ≤ 2η`. -/
theorem slope_sq_le {hn : 0 < 1} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin 1))}
    (hΩ : IsC2AlphaDomain hn Ω α) (hΩc : IsConnected Ω) {m θ : EuclideanSpace ℝ (Fin 1) → ℝ}
    {d : ℝ} (hθ : Dockery.IsPositiveSteadyState Ω m d θ)
    (hm0 : ∀ x ∈ closure Ω, 0 ≤ m x)
    (hnorm : ∀ x ∈ closure Ω, 20 / 33 ≤ θ x ∧ θ x ≤ Real.exp 0.56 * (20 / 33)) {η : ℝ}
    (hη : 0.282 ≤ η) {x : EuclideanSpace ℝ (Fin 1)} (hx : x ∈ Ω) :
    d * ‖fderiv ℝ θ x‖ ^ 2 ≤ 2 * η * θ x ^ 3 := by
  have hxc : x ∈ closure Ω := subset_closure hx
  have h1 := slope_bound_one hΩ hΩc.isPreconnected hθ (fun y hy ↦ hm0 y (subset_closure hy))
    (c := 20 / 33) (by norm_num) (fun y hy ↦ (hnorm y hy).1) hx
  obtain ⟨hlo, hhi⟩ := hnorm x hxc
  have he := exp_056_lt
  have hθ9 : θ x ≤ 9 / 5 * (20 / 33) := hhi.trans (by nlinarith)
  have hθ0 : 0 ≤ θ x := le_trans (by norm_num) hlo
  have h3 : θ x ^ 3 ≤ (9 / 5 * (20 / 33)) ^ 3 := pow_le_pow_left₀ hθ0 hθ9 3
  have hη' : 0.564 * θ x ^ 3 ≤ 2 * η * θ x ^ 3 := by
    have := pow_nonneg hθ0 3
    nlinarith
  refine h1.trans (le_trans ?_ hη')
  norm_num at h3 ⊢
  linarith

/-- **The pointwise bound of Lemma 3.5.2** with constant `1/2` on `X²`: if `0 < d`, `0 < θ`,
`0 < η` and `d ‖h‖² ≤ 2ηθ`, then
`X²/2 ≤ X² + d(ηθ‖W‖² − X⟪h, W⟫)`. -/
theorem half_sq_le_quadForm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {d θ η X : ℝ} {h W : E} (hd : 0 < d) (hθ : 0 < θ) (hη : 0 < η)
    (hk : d * ‖h‖ ^ 2 ≤ 2 * η * θ) :
    X ^ 2 / 2 ≤ X ^ 2 + d * (η * θ * ‖W‖ ^ 2 - X * ⟪h, W⟫) := by
  have hi : X * ⟪h, W⟫ ≤ |X| * (‖h‖ * ‖W‖) := by
    calc X * ⟪h, W⟫ ≤ |X * ⟪h, W⟫| := le_abs_self _
      _ = |X| * |⟪h, W⟫| := abs_mul _ _
      _ ≤ |X| * (‖h‖ * ‖W‖) := by
          gcongr
          exact abs_real_inner_le_norm h W
  set u := |X|
  set v := ‖h‖
  set w := ‖W‖
  have hu2 : u ^ 2 = X ^ 2 := sq_abs X
  -- `2ηθ (u²/2 + dηθ w² − d u v w) ≥ (d/2)(vu − 2ηθw)² ≥ 0`
  have hsq : 0 ≤ d * (v * u - 2 * η * θ * w) ^ 2 := mul_nonneg hd.le (sq_nonneg _)
  have hku : d * v ^ 2 * u ^ 2 ≤ 2 * η * θ * u ^ 2 :=
    mul_le_mul_of_nonneg_right hk (sq_nonneg u)
  have hpos : 0 < 2 * η * θ := by positivity
  have key : 0 ≤ 2 * η * θ * (u ^ 2 / 2 + d * η * θ * w ^ 2 - d * (u * (v * w))) := by
    nlinarith
  have key' : 0 ≤ u ^ 2 / 2 + d * η * θ * w ^ 2 - d * (u * (v * w)) :=
    (mul_nonneg_iff_of_pos_left hpos).1 key
  have hdi : d * (X * ⟪h, W⟫) ≤ d * (u * (v * w)) := mul_le_mul_of_nonneg_left hi hd.le
  nlinarith

/-- **Lemma 3.5.2, in the form used for Theorem C** (`n = 1`, `m ≥ 0` on `Ω̄`), integrated over
`Ω`, for any reserve `η ≥ 0.282`, with `c₁ = 1/2`. -/
theorem densityEstimate_integrated_one {n : ℕ} {hn : 0 < n} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2AlphaDomain hn Ω α) (hΩc : IsConnected Ω)
    {m : EuclideanSpace ℝ (Fin n) → ℝ} {d : ℝ} (hd : 0 < d)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθ : Dockery.IsPositiveSteadyState Ω m d θ)
    (hnorm : ∀ x ∈ closure Ω, 20 / 33 ≤ θ x ∧ θ x ≤ Real.exp 0.56 * (20 / 33))
    (hn₁ : n = 1) (hm0 : ∀ x ∈ closure Ω, 0 ≤ m x) {η : ℝ} (hη : 0.282 ≤ η) :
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
  subst hn₁
  have hΩo : IsOpen Ω := hΩ.isOpen
  have hΩb : Bornology.IsBounded Ω := hΩ.isBounded
  have hcpt : IsCompact (closure Ω) := hΩb.isCompact_closure
  obtain ⟨⟨hC2, hθc, Dθ, hDθc, hDθeq, -, -⟩, hθpos⟩ := id hθ
  have hηpos : 0 < η := lt_of_lt_of_le (by norm_num) hη
  refine ⟨1 / 2, by norm_num, fun S hS hSc hSpos hDS ↦ ?_⟩
  obtain ⟨B, hB⟩ := hDS
  -- bounds on `Ω`
  have bS : BCOn Ω S := (BCOn.of_compact hcpt hSc).mono subset_closure
  have bθ : BCOn Ω θ := (BCOn.of_compact hcpt hθc).mono subset_closure
  have hSne : ∀ x ∈ closure Ω, S x ≠ 0 := fun x hx ↦ (hSpos x hx).ne'
  have bSinv : BCOn Ω (fun x ↦ (S x)⁻¹) :=
    (BCOn.of_compact hcpt (hSc.inv₀ hSne)).mono subset_closure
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
  set W := fun x ↦ (S x)⁻¹ • ∇ S x - (θ x)⁻¹ • ∇ θ x with hWdef
  have bW : BCOn Ω W := (bSinv.smul bgS).sub (bθinv.smul bgθ)
  set tgt := fun x ↦ (S x - θ x) ^ 2 + d * (η * θ x *
      ‖(S x)⁻¹ • gradient S x - (θ x)⁻¹ • gradient θ x‖ ^ 2 -
      (S x - θ x) * inner ℝ ((θ x)⁻¹ • gradient θ x)
        ((S x)⁻¹ • gradient S x - (θ x)⁻¹ • gradient θ x)) with htgt
  have bsq : BCOn Ω (fun x ↦ (S x - θ x) ^ 2) := (bS.sub bθ).pow 2
  have btgt : BCOn Ω tgt := bsq.add ((BCOn.const Ω d).mul
    ((((BCOn.const Ω η).mul bθ).mul (bW.norm.pow 2)).sub
      ((bS.sub bθ).mul ((bθinv.smul bgθ).inner bW))))
  have hInt : IntegrableOn tgt Ω := btgt.integrableOn hΩo hΩb
  have hsqI : IntegrableOn (fun x ↦ (S x - θ x) ^ 2) Ω := bsq.integrableOn hΩo hΩb
  refine ⟨hInt, ?_⟩
  rw [← integral_const_mul]
  refine setIntegral_mono_on (hsqI.const_mul _) hInt hΩo.measurableSet fun x hx ↦ ?_
  have hθx : 0 < θ x := hθpos x (subset_closure hx)
  have hk := slope_sq_le hΩ hΩc hθ hm0 hnorm hη hx
  have hk' : d * ‖(θ x)⁻¹ • ∇ θ x‖ ^ 2 ≤ 2 * η * θ x := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hθx.le, gradient,
      LinearIsometryEquiv.norm_map, mul_pow, ← mul_assoc, mul_comm d, mul_assoc, inv_pow]
    rw [inv_mul_le_iff₀ (by positivity)]
    nlinarith
  have := half_sq_le_quadForm (X := S x - θ x) (W := W x) hd hθx hηpos hk'
  simp only [hWdef] at this ⊢
  linarith

end Dockery.Internal.ThmC
