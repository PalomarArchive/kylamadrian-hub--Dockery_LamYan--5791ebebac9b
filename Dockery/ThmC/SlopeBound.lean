/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Order.IntermediateValue
public import Dockery.WellPosedness.Neumann.DivergenceAllDims
public import Dockery.Frozen.Defs.IsPositiveSteadyState
import ReactionDiffusionLib.ObliqueProblem.Internal.MaximumPrinciple.InteriorBall

/-!
# The slope bound in one space dimension (Lemma 3.5.1 of the joint paper)

"Let `d > 0` and `m ∈ L^∞(Ω)` with `m ≥ 0`, and let `θ > 0` solve `dθ'' + θ(m − θ) = 0` in `Ω`,
`θ' = 0` at both endpoints. Then at every `x ∈ Ω`, `d θ'(x)² ≤ (2/3)(θ(x)³ − θ♭³)`."

Proof as in the paper: on the monotone piece ending at `x` (`(a, x)` with `θ'(a) = 0` if
`θ'(x) > 0`, `(x, b)` with `θ'(b) = 0` if `θ'(x) < 0`) the function
`G = (d/2) θ'² − θ³/3` is monotone, since `G' = −m θ θ'` and `m ≥ 0`; so
`G(x) ≤ G(a) = −θ(a)³/3 ≤ −θ♭³/3`. We state it with any lower bound `c ≥ 0` of `θ` on `Ω̄` in
place of `θ♭ = min θ`.

## Main statements

* `Dockery.Internal.ThmC.slope_bound_real`: the statement on an open bounded interval of `ℝ`.
* `Dockery.Internal.ThmC.slope_bound_one`: the statement for a positive steady state on a
  one-dimensional `C^{2,α}` domain `Ω ⊆ ℝ¹`, `d ‖Dθ(x)‖² ≤ (2/3)(θ(x)³ − c³)`.

## References

* A. Yan and K.-Y. Lam, joint paper on the Dockery conjecture (manuscript,
  revised version of 21 December 2026), §3.5, Lemma 3.5.1.
-/

public section

namespace Dockery.Internal.ThmC

open Set Filter Topology TauCeti.PDE
open scoped NNReal

/-- An open set of `ℝ` bounded below has a boundary point below each of its points. -/
theorem exists_frontier_le {U : Set ℝ} (hUo : IsOpen U) (hb : BddBelow U) {x : ℝ}
    (hx : x ∈ U) : ∃ l ∈ frontier U, l ≤ x := by
  refine ⟨sInf U, ⟨csInf_mem_closure ⟨x, hx⟩ hb, ?_⟩, csInf_le hb hx⟩
  rw [hUo.interior_eq]
  intro hl
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hUo _ hl
  have hm : sInf U - ε / 2 ∈ U := hball (by
    rw [Metric.mem_ball, Real.dist_eq, show sInf U - ε / 2 - sInf U = -(ε / 2) by ring,
      abs_neg, abs_of_pos (half_pos hε)]
    linarith)
  have := csInf_le hb hm
  linarith

/-- An open set of `ℝ` bounded above has a boundary point above each of its points. -/
theorem exists_frontier_ge {U : Set ℝ} (hUo : IsOpen U) (hb : BddAbove U) {x : ℝ}
    (hx : x ∈ U) : ∃ r ∈ frontier U, x ≤ r := by
  refine ⟨sSup U, ⟨csSup_mem_closure ⟨x, hx⟩ hb, ?_⟩, le_csSup hb hx⟩
  rw [hUo.interior_eq]
  intro hl
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hUo _ hl
  have hm : sSup U + ε / 2 ∈ U := hball (by
    rw [Metric.mem_ball, Real.dist_eq, show sSup U + ε / 2 - sSup U = ε / 2 by ring,
      abs_of_pos (half_pos hε)]
    linarith)
  have := le_csSup hb hm
  linarith

/-- **The increasing piece ending at `x`.** On an open interval `U` of `ℝ`, let `p` be
continuous on `Ū` and zero on `∂U`, and let `G` be continuous on `Ū` with `G' ≤ 0` where
`p > 0`. If `p(x) > 0`, there is `a ∈ Ū` with `p(a) = 0` and `G(x) ≤ G(a)`. -/
theorem exists_le_of_pos {U : Set ℝ} (hUo : IsOpen U) (hUc : IsPreconnected U)
    (hb : BddBelow U) {p G G' : ℝ → ℝ} (hp : ContinuousOn p (closure U))
    (hfr : ∀ y ∈ frontier U, p y = 0) (hG : ContinuousOn G (closure U))
    (hGd : ∀ y ∈ U, HasDerivAt G (G' y) y) (hG' : ∀ y ∈ U, 0 < p y → G' y ≤ 0)
    {x : ℝ} (hx : x ∈ U) (hpx : 0 < p x) : ∃ a ∈ closure U, p a = 0 ∧ G x ≤ G a := by
  set A := closure U ∩ p ⁻¹' Iic 0 ∩ Iic x with hA
  have hAc : IsClosed A :=
    (hp.preimage_isClosed_of_isClosed isClosed_closure isClosed_Iic).inter isClosed_Iic
  obtain ⟨l, hl, hlx⟩ := exists_frontier_le hUo hb hx
  have hlA : l ∈ A := ⟨⟨frontier_subset_closure hl, by simp [hfr l hl]⟩, hlx⟩
  have hAb : BddAbove A := ⟨x, fun y hy ↦ hy.2⟩
  set a := sSup A with ha
  have haA : a ∈ A := hAc.csSup_mem ⟨l, hlA⟩ hAb
  have hax : a < x := by
    refine lt_of_le_of_ne haA.2 fun h ↦ ?_
    have h1 : p a ≤ 0 := haA.1.2
    rw [h] at h1
    linarith
  have hIcc : Icc a x ⊆ closure U :=
    hUc.closure.ordConnected.out haA.1.1 (subset_closure hx)
  have hpos : ∀ y ∈ Ioo a x, 0 < p y := fun y hy ↦ by
    by_contra h
    have hyA : y ∈ A := ⟨⟨hIcc (Ioo_subset_Icc_self hy), not_lt.1 h⟩, hy.2.le⟩
    have := le_csSup hAb hyA
    linarith [hy.1]
  have hU : ∀ y ∈ Ioo a x, y ∈ U := fun y hy ↦ by
    by_contra h
    have hfy : y ∈ frontier U := ⟨hIcc (Ioo_subset_Icc_self hy), by rwa [hUo.interior_eq]⟩
    have := hpos y hy
    rw [hfr y hfy] at this
    exact lt_irrefl _ this
  have hanti : AntitoneOn G (Icc a x) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a x) (hG.mono hIcc)
      (fun y hy ↦ by
        rw [interior_Icc] at hy ⊢
        exact (hGd y (hU y hy)).hasDerivWithinAt)
      (fun y hy ↦ by
        rw [interior_Icc] at hy
        exact hG' y (hU y hy) (hpos y hy))
  refine ⟨a, haA.1.1, le_antisymm haA.1.2 ?_,
    hanti ⟨le_rfl, hax.le⟩ ⟨hax.le, le_rfl⟩ hax.le⟩
  have hc : ContinuousWithinAt p (Ioo a x) a :=
    ((hp.mono hIcc).continuousWithinAt ⟨le_rfl, hax.le⟩).mono Ioo_subset_Icc_self
  have := left_nhdsWithin_Ioo_neBot hax
  exact ge_of_tendsto hc (eventually_nhdsWithin_of_forall fun y hy ↦ (hpos y hy).le)

/-- **The decreasing piece starting at `x`.** As `exists_le_of_pos`, for `p(x) < 0` and
`G' ≥ 0` where `p < 0`: there is `b ∈ Ū` with `p(b) = 0` and `G(x) ≤ G(b)`. -/
theorem exists_le_of_neg {U : Set ℝ} (hUo : IsOpen U) (hUc : IsPreconnected U)
    (hb : BddAbove U) {p G G' : ℝ → ℝ} (hp : ContinuousOn p (closure U))
    (hfr : ∀ y ∈ frontier U, p y = 0) (hG : ContinuousOn G (closure U))
    (hGd : ∀ y ∈ U, HasDerivAt G (G' y) y) (hG' : ∀ y ∈ U, p y < 0 → 0 ≤ G' y)
    {x : ℝ} (hx : x ∈ U) (hpx : p x < 0) : ∃ b ∈ closure U, p b = 0 ∧ G x ≤ G b := by
  set B := closure U ∩ p ⁻¹' Ici 0 ∩ Ici x with hB
  have hBc : IsClosed B :=
    (hp.preimage_isClosed_of_isClosed isClosed_closure isClosed_Ici).inter isClosed_Ici
  obtain ⟨r, hr, hxr⟩ := exists_frontier_ge hUo hb hx
  have hrB : r ∈ B := ⟨⟨frontier_subset_closure hr, by simp [hfr r hr]⟩, hxr⟩
  have hBb : BddBelow B := ⟨x, fun y hy ↦ hy.2⟩
  set b := sInf B with hbdef
  have hbB : b ∈ B := hBc.csInf_mem ⟨r, hrB⟩ hBb
  have hxb : x < b := by
    refine lt_of_le_of_ne hbB.2 fun h ↦ ?_
    have h1 : 0 ≤ p b := hbB.1.2
    rw [← h] at h1
    linarith
  have hIcc : Icc x b ⊆ closure U :=
    hUc.closure.ordConnected.out (subset_closure hx) hbB.1.1
  have hneg : ∀ y ∈ Ioo x b, p y < 0 := fun y hy ↦ by
    by_contra h
    have hyB : y ∈ B := ⟨⟨hIcc (Ioo_subset_Icc_self hy), not_lt.1 h⟩, hy.1.le⟩
    have := csInf_le hBb hyB
    linarith [hy.2]
  have hU : ∀ y ∈ Ioo x b, y ∈ U := fun y hy ↦ by
    by_contra h
    have hfy : y ∈ frontier U := ⟨hIcc (Ioo_subset_Icc_self hy), by rwa [hUo.interior_eq]⟩
    have := hneg y hy
    rw [hfr y hfy] at this
    exact lt_irrefl _ this
  have hmono : MonotoneOn G (Icc x b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc x b) (hG.mono hIcc)
      (fun y hy ↦ by
        rw [interior_Icc] at hy ⊢
        exact (hGd y (hU y hy)).hasDerivWithinAt)
      (fun y hy ↦ by
        rw [interior_Icc] at hy
        exact hG' y (hU y hy) (hneg y hy))
  refine ⟨b, hbB.1.1, le_antisymm ?_ hbB.1.2,
    hmono ⟨le_rfl, hxb.le⟩ ⟨hxb.le, le_rfl⟩ hxb.le⟩
  have hc : ContinuousWithinAt p (Ioo x b) b :=
    ((hp.mono hIcc).continuousWithinAt ⟨hxb.le, le_rfl⟩).mono Ioo_subset_Icc_self
  have := right_nhdsWithin_Ioo_neBot hxb
  exact le_of_tendsto hc (eventually_nhdsWithin_of_forall fun y hy ↦ (hneg y hy).le)

/-- **Lemma 3.5.1 on an interval of `ℝ`.** Let `U ⊆ ℝ` be open, bounded and connected,
`f, p` continuous on `Ū` with `f' = p`, `p' = q` and `d q = f (f − m)` in `U`, `m ≥ 0` and
`f > 0` in `U`, `p = 0` on `∂U`, and `0 ≤ c ≤ f` on `Ū`. Then
`d p(x)² ≤ (2/3)(f(x)³ − c³)` for `x ∈ U`. -/
theorem slope_bound_real {U : Set ℝ} (hUo : IsOpen U) (hUc : IsPreconnected U)
    (hUb : Bornology.IsBounded U) {f p q m : ℝ → ℝ} {d c : ℝ}
    (hfc : ContinuousOn f (closure U)) (hpc : ContinuousOn p (closure U))
    (hfr : ∀ y ∈ frontier U, p y = 0) (hf : ∀ y ∈ U, HasDerivAt f (p y) y)
    (hp : ∀ y ∈ U, HasDerivAt p (q y) y) (heq : ∀ y ∈ U, d * q y = f y * (f y - m y))
    (hm : ∀ y ∈ U, 0 ≤ m y) (hfpos : ∀ y ∈ U, 0 < f y) (hc0 : 0 ≤ c)
    (hc : ∀ y ∈ closure U, c ≤ f y) {x : ℝ} (hx : x ∈ U) :
    d * p x ^ 2 ≤ 2 / 3 * (f x ^ 3 - c ^ 3) := by
  set G : ℝ → ℝ := fun y ↦ d / 2 * (p y * p y) - f y * f y * f y / 3 with hGdef
  set G' : ℝ → ℝ := fun y ↦ d / 2 * (q y * p y + p y * q y) -
    ((p y * f y + f y * p y) * f y + f y * f y * p y) / 3 with hG'def
  have hGd : ∀ y ∈ U, HasDerivAt G (G' y) y := fun y hy ↦
    ((((hp y hy).mul (hp y hy)).const_mul (d / 2))).sub
      ((((hf y hy).mul (hf y hy)).mul (hf y hy)).div_const 3)
  have hG'eq : ∀ y ∈ U, G' y = -(m y * f y * p y) := fun y hy ↦ by
    simp only [hG'def]
    linear_combination p y * heq y hy
  have hGc : ContinuousOn G (closure U) :=
    (continuousOn_const.mul (hpc.mul hpc)).sub (((hfc.mul hfc).mul hfc).div_const 3)
  have hcx : c ^ 3 ≤ f x ^ 3 := pow_le_pow_left₀ hc0 (hc x (subset_closure hx)) 3
  have key : ∀ a ∈ closure U, p a = 0 → G x ≤ G a → d * p x ^ 2 ≤ 2 / 3 * (f x ^ 3 - c ^ 3) :=
    fun a ha hpa hle ↦ by
      have hca : c ^ 3 ≤ f a ^ 3 := pow_le_pow_left₀ hc0 (hc a ha) 3
      simp only [hGdef, hpa] at hle
      nlinarith
  rcases lt_trichotomy (p x) 0 with h | h | h
  · obtain ⟨b, hb, hpb, hle⟩ := exists_le_of_neg hUo hUc hUb.bddAbove hpc hfr hGc hGd
      (fun y hy hpy ↦ by
        rw [hG'eq y hy]
        have := mul_nonneg (hm y hy) (hfpos y hy).le
        nlinarith) hx h
    exact key b hb hpb hle
  · rw [h]
    nlinarith
  · obtain ⟨a, ha, hpa, hle⟩ := exists_le_of_pos hUo hUc hUb.bddBelow hpc hfr hGc hGd
      (fun y hy hpy ↦ by
        rw [hG'eq y hy]
        have := mul_nonneg (hm y hy) (hfpos y hy).le
        nlinarith) hx h
    exact key a ha hpa hle

/-- `ℝ¹`. -/
local notation "E₁" => EuclideanSpace ℝ (Fin 1)

/-- In `ℝ¹`, the norm of a linear form `D` is `|D e₁|`, `e₁ = (1)`. -/
theorem norm_eq_abs_apply_line (D : E₁ →L[ℝ] ℝ) : ‖D‖ = |D (N1.lineEquiv 1)| := by
  have hv : ∀ v : E₁, v = v 0 • N1.lineEquiv 1 := fun v ↦ by
    ext j
    rw [Subsingleton.elim j 0]
    simp [N1.lineEquiv_apply]
  have hn : ∀ v : E₁, ‖v‖ = |v 0| := fun v ↦ by
    rw [EuclideanSpace.norm_eq]
    simp [Real.sqrt_sq_eq_abs]
  refine le_antisymm (D.opNorm_le_bound (abs_nonneg _) fun v ↦ ?_) ?_
  · conv_lhs => rw [hv v]
    rw [map_smul, smul_eq_mul, Real.norm_eq_abs, abs_mul, hn v, mul_comm]
  · have h := D.le_opNorm (N1.lineEquiv 1)
    rw [Real.norm_eq_abs, hn, N1.lineEquiv_apply, abs_one, mul_one] at h
    exact h

/-- **Neumann condition in `ℝ¹`.** At a boundary point of a one-dimensional `C^{2,α}` domain,
a linear form vanishing on the inward normal vanishes (as
`Dockery.Internal.N1D.eq_zero_of_apply_inwardUnitNormal_one`). -/
theorem eq_zero_of_apply_inwardUnitNormal {hn : 0 < 1} {α : ℝ≥0} {Ω : Set E₁}
    (hΩ : IsC2AlphaDomain hn Ω α) {e : E₁} (he : e ∈ frontier Ω) {D : E₁ →L[ℝ] ℝ}
    (hD : D (inwardUnitNormal Ω e) = 0) : D = 0 := by
  have hν := (ReactionDiffusionLib.ObliqueProblem.exists_ball_subset_of_isC2AlphaDomain
    hΩ he).1
  have hν0 : inwardUnitNormal Ω e 0 ≠ 0 := by
    intro h
    have : inwardUnitNormal Ω e = 0 := by
      ext j
      rw [Subsingleton.elim j 0, h]
      rfl
    rw [this, norm_zero] at hν
    exact zero_ne_one hν
  ext1 v
  have hv : v = (v 0 / inwardUnitNormal Ω e 0) • inwardUnitNormal Ω e := by
    ext j
    rw [Subsingleton.elim j 0, PiLp.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hν0]
  rw [hv, map_smul, hD, smul_zero, zero_apply]

/-- **Lemma 3.5.1** (joint paper, §3.5), for a positive steady state on a one-dimensional
`C^{2,α}` domain: if `m ≥ 0` in `Ω` and `0 ≤ c ≤ θ` on `Ω̄`, then
`d ‖Dθ(x)‖² ≤ (2/3)(θ(x)³ − c³)` for `x ∈ Ω`. -/
theorem slope_bound_one {hn : 0 < 1} {α : ℝ≥0} {Ω : Set E₁} (hΩ : IsC2AlphaDomain hn Ω α)
    (hΩc : IsPreconnected Ω) {m θ : E₁ → ℝ} {d : ℝ}
    (hθ : Dockery.IsPositiveSteadyState Ω m d θ) (hm : ∀ x ∈ Ω, 0 ≤ m x) {c : ℝ}
    (hc0 : 0 ≤ c) (hc : ∀ x ∈ closure Ω, c ≤ θ x) {x : E₁} (hx : x ∈ Ω) :
    d * ‖fderiv ℝ θ x‖ ^ 2 ≤ 2 / 3 * (θ x ^ 3 - c ^ 3) := by
  obtain ⟨⟨hC2, hθc, Dθ, hDθc, hDθeq, hpde, hbc⟩, hθpos⟩ := hθ
  have hΩo : IsOpen Ω := hΩ.isOpen
  set L := N1.lineEquiv with hL
  set U := L ⁻¹' Ω with hU
  have hcl : closure U = L ⁻¹' closure Ω := (L.toHomeomorph.preimage_closure Ω).symm
  have hfr : frontier U = L ⁻¹' frontier Ω := (L.toHomeomorph.preimage_frontier Ω).symm
  have hUo : IsOpen U := hΩo.preimage L.continuous
  have hUc : IsPreconnected U := by
    rw [hU, ← L.image_symm_eq_preimage]
    exact hΩc.image _ L.symm.continuous.continuousOn
  have hUb : Bornology.IsBounded U :=
    ((L.toHomeomorph.isCompact_preimage).2 hΩ.isCompact_closure).isBounded.subset
      (preimage_mono subset_closure)
  set e : E₁ := L 1 with he
  have he1 : e = EuclideanSpace.single 0 1 := by
    ext j
    rw [Subsingleton.elim j 0]
    simp [he, hL, N1.lineEquiv_apply]
  have hθd : ∀ z ∈ Ω, HasFDerivAt θ (fderiv ℝ θ z) z := fun z hz ↦
    ((hC2.differentiableOn (by norm_num) z hz).differentiableAt (hΩo.mem_nhds hz)).hasFDerivAt
  have hD2 : ∀ z ∈ Ω, HasFDerivAt (fderiv ℝ θ) (fderiv ℝ (fderiv ℝ θ) z) z := fun z hz ↦
    (((hC2.fderiv_of_isOpen hΩo (m := 1) (by norm_num)).differentiableOn one_ne_zero z
      hz).differentiableAt (hΩo.mem_nhds hz)).hasFDerivAt
  have hLd : ∀ y : ℝ, HasDerivAt (fun t ↦ L t) e y := fun y ↦
    (L : ℝ →L[ℝ] E₁).hasDerivAt
  have key := slope_bound_real (f := fun y ↦ θ (L y)) (p := fun y ↦ Dθ (L y) e)
    (q := fun y ↦ fderiv ℝ (fderiv ℝ θ) (L y) e e) (m := fun y ↦ m (L y)) (d := d) (c := c)
    hUo hUc hUb ?_ ?_ ?_ ?_ ?_ ?_ (fun y hy ↦ hm _ hy)
    (fun y hy ↦ hθpos _ (subset_closure hy)) hc0 ?_ (x := L.symm x) (by simpa [hU] using hx)
  · simp only [L.apply_symm_apply] at key
    rw [← hDθeq hx, norm_eq_abs_apply_line, sq_abs]
    exact key
  · rw [hcl]
    exact hθc.comp L.continuous.continuousOn fun y hy ↦ hy
  · rw [hcl]
    exact (hDθc.comp L.continuous.continuousOn fun y hy ↦ hy).clm_apply continuousOn_const
  · intro y hy
    rw [hfr] at hy
    have h := hbc (L y) hy
    simp only [map_neg, zero_mul, add_zero, neg_eq_zero] at h
    simp [eq_zero_of_apply_inwardUnitNormal hΩ hy h]
  · intro y hy
    have h := (hθd _ hy).comp_hasDerivAt y (hLd y)
    rw [hDθeq hy]
    exact h
  · intro y hy
    have h := ((hD2 _ hy).comp_hasDerivAt y (hLd y)).clm_apply (hasDerivAt_const y e)
    simp only [Function.comp_apply, map_zero, add_zero] at h
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [hUo.mem_nhds hy] with z hz
    rw [hDθeq hz]
  · intro y hy
    have h := hpde (L y) hy
    rw [nonDivergenceOp_apply] at h
    simp only [Fin.sum_univ_one, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one, map_zero, add_zero, zero_mul] at h
    rw [he1]
    linarith
  · intro y hy
    rw [hcl] at hy
    exact hc _ hy

end Dockery.Internal.ThmC
