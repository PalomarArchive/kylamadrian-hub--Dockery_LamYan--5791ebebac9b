/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Convergence.LimitCont
public import Dockery.Convergence.LimitUC
public import Dockery.Convergence.LaSalleLimitEntropy
public import Dockery.Convergence.LaSalleBasics
public import Dockery.Frozen.Inputs.InputA3

/-!
# The limit argument of the rate-ratio criterion

Along any limit of time translates `S = θ`, so `U(s) ≥ e^{−qs}` there, and one may pass to the
limit in `Y_s = −∇M` on bounded `s`-intervals and in `B`. The time integrability of the
dissipation then gives `∇M = 0` and `B = 0` on the limiting trajectory, so `∇n = 0` and
`nh = 0`; as `Ω` is connected and `h` does not vanish identically, `n = 0`. Since
`n = ∑ᵢ kᵢuᵢ/S` with `kᵢ > 0` for `i > 1`, only the slowest species survives.

No strong maximum principle is used. The dissipation enters through an entropy `ℋ ≥ 0` with
`K ∫_Ω D ≤ −ℋ'` and `(S − θ)² + phiTwo ≤ D` (`DissipationBound`, `LimitCont`).

## Main statements

* `Dockery.Proof.limit_vanishing`: identification of a limit state with `phiTwo = 0`.
* `Dockery.Proof.exclusionLimit_two`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §1, (S).
-/

public section

namespace Dockery.Proof

open Set Finset Filter Topology MeasureTheory InnerProductSpace TauCeti.PDE
  ReactionDiffusionLib.LamLou Dockery.Internal.ALG2 Dockery.Internal.ALG7
open scoped NNReal Gradient Laplacian RealInnerProductSpace

/-- A continuous nonnegative function with `∫₀¹ f = 0` vanishes at `0`. -/
theorem eq_zero_at_zero_of_intervalIntegral {f : ℝ → ℝ} (hf : Continuous f)
    (hf0 : ∀ s, 0 ≤ f s) (hI : ∫ s in (0 : ℝ)..1, f s = 0) : f 0 = 0 := by
  by_contra hne
  have hpos : 0 < f 0 := lt_of_le_of_ne (hf0 0) (Ne.symm hne)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    (hf.continuousAt.eventually (lt_mem_nhds hpos))
  set e : ℝ := min ε 1 / 2 with he
  have he0 : 0 < e := by positivity
  have he1 : e ≤ 1 := by simp only [he]; linarith [min_le_right ε 1]
  have heε : e < ε := by simp only [he]; linarith [min_le_left ε 1]
  have h1 : 0 < ∫ s in (0 : ℝ)..e, f s :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (hf.intervalIntegrable _ _)
      (fun s hs ↦ hball (by rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]; linarith [hs.2]))
      he0
  have h2 : (∫ s in (0 : ℝ)..e, f s) ≤ ∫ s in (0 : ℝ)..1, f s :=
    intervalIntegral.integral_mono_interval le_rfl he0.le he1 (ae_of_all _ hf0)
      (hf.intervalIntegrable _ _)
  linarith

variable {n N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Identification of a limit state**. If `w ≥ 0`, `∑ wᵢ = θ` on the connected open
`Ω`, `∇θ(x₀) ≠ 0`, and `phiTwo = 0` at every point of `Ω`, then `wᵢ = 0` on `Ω` for `i ≠ i₀`. -/
theorem limit_vanishing {k : Fin N → ℝ} {κ : ℝ} {i₀ : Fin N} (hk : RateData k κ i₀) {mp : ℝ}
    (hmp : 0 < mp) {Ω : Set E} (hΩo : IsOpen Ω) (hΩc : IsPreconnected Ω) {θ : E → ℝ}
    (hθpos : ∀ x ∈ Ω, 0 < θ x) (hθd : ∀ x ∈ Ω, DifferentiableAt ℝ θ x) {x₀ : E}
    (hx₀ : x₀ ∈ Ω) (hDx₀ : fderiv ℝ θ x₀ ≠ 0) {w : Fin N → E → ℝ}
    (hwd : ∀ i, ∀ x ∈ Ω, DifferentiableAt ℝ (w i) x) (hw0 : ∀ i, ∀ x ∈ Ω, 0 ≤ w i x)
    (hS : ∀ x ∈ Ω, ∑ j, w j x = θ x)
    (hΦ : ∀ x ∈ Ω, phiTwo k mp (θ x, ∇ θ x, fun i ↦ w i x, fun i ↦ ∇ (w i) x) = 0) :
    ∀ i, i ≠ i₀ → ∀ x ∈ Ω, w i x = 0 := by
  classical
  set p : E → ℝ × E × (Fin N → ℝ) × (Fin N → E) :=
    fun x ↦ (θ x, ∇ θ x, fun i ↦ w i x, fun i ↦ ∇ (w i) x) with hp
  have hpos : ∀ x ∈ Ω, p x ∈ posReg N E := fun x hx ↦
    ⟨hθpos x hx, fun i ↦ hw0 i x hx, by simp only [hp]; rw [hS x hx]; exact hθpos x hx⟩
  -- the two vanishing pieces at each point
  have hpieces : ∀ x ∈ Ω, varVec univ k (vP (p x)) 0 (gP (p x)) = 0 ∧
      varVec univ k (vP (p x)) 0 (gP (p x)) +
        Internal.ALG2.tiltMean univ k (vP (p x)) 0 • hP (p x) +
        ((Internal.ALG6.cZero / ((p x).1 / mp) -
            phi1 ((p x).1 / mp) (Internal.ALG2.tiltMean univ k (vP (p x)) 0)) /
          phi2 ((p x).1 / mp) (Internal.ALG2.tiltMean univ k (vP (p x)) 0)) •
          tiltVec univ k (vP (p x)) (gP (p x)) 0 = 0 := by
    intro x hx
    have hpx := hpos x hx
    have h0 := hΦ x hx
    have hθ2 : 0 < (p x).1 ^ 2 := pow_pos hpx.1 2
    have hf := phi2_pos (div_pos hpx.1 hmp).le (tiltMean_nonneg_of_pos hk.nonneg (vP_nonneg hpx) 0)
    have hI : 0 ≤ ∫ s in (0 : ℝ)..1, ‖varVec univ k (vP (p x)) s (gP (p x))‖ ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun s _ ↦ sq_nonneg _
    have hβ2 : 0 < ((p x).1 / mp) ^ 2 := pow_pos (div_pos hpx.1 hmp) 2
    unfold phiTwo at h0
    rcases mul_eq_zero.1 h0 with h | h
    · exact absurd h hθ2.ne'
    have hA : 0 ≤ phi2 ((p x).1 / mp) (Internal.ALG2.tiltMean univ k (vP (p x)) 0) / 2 *
        ‖varVec univ k (vP (p x)) 0 (gP (p x)) +
          Internal.ALG2.tiltMean univ k (vP (p x)) 0 • hP (p x) +
          ((Internal.ALG6.cZero / ((p x).1 / mp) -
              phi1 ((p x).1 / mp) (Internal.ALG2.tiltMean univ k (vP (p x)) 0)) /
            phi2 ((p x).1 / mp) (Internal.ALG2.tiltMean univ k (vP (p x)) 0)) •
            tiltVec univ k (vP (p x)) (gP (p x)) 0‖ ^ 2 := by positivity
    have hB : 0 ≤ (∫ s in (0 : ℝ)..1, ‖varVec univ k (vP (p x)) s (gP (p x))‖ ^ 2) /
        4000000 / ((p x).1 / mp) ^ 2 := by positivity
    have hA0 : _ = (0 : ℝ) := le_antisymm (by linarith) hA
    have hB0 : (∫ s in (0 : ℝ)..1, ‖varVec univ k (vP (p x)) s (gP (p x))‖ ^ 2) = 0 := by
      have : (∫ s in (0 : ℝ)..1, ‖varVec univ k (vP (p x)) s (gP (p x))‖ ^ 2) /
          4000000 / ((p x).1 / mp) ^ 2 = 0 := le_antisymm (by linarith) hB
      rw [div_eq_zero_iff, div_eq_zero_iff] at this
      rcases this with (h1 | h1) | h1
      · exact h1
      · norm_num at h1
      · exact absurd h1 hβ2.ne'
    refine ⟨?_, ?_⟩
    · have hc : Continuous fun s ↦ ‖varVec univ k (vP (p x)) s (gP (p x))‖ ^ 2 := by
        rw [← continuousOn_univ]
        exact ((continuousOn_varVec_comp k continuousOn_const continuousOn_id continuousOn_const
          fun s _ ↦ tiltU_vP_ne k hpx s).norm).pow 2
      have := eq_zero_at_zero_of_intervalIntegral hc (fun s ↦ sq_nonneg _) hB0
      simpa using this
    · rw [mul_eq_zero] at hA0
      rcases hA0 with h1 | h1
      · exact absurd h1 (by positivity)
      · simpa using h1
  -- `W = 0`, hence `∇n + n h = 0` and `∇n = 0`
  have hgsum : ∀ x ∈ Ω, ∑ i, gP (p x) i = 0 := by
    intro x hx
    have hθx := hθpos x hx
    have hgS : ∑ i, ∇ (w i) x = ∇ θ x := by
      rw [← gradient_eq_of_hasFDerivAt (HasFDerivAt.toDual_sum univ fun i _ ↦
        hasFDerivAt_toDual_gradient (hwd i x hx))]
      have hfe : fderiv ℝ (fun y ↦ ∑ i, w i y) x = fderiv ℝ θ x := by
        refine Filter.EventuallyEq.fderiv_eq ?_
        filter_upwards [hΩo.mem_nhds hx] with y hy
        exact hS y hy
      simp only [gradient]
      rw [hfe]
    simp only [gP, hp, sum_sub_distrib, ← smul_sum, ← sum_div, ← sum_smul, hgS, hS x hx]
    rw [sub_eq_zero]
    congr 1
    field_simp
  have hW0 : ∀ x ∈ Ω, tiltVec univ k (vP (p x)) (gP (p x)) 0 = 0 := fun x hx ↦ by
    simp only [tiltVec, neg_zero, zero_mul, Real.exp_zero, one_smul, hgsum x hx, smul_zero]
  have hnh : ∀ x ∈ Ω, Internal.ALG2.tiltMean univ k (vP (p x)) 0 • hP (p x) = 0 := by
    intro x hx
    have := (hpieces x hx).2
    rwa [(hpieces x hx).1, hW0 x hx, smul_zero, add_zero, zero_add] at this
  -- `n` is constant on `Ω`
  have hnd : ∀ x ∈ Ω, HasFDerivAt (fun y ↦ Internal.ALG2.tiltMean univ k (vP (p y)) 0)
      (0 : E →L[ℝ] ℝ) x := by
    intro x hx
    have hv' : ∀ i, HasFDerivAt (fun y ↦ vP (p y) i) (toDual ℝ E (gP (p x) i)) x := fun i ↦
      HasFDerivAt.toDual_div (hasFDerivAt_toDual_gradient (hwd i x hx))
        (hasFDerivAt_toDual_gradient (hθd x hx)) (hθpos x hx).ne'
    have h := hasFDerivAt_tiltMean_comp k (v := fun y ↦ vP (p y)) hv' (tiltU_vP_ne k (hpos x hx) 0)
    rwa [(hpieces x hx).1, map_zero] at h
  have hconst : ∀ x ∈ Ω, Internal.ALG2.tiltMean univ k (vP (p x)) 0 =
      Internal.ALG2.tiltMean univ k (vP (p x₀)) 0 := fun x hx ↦
    hΩo.is_const_of_fderiv_eq_zero hΩc
      (fun y hy ↦ (hnd y hy).differentiableAt.differentiableWithinAt)
      (fun y hy ↦ (hnd y hy).fderiv) hx hx₀
  have hn0 : Internal.ALG2.tiltMean univ k (vP (p x₀)) 0 = 0 := by
    have h := hnh x₀ hx₀
    rcases smul_eq_zero.1 h with h1 | h1
    · exact h1
    · exfalso
      have : ∇ θ x₀ = 0 := by
        simpa [hP, hp, (hθpos x₀ hx₀).ne'] using h1
      apply hDx₀
      rw [gradient] at this
      simpa using this
  intro i hi x hx
  have hnx : Internal.ALG2.tiltMean univ k (vP (p x)) 0 = 0 := (hconst x hx).trans hn0
  have hU := tiltU_vP_ne k (hpos x hx) 0
  simp only [Internal.ALG2.tiltMean, div_eq_zero_iff, hU, or_false, tiltZ, neg_zero, zero_mul,
    Real.exp_zero, one_mul, pow_one] at hnx
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦
    mul_nonneg (vP_nonneg (hpos x hx) j) (hk.nonneg j))).1 hnx i (mem_univ i)
  rcases mul_eq_zero.1 hterm with h1 | h1
  · simp only [vP, hp, div_eq_zero_iff] at h1
    exact h1.resolve_right (hθpos x hx).ne'
  · exact absurd h1 (hk.pos i hi).ne'

end Dockery.Proof
