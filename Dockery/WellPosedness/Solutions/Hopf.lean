/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Frozen.Defs.IsParabolicC21On
public import Dockery.Frozen.Defs.HasNeumannTrace
public import PaperLib.Analysis.EllipticPDE.RegularDomains
public import Dockery.WellPosedness.MaxPrinciple.StrongBarrier
import TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.LocalExtr
import ReactionDiffusionLib.ObliqueProblem.Internal.MaximumPrinciple.BoundaryDerivative
import ReactionDiffusionLib.ObliqueProblem.Internal.MaximumPrinciple.InteriorBall

/-!
# Positivity up to the boundary: a parabolic boundary point argument

Let `Ω` be a `C^{2,α}` domain and `z ≥ 0` a `C^{2,1}` solution of `∂ₜz = d Δz + c z` on
`(0, ∞) × Ω` (`d > 0`, `c ≥ -K`), continuous on `[0, ∞) × Ω̄`, with homogeneous Neumann data
(`HasNeumannTrace`). If `z > 0` on `(0, ∞) × Ω`, then `z > 0` on `(0, ∞) × ∂Ω`
(`pos_on_frontier`).

Proof. Suppose `z(t₁, x₀) = 0`, `x₀ ∈ ∂Ω`. Take the interior ball `B(y, R) ⊆ Ω`,
`y = x₀ + R ν(x₀)`
(`ReactionDiffusionLib.ObliqueProblem.exists_ball_subset_of_isC2AlphaDomain`),
`T₀ = t₁ / 2`, `η = min z` on `[t₁ - T₀, t₁] × B̄(y, R/2)` and the barrier
`v(τ, x) = η (exp (β (τ − T₀) − ‖x − y‖² / q) − exp (−R² / q))`, `β = R² / (q T₀)`, with
`q > 0` so small that `∂_τ v − d Δv + K v ≤ 0` where `‖x − y‖ ≥ R/2`. The weak maximum principle
on the annulus `B̄(y, R) \ B(y, R/2)` gives `v ≤ z(t₁ − T₀ + ·)`
(`TauCeti.le_of_deriv_nonpos_of_isLocalMax_le_parabolicBoundary`); at `τ = T₀` the
function `v(T₀) − z(t₁)` attains its maximum `0` over `B̄(y, R)` at `x₀`, so its inward normal
derivative is `≤ 0`
(`ReactionDiffusionLib.ObliqueProblem.apply_nonpos_of_isMaxOn`); but `∂_ν z = 0` and the inward
derivative of `v(T₀)` at `x₀` is `2 η R e^{−R²/q} / q > 0`.

This is the boundary point lemma (Hopf lemma) for parabolic equations, used with the Neumann
condition.

## References

* G. M. Lieberman, *Second Order Parabolic Differential Equations*, World Scientific, 1996,
  Ch. II, Lemma 2.8 (boundary point lemma); the barrier here is a Gaussian one.
* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §1, (H) (the solution of (1.1) has `uᵢ > 0` for
  `t > 0`).
-/

public section

namespace Dockery.Internal.A2

open Set Real Metric Filter Topology TauCeti.PDE
open scoped Laplacian NNReal InnerProductSpace

variable {n : ℕ}

/-- `𝔼` is `EuclideanSpace ℝ (Fin n)` for the ambient `n`. -/
local macro "𝔼" : term => `(EuclideanSpace ℝ (Fin $(Lean.mkIdent `n)))

/-- The Hopf barrier `η (exp (β (τ − T₀) − ‖x − y‖² / q) − κ)`. -/
@[expose] noncomputable def hopfBarrier (η β T₀ q κ : ℝ) (y : 𝔼) (τ : ℝ) (x : 𝔼) : ℝ :=
  η * (Real.exp (β * (τ - T₀) - ‖x - y‖ ^ 2 / q) - κ)

theorem hasDerivAt_hopfBarrier (η β T₀ q κ : ℝ) (y x : 𝔼) (τ : ℝ) :
    HasDerivAt (fun σ ↦ hopfBarrier η β T₀ q κ y σ x)
      (η * (Real.exp (β * (τ - T₀) - ‖x - y‖ ^ 2 / q) * β)) τ := by
  have h1 : HasDerivAt (fun σ : ℝ ↦ β * (σ - T₀) - ‖x - y‖ ^ 2 / q) β τ := by
    simpa using (((hasDerivAt_id τ).sub_const T₀).const_mul β).sub_const (‖x - y‖ ^ 2 / q)
  exact (h1.exp.sub_const κ).const_mul η

theorem laplacian_hopfBarrier (η β T₀ q κ : ℝ) (y : 𝔼) (τ : ℝ) (x : 𝔼) :
    Δ (hopfBarrier η β T₀ q κ y τ) x =
      η * Real.exp (β * (τ - T₀) - ‖x - y‖ ^ 2 / q) * (4 * ‖x - y‖ ^ 2 / q ^ 2 - 2 * n / q) :=
  Dockery.Internal.SMP.laplacian_gauss η (β * (τ - T₀)) q κ y x

theorem contDiff_hopfBarrier (η β T₀ q κ : ℝ) (y : 𝔼) (τ : ℝ) :
    ContDiff ℝ 2 (hopfBarrier η β T₀ q κ y τ) := by
  have h2 : ContDiff ℝ 2 (fun x : 𝔼 ↦ ‖x - y‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  unfold hopfBarrier
  fun_prop

theorem continuous_hopfBarrier (η β T₀ q κ : ℝ) (y : 𝔼) :
    Continuous (fun p : ℝ × 𝔼 ↦ hopfBarrier η β T₀ q κ y p.1 p.2) := by
  unfold hopfBarrier
  fun_prop

/-- Spatial derivative of the barrier at time `T₀` in direction `ν`, at a point
`x₀ = y − R ν` with `‖ν‖ = 1`. -/
theorem fderiv_hopfBarrier_apply (η β T₀ q κ : ℝ) (y ν : 𝔼) (hν : ‖ν‖ = 1) (R : ℝ) :
    fderiv ℝ (hopfBarrier η β T₀ q κ y T₀) (y - R • ν) ν =
      η * Real.exp (-(R ^ 2) / q) * (2 * R / q) := by
  set x₀ := y - R • ν
  have h1 : HasFDerivAt (fun x : 𝔼 ↦ ‖x - y‖ ^ 2)
      (2 • (innerSL ℝ (x₀ - y)).comp (ContinuousLinearMap.id ℝ 𝔼)) x₀ :=
    ((hasFDerivAt_id x₀).sub_const y).norm_sq
  have h1' : HasFDerivAt (fun x : 𝔼 ↦ ‖x - y‖ ^ 2 / q)
      (q⁻¹ • 2 • (innerSL ℝ (x₀ - y)).comp (ContinuousLinearMap.id ℝ 𝔼)) x₀ := by
    simpa only [div_eq_mul_inv] using h1.mul_const q⁻¹
  have h2 := ((((h1').const_sub (β * (T₀ - T₀))).exp).sub_const κ).const_mul η
  have hfun : hopfBarrier η β T₀ q κ y T₀ =
      fun x ↦ η * (Real.exp (β * (T₀ - T₀) - ‖x - y‖ ^ 2 / q) - κ) := rfl
  rw [hfun, h2.fderiv]
  have hxy : x₀ - y = -(R • ν) := by simp [x₀]
  have hn2 : ‖x₀ - y‖ ^ 2 = R ^ 2 := by
    rw [hxy, norm_neg, norm_smul, hν, mul_one, Real.norm_eq_abs, sq_abs]
  have hin : ⟪x₀ - y, ν⟫_ℝ = -R := by
    rw [hxy, inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν]
    ring
  simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, hin, hn2, sub_self, mul_zero,
    zero_sub, neg_apply]
  rw [neg_div]
  ring

/-- **The barrier inequality.** If `q ≤ 1` and `q (R²/T₀ + 2dn + K + 1) ≤ d R²`, then
`β − d (4r²/q² − 2n/q) + K ≤ 0` for `β = R²/(q T₀)` and `r ≥ R/2`. -/
theorem hopf_barrier_ineq {d K q T₀ R r : ℝ} (hd : 0 < d) (hK : 0 ≤ K) (hT₀ : 0 < T₀)
    (hR : 0 < R) (hq : 0 < q) (hq1 : q ≤ 1)
    (hqA : q * (R ^ 2 / T₀ + 2 * d * n + K + 1) ≤ d * R ^ 2) (hr : R / 2 ≤ r) :
    R ^ 2 / (q * T₀) - d * (4 * r ^ 2 / q ^ 2 - 2 * n / q) + K ≤ 0 := by
  set P := R ^ 2 / (q * T₀) - d * (4 * r ^ 2 / q ^ 2 - 2 * n / q) + K
  have e : P * q ^ 2 = q * (R ^ 2 / T₀) - 4 * d * r ^ 2 + 2 * d * n * q + K * q ^ 2 := by
    simp only [P]; field_simp; ring
  have hr2 : R ^ 2 ≤ 4 * r ^ 2 := by nlinarith
  have hKq : K * q ^ 2 ≤ K * q := by
    have : q ^ 2 ≤ q := by nlinarith
    exact mul_le_mul_of_nonneg_left this hK
  have hR2T : 0 ≤ R ^ 2 / T₀ := by positivity
  have hP : P * q ^ 2 ≤ 0 := by
    rw [e]; nlinarith [mul_le_mul_of_nonneg_left hr2 hd.le]
  by_contra h
  push Not at h
  have := mul_pos h (pow_pos hq 2)
  linarith

/-- The pointwise inequality at a positive local maximum of `v − z`. -/
theorem hopf_loc_ineq {d K η E κ β L Δz z c : ℝ} (hd : 0 < d) (hK : 0 ≤ K) (hη : 0 < η)
    (hE : 0 < E) (hκ : 0 < κ) (hlap : η * E * L - Δz ≤ 0) (hB : β - d * L + K ≤ 0)
    (hz : 0 ≤ z) (hc : -K ≤ c) (hpos : 0 < η * (E - κ) - z) :
    η * (E * β) - (d * Δz + c * z) ≤ 0 := by
  have hpos' : z ≤ η * E := by nlinarith
  have k1 := mul_le_mul_of_nonneg_left hlap hd.le
  have k2 : 0 ≤ (c + K) * z := mul_nonneg (by linarith) hz
  have k3 : K * z ≤ K * (η * E) := mul_le_mul_of_nonneg_left hpos' hK
  have k4 : η * E * (β - d * L + K) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hB
  linarith

/-- **Positivity on the boundary (parabolic boundary point lemma, Neumann).** -/
theorem pos_on_frontier {hn : 0 < n} {α : ℝ≥0} {Ω : Set 𝔼} (hΩ : IsC2AlphaDomain hn Ω α)
    {d K : ℝ} (hd : 0 < d) (hK : 0 ≤ K) {c z : ℝ → 𝔼 → ℝ}
    (hzc : ContinuousOn (fun q : ℝ × 𝔼 ↦ z q.1 q.2) (Ici 0 ×ˢ closure Ω))
    (hz : Dockery.IsParabolicC21On (Ioi 0) Ω z) (hN : Dockery.HasNeumannTrace (Ioi 0) Ω z)
    (hnn : ∀ t > 0, ∀ x ∈ closure Ω, 0 ≤ z t x) (hint : ∀ t > 0, ∀ x ∈ Ω, 0 < z t x)
    (hc : ∀ t > 0, ∀ x ∈ Ω, -K ≤ c t x)
    (heq : ∀ t > 0, ∀ x ∈ Ω, deriv (fun s ↦ z s x) t = d * Δ (z t) x + c t x * z t x) :
    ∀ t > 0, ∀ x ∈ frontier Ω, 0 < z t x := by
  intro t₁ ht₁ x₀ hx₀
  have hx₀c : x₀ ∈ closure Ω := frontier_subset_closure hx₀
  refine lt_of_le_of_ne (hnn t₁ ht₁ x₀ hx₀c) fun h0 ↦ ?_
  obtain ⟨hν1, R, hR, hball⟩ :=
    ReactionDiffusionLib.ObliqueProblem.exists_ball_subset_of_isC2AlphaDomain hΩ hx₀
  set ν := inwardUnitNormal Ω x₀ with hνdef
  set y := x₀ + R • ν with hy
  have hx₀y : x₀ = y - R • ν := by simp [hy]
  have hdist0 : ‖x₀ - y‖ = R := by
    rw [hx₀y, sub_sub_cancel_left, norm_neg, norm_smul, hν1, mul_one, Real.norm_eq_abs,
      abs_of_pos hR]
  have hcb : closedBall y R ⊆ closure Ω := by
    rw [← closure_ball y hR.ne']; exact closure_mono hball
  set T₀ := t₁ / 2 with hT₀def
  set t₀ := t₁ - T₀ with ht₀def
  have hT₀ : 0 < T₀ := by positivity
  have ht₀ : 0 < t₀ := by rw [ht₀def, hT₀def]; linarith
  have ht₀T : t₀ + T₀ = t₁ := by rw [ht₀def]; ring
  -- the lower bound `η` on the inner ball
  have hsmall : closedBall y (R / 2) ⊆ Ω := (closedBall_subset_ball (by linarith)).trans hball
  obtain ⟨p₁, hp₁, hmin⟩ :=
    ((isCompact_Icc (a := t₀) (b := t₁)).prod (isCompact_closedBall y (R / 2))).exists_isMinOn
    ⟨(t₀, y), ⟨le_rfl, by linarith⟩, mem_closedBall_self (by positivity)⟩
    (hzc.mono (prod_mono (fun s hs ↦ mem_Ici.2 (ht₀.le.trans hs.1))
      (hsmall.trans subset_closure)))
  set η := z p₁.1 p₁.2 with hηdef
  have hη : 0 < η := hint _ (ht₀.trans_le hp₁.1.1) _ (hsmall hp₁.2)
  have hηle : ∀ s ∈ Icc t₀ t₁, ∀ x ∈ closedBall y (R / 2), η ≤ z s x := fun s hs x hx ↦
    isMinOn_iff.mp hmin (s, x) ⟨hs, hx⟩
  -- the parameters of the barrier
  set A := R ^ 2 / T₀ + 2 * d * n + K + 1 with hAdef
  have hA : 0 < A := by rw [hAdef]; positivity
  set q := min 1 (d * R ^ 2 / A) with hqdef
  have hq : 0 < q := lt_min one_pos (by positivity)
  have hq1 : q ≤ 1 := min_le_left _ _
  have hqA : q * A ≤ d * R ^ 2 := (le_div_iff₀ hA).mp (min_le_right _ _)
  set β := R ^ 2 / (q * T₀) with hβdef
  have hβ : 0 ≤ β := by positivity
  have hβT : β * T₀ = R ^ 2 / q := by rw [hβdef]; field_simp
  set κ := Real.exp (-(R ^ 2) / q) with hκdef
  have hκ : 0 < κ := Real.exp_pos _
  set v := hopfBarrier η β T₀ q κ y with hvdef
  set Ks : Set 𝔼 := closedBall y R ∩ (ball y (R / 2))ᶜ with hKs
  have hKsR : ∀ x ∈ Ks, R / 2 ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ R := fun x hx ↦ by
    have h1 := hx.1; have h2 := hx.2
    rw [mem_closedBall, dist_eq_norm] at h1
    rw [mem_compl_iff, mem_ball, dist_eq_norm, not_lt] at h2
    exact ⟨h2, h1⟩
  have hintK : interior Ks ⊆ Ω := fun x hx ↦
    hball ((interior_closedBall y hR.ne') ▸ interior_mono inter_subset_left hx)
  have hzΩ : ∀ s > 0, ∀ x ∈ Ω, 0 ≤ z s x := fun s hs x hx ↦ hnn s hs x (subset_closure hx)
  -- `exp` of the barrier exponent is at most `κ` when `‖x - y‖ ≥ R` or at `τ = 0`
  have hexp_le : ∀ τ x, β * (τ - T₀) - ‖x - y‖ ^ 2 / q ≤ -(R ^ 2) / q →
      v τ x ≤ 0 := fun τ x h ↦ by
    have : Real.exp (β * (τ - T₀) - ‖x - y‖ ^ 2 / q) ≤ κ := Real.exp_le_exp.mpr h
    simp only [hvdef, hopfBarrier]
    nlinarith
  have hv_le_η : ∀ τ ∈ Icc 0 T₀, ∀ x, v τ x ≤ η := fun τ hτ x ↦ by
    have h : β * (τ - T₀) - ‖x - y‖ ^ 2 / q ≤ 0 := by
      have : β * (τ - T₀) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hβ (by linarith [hτ.2])
      have : 0 ≤ ‖x - y‖ ^ 2 / q := by positivity
      linarith
    have : Real.exp (β * (τ - T₀) - ‖x - y‖ ^ 2 / q) ≤ 1 := Real.exp_le_one_iff.mpr h
    simp only [hvdef, hopfBarrier]
    nlinarith
  -- the comparison on the annulus
  have key : ∀ ⦃τ⦄, τ ∈ Icc 0 T₀ → ∀ ⦃x⦄, x ∈ Ks → v τ x - z (t₀ + τ) x ≤ 0 := by
    refine TauCeti.le_of_deriv_nonpos_of_isLocalMax_le_parabolicBoundary
      (u := fun τ x ↦ v τ x - z (t₀ + τ) x)
      ((isCompact_closedBall y R).inter_right isOpen_ball.isClosed_compl) ?_ ?_ ?_ ?_ ?_
    · have h2 : ContinuousOn (fun p : ℝ × 𝔼 ↦ z (t₀ + p.1) p.2) (Icc 0 T₀ ×ˢ Ks) :=
        hzc.comp (f := fun p : ℝ × 𝔼 ↦ (t₀ + p.1, p.2))
          ((continuous_const.add continuous_fst).prodMk continuous_snd).continuousOn
          (fun p hp ↦ ⟨mem_Ici.2 (by linarith [hp.1.1]), hcb hp.2.1⟩)
      exact (continuous_hopfBarrier η β T₀ q κ y).continuousOn.sub h2
    · intro τ hτ x hx
      have hxΩ := hintK hx
      exact (hasDerivAt_hopfBarrier η β T₀ q κ y x τ).differentiableAt.sub
        ((hz.1 (t₀ + τ) (by simp only [mem_Ioi]; linarith [hτ.1]) x
          hxΩ).hasDerivAt.comp_const_add t₀ τ).differentiableAt
    · intro τ hτ x hx hmax hpos
      have hxΩ := hintK hx
      have htpos : t₀ + τ > 0 := by linarith [hτ.1]
      have hr := (hKsR x (interior_subset hx)).1
      have hzc2 : ContDiffAt ℝ 2 (z (t₀ + τ)) x :=
        (hz.2.1 (t₀ + τ) htpos).contDiffAt (hΩ.isOpen.mem_nhds hxΩ)
      have hvc2 : ContDiffAt ℝ 2 (v τ) x := (contDiff_hopfBarrier η β T₀ q κ y τ).contDiffAt
      have hlap : Δ (v τ - z (t₀ + τ)) x ≤ 0 :=
        TauCeti.laplacian_nonpos_of_isLocalMax (hvc2.sub hzc2) hmax
      rw [hvc2.laplacian_sub hzc2, hvdef, laplacian_hopfBarrier] at hlap
      have hd' := (hasDerivAt_hopfBarrier η β T₀ q κ y x τ).sub
        ((hz.1 (t₀ + τ) htpos x hxΩ).hasDerivAt.comp_const_add t₀ τ)
      have hd'' : HasDerivAt (fun s ↦ v s x - z (t₀ + s) x) _ τ := hd'
      rw [hd''.deriv, heq (t₀ + τ) htpos x hxΩ]
      set E := Real.exp (β * (τ - T₀) - ‖x - y‖ ^ 2 / q)
      have hE : 0 < E := Real.exp_pos _
      set L := 4 * ‖x - y‖ ^ 2 / q ^ 2 - 2 * n / q
      have hB : β - d * L + K ≤ 0 := hopf_barrier_ineq hd hK hT₀ hR hq hq1 hqA hr
      exact hopf_loc_ineq hd hK hη hE hκ hlap hB (hzΩ (t₀ + τ) htpos x hxΩ)
        (hc (t₀ + τ) htpos x hxΩ) hpos
    · intro x hx
      have h1 : β * (0 - T₀) - ‖x - y‖ ^ 2 / q ≤ -(R ^ 2) / q := by
        have : β * (0 - T₀) = -(R ^ 2 / q) := by rw [← hβT]; ring
        rw [this, neg_div]
        have : 0 ≤ ‖x - y‖ ^ 2 / q := by positivity
        linarith
      have := hexp_le 0 x h1
      have := hnn (t₀ + 0) (by linarith) x (hcb hx.1)
      linarith
    · intro τ hτ x hx
      have hxK : x ∈ Ks := (isClosed_closedBall.inter isOpen_ball.isClosed_compl).frontier_subset hx
      have htpos : t₀ + τ > 0 := by linarith [hτ.1]
      obtain ⟨hr1, hr2⟩ := hKsR x hxK
      by_cases hin : R / 2 < ‖x - y‖ ∧ ‖x - y‖ < R
      · exfalso
        have hopen : IsOpen {w : 𝔼 | R / 2 < ‖w - y‖ ∧ ‖w - y‖ < R} :=
          (isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub
            continuous_const))).inter
            (isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const))
              continuous_const)
        have hsub : {w : 𝔼 | R / 2 < ‖w - y‖ ∧ ‖w - y‖ < R} ⊆ Ks := fun w hw ↦
          ⟨by rw [mem_closedBall, dist_eq_norm]; exact hw.2.le,
            by rw [mem_compl_iff, mem_ball, dist_eq_norm, not_lt]; exact hw.1.le⟩
        exact hx.2 (interior_maximal hsub hopen hin)
      rw [not_and_or, not_lt, not_lt] at hin
      rcases hin with hin | hin
      · have hxb : x ∈ closedBall y (R / 2) := by rw [mem_closedBall, dist_eq_norm]; exact hin
        have := hv_le_η τ hτ x
        have := hηle (t₀ + τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ x hxb
        linarith
      · have hxR : ‖x - y‖ = R := le_antisymm hr2 hin
        have h1 : β * (τ - T₀) - ‖x - y‖ ^ 2 / q ≤ -(R ^ 2) / q := by
          have : β * (τ - T₀) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hβ (by linarith [hτ.2])
          rw [hxR, neg_div]
          linarith
        have := hexp_le τ x h1
        have := hnn (t₀ + τ) htpos x (hcb hxK.1)
        linarith
  -- at the final time: `v(T₀) − z(t₁) ≤ 0` on `B̄(y, R)`, with equality at `x₀`
  have hfin : ∀ x ∈ closedBall y R, v T₀ x - z t₁ x ≤ 0 := by
    intro x hx
    by_cases hxi : x ∈ ball y (R / 2)
    · have := hv_le_η T₀ ⟨hT₀.le, le_rfl⟩ x
      have := hηle t₁ ⟨by linarith, le_rfl⟩ x (ball_subset_closedBall hxi)
      linarith
    · have := key ⟨hT₀.le, le_rfl⟩ (show x ∈ Ks from ⟨hx, hxi⟩)
      rwa [ht₀T] at this
  have hv0 : v T₀ x₀ = 0 := by
    simp only [hvdef, hopfBarrier, sub_self, mul_zero, zero_sub, hdist0, hκdef, neg_div]
  obtain ⟨Dz, hDzc, hDzeq, hDzν⟩ := hN
  have ht₁I : t₁ ∈ Ioi (0 : ℝ) := ht₁
  have hDzc₁ : ContinuousOn (Dz t₁) (closure Ω) :=
    hDzc.comp (continuousOn_const.prodMk continuousOn_id) fun x hx ↦ ⟨ht₁I, hx⟩
  have hzc₁ : ContinuousOn (z t₁) (closure Ω) :=
    hzc.comp (continuousOn_const.prodMk continuousOn_id) fun x hx ↦ ⟨mem_Ici.2 ht₁.le, hx⟩
  have hvC := contDiff_hopfBarrier η β T₀ q κ y T₀
  have hzd : DifferentiableOn ℝ (z t₁) Ω :=
    (hz.2.1 t₁ ht₁I).differentiableOn (by norm_num)
  have hclb : closure (ball y R) = closedBall y R := closure_ball y hR.ne'
  have hseg := ReactionDiffusionLib.ObliqueProblem.exists_add_smul_mem_ball (w := ν) hdist0
    (by rw [hy, add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hν1]
        simpa using hR)
  obtain ⟨ε, hε, hseg⟩ := hseg
  have hsign := ReactionDiffusionLib.ObliqueProblem.apply_nonpos_of_isMaxOn
    (u := fun x ↦ v T₀ x - z t₁ x) (Du := fun x ↦ fderiv ℝ (v T₀) x - Dz t₁ x) (w := ν)
    isOpen_ball
    (by rw [hclb]; exact hvC.continuous.continuousOn.sub (hzc₁.mono hcb))
    (fun x hx ↦ ((hvC.differentiable (by norm_num) x).sub
      ((hzd x (hball hx)).differentiableAt (hΩ.isOpen.mem_nhds (hball hx)))).differentiableWithinAt)
    (by rw [hclb]; exact (hvC.continuous_fderiv (by norm_num)).continuousOn.sub (hDzc₁.mono hcb))
    (fun x hx ↦ by
      have hzdx : DifferentiableAt ℝ (z t₁) x :=
        (hzd x (hball hx)).differentiableAt (hΩ.isOpen.mem_nhds (hball hx))
      simp only
      rw [fderiv_fun_sub (hvC.differentiable (by norm_num) x) hzdx, hDzeq t₁ ht₁I (hball hx)])
    (by rw [hclb, mem_closedBall, dist_eq_norm, hdist0])
    (fun x hx ↦ by
      rw [hclb] at hx
      have := hfin x hx
      simp only [mem_ofPred_eq, hv0, ← h0, sub_zero]
      exact this)
    hε hseg
  have hN0 : Dz t₁ x₀ ν = 0 := by
    have := hDzν t₁ ht₁I x₀ hx₀
    rw [map_neg] at this
    exact neg_eq_zero.mp this
  simp only [sub_apply, hN0, sub_zero] at hsign
  rw [hx₀y, fderiv_hopfBarrier_apply η β T₀ q κ y ν hν1 R] at hsign
  have : 0 < η * Real.exp (-(R ^ 2) / q) * (2 * R / q) := by positivity
  linarith

end Dockery.Internal.A2
