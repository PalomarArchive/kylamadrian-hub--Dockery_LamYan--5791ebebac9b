/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# A dissipated quantity vanishes on every limiting trajectory

Abstract form of the step: a nonnegative quantity whose spatial integral is integrable in time
(such as `(S − θ)²` or `P|h|²`, joint paper (3.4.2)) vanishes along every limit of time
translates.

If `V ≥ 0` on `(0, ∞) × Ω`, `t ↦ ∫_Ω V(t)` is integrable on `(c, ∞)`, and the time translates
`V(t_k + ·)` converge to a continuous `W` uniformly on `[a, b] × Ω` for all `a ≤ b`, then
`W = 0` on `ℝ × Ω`.

## Main statements

* `Dockery.Proof.eq_zero_of_integrable_of_translates`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, (3.4.2) and the
  proof of Proposition 2.1.
-/

public section

namespace Dockery.Proof

open Set Filter Topology MeasureTheory

/-- **A time-integrable dissipated quantity vanishes on the limiting trajectory.** Let `Ω` be
open in `ℝⁿ`, `V ≥ 0` on `(0, ∞) × Ω`, `V(t, ·)` integrable on `Ω` for `t > 0`, and
`t ↦ ∫_Ω V(t)` integrable on `(c, ∞)`. If `t_k → ∞` and `V(t_k + s, x) → W(s, x)` uniformly on
`[a, b] × Ω` for all `a, b`, with `W` continuous on `ℝ × Ω`, then `W = 0` on `ℝ × Ω`. -/
theorem eq_zero_of_integrable_of_translates {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : IsOpen Ω) {V W : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hV_nonneg : ∀ t > (0 : ℝ), ∀ x ∈ Ω, 0 ≤ V t x)
    (hV_int : ∀ t > (0 : ℝ), IntegrableOn (V t) Ω) {c : ℝ}
    (hI : IntegrableOn (fun t ↦ ∫ x in Ω, V t x) (Ioi c))
    (hW : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ W q.1 q.2) (univ ×ˢ Ω))
    {tk : ℕ → ℝ} (htk : Tendsto tk atTop atTop)
    (hconv : ∀ a b : ℝ, ∀ ε > (0 : ℝ), ∀ᶠ k in atTop, ∀ s ∈ Icc a b, ∀ x ∈ Ω,
      |V (tk k + s) x - W s x| < ε) :
    ∀ s : ℝ, ∀ x ∈ Ω, W s x = 0 := by
  -- `W ≥ 0`
  have hW_nonneg : ∀ s : ℝ, ∀ x ∈ Ω, 0 ≤ W s x := by
    intro s x hx
    by_contra hneg
    push Not at hneg
    have hε : 0 < -W s x := by linarith
    obtain ⟨k, hk, hpos⟩ := ((hconv s s (-W s x) hε).and
      (htk.eventually (eventually_gt_atTop (-s)))).exists
    have h1 := hk s ⟨le_rfl, le_rfl⟩ x hx
    have h2 := hV_nonneg (tk k + s) (by linarith) x hx
    rw [abs_lt] at h1
    linarith [h1.1]
  intro s₀ x₀ hx₀
  by_contra hne
  have hpos : 0 < W s₀ x₀ := lt_of_le_of_ne (hW_nonneg s₀ x₀ hx₀) (Ne.symm hne)
  set δ : ℝ := W s₀ x₀ / 2 with hδ
  have hδpos : 0 < δ := by positivity
  -- a box around `(s₀, x₀)` where `W > δ`
  have hcontAt : ContinuousAt (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ W q.1 q.2) (s₀, x₀) :=
    hW.continuousAt (prod_mem_nhds univ_mem (hΩo.mem_nhds hx₀))
  have hev : ∀ᶠ q in 𝓝 (s₀, x₀), δ < W q.1 q.2 :=
    hcontAt.eventually (lt_mem_nhds (by simp only [hδ]; linarith))
  obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨ε₂, hε₂, hball₂⟩ := Metric.isOpen_iff.1 hΩo x₀ hx₀
  set r : ℝ := min ε₁ ε₂ / 2 with hr
  have hrpos : 0 < r := by positivity
  have hr₁ : r < ε₁ := by simp only [hr]; linarith [min_le_left ε₁ ε₂]
  have hr₂ : r < ε₂ := by simp only [hr]; linarith [min_le_right ε₁ ε₂]
  have hballΩ : Metric.ball x₀ r ⊆ Ω := (Metric.ball_subset_ball hr₂.le).trans hball₂
  have hbox : ∀ s ∈ Icc (s₀ - r) (s₀ + r), ∀ x ∈ Metric.ball x₀ r, δ < W s x := by
    intro s hs x hx
    refine hball₁ (y := (s, x)) ?_
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_lt]
    exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩,
      (Metric.mem_ball.1 hx).trans hr₁⟩
  -- the mass of the ball
  set β : ℝ := volume.real (Metric.ball x₀ r) with hβ
  have hβpos : 0 < β := by
    rw [hβ, measureReal_def]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos volume x₀ hrpos).ne'
      measure_ball_lt_top.ne
  set η : ℝ := δ / 2 * β with hη
  have hηpos : 0 < η := by positivity
  -- along the sequence, `∫_Ω V(t) ≥ η` for `t` in a window of length `2r`
  have hlow : ∀ᶠ k in atTop, ∀ t ∈ Ioc (tk k + (s₀ - r)) (tk k + (s₀ + r)),
      η ≤ ∫ x in Ω, V t x := by
    filter_upwards [hconv (s₀ - r) (s₀ + r) (δ / 2) (by positivity),
      htk.eventually (eventually_gt_atTop (r - s₀))] with k hk hk0 t ht
    have hs : t - tk k ∈ Icc (s₀ - r) (s₀ + r) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have htpos : 0 < t := by linarith [ht.1]
    have hVball : ∀ x ∈ Metric.ball x₀ r, δ / 2 ≤ V t x := by
      intro x hx
      have h1 := hk (t - tk k) hs x (hballΩ hx)
      have h2 := hbox (t - tk k) hs x hx
      rw [show tk k + (t - tk k) = t by ring, abs_lt] at h1
      linarith [h1.1]
    calc η = ∫ _ in Metric.ball x₀ r, δ / 2 := by
          rw [setIntegral_const, smul_eq_mul, hη, mul_comm]
      _ ≤ ∫ x in Metric.ball x₀ r, V t x :=
          setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
            ((hV_int t htpos).mono_set hballΩ) measurableSet_ball hVball
      _ ≤ ∫ x in Ω, V t x :=
          setIntegral_mono_set (hV_int t htpos)
            ((ae_restrict_iff' hΩo.measurableSet).2
              (Eventually.of_forall fun x hx ↦ hV_nonneg t htpos x hx))
            (Eventually.of_forall hballΩ)
  -- hence the tail integrals stay above `2 r η`
  have htail : ∀ᶠ k in atTop, 2 * r * η ≤ ∫ t in Ioi (tk k + (s₀ - r)), ∫ x in Ω, V t x := by
    filter_upwards [hlow, htk.eventually (eventually_gt_atTop (max c 0 + r - s₀))] with k hk hkc
    have hT : max c 0 < tk k + (s₀ - r) := by linarith
    have hTc : c < tk k + (s₀ - r) := lt_of_le_of_lt (le_max_left _ _) hT
    have hT0 : 0 < tk k + (s₀ - r) := lt_of_le_of_lt (le_max_right _ _) hT
    have hIT : IntegrableOn (fun t ↦ ∫ x in Ω, V t x) (Ioi (tk k + (s₀ - r))) :=
      hI.mono_set (Ioi_subset_Ioi hTc.le)
    have hnn : ∀ t ∈ Ioi (tk k + (s₀ - r)), 0 ≤ ∫ x in Ω, V t x := fun t ht ↦
      setIntegral_nonneg hΩo.measurableSet fun x hx ↦ hV_nonneg t (hT0.trans ht) x hx
    calc 2 * r * η = ∫ _ in Ioc (tk k + (s₀ - r)) (tk k + (s₀ + r)), η := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith)]
          ring
      _ ≤ ∫ t in Ioc (tk k + (s₀ - r)) (tk k + (s₀ + r)), ∫ x in Ω, V t x :=
          setIntegral_mono_on (integrableOn_const measure_Ioc_lt_top.ne)
            (hIT.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc hk
      _ ≤ ∫ t in Ioi (tk k + (s₀ - r)), ∫ x in Ω, V t x :=
          setIntegral_mono_set hIT
            ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hnn))
            (Eventually.of_forall Ioc_subset_Ioi_self)
  -- but the tail integrals tend to zero
  have hzero : Tendsto (fun k ↦ ∫ t in Ioi (tk k + (s₀ - r)), ∫ x in Ω, V t x) atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero (tendsto_atTop_add_const_right _ _ htk)
  have hsmall := hzero.eventually (gt_mem_nhds (show (0 : ℝ) < 2 * r * η by positivity))
  obtain ⟨k, hk1, hk2⟩ := (htail.and hsmall).exists
  linarith

end Dockery.Proof
