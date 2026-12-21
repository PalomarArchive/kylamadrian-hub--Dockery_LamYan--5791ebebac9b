/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Order.MonotoneConvergence

/-!
# A dissipated quantity vanishes on every limiting trajectory (entropy form)

Variant of `Dockery.Proof.eq_zero_of_integrable_of_translates` used for the rate-ratio criterion:
since `ℋ ≥ 0`, the time integral of `⟨R² + |W|² + |B|² + ∫₀^∞|Y_s|² ds⟩` over `[1, ∞)` is
finite, and this forces `∇M = 0` and `B = 0` on every limiting trajectory.

Instead of the time-integrability of `∫_Ω V`, the hypothesis is an entropy `ℋ ≥ 0` with
`κ ∫_Ω D(t) ≤ −ℋ'(t)` and `0 ≤ V ≤ D` pointwise; only `D(t)` has to be integrable in space. This
avoids any measurability of `V` (which contains an `s`-integral). On a window where the limit `W`
is positive, `ℋ` drops by a fixed amount (mean value theorem), which is impossible for `ℋ`
nonincreasing and bounded below along `t_k → ∞`.

## Main statements

* `Dockery.Proof.antitoneOn_of_entropy`, `Dockery.Proof.eq_zero_of_entropy_of_translates`.

-/

public section

namespace Dockery.Proof

open Set Filter Topology MeasureTheory

/-- An entropy with nonpositive derivative on `[c, ∞)` is nonincreasing there. -/
theorem antitoneOn_of_entropy {ℋ ℋ' : ℝ → ℝ} {c : ℝ}
    (hderiv : ∀ t ≥ c, HasDerivAt ℋ (ℋ' t) t) (hneg : ∀ t ≥ c, ℋ' t ≤ 0) :
    ∀ a ≥ c, ∀ b ≥ a, ℋ b ≤ ℋ a := by
  intro a ha b hab
  rcases eq_or_lt_of_le hab with h | h
  · rw [h]
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope ℋ ℋ' h
    (fun t ht ↦ (hderiv t (ha.trans ht.1)).continuousAt.continuousWithinAt)
    (fun t ht ↦ hderiv t (ha.trans ht.1.le))
  have h1 := hneg ξ (ha.trans hξ.1.le)
  rw [hslope, div_nonpos_iff] at h1
  rcases h1 with h1 | h1
  · linarith [h1.2]
  · linarith [h1.1]

/-- **A dissipated quantity vanishes on the limiting trajectory** (entropy form). -/
theorem eq_zero_of_entropy_of_translates {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : IsOpen Ω) {ℋ ℋ' : ℝ → ℝ} {c κ : ℝ} (hκ : 0 < κ)
    (hderiv : ∀ t ≥ c, HasDerivAt ℋ (ℋ' t) t) (hlow : ∀ t ≥ c, 0 ≤ ℋ t)
    {V D W : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hD : ∀ t ≥ c, IntegrableOn (D t) Ω)
    (hVD : ∀ t ≥ c, ∀ x ∈ Ω, 0 ≤ V t x ∧ V t x ≤ D t x)
    (hdiss : ∀ t ≥ c, κ * ∫ x in Ω, D t x ≤ -ℋ' t)
    (hW : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ W q.1 q.2) (univ ×ˢ Ω))
    {tk : ℕ → ℝ} (htk : Tendsto tk atTop atTop)
    (hconv : ∀ a b : ℝ, ∀ ε > (0 : ℝ), ∀ᶠ k in atTop, ∀ s ∈ Icc a b, ∀ x ∈ Ω,
      |V (tk k + s) x - W s x| < ε) :
    ∀ s : ℝ, ∀ x ∈ Ω, W s x = 0 := by
  have hDnn : ∀ t ≥ c, ∀ x ∈ Ω, 0 ≤ D t x := fun t ht x hx ↦
    (hVD t ht x hx).1.trans (hVD t ht x hx).2
  have hneg : ∀ t ≥ c, ℋ' t ≤ 0 := fun t ht ↦ by
    have := hdiss t ht
    have : 0 ≤ ∫ x in Ω, D t x :=
      setIntegral_nonneg hΩo.measurableSet fun x hx ↦ hDnn t ht x hx
    nlinarith
  have hanti := antitoneOn_of_entropy hderiv hneg
  -- `W ≥ 0`
  have hW_nonneg : ∀ s : ℝ, ∀ x ∈ Ω, 0 ≤ W s x := by
    intro s x hx
    by_contra hneg'
    push Not at hneg'
    have hε : 0 < -W s x := by linarith
    obtain ⟨k, hk, hpos⟩ := ((hconv s s (-W s x) hε).and
      (htk.eventually (eventually_ge_atTop (c - s)))).exists
    have h1 := hk s ⟨le_rfl, le_rfl⟩ x hx
    have h2 := (hVD (tk k + s) (by linarith) x hx).1
    rw [abs_lt] at h1
    linarith [h1.1]
  intro s₀ x₀ hx₀
  by_contra hne
  have hpos : 0 < W s₀ x₀ := lt_of_le_of_ne (hW_nonneg s₀ x₀ hx₀) (Ne.symm hne)
  set δ : ℝ := W s₀ x₀ / 2 with hδ
  have hδpos : 0 < δ := by positivity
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
    exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, (Metric.mem_ball.1 hx).trans hr₁⟩
  set β : ℝ := volume.real (Metric.ball x₀ r) with hβ
  have hβpos : 0 < β := by
    rw [hβ, measureReal_def]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos volume x₀ hrpos).ne'
      measure_ball_lt_top.ne
  set η : ℝ := δ / 2 * β with hη
  have hηpos : 0 < η := by positivity
  -- along the sequence, `ℋ' ≤ -κη` on a window of length `2r`
  have hlowD : ∀ᶠ k in atTop, ∀ t ∈ Icc (tk k + (s₀ - r)) (tk k + (s₀ + r)),
      c ≤ t ∧ ℋ' t ≤ -(κ * η) := by
    filter_upwards [hconv (s₀ - r) (s₀ + r) (δ / 2) (by positivity),
      htk.eventually (eventually_ge_atTop (c + r - s₀))] with k hk hk0 t ht
    have hs : t - tk k ∈ Icc (s₀ - r) (s₀ + r) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have htc : c ≤ t := by linarith [ht.1]
    have hDball : ∀ x ∈ Metric.ball x₀ r, δ / 2 ≤ D t x := by
      intro x hx
      have h1 := hk (t - tk k) hs x (hballΩ hx)
      have h2 := hbox (t - tk k) hs x hx
      rw [show tk k + (t - tk k) = t by ring, abs_lt] at h1
      linarith [h1.1, (hVD t htc x (hballΩ hx)).2]
    have hη_le : η ≤ ∫ x in Ω, D t x :=
      calc η = ∫ _ in Metric.ball x₀ r, δ / 2 := by
            rw [setIntegral_const, smul_eq_mul, hη, mul_comm]
        _ ≤ ∫ x in Metric.ball x₀ r, D t x :=
            setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
              ((hD t htc).mono_set hballΩ) measurableSet_ball hDball
        _ ≤ ∫ x in Ω, D t x :=
            setIntegral_mono_set (hD t htc)
              ((ae_restrict_iff' hΩo.measurableSet).2
                (Eventually.of_forall fun x hx ↦ hDnn t htc x hx))
              (Eventually.of_forall hballΩ)
    refine ⟨htc, ?_⟩
    have := hdiss t htc
    nlinarith
  -- hence `ℋ` drops by `2rκη` across each window
  have hdrop : ∀ᶠ k in atTop, ℋ (tk k + (s₀ + r)) ≤ ℋ (tk k + (s₀ - r)) - 2 * r * (κ * η) := by
    filter_upwards [hlowD] with k hk
    have hab : tk k + (s₀ - r) < tk k + (s₀ + r) := by linarith
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope ℋ ℋ' hab
      (fun t ht ↦ (hderiv t (hk t ht).1).continuousAt.continuousWithinAt)
      (fun t ht ↦ hderiv t (hk t ⟨ht.1.le, ht.2.le⟩).1)
    have h1 := (hk ξ ⟨hξ.1.le, hξ.2.le⟩).2
    rw [hslope, div_le_iff₀ (by linarith)] at h1
    nlinarith
  -- but `ℋ` converges
  set g : ℝ → ℝ := fun t ↦ ℋ (max t c) with hg
  have hganti : Antitone g := fun a b hab ↦
    hanti (max a c) (le_max_right _ _) (max b c) (max_le_max hab le_rfl)
  have hgbdd : BddBelow (range g) := ⟨0, by
    rintro _ ⟨t, rfl⟩; exact hlow _ (le_max_right _ _)⟩
  have hglim := tendsto_atTop_ciInf hganti hgbdd
  have h1 : Tendsto (fun k ↦ g (tk k + (s₀ - r)) - g (tk k + (s₀ + r))) atTop (𝓝 0) := by
    have := (hglim.comp (tendsto_atTop_add_const_right _ (s₀ - r) htk)).sub
      (hglim.comp (tendsto_atTop_add_const_right _ (s₀ + r) htk))
    simpa using this
  have hgeq : ∀ᶠ k in atTop, g (tk k + (s₀ - r)) = ℋ (tk k + (s₀ - r)) ∧
      g (tk k + (s₀ + r)) = ℋ (tk k + (s₀ + r)) := by
    filter_upwards [htk.eventually (eventually_ge_atTop (c + r - s₀))] with k hk
    exact ⟨by simp only [hg]; rw [max_eq_left (by linarith)],
      by simp only [hg]; rw [max_eq_left (by linarith)]⟩
  have hsmall := h1.eventually (gt_mem_nhds (show (0 : ℝ) < 2 * r * (κ * η) by positivity))
  obtain ⟨k, hk1, hk2, hk3⟩ := (hdrop.and (hgeq.and hsmall)).exists
  rw [hk2.1, hk2.2] at hk3
  linarith

end Dockery.Proof
