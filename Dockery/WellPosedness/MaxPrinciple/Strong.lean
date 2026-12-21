/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Frozen.Inputs.InputSMP
public import Dockery.WellPosedness.MaxPrinciple.StrongStep

/-!
# The strong maximum principle `Dockery.InputSMP`, proved

Let `Ω ⊆ ℝⁿ` be open and connected, `δ > 0`, `|c| ≤ C`, and let `z ≥ 0` be a `C^{2,1}` solution
of `∂ₜz = δΔz + cz` on `ℝ × Ω`. If `z(s, y) > 0` for some `y ∈ Ω`, then `z(t, x) > 0` for all
`t > s` and `x ∈ Ω` (`pos_of_pos`). Hence a zero `z(t₀, x₀) = 0` forces `z = 0` on
`(−∞, t₀] × Ω` (`inputSMP_holds`).

Proof. One step (`Dockery.Internal.SMP.pos_of_le_on_ball`): a positive lower bound on a small ball
`B(y, ρ)` at time `s` gives positivity on `B̄(y, R/2)` at every time `s + h`, `0 < h ≤ h₀(ρ, R)`
(`B̄(y, R) ⊆ Ω`). Iterating the step with `ρ = R/2` and the compactness of `B̄(y, R/2)` gives
positivity at `y` for all later times (`pos_forward`); one more step gives positivity on a
neighbourhood (`pos_near`). The set of `x ∈ Ω` with `z(t, x) > 0` for all `t > s` is then open
and relatively closed in the connected set `Ω`. This follows the structure of Lieberman's proof
of Theorem 2.7 (a priori estimate Lemma 2.6, then propagation along paths that go forward in
time), with a Gaussian barrier.

## References

* G. M. Lieberman, *Second Order Parabolic Differential Equations*, World Scientific, 1996,
  Chapter II, Section 2, Lemma 2.6 and Theorem 2.7.
-/

public section

namespace Dockery.Internal.SMP

open Set Real Metric Filter Topology
open scoped Laplacian

variable {n : ℕ}

/-- The standing hypotheses: `z ≥ 0` is a `C^{2,1}` solution of `∂ₜz = δΔz + cz` on `ℝ × Ω`,
`Ω` open, `δ > 0`, `|c| ≤ C`. -/
structure Data (Ω : Set (EuclideanSpace ℝ (Fin n))) (δ C : ℝ)
    (c z : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) : Prop where
  isOpen : IsOpen Ω
  pos_δ : 0 < δ
  nonneg_C : 0 ≤ C
  abs_c_le : ∀ t : ℝ, ∀ x ∈ Ω, |c t x| ≤ C
  reg : IsParabolicC21On univ Ω z
  nonneg : ∀ t : ℝ, ∀ x ∈ Ω, 0 ≤ z t x
  eq : ∀ t : ℝ, ∀ x ∈ Ω, deriv (fun s ↦ z s x) t = δ * Δ (z t) x + c t x * z t x

/-- The smallness condition of the step holds for all small `h`. -/
theorem exists_small {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R) :
    ∃ h₀ > 0, ∀ h ∈ Ioc 0 h₀,
      C * h + n * R ^ 2 / (2 * ρ ^ 2) < 3 * R ^ 2 / (32 * δ * h) := by
  set K : ℝ := n * R ^ 2 / (2 * ρ ^ 2) with hK
  have hK0 : 0 ≤ K := by positivity
  set h₁ : ℝ := 3 * R ^ 2 / (32 * δ * (C + K + 1)) with hh₁
  have hh₁0 : 0 < h₁ := by positivity
  refine ⟨min 1 h₁, lt_min one_pos hh₁0, fun h hh ↦ ?_⟩
  have hh1 : h ≤ 1 := hh.2.trans (min_le_left _ _)
  have hhh : h ≤ h₁ := hh.2.trans (min_le_right _ _)
  have e : 3 * R ^ 2 / (32 * δ * h₁) = C + K + 1 := by
    rw [hh₁]; field_simp
  have : 3 * R ^ 2 / (32 * δ * h₁) ≤ 3 * R ^ 2 / (32 * δ * h) := by
    have := hh.1; gcongr
  nlinarith

/-- The step, with `h₀` depending only on `ρ`, `R` (and `C`, `δ`, `n`). -/
theorem step {Ω : Set (EuclideanSpace ℝ (Fin n))} {δ C : ℝ}
    {c z : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (H : Data Ω δ C c z)
    {y : EuclideanSpace ℝ (Fin n)} {R ρ : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R)
    (hball : closedBall y R ⊆ Ω) :
    ∃ h₀ > 0, ∀ s η : ℝ, 0 < η → (∀ x ∈ ball y ρ, η ≤ z s x) → ∀ h ∈ Ioc 0 h₀,
      ∀ x ∈ closedBall y (R / 2), 0 < z (s + h) x := by
  obtain ⟨h₀, hh₀, hsm⟩ := exists_small (n := n) H.pos_δ H.nonneg_C hρ (hρ.trans_le hρR)
  exact ⟨h₀, hh₀, fun s η hη hlow h hh ↦ pos_of_le_on_ball H.isOpen H.pos_δ H.nonneg_C
    H.abs_c_le H.reg H.nonneg H.eq hρ hρR hball hη hlow hh.1 (hsm h hh)⟩

/-- An interior point has a closed ball around it inside `Ω`. -/
theorem exists_closedBall_subset {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Ω) : ∃ R > 0, closedBall y R ⊆ Ω := by
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hΩ y hy
  exact ⟨ε / 2, by positivity, (closedBall_subset_ball (by linarith)).trans hsub⟩

/-- A positive value gives a positive lower bound on a small ball. -/
theorem exists_lower_bound {Ω : Set (EuclideanSpace ℝ (Fin n))} {δ C : ℝ}
    {c z : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (H : Data Ω δ C c z)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Ω) {s : ℝ} (hpos : 0 < z s y) {R : ℝ}
    (hR : 0 < R) : ∃ ρ > 0, ρ ≤ R ∧ ∃ η > 0, ∀ x ∈ ball y ρ, η ≤ z s x := by
  have hc : ContinuousAt (z s) y :=
    ((H.reg.2.1 s (mem_univ _)).continuousOn).continuousAt (H.isOpen.mem_nhds hy)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp
    (hc.eventually (lt_mem_nhds (half_lt_self hpos)))
  refine ⟨min ε R, lt_min hε hR, min_le_right _ _, z s y / 2, by positivity,
    fun x hx ↦ (hball ?_).le⟩
  exact (mem_ball.mp hx).trans_le (min_le_left _ _)

/-- Positivity on a closed ball inside `Ω` gives a positive lower bound there. -/
theorem exists_lower_bound_closedBall {Ω : Set (EuclideanSpace ℝ (Fin n))} {δ C : ℝ}
    {c z : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (H : Data Ω δ C c z)
    {y : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 ≤ r) (hball : closedBall y r ⊆ Ω) {t : ℝ}
    (hpos : ∀ x ∈ closedBall y r, 0 < z t x) : ∃ η > 0, ∀ x ∈ ball y r, η ≤ z t x := by
  obtain ⟨x₁, hx₁, hmin⟩ := (isCompact_closedBall y r).exists_isMinOn
    ⟨y, mem_closedBall_self hr⟩ ((H.reg.2.1 t (mem_univ _)).continuousOn.mono hball)
  exact ⟨z t x₁, hpos x₁ hx₁, fun x hx ↦ hmin (ball_subset_closedBall hx)⟩

/-- **Forward propagation at a point.** -/
theorem pos_forward {Ω : Set (EuclideanSpace ℝ (Fin n))} {δ C : ℝ}
    {c z : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (H : Data Ω δ C c z)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Ω) {s : ℝ} (hpos : 0 < z s y) :
    ∀ t ≥ s, 0 < z t y := by
  obtain ⟨R, hR, hball⟩ := exists_closedBall_subset H.isOpen hy
  obtain ⟨ρ, hρ, hρR, η, hη, hlow⟩ := exists_lower_bound H hy hpos hR
  obtain ⟨h₀, hh₀, hst₀⟩ := step H hρ hρR hball
  obtain ⟨h₁, hh₁, hst₁⟩ := step H (half_pos hR) (half_le_self hR.le) hball
  have hyc : y ∈ closedBall y (R / 2) := mem_closedBall_self (by positivity)
  have hcb : closedBall y (R / 2) ⊆ Ω := (closedBall_subset_closedBall (by linarith)).trans hball
  -- positivity on `B̄(y, R/2)` at `s + h₀ + k h₁`, then at any time `≥ s + h₀ + k h₁` before the
  -- next grid point
  have hgrid : ∀ k : ℕ, ∀ x ∈ closedBall y (R / 2), 0 < z (s + h₀ + k * h₁) x := by
    intro k
    induction k with
    | zero =>
      intro x hx
      simpa using hst₀ s η hη hlow h₀ ⟨hh₀, le_rfl⟩ x hx
    | succ k ih =>
      obtain ⟨η', hη', hlow'⟩ := exists_lower_bound_closedBall H (by positivity) hcb ih
      intro x hx
      have := hst₁ _ η' hη' hlow' h₁ ⟨hh₁, le_rfl⟩ x hx
      convert this using 2
      push_cast; ring
  intro t ht
  rcases ht.eq_or_lt with rfl | ht
  · exact hpos
  by_cases ht₀ : t ≤ s + h₀
  · simpa using hst₀ s η hη hlow (t - s) ⟨by linarith, by linarith⟩ y hyc
  replace ht₀ := not_le.mp ht₀
  set a : ℝ := (t - s - h₀) / h₁ with ha
  have ha0 : 0 ≤ a := by rw [ha]; exact div_nonneg (by linarith) hh₁.le
  set k : ℕ := ⌊a⌋₊
  have hk1 : (k : ℝ) ≤ a := Nat.floor_le ha0
  have hk2 : a < k + 1 := Nat.lt_floor_add_one a
  have hle : s + h₀ + k * h₁ ≤ t := by
    have := mul_le_mul_of_nonneg_right hk1 hh₁.le
    rw [ha, div_mul_cancel₀ _ hh₁.ne'] at this; linarith
  have hlt : t < s + h₀ + k * h₁ + h₁ := by
    have := mul_lt_mul_of_pos_right hk2 hh₁
    rw [ha, div_mul_cancel₀ _ hh₁.ne'] at this; linarith
  rcases hle.eq_or_lt with heq | hlt'
  · rw [← heq]; exact hgrid k y hyc
  obtain ⟨η', hη', hlow'⟩ := exists_lower_bound_closedBall H (by positivity) hcb (hgrid k)
  have := hst₁ _ η' hη' hlow' (t - (s + h₀ + k * h₁)) ⟨by linarith, by linarith⟩ y hyc
  simpa using this

/-- **Spreading to a neighbourhood.** -/
theorem pos_near {Ω : Set (EuclideanSpace ℝ (Fin n))} {δ C : ℝ}
    {c z : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (H : Data Ω δ C c z)
    {x : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 < R) (hball : closedBall x R ⊆ Ω) {s : ℝ}
    (hpos : ∀ t > s, 0 < z t x) : ∀ x' ∈ closedBall x (R / 2), ∀ t > s, 0 < z t x' := by
  intro x' hx' t ht
  have hx : x ∈ Ω := hball (mem_closedBall_self hR.le)
  have hx'Ω : x' ∈ Ω := hball (closedBall_subset_closedBall (by linarith) hx')
  set s₁ := (s + t) / 2 with hs₁
  obtain ⟨ρ, hρ, hρR, η, hη, hlow⟩ := exists_lower_bound H hx (hpos s₁ (by rw [hs₁]; linarith)) hR
  obtain ⟨h₀, hh₀, hst⟩ := step H hρ hρR hball
  set h := min h₀ ((t - s) / 2)
  have hh : 0 < h := lt_min hh₀ (by linarith)
  have h1 := hst s₁ η hη hlow h ⟨hh, min_le_left _ _⟩ x' hx'
  exact pos_forward H hx'Ω h1 t (by have := min_le_right h₀ ((t - s) / 2); rw [hs₁]; linarith)

/-- **Strong maximum principle, positivity form.** If `z(s, y) > 0` for some `y ∈ Ω`, then
`z > 0` on `(s, ∞) × Ω`. -/
theorem pos_of_pos {Ω : Set (EuclideanSpace ℝ (Fin n))} {δ C : ℝ}
    {c z : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (H : Data Ω δ C c z) (hconn : IsConnected Ω)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Ω) {s : ℝ} (hpos : 0 < z s y) :
    ∀ t > s, ∀ x ∈ Ω, 0 < z t x := by
  set S : Set (EuclideanSpace ℝ (Fin n)) := {x | x ∈ Ω ∧ ∀ t > s, 0 < z t x} with hS
  have hyS : y ∈ S := ⟨hy, fun t ht ↦ pos_forward H hy hpos t ht.le⟩
  have hSo : IsOpen S := by
    refine Metric.isOpen_iff.mpr fun x hx ↦ ?_
    obtain ⟨R, hR, hball⟩ := exists_closedBall_subset H.isOpen hx.1
    refine ⟨R / 2, by positivity, fun x' hx' ↦ ?_⟩
    have hx'c : x' ∈ closedBall x (R / 2) := ball_subset_closedBall hx'
    exact ⟨hball (closedBall_subset_closedBall (by linarith) hx'c),
      pos_near H hR hball hx.2 x' hx'c⟩
  have hTo : IsOpen (Ω \ S) := by
    refine Metric.isOpen_iff.mpr fun x hx ↦ ?_
    obtain ⟨R, hR, hball⟩ := exists_closedBall_subset H.isOpen hx.1
    refine ⟨R / 4, by positivity, fun x' hx' ↦ ?_⟩
    have hd : dist x' x < R / 4 := mem_ball.mp hx'
    have hx'Ω : x' ∈ Ω := hball (ball_subset_closedBall
      (mem_ball.mpr (by linarith)))
    refine ⟨hx'Ω, fun hx'S ↦ hx.2 ⟨hx.1, fun t ht ↦ ?_⟩⟩
    have hball' : closedBall x' (R / 2) ⊆ Ω := by
      refine (closedBall_subset_closedBall' ?_).trans hball
      linarith
    have hxx' : x ∈ closedBall x' (R / 2 / 2) := by
      rw [mem_closedBall, dist_comm]; linarith
    exact pos_near H (half_pos hR) hball' hx'S.2 x hxx' t ht
  intro t ht x hx
  by_contra hneg
  have hxT : x ∈ Ω \ S := ⟨hx, fun h ↦ hneg (h.2 t ht)⟩
  obtain ⟨w, hwΩ, hwS, hwT⟩ := hconn.isPreconnected S (Ω \ S) hSo hTo
    (fun w hw ↦ by by_cases h : w ∈ S; exacts [Or.inl h, Or.inr ⟨hw, h⟩])
    ⟨y, hy, hyS⟩ ⟨x, hx, hxT⟩
  exact hwT.2 hwS

/-- **`Dockery.InputSMP` holds.** -/
theorem inputSMP_holds : Dockery.InputSMP := by
  intro n Ω hΩ hconn δ hδ c ⟨C, hC⟩ z hz hnn heq t₀ x₀ hx₀ hz0 t ht x hx
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC t₀ x₀ hx₀)
  have H : Data Ω δ C c z := ⟨hΩ, hδ, hC0, hC, hz, hnn, heq⟩
  by_contra hne
  have hpos : 0 < z t x := lt_of_le_of_ne (hnn t x hx) (Ne.symm hne)
  -- a strictly earlier time with `z(·, x) > 0`
  obtain ⟨t', ht', hpos'⟩ : ∃ t' < t₀, 0 < z t' x := by
    rcases ht.lt_or_eq with ht | rfl
    · exact ⟨t, ht, hpos⟩
    have hc : ContinuousAt (fun s ↦ z s x) t :=
      (hz.1 t (mem_univ _) x hx).continuousAt
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (hc.eventually (lt_mem_nhds hpos))
    refine ⟨t - ε / 2, by linarith, hball ?_⟩
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  exact (pos_of_pos H hconn hx hpos' t₀ ht' x₀ hx₀).ne' hz0

end Dockery.Internal.SMP
