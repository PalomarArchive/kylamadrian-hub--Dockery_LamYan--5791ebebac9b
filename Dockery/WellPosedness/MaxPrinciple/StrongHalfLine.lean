/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Frozen.Defs.IsParabolicC21On
public import Dockery.WellPosedness.MaxPrinciple.Strong
import TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.LocalExtr

/-!
# Interior positivity propagation on a time half-line `(a, ∞)`

The strong maximum principle `Dockery.Internal.SMP.pos_of_pos` is stated for entire
solutions (`t ∈ ℝ`). Its proof only uses times after the initial time, so it holds verbatim on a
half-line `(a, ∞)`: if `z ≥ 0` is a `C^{2,1}` solution of `∂ₜz = δΔz + cz` on `(a, ∞) × Ω`
(`Ω` open connected, `δ > 0`, `|c| ≤ C`) and `z(s, y) > 0` for some `s > a`, `y ∈ Ω`, then
`z > 0` on `(s, ∞) × Ω` (`pos_of_pos`). The proofs are those of
`Dockery.WellPosedness.MaxPrinciple.StrongStep` and `Dockery.WellPosedness.MaxPrinciple.Strong`,
with the hypotheses restricted to `t > a`.

## References

* G. M. Lieberman, *Second Order Parabolic Differential Equations*, World Scientific, 1996,
  Chapter II, Section 2, Lemma 2.6 and Theorem 2.7.
* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §1, (H) (the solution of (1.1) has `uᵢ > 0` for
  `t > 0`).
-/

public section

namespace Dockery.Internal.A2.Local

open Set Real Metric Filter Topology Dockery.Internal.SMP
open scoped Laplacian

variable {n : ℕ}

/-- **One propagation step.** -/
theorem pos_of_le_on_ball_local {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) {δ C : ℝ}
    (hδ : 0 < δ) (hC : 0 ≤ C) {c z : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {a : ℝ} (hcb : ∀ t > a, ∀ x ∈ Ω, |c t x| ≤ C) (hz : IsParabolicC21On (Ioi a) Ω z)
    (hnn : ∀ t > a, ∀ x ∈ Ω, 0 ≤ z t x)
    (heq : ∀ t > a, ∀ x ∈ Ω, deriv (fun s ↦ z s x) t = δ * Δ (z t) x + c t x * z t x)
    {y : EuclideanSpace ℝ (Fin n)} {R ρ : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R)
    (hball : closedBall y R ⊆ Ω) {s η h : ℝ} (hsa : a < s) (hη : 0 < η)
    (hlow : ∀ x ∈ ball y ρ, η ≤ z s x)
    (hh : 0 < h) (hsmall : C * h + n * R ^ 2 / (2 * ρ ^ 2) < 3 * R ^ 2 / (32 * δ * h)) :
    ∀ x ∈ closedBall y (R / 2), 0 < z (s + h) x := by
  have hR : 0 < R := hρ.trans_le hρR
  have hsτ : ∀ τ : ℝ, 0 ≤ τ → s + τ > a := fun τ hτ ↦ by linarith
  have hsa' : s > a := by simpa using hsτ 0 le_rfl
  clear hsa
  set τ₀ : ℝ := ρ ^ 2 * h / R ^ 2 with hτ₀def
  have hτ₀ : 0 < τ₀ := by positivity
  have hRτ : R ^ 2 * τ₀ = ρ ^ 2 * h := by rw [hτ₀def]; field_simp
  have hτ₀h : τ₀ ≤ h := by
    have : ρ ^ 2 * h ≤ R ^ 2 * h := by gcongr
    exact le_of_mul_le_mul_left (by linarith) (pow_pos hR 2)
  set μ : ℝ := C + n / (2 * τ₀) with hμdef
  have hμ : 0 ≤ μ := by positivity
  set κ : ℝ := Real.exp (-(R ^ 2) / (4 * δ * (h + τ₀))) with hκdef
  have hκ : 0 < κ := Real.exp_pos _
  set Ψ := gaussBarrier η μ δ τ₀ κ y with hΨdef
  set u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun τ x ↦ Ψ τ x - z (s + τ) x with hudef
  have hq : ∀ τ : ℝ, 0 ≤ τ → 0 < 4 * δ * (τ + τ₀) := fun τ hτ ↦ by positivity
  have hzc := hz.2.2.1
  -- the comparison
  have key : ∀ ⦃τ⦄, τ ∈ Icc 0 h → ∀ ⦃x⦄, x ∈ closedBall y R → u τ x ≤ 0 := by
    refine TauCeti.le_of_deriv_nonpos_of_isLocalMax_le_parabolicBoundary
      (isCompact_closedBall y R) ?_ ?_ ?_ ?_ ?_
    · -- continuity
      have h1 := continuousOn_gaussBarrier η μ δ τ₀ κ y
        (S := Icc 0 h) (fun τ hτ ↦ (hq τ hτ.1).ne')
      have h2 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ z (s + p.1) p.2)
          (Icc 0 h ×ˢ closedBall y R) :=
        hzc.comp (Continuous.continuousOn (by fun_prop))
          (show MapsTo (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ (s + p.1, p.2))
            (Icc 0 h ×ˢ closedBall y R) (Ioi a ×ˢ Ω) from fun p hp ↦
              ⟨show a < s + p.1 by linarith [hp.1.1], hball hp.2⟩)
      exact (h1.mono (prod_mono le_rfl (subset_univ _))).sub h2
    · intro τ hτ x hx
      have hxΩ : x ∈ Ω := hball (interior_subset hx)
      exact (hasDerivAt_gaussBarrier η μ δ τ₀ κ τ y x (hq τ hτ.1.le).ne').differentiableAt.sub
        ((hz.1 (s + τ) (hsτ τ hτ.1.le) x hxΩ).hasDerivAt.comp_const_add s τ).differentiableAt
    · intro τ hτ x hx hmax hpos
      have hxΩ : x ∈ Ω := hball (interior_subset hx)
      have hzc2 : ContDiffAt ℝ 2 (z (s + τ)) x :=
        (hz.2.1 (s + τ) (hsτ τ hτ.1.le)).contDiffAt (hΩ.mem_nhds hxΩ)
      have hΨc2 : ContDiffAt ℝ 2 (Ψ τ) x := (contDiff_gaussBarrier η μ δ τ₀ κ τ y).contDiffAt
      have hlap : Δ (Ψ τ - z (s + τ)) x ≤ 0 :=
        TauCeti.laplacian_nonpos_of_isLocalMax (hΨc2.sub hzc2) hmax
      rw [hΨc2.laplacian_sub hzc2, hΨdef, laplacian_gaussBarrier] at hlap
      have hd := (hasDerivAt_gaussBarrier η μ δ τ₀ κ τ y x (hq τ hτ.1.le).ne').sub
        ((hz.1 (s + τ) (hsτ τ hτ.1.le) x hxΩ).hasDerivAt.comp_const_add s τ)
      have hderiv : deriv (fun σ ↦ u σ x) τ = _ := hd.deriv
      rw [hderiv, heq (s + τ) (hsτ τ hτ.1.le) x hxΩ]
      have hpos' : z (s + τ) x < Ψ τ x := by simp only [hudef] at hpos; linarith
      set D := ‖x - y‖ ^ 2
      set q := 4 * δ * (τ + τ₀) with hqdef
      have hq0 : 0 < q := hq τ hτ.1.le
      set P := η * Real.exp (-μ * τ - D / q) with hPdef
      have hP : 0 < P := by positivity
      have hΨx : Ψ τ x = P - η * κ := by
        simp only [hΨdef, gaussBarrier, hPdef]; ring
      have hzx := hnn (s + τ) (hsτ τ hτ.1.le) x hxΩ
      have hcx := abs_le.mp (hcb (s + τ) (hsτ τ hτ.1.le) x hxΩ)
      have hA : -μ + D * (4 * δ) / q ^ 2 - δ * (4 * D / q ^ 2 - 2 * n / q) + C ≤ 0 := by
        have e : -μ + D * (4 * δ) / q ^ 2 - δ * (4 * D / q ^ 2 - 2 * n / q) + C =
            n / (2 * (τ + τ₀)) - n / (2 * τ₀) := by
          have h1 : τ + τ₀ ≠ 0 := by linarith [hτ.1]
          have h2 : τ₀ ≠ 0 := hτ₀.ne'
          have h3 : δ ≠ 0 := hδ.ne'
          rw [hμdef, hqdef]; field_simp; ring
        rw [e, sub_nonpos]
        gcongr
        linarith [hτ.1]
      have hPA := mul_nonpos_of_nonneg_of_nonpos hP.le hA
      have hcz : -(C * z (s + τ) x) ≤ c (s + τ) x * z (s + τ) x := by
        have := mul_le_mul_of_nonneg_right hcx.1 hzx
        linarith
      clear hsa' hsτ
      have hCz : C * z (s + τ) x ≤ C * Ψ τ x := mul_le_mul_of_nonneg_left hpos'.le hC
      have hηκ : 0 ≤ C * (η * κ) := by positivity
      nlinarith
    · intro x hx
      simp only [hudef, add_zero, sub_nonpos, hΨdef, gaussBarrier, mul_zero, zero_sub, zero_add]
      by_cases hxρ : x ∈ ball y ρ
      · have h1 : Real.exp (-(‖x - y‖ ^ 2 / (4 * δ * τ₀))) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by
            have : 0 ≤ ‖x - y‖ ^ 2 / (4 * δ * τ₀) := by positivity
            linarith)
        have := hlow x hxρ
        nlinarith
      · have hd : ρ ≤ ‖x - y‖ := by
          rw [mem_ball, dist_eq_norm, not_lt] at hxρ; exact hxρ
        have hle : Real.exp (-(‖x - y‖ ^ 2 / (4 * δ * τ₀))) ≤ κ := by
          rw [hκdef, Real.exp_le_exp, neg_div, neg_le_neg_iff,
            div_le_div_iff₀ (by positivity) (by positivity)]
          have hρ2 : ρ ^ 2 ≤ ‖x - y‖ ^ 2 := by gcongr
          have : R ^ 2 * (4 * δ * τ₀) = 4 * δ * (ρ ^ 2 * h) := by rw [← hRτ]; ring
          rw [this]
          have : ρ ^ 2 * h ≤ ‖x - y‖ ^ 2 * (h + τ₀) := by nlinarith
          nlinarith
        have := hnn s hsa' x (hball hx)
        have : 0 ≤ η * (κ - Real.exp (-(‖x - y‖ ^ 2 / (4 * δ * τ₀)))) :=
          mul_nonneg hη.le (by linarith)
        linarith
    · intro τ hτ x hx
      have hxsph := frontier_closedBall_subset_sphere hx
      have hxs : ‖x - y‖ = R := by rw [← dist_eq_norm]; exact mem_sphere.mp hxsph
      have hz0 := hnn (s + τ) (hsτ τ hτ.1) x (hball (sphere_subset_closedBall hxsph))
      simp only [hudef, sub_nonpos, hΨdef, gaussBarrier]
      have hle : Real.exp (-μ * τ - ‖x - y‖ ^ 2 / (4 * δ * (τ + τ₀))) ≤ κ := by
        rw [hκdef, Real.exp_le_exp, hxs]
        have h1 : R ^ 2 / (4 * δ * (h + τ₀)) ≤ R ^ 2 / (4 * δ * (τ + τ₀)) := by
          have := hq τ hτ.1
          gcongr
          exact hτ.2
        have h2 : 0 ≤ μ * τ := mul_nonneg hμ hτ.1
        rw [neg_div]
        linarith
      nlinarith [mul_nonneg hη.le (sub_nonneg.mpr hle)]
  intro x hx
  have hxK : x ∈ closedBall y R := closedBall_subset_closedBall (by linarith) hx
  have hk := key ⟨hh.le, le_rfl⟩ hxK
  simp only [hudef, sub_nonpos] at hk
  refine lt_of_lt_of_le ?_ hk
  simp only [hΨdef, gaussBarrier]
  apply mul_pos hη
  rw [sub_pos, hκdef, Real.exp_lt_exp]
  have hD : ‖x - y‖ ^ 2 ≤ R ^ 2 / 4 := by
    have h1 : ‖x - y‖ ≤ R / 2 := by rw [← dist_eq_norm]; exact mem_closedBall.mp hx
    have h0 : 0 ≤ ‖x - y‖ := norm_nonneg _
    nlinarith
  have hμh : μ * h = C * h + n * R ^ 2 / (2 * ρ ^ 2) := by
    have : ρ ≠ 0 := hρ.ne'
    have : R ≠ 0 := hR.ne'
    have : h ≠ 0 := hh.ne'
    rw [hμdef, hτ₀def]; field_simp
  set q' := 4 * δ * (h + τ₀) with hq'
  have hq'0 : 0 < q' := hq h hh.le
  have hq'le : q' ≤ 8 * δ * h := by rw [hq']; nlinarith
  have h3 : 3 * R ^ 2 / (32 * δ * h) ≤ (R ^ 2 - ‖x - y‖ ^ 2) / q' := by
    calc 3 * R ^ 2 / (32 * δ * h) = (3 * R ^ 2 / 4) / (8 * δ * h) := by
          field_simp; ring
      _ ≤ (3 * R ^ 2 / 4) / q' := by gcongr
      _ ≤ (R ^ 2 - ‖x - y‖ ^ 2) / q' := by gcongr; linarith
  rw [sub_div] at h3
  rw [neg_div]
  nlinarith


/-- The standing hypotheses on `(a, ∞)`: `z ≥ 0` is a `C^{2,1}` solution of `∂ₜz = δΔz + cz` on
`(a, ∞) × Ω`,
`Ω` open, `δ > 0`, `|c| ≤ C`. -/
structure DataI (Ω : Set (EuclideanSpace ℝ (Fin n))) (δ C : ℝ)
    (c z : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (a : ℝ) : Prop where
  isOpen : IsOpen Ω
  pos_δ : 0 < δ
  nonneg_C : 0 ≤ C
  abs_c_le : ∀ t > a, ∀ x ∈ Ω, |c t x| ≤ C
  reg : IsParabolicC21On (Ioi a) Ω z
  nonneg : ∀ t > a, ∀ x ∈ Ω, 0 ≤ z t x
  eq : ∀ t > a, ∀ x ∈ Ω, deriv (fun s ↦ z s x) t = δ * Δ (z t) x + c t x * z t x

/-- The step, with `h₀` depending only on `ρ`, `R` (and `C`, `δ`, `n`). -/
theorem step {Ω : Set (EuclideanSpace ℝ (Fin n))} {δ C : ℝ}
    {c z : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {a : ℝ} (H : DataI Ω δ C c z a)
    {y : EuclideanSpace ℝ (Fin n)} {R ρ : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R)
    (hball : closedBall y R ⊆ Ω) :
    ∃ h₀ > 0, ∀ s η : ℝ, a < s → 0 < η → (∀ x ∈ ball y ρ, η ≤ z s x) → ∀ h ∈ Ioc 0 h₀,
      ∀ x ∈ closedBall y (R / 2), 0 < z (s + h) x := by
  obtain ⟨h₀, hh₀, hsm⟩ :=
    Dockery.Internal.SMP.exists_small (n := n) H.pos_δ H.nonneg_C hρ (hρ.trans_le hρR)
  exact ⟨h₀, hh₀, fun s η hs hη hlow h hh ↦ pos_of_le_on_ball_local H.isOpen H.pos_δ
    H.nonneg_C H.abs_c_le H.reg H.nonneg H.eq hρ hρR hball hs hη hlow hh.1 (hsm h hh)⟩

/-- A positive value gives a positive lower bound on a small ball. -/
theorem exists_lower_bound {Ω : Set (EuclideanSpace ℝ (Fin n))} {δ C : ℝ}
    {c z : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {a : ℝ} (H : DataI Ω δ C c z a)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Ω) {s : ℝ} (hs : a < s) (hpos : 0 < z s y)
    {R : ℝ} (hR : 0 < R) : ∃ ρ > 0, ρ ≤ R ∧ ∃ η > 0, ∀ x ∈ ball y ρ, η ≤ z s x := by
  have hc : ContinuousAt (z s) y :=
    ((H.reg.2.1 s hs).continuousOn).continuousAt (H.isOpen.mem_nhds hy)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp
    (hc.eventually (lt_mem_nhds (half_lt_self hpos)))
  refine ⟨min ε R, lt_min hε hR, min_le_right _ _, z s y / 2, by positivity,
    fun x hx ↦ (hball ?_).le⟩
  exact (mem_ball.mp hx).trans_le (min_le_left _ _)

/-- Positivity on a closed ball inside `Ω` gives a positive lower bound there. -/
theorem exists_lower_bound_closedBall {Ω : Set (EuclideanSpace ℝ (Fin n))} {δ C : ℝ}
    {c z : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {a : ℝ} (H : DataI Ω δ C c z a)
    {y : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 ≤ r) (hball : closedBall y r ⊆ Ω) {t : ℝ}
    (ht : a < t) (hpos : ∀ x ∈ closedBall y r, 0 < z t x) : ∃ η > 0, ∀ x ∈ ball y r, η ≤ z t x := by
  obtain ⟨x₁, hx₁, hmin⟩ := (isCompact_closedBall y r).exists_isMinOn
    ⟨y, mem_closedBall_self hr⟩ ((H.reg.2.1 t ht).continuousOn.mono hball)
  exact ⟨z t x₁, hpos x₁ hx₁, fun x hx ↦ hmin (ball_subset_closedBall hx)⟩

/-- **Forward propagation at a point.** -/
theorem pos_forward {Ω : Set (EuclideanSpace ℝ (Fin n))} {δ C : ℝ}
    {c z : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {a : ℝ} (H : DataI Ω δ C c z a)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Ω) {s : ℝ} (hsa : a < s) (hpos : 0 < z s y) :
    ∀ t ≥ s, 0 < z t y := by
  obtain ⟨R, hR, hball⟩ := Dockery.Internal.SMP.exists_closedBall_subset H.isOpen hy
  obtain ⟨ρ, hρ, hρR, η, hη, hlow⟩ := exists_lower_bound H hy hsa hpos hR
  obtain ⟨h₀, hh₀, hst₀⟩ := step H hρ hρR hball
  obtain ⟨h₁, hh₁, hst₁⟩ := step H (half_pos hR) (half_le_self hR.le) hball
  have hyc : y ∈ closedBall y (R / 2) := mem_closedBall_self (by positivity)
  have hcb : closedBall y (R / 2) ⊆ Ω := (closedBall_subset_closedBall (by linarith)).trans hball
  have hgt : ∀ k : ℕ, a < s + h₀ + k * h₁ := fun k ↦ by
    have : (0 : ℝ) ≤ k * h₁ := by positivity
    linarith
  -- positivity on `B̄(y, R/2)` at `s + h₀ + k h₁`, then at any time `≥ s + h₀ + k h₁` before the
  -- next grid point
  have hgrid : ∀ k : ℕ, ∀ x ∈ closedBall y (R / 2), 0 < z (s + h₀ + k * h₁) x := by
    intro k
    induction k with
    | zero =>
      intro x hx
      simpa using hst₀ s η hsa hη hlow h₀ ⟨hh₀, le_rfl⟩ x hx
    | succ k ih =>
      obtain ⟨η', hη', hlow'⟩ := exists_lower_bound_closedBall H (by positivity) hcb (hgt k) ih
      intro x hx
      have := hst₁ _ η' (hgt k) hη' hlow' h₁ ⟨hh₁, le_rfl⟩ x hx
      convert this using 2
      push_cast; ring
  intro t ht
  rcases ht.eq_or_lt with rfl | ht
  · exact hpos
  by_cases ht₀ : t ≤ s + h₀
  · simpa using hst₀ s η hsa hη hlow (t - s) ⟨by linarith, by linarith⟩ y hyc
  replace ht₀ := not_le.mp ht₀
  set q : ℝ := (t - s - h₀) / h₁ with hq
  have hq0 : 0 ≤ q := by rw [hq]; exact div_nonneg (by linarith) hh₁.le
  set k : ℕ := ⌊q⌋₊
  have hk1 : (k : ℝ) ≤ q := Nat.floor_le hq0
  have hk2 : q < k + 1 := Nat.lt_floor_add_one q
  have hle : s + h₀ + k * h₁ ≤ t := by
    have := mul_le_mul_of_nonneg_right hk1 hh₁.le
    rw [hq, div_mul_cancel₀ _ hh₁.ne'] at this; linarith
  have hlt : t < s + h₀ + k * h₁ + h₁ := by
    have := mul_lt_mul_of_pos_right hk2 hh₁
    rw [hq, div_mul_cancel₀ _ hh₁.ne'] at this; linarith
  rcases hle.eq_or_lt with heq | hlt'
  · rw [← heq]; exact hgrid k y hyc
  obtain ⟨η', hη', hlow'⟩ := exists_lower_bound_closedBall H (by positivity) hcb (hgt k) (hgrid k)
  have := hst₁ _ η' (hgt k) hη' hlow' (t - (s + h₀ + k * h₁)) ⟨by linarith, by linarith⟩ y hyc
  simpa using this

/-- **Spreading to a neighbourhood.** -/
theorem pos_near {Ω : Set (EuclideanSpace ℝ (Fin n))} {δ C : ℝ}
    {c z : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {a : ℝ} (H : DataI Ω δ C c z a)
    {x : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 < R) (hball : closedBall x R ⊆ Ω) {s : ℝ}
    (hsa : a ≤ s) (hpos : ∀ t > s, 0 < z t x) :
    ∀ x' ∈ closedBall x (R / 2), ∀ t > s, 0 < z t x' := by
  intro x' hx' t ht
  have hx : x ∈ Ω := hball (mem_closedBall_self hR.le)
  have hx'Ω : x' ∈ Ω := hball (closedBall_subset_closedBall (by linarith) hx')
  set s₁ := (s + t) / 2 with hs₁
  have hs₁a : a < s₁ := by rw [hs₁]; linarith
  obtain ⟨ρ, hρ, hρR, η, hη, hlow⟩ :=
    exists_lower_bound H hx hs₁a (hpos s₁ (by rw [hs₁]; linarith)) hR
  obtain ⟨h₀, hh₀, hst⟩ := step H hρ hρR hball
  set h := min h₀ ((t - s) / 2)
  have hh : 0 < h := lt_min hh₀ (by linarith)
  have h1 := hst s₁ η hs₁a hη hlow h ⟨hh, min_le_left _ _⟩ x' hx'
  exact pos_forward H hx'Ω (by linarith) h1 t
    (by have := min_le_right h₀ ((t - s) / 2); rw [hs₁]; linarith)

/-- **Strong maximum principle, positivity form.** If `z(s, y) > 0` for some `y ∈ Ω`, then
`z > 0` on `(s, ∞) × Ω`. -/
theorem pos_of_pos {Ω : Set (EuclideanSpace ℝ (Fin n))} {δ C : ℝ}
    {c z : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {a : ℝ} (H : DataI Ω δ C c z a)
    (hconn : IsConnected Ω) {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Ω) {s : ℝ} (hsa : a < s)
    (hpos : 0 < z s y) :
    ∀ t > s, ∀ x ∈ Ω, 0 < z t x := by
  set S : Set (EuclideanSpace ℝ (Fin n)) := {x | x ∈ Ω ∧ ∀ t > s, 0 < z t x} with hS
  have hyS : y ∈ S := ⟨hy, fun t ht ↦ pos_forward H hy hsa hpos t ht.le⟩
  have hSo : IsOpen S := by
    refine Metric.isOpen_iff.mpr fun x hx ↦ ?_
    obtain ⟨R, hR, hball⟩ := Dockery.Internal.SMP.exists_closedBall_subset H.isOpen hx.1
    refine ⟨R / 2, by positivity, fun x' hx' ↦ ?_⟩
    have hx'c : x' ∈ closedBall x (R / 2) := ball_subset_closedBall hx'
    exact ⟨hball (closedBall_subset_closedBall (by linarith) hx'c),
      pos_near H hR hball hsa.le hx.2 x' hx'c⟩
  have hTo : IsOpen (Ω \ S) := by
    refine Metric.isOpen_iff.mpr fun x hx ↦ ?_
    obtain ⟨R, hR, hball⟩ := Dockery.Internal.SMP.exists_closedBall_subset H.isOpen hx.1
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
    exact pos_near H (half_pos hR) hball' hsa.le hx'S.2 x hxx' t ht
  intro t ht x hx
  by_contra hneg
  have hxT : x ∈ Ω \ S := ⟨hx, fun h ↦ hneg (h.2 t ht)⟩
  obtain ⟨w, hwΩ, hwS, hwT⟩ := hconn.isPreconnected S (Ω \ S) hSo hTo
    (fun w hw ↦ by by_cases h : w ∈ S; exacts [Or.inl h, Or.inr ⟨hw, h⟩])
    ⟨y, hy, hyS⟩ ⟨x, hx, hxT⟩
  exact hwT.2 hwS

end Dockery.Internal.A2.Local
