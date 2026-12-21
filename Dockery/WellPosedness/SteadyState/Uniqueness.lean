/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Frozen.Defs.IsPositiveSteadyState
public import Dockery.WellPosedness.SteadyState.Comparison

/-!
# Uniqueness of the positive solution of (1.2)

Let `Ω` be a connected `C^{2,α}` domain, `m` continuous on `Ω̄` and `d > 0`. Two positive classical
solutions `θ₁, θ₂` of `d Δθ + θ (m − θ) = 0` in `Ω`, `∂_ν θ = 0` on `∂Ω` (the frozen
`Dockery.IsPositiveSteadyState`) coincide on `Ω̄`. All dimensions `n ≥ 1`.

Proof (sliding). Let `s* = inf {s ≥ 1 : θ₁ ≤ s θ₂ on Ω̄}`; the set is nonempty since `θ₂ > 0` on
the compact `Ω̄`, and `θ₁ ≤ s* θ₂`. If `s* > 1`, then `w = θ₁ − s* θ₂ ≤ 0` satisfies
`d Δw = w (θ₁ + s* θ₂ − m) + s* (s* − 1) θ₂²`, so for `K ≥ θ₁ + s* θ₂ − m` and
`δ = s* (s* − 1) min θ₂² / K` the function `v = w + δ` has `d Δv − K v ≥ 0` and `∂_ν v = 0`; the
comparison principle gives `v ≤ 0`, i.e. `θ₁ ≤ (s* − δ / max θ₂) θ₂`, contradicting minimality.
Hence `θ₁ ≤ θ₂`, and by symmetry `θ₁ = θ₂`.

## Main statements

* `Dockery.Internal.A1.le_of_isPositiveSteadyState`
* `Dockery.Internal.A1.eqOn_of_isPositiveSteadyState`

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §1, (H5) (the positive solution of (1.2) is
  unique).
-/

public section

namespace Dockery.Internal.A1

open Set Filter Topology TauCeti.PDE ReactionDiffusionLib.LamLou
open scoped NNReal

variable {n : ℕ}

/-- The classical content of `Dockery.IsPositiveSteadyState`, in the form used below. -/
theorem isPositiveSteadyState_data {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {m : EuclideanSpace ℝ (Fin n) → ℝ} {d : ℝ} {θ : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsPositiveSteadyState Ω m d θ) :
    ContDiffOn ℝ 2 θ Ω ∧ ContinuousOn θ (closure Ω) ∧
      (∃ Dθ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ,
        ContinuousOn Dθ (closure Ω) ∧ EqOn Dθ (fderiv ℝ θ) Ω ∧
          ∀ z ∈ frontier Ω, Dθ z (-inwardUnitNormal Ω z) = 0) ∧
      (∀ x ∈ Ω, prin d θ x = -((m x - θ x) * θ x)) ∧ ∀ x ∈ closure Ω, 0 < θ x := by
  obtain ⟨⟨hθ2, hθc, Dθ, hDc, hDeq, heq, hbc⟩, hpos⟩ := h
  refine ⟨hθ2, hθc, ⟨Dθ, hDc, hDeq, fun z hz ↦ by simpa using hbc z hz⟩, fun x hx ↦ ?_, hpos⟩
  have := heq x hx
  rw [nonDivergenceOp_eq_add] at this
  simp only [zero_mul] at this
  linarith

/-- **Ordering of positive solutions of (1.2)** (sliding argument; all `n ≥ 1`). -/
theorem le_of_isPositiveSteadyState {hn : 0 < n} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2AlphaDomain hn Ω α) (hconn : IsPreconnected Ω)
    {m : EuclideanSpace ℝ (Fin n) → ℝ} (hm : ContinuousOn m (closure Ω)) {d : ℝ} (hd : 0 < d)
    {θ₁ θ₂ : EuclideanSpace ℝ (Fin n) → ℝ} (h₁ : IsPositiveSteadyState Ω m d θ₁)
    (h₂ : IsPositiveSteadyState Ω m d θ₂) : ∀ x ∈ closure Ω, θ₁ x ≤ θ₂ x := by
  obtain ⟨h₁2, h₁c, ⟨D₁, hD₁c, hD₁eq, hN₁⟩, heq₁, hpos₁⟩ := isPositiveSteadyState_data h₁
  obtain ⟨h₂2, h₂c, ⟨D₂, hD₂c, hD₂eq, hN₂⟩, heq₂, hpos₂⟩ := isPositiveSteadyState_data h₂
  have hΩ' := (isC2AlphaDomain_iff hn Ω α).1 hΩ
  have hΩo : IsOpen Ω := hΩ'.1
  have hK : IsCompact (closure Ω) := hΩ'.2.1.isCompact_closure
  have hKne : (closure Ω).Nonempty := hΩ'.2.2.1.closure
  obtain ⟨x₀, hx₀⟩ := hΩ'.2.2.1
  -- bounds on `Ω̄`
  obtain ⟨B₁, hB₁⟩ := hK.exists_bound_of_continuousOn h₁c
  obtain ⟨B₂, hB₂⟩ := hK.exists_bound_of_continuousOn h₂c
  obtain ⟨Bm, hBm⟩ := hK.exists_bound_of_continuousOn hm
  obtain ⟨xm, hxm, hmin⟩ := hK.exists_isMinOn hKne h₂c
  set δ₂ := θ₂ xm with hδ₂
  have hδ₂pos : 0 < δ₂ := hpos₂ xm hxm
  have hθ₂ge : ∀ x ∈ closure Ω, δ₂ ≤ θ₂ x := fun x hx ↦ hmin hx
  have hθ₂le : ∀ x ∈ closure Ω, θ₂ x ≤ B₂ := fun x hx ↦
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hB₂ x hx)
  have hθ₁le : ∀ x ∈ closure Ω, |θ₁ x| ≤ B₁ := fun x hx ↦ by
    simpa [Real.norm_eq_abs] using hB₁ x hx
  have hmle : ∀ x ∈ closure Ω, |m x| ≤ Bm := fun x hx ↦ by
    simpa [Real.norm_eq_abs] using hBm x hx
  have hB₂pos : 0 < B₂ := hδ₂pos.trans_le ((hθ₂ge xm hxm).trans (hθ₂le xm hxm))
  have hB₁nn : 0 ≤ B₁ := (abs_nonneg _).trans (hθ₁le xm hxm)
  have hBmnn : 0 ≤ Bm := (abs_nonneg _).trans (hmle xm hxm)
  -- the set of admissible slopes
  set S : Set ℝ := {s | 1 ≤ s ∧ ∀ x ∈ closure Ω, θ₁ x ≤ s * θ₂ x} with hS
  have hSne : S.Nonempty := by
    refine ⟨max 1 (B₁ / δ₂), le_max_left _ _, fun x hx ↦ ?_⟩
    have h1 : θ₁ x ≤ B₁ := (le_abs_self _).trans (hθ₁le x hx)
    have h2 : B₁ = B₁ / δ₂ * δ₂ := by field_simp
    have h3 : B₁ / δ₂ * δ₂ ≤ B₁ / δ₂ * θ₂ x :=
      mul_le_mul_of_nonneg_left (hθ₂ge x hx) (by positivity)
    have h4 : B₁ / δ₂ * θ₂ x ≤ max 1 (B₁ / δ₂) * θ₂ x :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (hpos₂ x hx).le
    linarith
  set s := sInf S with hs
  have hs1 : 1 ≤ s := le_csInf hSne fun t ht ↦ ht.1
  have hsS : ∀ x ∈ closure Ω, θ₁ x ≤ s * θ₂ x := fun x hx ↦ by
    have hp := hpos₂ x hx
    have : θ₁ x / θ₂ x ≤ s :=
      le_csInf hSne fun t ht ↦ (div_le_iff₀ hp).2 (ht.2 x hx)
    exact (div_le_iff₀ hp).1 this
  have hsInf : ∀ t ∈ S, s ≤ t := fun t ht ↦ csInf_le ⟨1, fun u hu ↦ hu.1⟩ ht
  -- `s = 1`
  have hs_eq : s = 1 := by
    by_contra hne
    have hs1' : 1 < s := lt_of_le_of_ne hs1 (Ne.symm hne)
    set K₀ : ℝ := B₁ + s * B₂ + Bm + 1 with hK₀
    have hK₀pos : 0 < K₀ := by positivity
    set δ : ℝ := s * (s - 1) * δ₂ ^ 2 / K₀ with hδ
    have hδpos : 0 < δ := by
      have : 0 < s - 1 := by linarith
      positivity
    have hKδ : K₀ * δ = s * (s - 1) * δ₂ ^ 2 := by rw [hδ]; field_simp
    set v : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ (θ₁ y - s * θ₂ y) - -δ with hv
    have hle := le_zero_of_neumann (c := fun _ ↦ -K₀) (C₀ := K₀) (u := v)
      (Du := D₁ - s • D₂) hΩ hconn hd (fun _ _ ↦ by linarith) (fun _ _ ↦ le_rfl)
      ⟨x₀, hx₀, by simp [hK₀pos.ne']⟩
      ((h₁c.sub (continuousOn_const.mul h₂c)).sub continuousOn_const)
      ((h₁2.sub (contDiffOn_const.mul h₂2)).sub contDiffOn_const) (hD₁c.sub (hD₂c.const_smul s))
      (fun y hy ↦ by
        have hd₁ := (h₁2.differentiableOn (by norm_num)).differentiableAt (hΩo.mem_nhds hy)
        have hd₂ := (h₂2.differentiableOn (by norm_num)).differentiableAt (hΩo.mem_nhds hy)
        simp only [hv, fderiv_sub_const]
        rw [fderiv_fun_sub hd₁ (hd₂.const_mul s), fderiv_const_mul hd₂, Pi.sub_apply,
          Pi.smul_apply, hD₁eq hy, hD₂eq hy])
      (fun x hx ↦ by
        have hc₁ := h₁2.contDiffAt (hΩo.mem_nhds hx)
        have hc₂ := h₂2.contDiffAt (hΩo.mem_nhds hx)
        have hxK : x ∈ closure Ω := subset_closure hx
        rw [hv, prin_sub_const, prin_sub d hc₁ (contDiffAt_const.mul hc₂), prin_smul,
          heq₁ x hx, heq₂ x hx]
        have hw : θ₁ x - s * θ₂ x ≤ 0 := by linarith [hsS x hxK]
        have ha1 := (le_abs_self (θ₁ x)).trans (hθ₁le x hxK)
        have ha2 := hθ₂le x hxK
        have ha3 := neg_abs_le (m x)
        have ha4 := hmle x hxK
        have hfac : θ₁ x + s * θ₂ x - m x - K₀ ≤ 0 := by
          have : s * θ₂ x ≤ s * B₂ := mul_le_mul_of_nonneg_left ha2 (by linarith)
          linarith
        have hprod : 0 ≤ (θ₁ x - s * θ₂ x) * (θ₁ x + s * θ₂ x - m x - K₀) :=
          mul_nonneg_of_nonpos_of_nonpos hw hfac
        have hsq : δ₂ ^ 2 ≤ θ₂ x ^ 2 := by
          have := hθ₂ge x hxK
          nlinarith
        have hss : 0 ≤ s * (s - 1) := by nlinarith
        have hq : s * (s - 1) * δ₂ ^ 2 ≤ s * (s - 1) * θ₂ x ^ 2 :=
          mul_le_mul_of_nonneg_left hsq hss
        nlinarith)
      (fun z hz ↦ by simp [hN₁ z hz, hN₂ z hz])
    -- the improved slope
    set s' : ℝ := max 1 (s - δ / B₂) with hs'
    have hs'S : s' ∈ S := by
      refine ⟨le_max_left _ _, fun x hx ↦ ?_⟩
      have h1 := hle x hx
      simp only [hv] at h1
      have hp := hpos₂ x hx
      have h2 : δ * θ₂ x / B₂ ≤ δ := by
        rw [div_le_iff₀ hB₂pos]
        exact mul_le_mul_of_nonneg_left (hθ₂le x hx) hδpos.le
      have h3 : (s - δ / B₂) * θ₂ x ≤ s' * θ₂ x :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hp.le
      have h4 : (s - δ / B₂) * θ₂ x = s * θ₂ x - δ * θ₂ x / B₂ := by ring
      linarith
    have hδB : 0 < δ / B₂ := by positivity
    have hlt : s' < s := max_lt hs1' (by linarith)
    exact absurd (hsInf s' hs'S) (not_le.2 hlt)
  intro x hx
  have := hsS x hx
  rwa [hs_eq, one_mul] at this

/-- **Uniqueness of the positive solution of (1.2)** (all `n ≥ 1`). -/
theorem eqOn_of_isPositiveSteadyState {hn : 0 < n} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2AlphaDomain hn Ω α) (hconn : IsPreconnected Ω)
    {m : EuclideanSpace ℝ (Fin n) → ℝ} (hm : ContinuousOn m (closure Ω)) {d : ℝ} (hd : 0 < d)
    {θ₁ θ₂ : EuclideanSpace ℝ (Fin n) → ℝ} (h₁ : IsPositiveSteadyState Ω m d θ₁)
    (h₂ : IsPositiveSteadyState Ω m d θ₂) : EqOn θ₁ θ₂ (closure Ω) := fun x hx ↦
  le_antisymm (le_of_isPositiveSteadyState hΩ hconn hm hd h₁ h₂ x hx)
    (le_of_isPositiveSteadyState hΩ hconn hm hd h₂ h₁ x hx)

end Dockery.Internal.A1
