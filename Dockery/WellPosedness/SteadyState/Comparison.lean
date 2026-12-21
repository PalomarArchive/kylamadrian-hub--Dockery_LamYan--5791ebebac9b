/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import PaperLib.Analysis.EllipticPDE.NonDivergence
public import PaperLib.Analysis.EllipticPDE.RegularDomains
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
import ReactionDiffusionLib.ObliqueProblem.Internal.MaximumPrinciple.InteriorBall
import ReactionDiffusionLib.ObliqueProblem.Internal.MaximumPrinciple.Uniqueness

/-!
# Comparison principle for `d Δu + c u` with Neumann data on a `C^{2,α}` domain

Let `Ω` be a connected `C^{2,α}` domain, `d > 0` and `-C₀ ≤ c ≤ 0` in `Ω` with `c ≢ 0`. If
`u ∈ C(Ω̄) ∩ C²(Ω)` has a continuous gradient extension `Du` to `Ω̄`, `d Δu + c u ≥ 0` in `Ω` and
`Du · ν ≤ 0` on `∂Ω` (`ν = -inwardUnitNormal Ω` the outward unit normal), then `u ≤ 0` on `Ω̄`.
This is the one-sided maximum principle `ReactionDiffusionLib.ObliqueProblem.le_zero_of_oblique`
(strong maximum principle and Hopf lemma) with `a = d • 1`, `b = 0`, `γ = 0`, `β = ν`, the
interior balls coming from
`ReactionDiffusionLib.ObliqueProblem.exists_ball_subset_of_isC2AlphaDomain`. All dimensions
`n ≥ 1`.

The principal part `d Δu` is written `nonDivergenceOp (fun _ ↦ d • 1) (fun _ ↦ 0) (fun _ ↦ 0) u`,
the encoding of the frozen `Dockery.IsPositiveSteadyState`.

## Main statements

* `Dockery.Internal.A1.nonDivergenceOp_eq_add`: splitting off the zeroth-order term.
* `Dockery.Internal.A1.le_zero_of_neumann`: the comparison principle.
* `Dockery.Internal.A1.le_add_of_neumann`: comparison of two Neumann functions for
  `d Δ − μ`, with a slack `s`: `u ≤ v + s / μ`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §1, problem (1.2) (input A1).
-/

public section

namespace Dockery.Internal.A1

open Set Filter Topology Metric TauCeti.PDE
open scoped InnerProductSpace NNReal

variable {n : ℕ}

/-- The principal part `d Δu` of (1.2), in the `nonDivergenceOp` encoding. -/
noncomputable abbrev prin (d : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  nonDivergenceOp (fun _ ↦ d • (1 : Matrix (Fin n) (Fin n) ℝ)) (fun _ ↦ 0) (fun _ ↦ 0) u x

/-- Splitting off the zeroth-order term of `nonDivergenceOp`. -/
theorem nonDivergenceOp_eq_add (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    nonDivergenceOp a b c u x = nonDivergenceOp a b (fun _ ↦ 0) u x + c x * u x := by
  simp only [nonDivergenceOp_apply, zero_mul, add_zero]

/-- `d Δ` annihilates constants shifts: `d Δ(u − k) = d Δu`. -/
theorem prin_sub_const (d : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ) (k : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : prin d (fun y ↦ u y - k) x = prin d u x := by
  have h : fderiv ℝ (fun y ↦ u y - k) = fderiv ℝ u := funext fun y ↦ fderiv_sub_const k
  simp only [prin, nonDivergenceOp_apply, h, zero_mul]

/-- `d Δ` of a constant vanishes. -/
theorem prin_const (d k : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    prin d (fun _ ↦ k) x = 0 := by
  simp only [prin, nonDivergenceOp_const, zero_mul]

/-- `d Δ` is additive on `C²` functions. -/
theorem prin_sub (d : ℝ) {u v : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    prin d (fun y ↦ u y - v y) x = prin d u x - prin d v x :=
  nonDivergenceOp_sub _ _ _ hu hv

/-- `d Δ` is homogeneous. -/
theorem prin_smul (d r : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    prin d (fun y ↦ r * u y) x = r * prin d u x :=
  nonDivergenceOp_smul _ _ _ r u x

/-- **Comparison principle** for `d Δu + c u` with `-C₀ ≤ c ≤ 0`, `c ≢ 0`, and outward normal
derivative `≤ 0`, on a connected `C^{2,α}` domain (all `n ≥ 1`). -/
theorem le_zero_of_neumann {hn : 0 < n} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn Ω α) (hconn : IsPreconnected Ω) {d C₀ : ℝ} (hd : 0 < d)
    {c u : EuclideanSpace ℝ (Fin n) → ℝ}
    {Du : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hc : ∀ x ∈ Ω, c x ≤ 0) (hcb : ∀ x ∈ Ω, -C₀ ≤ c x) (hnondeg : ∃ x ∈ Ω, c x ≠ 0)
    (hu : ContinuousOn u (closure Ω)) (hu2 : ContDiffOn ℝ 2 u Ω)
    (hDu : ContinuousOn Du (closure Ω)) (hDuEq : EqOn Du (fderiv ℝ u) Ω)
    (hL : ∀ x ∈ Ω, 0 ≤ prin d u x + c x * u x)
    (hN : ∀ z ∈ frontier Ω, Du z (-inwardUnitNormal Ω z) ≤ 0) :
    ∀ x ∈ closure Ω, u x ≤ 0 := by
  have hΩ' := (isC2AlphaDomain_iff hn Ω α).1 hΩ
  refine ReactionDiffusionLib.ObliqueProblem.le_zero_of_oblique
    (a := fun _ ↦ d • (1 : Matrix (Fin n) (Fin n) ℝ)) (b := fun _ ↦ 0)
    (β := fun z ↦ -inwardUnitNormal Ω z) (γ := fun _ ↦ 0) (lam := d) (Λ := d) (B := 0)
    (C₀ := C₀) hΩ'.1 hΩ'.2.1 hconn hd ?_ ?_ (fun _ _ ↦ by simp) hc hcb (fun _ _ ↦ le_rfl) ?_
    (Or.inl hnondeg) hu hu2 hDu hDuEq ?_ ?_
  · intro x _ ξ
    have hξ := EuclideanSpace.norm_sq_eq ξ
    simp only [Real.norm_eq_abs, sq_abs] at hξ
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, hξ, Finset.mul_sum]
    exact le_of_eq (Finset.sum_congr rfl fun i _ ↦ by ring)
  · intro x _ i j
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp [abs_of_pos hd, hd.le]
  · intro z hz
    obtain ⟨hν, R, hR, hsub⟩ :=
      ReactionDiffusionLib.ObliqueProblem.exists_ball_subset_of_isC2AlphaDomain hΩ hz
    refine ⟨z + R • inwardUnitNormal Ω z, R, hR, hsub, by simp [norm_smul, hν, abs_of_pos hR], ?_⟩
    rw [show z - (z + R • inwardUnitNormal Ω z) = R • -inwardUnitNormal Ω z by
      rw [sub_add_cancel_left, smul_neg], real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_neg, hν]
    simpa using hR
  · intro x hx
    rw [nonDivergenceOp_eq_add]
    exact hL x hx
  · intro z hz
    simpa using hN z hz

/-- **Comparison of two Neumann functions** for `d Δ − μ` (`μ > 0`) with a slack `s ≥ 0`: if
`d Δu − μ u ≥ d Δv − μ v − s` in `Ω` and both have zero outward normal derivative, then
`u ≤ v + s / μ` on `Ω̄`. -/
theorem le_add_of_neumann {hn : 0 < n} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn Ω α) (hconn : IsPreconnected Ω) {d μ s : ℝ} (hd : 0 < d)
    (hμ : 0 < μ) {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    {Du Dv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hu : ContinuousOn u (closure Ω)) (hu2 : ContDiffOn ℝ 2 u Ω)
    (hDu : ContinuousOn Du (closure Ω)) (hDuEq : EqOn Du (fderiv ℝ u) Ω)
    (hNu : ∀ z ∈ frontier Ω, Du z (-inwardUnitNormal Ω z) = 0)
    (hv : ContinuousOn v (closure Ω)) (hv2 : ContDiffOn ℝ 2 v Ω)
    (hDv : ContinuousOn Dv (closure Ω)) (hDvEq : EqOn Dv (fderiv ℝ v) Ω)
    (hNv : ∀ z ∈ frontier Ω, Dv z (-inwardUnitNormal Ω z) = 0)
    (hL : ∀ x ∈ Ω, prin d v x - μ * v x - s ≤ prin d u x - μ * u x) :
    ∀ x ∈ closure Ω, u x ≤ v x + s / μ := by
  have hΩ' := (isC2AlphaDomain_iff hn Ω α).1 hΩ
  have hΩo : IsOpen Ω := hΩ'.1
  obtain ⟨x₀, hx₀⟩ := hΩ'.2.2.1
  set w : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ (u y - v y) - s / μ with hw
  have hw2 : ContDiffOn ℝ 2 w Ω := (hu2.sub hv2).sub contDiffOn_const
  have hle := le_zero_of_neumann (c := fun _ ↦ -μ) (C₀ := μ) (u := w) (Du := Du - Dv) hΩ hconn
    hd (fun _ _ ↦ by linarith) (fun _ _ ↦ le_rfl) ⟨x₀, hx₀, by simp [hμ.ne']⟩
    ((hu.sub hv).sub continuousOn_const) hw2 (hDu.sub hDv)
    (fun y hy ↦ by
      have hdu := (hu2.differentiableOn (by norm_num)).differentiableAt (hΩo.mem_nhds hy)
      have hdv := (hv2.differentiableOn (by norm_num)).differentiableAt (hΩo.mem_nhds hy)
      simp only [hw, Pi.sub_apply, fderiv_sub_const]
      rw [fderiv_fun_sub hdu hdv, hDuEq hy, hDvEq hy])
    (fun x hx ↦ by
      have hcu := hu2.contDiffAt (hΩo.mem_nhds hx)
      have hcv := hv2.contDiffAt (hΩo.mem_nhds hx)
      rw [hw, prin_sub_const, prin_sub d hcu hcv]
      have := hL x hx
      have hs : μ * (s / μ) = s := by field_simp
      nlinarith)
    (fun z hz ↦ by simp [hNu z hz, hNv z hz])
  intro x hx
  have := hle x hx
  simp only [hw] at this
  linarith

end Dockery.Internal.A1
