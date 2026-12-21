/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.WellPosedness.Neumann.MaxPrinciple
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.LinearCombination

/-!
# Comparison, uniqueness and `C⁰` bounds for the linear Neumann problem

For functions in `IsNeumannSlab a b Ω` on a `C^{2,α}` domain carrying a Neumann barrier
(`HasNeumannBarrier Ω`; for `n ≥ 2` supplied by `exists_neumann_barrier`):

* `le_of_neumann_sub_super`: comparison of a subsolution and a supersolution of
  `∂ₜz = δ Δz + c z + f` (`δ ≥ 0`, `c ≤ K`);
* `eqOn_of_neumann_linear`: uniqueness for `∂ₜz = δ Δz + c z + f` with given initial data;
* `le_exp_of_neumann_sub`: `∂ₜz ≤ δ Δz + c z + F`, `z(a) ≤ M` give
  `z(t) ≤ e^{K(t-a)} (M + (t - a) F)` (`K, M, F ≥ 0`);
* `abs_le_exp_of_neumann_eq`: `∂ₜz = δ Δz + c z`, `|z(a)| ≤ M` give `|z(t)| ≤ e^{K(t-a)} M`.

Only the upper bound `c ≤ K` is used.

## References

* G. M. Lieberman, *Second Order Parabolic Differential Equations*, World Scientific, 1996,
  Ch. II, Corollary 2.5 and Theorem 2.9.
* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, the system (1.1).
-/

public section

namespace Dockery.Internal.Bridge

open Set Filter Topology TauCeti.PDE
open scoped NNReal Laplacian

variable {n : ℕ}

/-- `𝔼` is `EuclideanSpace ℝ (Fin n)` for the ambient `n`. -/
local macro "𝔼" : term => `(EuclideanSpace ℝ (Fin $(Lean.mkIdent `n)))

/-- Time derivative of a difference in the class. -/
theorem IsNeumannSlab.deriv_sub {a b : ℝ} {Ω : Set 𝔼} {z w : ℝ → 𝔼 → ℝ}
    (hz : IsNeumannSlab a b Ω z) (hw : IsNeumannSlab a b Ω w) {t : ℝ} (ht : t ∈ Ioo a b)
    {x : 𝔼} (hx : x ∈ Ω) :
    deriv (fun s ↦ (z - w) s x) t = deriv (fun s ↦ z s x) t - deriv (fun s ↦ w s x) t :=
  _root_.deriv_sub (hz.2.1 t ht x hx) (hw.2.1 t ht x hx)

/-- Laplacian of a difference in the class. -/
theorem IsNeumannSlab.laplacian_sub {a b : ℝ} {Ω : Set 𝔼} (hΩ : IsOpen Ω) {z w : ℝ → 𝔼 → ℝ}
    (hz : IsNeumannSlab a b Ω z) (hw : IsNeumannSlab a b Ω w) {t : ℝ} (ht : t ∈ Ioo a b)
    {x : 𝔼} (hx : x ∈ Ω) : Δ ((z - w) t) x = Δ (z t) x - Δ (w t) x :=
  ContDiffAt.laplacian_sub ((hz.2.2.1 t ht).contDiffAt (hΩ.mem_nhds hx))
    ((hw.2.2.1 t ht).contDiffAt (hΩ.mem_nhds hx))

/-- A function of time only is in the class. -/
theorem IsNeumannSlab.of_time {a b : ℝ} {Ω : Set 𝔼} {φ : ℝ → ℝ} (hφc : ContinuousOn φ (Icc a b))
    (hφd : ∀ t ∈ Ioo a b, DifferentiableAt ℝ φ t) :
    IsNeumannSlab a b Ω (fun t (_ : 𝔼) ↦ φ t) := by
  refine ⟨hφc.comp continuousOn_fst fun q hq ↦ hq.1, fun t ht _ _ ↦ hφd t ht,
    fun _ _ ↦ contDiffOn_const, fun t _ ↦ ⟨fun _ ↦ 0, continuousOn_const, fun x _ ↦ ?_,
    fun _ _ ↦ rfl⟩⟩
  simp

/-- **Comparison principle (Neumann).** If `z` is a subsolution and `w` a supersolution of
`∂ₜu = δ Δu + c u + f` in `(a, b) × Ω` (`δ ≥ 0`, `c ≤ K`), both in `IsNeumannSlab`, and
`z(a) ≤ w(a)` on `Ω̄`, then `z ≤ w` on `[a, b] × Ω̄`. Any `n`, given a Neumann barrier. -/
theorem le_of_neumann_sub_super {hn : 0 < n} {α : ℝ≥0} {Ω : Set 𝔼}
    (hΩ : IsC2AlphaDomain hn Ω α) (hbar : HasNeumannBarrier Ω) {a b δ K : ℝ} (hδ : 0 ≤ δ)
    {c f z w : ℝ → 𝔼 → ℝ} (hz : IsNeumannSlab a b Ω z) (hw : IsNeumannSlab a b Ω w)
    (hc : ∀ t ∈ Ioo a b, ∀ x ∈ Ω, c t x ≤ K)
    (hzs : ∀ t ∈ Ioo a b, ∀ x ∈ Ω,
      deriv (fun s ↦ z s x) t ≤ δ * Δ (z t) x + c t x * z t x + f t x)
    (hws : ∀ t ∈ Ioo a b, ∀ x ∈ Ω,
      δ * Δ (w t) x + c t x * w t x + f t x ≤ deriv (fun s ↦ w s x) t)
    (h0 : ∀ x ∈ closure Ω, z a x ≤ w a x) :
    ∀ t ∈ Icc a b, ∀ x ∈ closure Ω, z t x ≤ w t x := by
  have hd := nonpos_of_neumann_sub_of_barrier hΩ hbar hδ (hz.sub hΩ.isOpen hw) hc
    (fun t ht x hx ↦ by
      rw [hz.deriv_sub hw ht hx, hz.laplacian_sub hΩ.isOpen hw ht hx]
      have h1 := hzs t ht x hx
      have h2 := hws t ht x hx
      simp only [Pi.sub_apply]
      linarith)
    (fun x hx ↦ by simpa [sub_nonpos] using h0 x hx)
  intro t ht x hx
  have := hd t ht x hx
  simp only [Pi.sub_apply] at this
  linarith

/-- **Uniqueness (Neumann, linear).** Two functions in `IsNeumannSlab a b Ω` solving
`∂ₜu = δ Δu + c u + f` in `(a, b) × Ω` (`δ ≥ 0`, `c ≤ K`) with the same values at `t = a` agree
on `[a, b] × Ω̄`. Any `n`, given a Neumann barrier. -/
theorem eqOn_of_neumann_linear {hn : 0 < n} {α : ℝ≥0} {Ω : Set 𝔼}
    (hΩ : IsC2AlphaDomain hn Ω α) (hbar : HasNeumannBarrier Ω) {a b δ K : ℝ} (hδ : 0 ≤ δ)
    {c f z w : ℝ → 𝔼 → ℝ} (hz : IsNeumannSlab a b Ω z) (hw : IsNeumannSlab a b Ω w)
    (hc : ∀ t ∈ Ioo a b, ∀ x ∈ Ω, c t x ≤ K)
    (hzeq : ∀ t ∈ Ioo a b, ∀ x ∈ Ω,
      deriv (fun s ↦ z s x) t = δ * Δ (z t) x + c t x * z t x + f t x)
    (hweq : ∀ t ∈ Ioo a b, ∀ x ∈ Ω,
      deriv (fun s ↦ w s x) t = δ * Δ (w t) x + c t x * w t x + f t x)
    (h0 : ∀ x ∈ closure Ω, z a x = w a x) :
    ∀ t ∈ Icc a b, ∀ x ∈ closure Ω, z t x = w t x := fun t ht x hx ↦
  le_antisymm
    (le_of_neumann_sub_super hΩ hbar hδ hz hw hc (fun t ht x hx ↦ (hzeq t ht x hx).le)
      (fun t ht x hx ↦ (hweq t ht x hx).ge) (fun x hx ↦ (h0 x hx).le) t ht x hx)
    (le_of_neumann_sub_super hΩ hbar hδ hw hz hc (fun t ht x hx ↦ (hweq t ht x hx).le)
      (fun t ht x hx ↦ (hzeq t ht x hx).ge) (fun x hx ↦ (h0 x hx).ge) t ht x hx)

/-- **Exponential `C⁰` bound.** If `∂ₜz ≤ δ Δz + c z + F` in `(a, b) × Ω` with `δ ≥ 0`, `c ≤ K`,
`K, M, F ≥ 0`, and `z(a) ≤ M` on `Ω̄`, then `z(t) ≤ e^{K(t-a)} (M + (t - a) F)` on
`[a, b] × Ω̄`. Any `n`, given a Neumann barrier. -/
theorem le_exp_of_neumann_sub {hn : 0 < n} {α : ℝ≥0} {Ω : Set 𝔼}
    (hΩ : IsC2AlphaDomain hn Ω α) (hbar : HasNeumannBarrier Ω) {a b δ K M F : ℝ}
    (hδ : 0 ≤ δ) (hK : 0 ≤ K) (hM : 0 ≤ M) (hF : 0 ≤ F) {c z : ℝ → 𝔼 → ℝ}
    (hz : IsNeumannSlab a b Ω z) (hc : ∀ t ∈ Ioo a b, ∀ x ∈ Ω, c t x ≤ K)
    (hsub : ∀ t ∈ Ioo a b, ∀ x ∈ Ω,
      deriv (fun s ↦ z s x) t ≤ δ * Δ (z t) x + c t x * z t x + F)
    (h0 : ∀ x ∈ closure Ω, z a x ≤ M) :
    ∀ t ∈ Icc a b, ∀ x ∈ closure Ω, z t x ≤ Real.exp (K * (t - a)) * (M + (t - a) * F) := by
  set φ : ℝ → ℝ := fun t ↦ Real.exp (K * (t - a)) * (M + (t - a) * F) with hφ
  have hφd : ∀ t, HasDerivAt φ
      (Real.exp (K * (t - a)) * K * (M + (t - a) * F) + Real.exp (K * (t - a)) * F) t := by
    intro t
    have h1 : HasDerivAt (fun s ↦ K * (s - a)) K t := by
      simpa using ((hasDerivAt_id t).sub_const a).const_mul K
    have h2 : HasDerivAt (fun s ↦ M + (s - a) * F) F t := by
      simpa using (((hasDerivAt_id t).sub_const a).mul_const F).const_add M
    exact h1.exp.mul h2
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun t ↦ (hφd t).continuousAt
  have hw : IsNeumannSlab a b Ω (fun t (_ : 𝔼) ↦ φ t) :=
    IsNeumannSlab.of_time hφc.continuousOn fun t _ ↦ (hφd t).differentiableAt
  refine le_of_neumann_sub_super (f := fun _ _ ↦ F) hΩ hbar hδ hz hw hc hsub
    (fun t ht x hx ↦ ?_) (fun x hx ↦ ?_)
  · have hta : 0 ≤ t - a := by linarith [ht.1]
    have he1 : 1 ≤ Real.exp (K * (t - a)) := Real.one_le_exp (mul_nonneg hK hta)
    have hφ0 : 0 ≤ φ t := by positivity
    rw [(hφd t).deriv]
    simp only [InnerProductSpace.laplacian_const, Pi.zero_apply, mul_zero, zero_add]
    have k1 := mul_le_mul_of_nonneg_right (hc t ht x hx) hφ0
    have k2 := mul_le_mul_of_nonneg_right he1 hF
    have : φ t = Real.exp (K * (t - a)) * (M + (t - a) * F) := rfl
    nlinarith
  · simpa [hφ] using h0 x hx

/-- **Two-sided exponential bound.** If `∂ₜz = δ Δz + c z` in `(a, b) × Ω` with `δ ≥ 0`,
`c ≤ K`, `K, M ≥ 0`, and `|z(a)| ≤ M` on `Ω̄`, then `|z(t)| ≤ e^{K(t-a)} M` on `[a, b] × Ω̄`.
Any `n`, given a Neumann barrier. -/
theorem abs_le_exp_of_neumann_eq {hn : 0 < n} {α : ℝ≥0} {Ω : Set 𝔼}
    (hΩ : IsC2AlphaDomain hn Ω α) (hbar : HasNeumannBarrier Ω) {a b δ K M : ℝ}
    (hδ : 0 ≤ δ) (hK : 0 ≤ K) (hM : 0 ≤ M) {c z : ℝ → 𝔼 → ℝ}
    (hz : IsNeumannSlab a b Ω z) (hc : ∀ t ∈ Ioo a b, ∀ x ∈ Ω, c t x ≤ K)
    (heq : ∀ t ∈ Ioo a b, ∀ x ∈ Ω,
      deriv (fun s ↦ z s x) t = δ * Δ (z t) x + c t x * z t x)
    (h0 : ∀ x ∈ closure Ω, |z a x| ≤ M) :
    ∀ t ∈ Icc a b, ∀ x ∈ closure Ω, |z t x| ≤ Real.exp (K * (t - a)) * M := by
  intro t ht x hx
  have hup := le_exp_of_neumann_sub hΩ hbar hδ hK hM le_rfl hz hc
    (fun t ht x hx ↦ by rw [heq t ht x hx, add_zero])
    (fun x hx ↦ (le_abs_self _).trans (h0 x hx)) t ht x hx
  have hlo := le_exp_of_neumann_sub hΩ hbar hδ hK hM le_rfl hz.neg hc
    (fun t ht x hx ↦ by
      have h1 : deriv (fun s ↦ (-z) s x) t = -deriv (fun s ↦ z s x) t := deriv.neg
      have h2 : Δ ((-z) t) x = -Δ (z t) x := by
        rw [show (-z) t = -(z t) from rfl, InnerProductSpace.laplacian_neg, Pi.neg_apply]
      rw [h1, h2, heq t ht x hx]
      simp only [Pi.neg_apply]
      linarith)
    (fun x hx ↦ (neg_le_abs _).trans (h0 x hx)) t ht x hx
  simp only [Pi.neg_apply, mul_zero, add_zero] at hup hlo
  exact abs_le.2 ⟨by linarith, hup⟩

end Dockery.Internal.Bridge
