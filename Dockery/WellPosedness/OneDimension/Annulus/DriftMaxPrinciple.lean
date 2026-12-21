/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.WellPosedness.Neumann.Comparison
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.LocalExtr

/-!
# Weak maximum principle with a bounded drift (Neumann, pointwise class)

The Bridge maximum principle (`Dockery.Internal.Bridge.nonpos_of_neumann_sub_of_barrier`) extended
to a first-order term: on a `C^{2,α}` domain `Ω ⊆ ℝⁿ` with a Neumann barrier, for `z` in
`IsNeumannSlab a b Ω`, `∂ₜz ≤ δ Δz + Dz(β) + c z` with `‖β‖ ≤ M_β`, `c ≤ K` and `z(a) ≤ 0` give
`z ≤ 0` on `[a, b] × Ω̄` (`nonpos_of_neumann_drift_of_barrier`); uniqueness for the linear equation
with drift (`eqOn_of_neumann_drift`).

The proof is the Bridge barrier argument for `v = e^{-λt} z - εψ - εB'(t - a)`, now with
`B' = δ sup|Δψ| + sup‖Dψ‖ M_β + 1`: at an interior maximum `e^{-λt} Dz = ε Dψ`, so the drift term
is at most `ε sup‖Dψ‖ M_β`. It is used for the annulus lift of the one-dimensional problem, whose
radial Laplacian produces the drift `β(y) = -y/‖y‖²`.

## Main statements

* `Dockery.Internal.ANN.nonpos_of_neumann_drift_of_barrier`.
* `Dockery.Internal.ANN.eqOn_of_neumann_drift`.

## References

* G. M. Lieberman, *Second Order Parabolic Differential Equations*, World Scientific, 1996,
  Ch. II, Lemma 2.3, Theorem 2.4, Corollary 2.5 (weak maximum principle and comparison).
* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §1, system (1.1).
-/

public section

namespace Dockery.Internal.ANN

open Set Filter Topology TauCeti.PDE Dockery.Internal.Bridge
open scoped NNReal Laplacian InnerProductSpace

variable {n : ℕ}

/-- `𝔼` is `EuclideanSpace ℝ (Fin n)` for the ambient `n`. -/
local macro "𝔼" : term => `(EuclideanSpace ℝ (Fin $(Lean.mkIdent `n)))

/-- Main step: on `[a, t₁] × Ω̄` with `t₁ ∈ (a, b)`, the barrier function
`v = e^{-λt} z - εψ - εB'(t - a)` is at most `εA`, now with a drift term. -/
theorem barrier_le_drift {hn : 0 < n} {α : ℝ≥0} {Ω : Set 𝔼} (hΩ : IsC2AlphaDomain hn Ω α)
    {a b δ K Mβ : ℝ} (hδ : 0 ≤ δ) (hMβ : 0 ≤ Mβ) {c z : ℝ → 𝔼 → ℝ} {β : ℝ → 𝔼 → 𝔼}
    (hz : IsNeumannSlab a b Ω z) (hc : ∀ t ∈ Ioo a b, ∀ x ∈ Ω, c t x ≤ K)
    (hβ : ∀ t ∈ Ioo a b, ∀ x ∈ Ω, ‖β t x‖ ≤ Mβ)
    (hsub : ∀ t ∈ Ioo a b, ∀ x ∈ Ω,
      deriv (fun s ↦ z s x) t ≤ δ * Δ (z t) x + fderiv ℝ (z t) x (β t x) + c t x * z t x)
    (h0 : ∀ x ∈ closure Ω, z a x ≤ 0) {ψ : 𝔼 → ℝ} (hψ2 : ContDiff ℝ 2 ψ) {A B G : ℝ}
    (hG0 : 0 ≤ G) (hA : ∀ x ∈ closure Ω, |ψ x| ≤ A) (hB : ∀ x ∈ Ω, |Δ ψ x| ≤ B)
    (hG : ∀ x ∈ closure Ω, ‖fderiv ℝ ψ x‖ ≤ G)
    (hψν : ∀ x ∈ frontier Ω, fderiv ℝ ψ x (inwardUnitNormal Ω x) ≤ -1) {ε : ℝ} (hε : 0 < ε)
    {t₁ : ℝ} (ht₁ : t₁ ∈ Ioo a b) :
    ∀ t ∈ Icc a t₁, ∀ x ∈ closure Ω, Real.exp (-(|K| + 1) * t) * z t x - ε * ψ x -
      ε * (δ * B + G * Mβ + 1) * (t - a) ≤ ε * A := by
  set lam := |K| + 1 with hlam
  set B' := δ * B + G * Mβ + 1 with hB'
  set S := Icc a t₁ ×ˢ closure Ω
  set v : ℝ × 𝔼 → ℝ := fun q ↦ Real.exp (-lam * q.1) * z q.1 q.2 - ε * ψ q.2 - ε * B' * (q.1 - a)
  have hSsub : Icc a t₁ ⊆ Icc a b := Icc_subset_Icc le_rfl ht₁.2.le
  have hvc : ContinuousOn v S := by
    have hzc : ContinuousOn (fun q : ℝ × 𝔼 ↦ z q.1 q.2) S :=
      hz.1.mono (prod_mono hSsub subset_rfl)
    refine ((((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).continuousOn).mul
      hzc).sub ((continuous_const.mul (hψ2.continuous.comp continuous_snd)).continuousOn)).sub
      ((continuous_const.mul (continuous_fst.sub continuous_const)).continuousOn)
  have hSc : IsCompact S := isCompact_Icc.prod hΩ.isCompact_closure
  obtain ⟨x', hx'⟩ := hΩ.nonempty
  have hSne : S.Nonempty := ⟨(a, x'), ⟨le_rfl, ht₁.1.le⟩, subset_closure hx'⟩
  obtain ⟨q₀, hq₀S, hq₀max⟩ := hSc.exists_isMaxOn hSne hvc
  suffices hq : v q₀ ≤ ε * A by
    intro t ht x hx
    exact (isMaxOn_iff.mp hq₀max (t, x) ⟨ht, hx⟩).trans hq
  obtain ⟨t₀, x₀⟩ := q₀
  obtain ⟨ht₀, hx₀⟩ := hq₀S
  simp only at ht₀ hx₀
  have hψx₀ : -ψ x₀ ≤ A := (neg_le_abs _).trans (hA x₀ hx₀)
  have he : 0 < Real.exp (-lam * t₀) := Real.exp_pos _
  have hB'0 : 0 ≤ B' := by
    have : 0 ≤ B := (abs_nonneg _).trans (hB x' hx')
    have : 0 ≤ δ * B := mul_nonneg hδ this
    have : 0 ≤ G * Mβ := mul_nonneg hG0 hMβ
    linarith
  rcases eq_or_lt_of_le ht₀.1 with hta | hta
  · -- bottom
    subst hta
    have := mul_nonpos_of_nonneg_of_nonpos he.le (h0 _ hx₀)
    simp only [v, sub_self, mul_zero, sub_zero]
    nlinarith
  have ht₀ab : t₀ ∈ Ioo a b := ⟨hta, ht₀.2.trans_lt ht₁.2⟩
  have hmaxsp : ∀ y ∈ closure Ω, v (t₀, y) ≤ v (t₀, x₀) := fun y hy ↦
    isMaxOn_iff.mp hq₀max (t₀, y) ⟨ht₀, hy⟩
  set e := Real.exp (-lam * t₀)
  set C := ε * B' * (t₀ - a)
  by_cases hx₀Ω : x₀ ∈ Ω
  · -- interior point
    by_contra hgt
    push Not at hgt
    set Z := z t₀ x₀
    have hZ : 0 ≤ Z := by
      by_contra hZ
      push Not at hZ
      have : e * Z < 0 := mul_neg_of_pos_of_neg he hZ
      have hC : 0 ≤ C := mul_nonneg (mul_nonneg hε.le hB'0) (by linarith [ht₀.1])
      have : v (t₀, x₀) = e * Z - ε * ψ x₀ - C := rfl
      nlinarith
    -- time derivative at the maximum
    have hzt := (hz.2.1 t₀ ht₀ab x₀ hx₀Ω).hasDerivAt
    have hlin : HasDerivAt (fun s : ℝ ↦ -lam * s) (-lam) t₀ := by
      simpa using (hasDerivAt_id t₀).const_mul (-lam)
    have hf : HasDerivAt (fun s ↦ v (s, x₀))
        (e * (-lam) * Z + e * deriv (fun s ↦ z s x₀) t₀ - ε * B' * 1) t₀ := by
      have h1 := (hlin.exp.mul hzt).sub_const (ε * ψ x₀)
      have h2 := ((hasDerivAt_id t₀).sub_const a).const_mul (ε * B')
      convert h1.sub h2 using 1
      funext s
      simp [v]
    have htime := nonneg_of_hasDerivAt_of_left_max hta hf fun s hs ↦
      isMaxOn_iff.mp hq₀max (s, x₀) ⟨Icc_subset_Icc le_rfl ht₀.2 hs, hx₀⟩
    -- spatial Laplacian and gradient at the maximum
    have hzc2 : ContDiffAt ℝ 2 (z t₀) x₀ :=
      (hz.2.2.1 t₀ ht₀ab).contDiffAt (hΩ.isOpen.mem_nhds hx₀Ω)
    have hloc : IsLocalMax (fun y ↦ e * z t₀ y - ε * ψ y - C) x₀ := by
      filter_upwards [hΩ.isOpen.mem_nhds hx₀Ω] with y hy
      exact hmaxsp y (subset_closure hy)
    have hlap := TauCeti.laplacian_nonpos_of_isLocalMax
      (((contDiffAt_const.mul hzc2).sub (contDiffAt_const.mul hψ2.contDiffAt)).sub
        contDiffAt_const) hloc
    rw [laplacian_comb hzc2 hψ2.contDiffAt] at hlap
    have hgrad : e • fderiv ℝ (z t₀) x₀ - ε • fderiv ℝ ψ x₀ = 0 :=
      hloc.hasFDerivAt_eq_zero (hasFDerivAt_comb (hzc2.differentiableAt (by norm_num))
        (hψ2.differentiable (by norm_num) x₀) e ε C)
    set w := β t₀ x₀
    have hdrift : e * fderiv ℝ (z t₀) x₀ w = ε * fderiv ℝ ψ x₀ w := by
      have := congrArg (fun L : 𝔼 →L[ℝ] ℝ ↦ L w) hgrad
      simp only [sub_apply, smul_apply, smul_eq_mul,
        zero_apply] at this
      linarith
    have hψw : fderiv ℝ ψ x₀ w ≤ G * Mβ := by
      calc fderiv ℝ ψ x₀ w ≤ ‖fderiv ℝ ψ x₀ w‖ := Real.le_norm_self _
        _ ≤ ‖fderiv ℝ ψ x₀‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ G * Mβ := mul_le_mul (hG x₀ hx₀) (hβ t₀ ht₀ab x₀ hx₀Ω) (norm_nonneg _) hG0
    have hsubx := hsub t₀ ht₀ab x₀ hx₀Ω
    have hcx := hc t₀ ht₀ab x₀ hx₀Ω
    have hPB := (le_abs_self _).trans (hB x₀ hx₀Ω)
    have hK : K < lam := by rw [hlam]; linarith [le_abs_self K]
    have k1 := mul_le_mul_of_nonneg_left hsubx he.le
    have k2 := mul_le_mul_of_nonneg_left hlap hδ
    have k3 := mul_le_mul_of_nonneg_left hPB (mul_nonneg hε.le hδ)
    have k4 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg he.le hZ)
      (by linarith : c t₀ x₀ - lam ≤ 0)
    have k5 := mul_le_mul_of_nonneg_left hψw hε.le
    nlinarith
  · -- boundary point: excluded by the barrier
    exfalso
    have hx₀fr : x₀ ∈ frontier Ω := by rw [hΩ.isOpen.frontier_eq]; exact ⟨hx₀, hx₀Ω⟩
    obtain ⟨Dz, hDzc, hDzeq, hDzν⟩ := hz.2.2.2 t₀ ht₀ab
    have hzd : ∀ y ∈ Ω, DifferentiableAt ℝ (z t₀) y := fun y hy ↦
      ((hz.2.2.1 t₀ ht₀ab).differentiableOn (by norm_num)).differentiableAt
        (hΩ.isOpen.mem_nhds hy)
    have hψd : ∀ y, DifferentiableAt ℝ ψ y := fun y ↦ hψ2.differentiable (by norm_num) y
    have hu : ContinuousOn (fun y ↦ e * z t₀ y - ε * ψ y - C) (closure Ω) := by
      have hmap : MapsTo (fun y : 𝔼 ↦ (t₀, y)) (closure Ω) (Icc a b ×ˢ closure Ω) :=
        fun y hy ↦ ⟨hSsub ht₀, hy⟩
      have hzs : ContinuousOn (z t₀) (closure Ω) :=
        hz.1.comp (continuousOn_const.prodMk continuousOn_id) hmap
      exact ((continuousOn_const.mul hzs).sub
        (continuous_const.mul hψ2.continuous).continuousOn).sub continuousOn_const
    have hDc : ContinuousOn (fun y ↦ e • Dz y - ε • fderiv ℝ ψ y) (closure Ω) :=
      (hDzc.const_smul e).sub
        ((hψ2.continuous_fderiv (by norm_num)).const_smul ε).continuousOn
    have hEq : EqOn (fun y ↦ e • Dz y - ε • fderiv ℝ ψ y)
        (fderiv ℝ (fun y ↦ e * z t₀ y - ε * ψ y - C)) Ω := by
      intro y hy
      rw [(hasFDerivAt_comb (hzd y hy) (hψd y) e ε C).fderiv]
      simp only [hDzeq hy]
    have hsign := apply_inwardUnitNormal_nonpos_of_isMaxOn hΩ hu
      (fun y hy ↦
        (hasFDerivAt_comb (hzd y hy) (hψd y) e ε C).differentiableAt.differentiableWithinAt)
      hDc hEq hx₀fr (fun y hy ↦ hmaxsp y hy)
    simp only [sub_apply, smul_apply,
      hDzν x₀ hx₀fr, smul_eq_mul] at hsign
    have := hψν x₀ hx₀fr
    nlinarith

/-- **Weak maximum principle with drift (Neumann, pointwise class), any `n`, given a barrier.**
If `∂ₜz ≤ δ Δz + Dz(β) + c z` in `(a, b) × Ω` with `δ ≥ 0`, `‖β‖ ≤ M_β`, `c ≤ K`, `∂_ν z = 0`,
and `z(a, ·) ≤ 0` on `Ω̄`, then `z ≤ 0` on `[a, b] × Ω̄`. -/
theorem nonpos_of_neumann_drift_of_barrier {hn : 0 < n} {α : ℝ≥0} {Ω : Set 𝔼}
    (hΩ : IsC2AlphaDomain hn Ω α) (hbar : HasNeumannBarrier Ω) {a b δ K Mβ : ℝ} (hδ : 0 ≤ δ)
    (hMβ : 0 ≤ Mβ) {c z : ℝ → 𝔼 → ℝ} {β : ℝ → 𝔼 → 𝔼} (hz : IsNeumannSlab a b Ω z)
    (hc : ∀ t ∈ Ioo a b, ∀ x ∈ Ω, c t x ≤ K) (hβ : ∀ t ∈ Ioo a b, ∀ x ∈ Ω, ‖β t x‖ ≤ Mβ)
    (hsub : ∀ t ∈ Ioo a b, ∀ x ∈ Ω,
      deriv (fun s ↦ z s x) t ≤ δ * Δ (z t) x + fderiv ℝ (z t) x (β t x) + c t x * z t x)
    (h0 : ∀ x ∈ closure Ω, z a x ≤ 0) :
    ∀ t ∈ Icc a b, ∀ x ∈ closure Ω, z t x ≤ 0 := by
  obtain ⟨ψ, hψ2, ⟨A, hA0, hA⟩, ⟨B, hB0, hB⟩, hψν⟩ := hbar
  obtain ⟨G₀, hG₀⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn
    (hψ2.continuous_fderiv (by norm_num)).continuousOn
  set G := max G₀ 0
  have hG0 : 0 ≤ G := le_max_right _ _
  have hG : ∀ x ∈ closure Ω, ‖fderiv ℝ ψ x‖ ≤ G := fun x hx ↦ (hG₀ x hx).trans (le_max_left _ _)
  have hin : ∀ t ∈ Ioo a b, ∀ x ∈ closure Ω, z t x ≤ 0 := by
    intro t ht x hx
    have hM : 0 ≤ 2 * A + (δ * B + G * Mβ + 1) * (t - a) := by
      have := ht.1; have : 0 ≤ δ * B := mul_nonneg hδ hB0
      have : 0 ≤ G * Mβ := mul_nonneg hG0 hMβ
      nlinarith
    have hX : Real.exp (-(|K| + 1) * t) * z t x ≤ 0 := by
      refine nonpos_of_forall_le_mul hM fun ε hε ↦ ?_
      have h := barrier_le_drift hΩ hδ hMβ hz hc hβ hsub h0 hψ2 hG0 hA hB hG hψν hε ht t
        ⟨ht.1.le, le_rfl⟩ x hx
      have := (le_abs_self _).trans (hA x hx)
      nlinarith
    exact nonpos_of_mul_nonpos_right (by linarith) (Real.exp_pos _)
  intro t ht x hx
  rcases eq_or_lt_of_le ht.1 with hta | hta
  · exact hta ▸ h0 x hx
  rcases eq_or_lt_of_le ht.2 with htb | htb
  · have hab : a < b := htb ▸ hta
    have hmap : MapsTo (fun s : ℝ ↦ (s, x)) (Icc a b) (Icc a b ×ˢ closure Ω) :=
      fun s hs ↦ ⟨hs, hx⟩
    have hcw : ContinuousWithinAt (fun s ↦ z s x) (Ioo a b) b :=
      ((hz.1.comp (continuousOn_id.prodMk continuousOn_const) hmap) b
        ⟨hab.le, le_rfl⟩).mono Ioo_subset_Icc_self
    rw [htb]
    refine hcw.closure_le (g := fun _ ↦ (0 : ℝ)) ?_ continuousWithinAt_const
      fun s hs ↦ hin s hs x hx
    rw [closure_Ioo hab.ne]
    exact ⟨hab.le, le_rfl⟩
  · exact hin t ⟨hta, htb⟩ x hx

/-- Spatial derivative of a difference in the class. -/
theorem IsNeumannSlab.fderiv_sub {a b : ℝ} {Ω : Set 𝔼} (hΩ : IsOpen Ω) {z w : ℝ → 𝔼 → ℝ}
    (hz : IsNeumannSlab a b Ω z) (hw : IsNeumannSlab a b Ω w) {t : ℝ} (ht : t ∈ Ioo a b)
    {x : 𝔼} (hx : x ∈ Ω) : fderiv ℝ ((z - w) t) x = fderiv ℝ (z t) x - fderiv ℝ (w t) x := by
  have hzd := ((hz.2.2.1 t ht).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by norm_num)
  have hwd := ((hw.2.2.1 t ht).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by norm_num)
  exact _root_.fderiv_sub hzd hwd

/-- **Comparison principle with drift (Neumann).** Sub- and supersolution of
`∂ₜu = δ Δu + Du(β) + c u + f` in `IsNeumannSlab`, ordered at `t = a`, stay ordered. -/
theorem le_of_neumann_drift {hn : 0 < n} {α : ℝ≥0} {Ω : Set 𝔼}
    (hΩ : IsC2AlphaDomain hn Ω α) (hbar : HasNeumannBarrier Ω) {a b δ K Mβ : ℝ} (hδ : 0 ≤ δ)
    (hMβ : 0 ≤ Mβ) {c f z w : ℝ → 𝔼 → ℝ} {β : ℝ → 𝔼 → 𝔼} (hz : IsNeumannSlab a b Ω z)
    (hw : IsNeumannSlab a b Ω w) (hc : ∀ t ∈ Ioo a b, ∀ x ∈ Ω, c t x ≤ K)
    (hβ : ∀ t ∈ Ioo a b, ∀ x ∈ Ω, ‖β t x‖ ≤ Mβ)
    (hzs : ∀ t ∈ Ioo a b, ∀ x ∈ Ω, deriv (fun s ↦ z s x) t ≤
      δ * Δ (z t) x + fderiv ℝ (z t) x (β t x) + c t x * z t x + f t x)
    (hws : ∀ t ∈ Ioo a b, ∀ x ∈ Ω,
      δ * Δ (w t) x + fderiv ℝ (w t) x (β t x) + c t x * w t x + f t x ≤
        deriv (fun s ↦ w s x) t)
    (h0 : ∀ x ∈ closure Ω, z a x ≤ w a x) :
    ∀ t ∈ Icc a b, ∀ x ∈ closure Ω, z t x ≤ w t x := by
  have hd := nonpos_of_neumann_drift_of_barrier hΩ hbar hδ hMβ (hz.sub hΩ.isOpen hw) hc hβ
    (fun t ht x hx ↦ by
      rw [hz.deriv_sub hw ht hx, hz.laplacian_sub hΩ.isOpen hw ht hx,
        IsNeumannSlab.fderiv_sub hΩ.isOpen hz hw ht hx]
      have h1 := hzs t ht x hx
      have h2 := hws t ht x hx
      simp only [Pi.sub_apply, sub_apply]
      linarith)
    (fun x hx ↦ by simpa [sub_nonpos] using h0 x hx)
  intro t ht x hx
  have := hd t ht x hx
  simp only [Pi.sub_apply] at this
  linarith

/-- **Uniqueness with drift (Neumann, linear).** Two functions in `IsNeumannSlab a b Ω` solving
`∂ₜu = δ Δu + Du(β) + c u + f` in `(a, b) × Ω` (`δ ≥ 0`, `‖β‖ ≤ M_β`, `c ≤ K`) with the same
values at `t = a` agree on `[a, b] × Ω̄`. Any `n`, given a Neumann barrier. -/
theorem eqOn_of_neumann_drift {hn : 0 < n} {α : ℝ≥0} {Ω : Set 𝔼}
    (hΩ : IsC2AlphaDomain hn Ω α) (hbar : HasNeumannBarrier Ω) {a b δ K Mβ : ℝ} (hδ : 0 ≤ δ)
    (hMβ : 0 ≤ Mβ) {c f z w : ℝ → 𝔼 → ℝ} {β : ℝ → 𝔼 → 𝔼} (hz : IsNeumannSlab a b Ω z)
    (hw : IsNeumannSlab a b Ω w) (hc : ∀ t ∈ Ioo a b, ∀ x ∈ Ω, c t x ≤ K)
    (hβ : ∀ t ∈ Ioo a b, ∀ x ∈ Ω, ‖β t x‖ ≤ Mβ)
    (hzeq : ∀ t ∈ Ioo a b, ∀ x ∈ Ω, deriv (fun s ↦ z s x) t =
      δ * Δ (z t) x + fderiv ℝ (z t) x (β t x) + c t x * z t x + f t x)
    (hweq : ∀ t ∈ Ioo a b, ∀ x ∈ Ω, deriv (fun s ↦ w s x) t =
      δ * Δ (w t) x + fderiv ℝ (w t) x (β t x) + c t x * w t x + f t x)
    (h0 : ∀ x ∈ closure Ω, z a x = w a x) :
    ∀ t ∈ Icc a b, ∀ x ∈ closure Ω, z t x = w t x := fun t ht x hx ↦
  le_antisymm
    (le_of_neumann_drift hΩ hbar hδ hMβ hz hw hc hβ (fun t ht x hx ↦ (hzeq t ht x hx).le)
      (fun t ht x hx ↦ (hweq t ht x hx).ge) (fun x hx ↦ (h0 x hx).le) t ht x hx)
    (le_of_neumann_drift hΩ hbar hδ hMβ hw hz hc hβ (fun t ht x hx ↦ (hweq t ht x hx).le)
      (fun t ht x hx ↦ (hzeq t ht x hx).ge) (fun x hx ↦ (h0 x hx).ge) t ht x hx)

end Dockery.Internal.ANN
