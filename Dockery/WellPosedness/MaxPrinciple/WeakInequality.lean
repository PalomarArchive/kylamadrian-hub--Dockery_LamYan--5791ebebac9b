/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.WellPosedness.Neumann.MaxPrinciple
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import TauCeti.Analysis.InnerProductSpace.Laplacian.LocalExtr

/-!
# Weak maximum principle with an inequality boundary condition

`IsSubNeumannSlab a b Ω z` is `IsNeumannSlab` with the boundary condition `∂_ν z = 0` replaced by
`D z · ν_in ≥ 0` (i.e. `∂_ν z ≤ 0` for the outward normal). The weak maximum principle of
`Dockery.WellPosedness.Neumann.MaxPrinciple` holds verbatim in this class (`nonpos_of_subNeumann`):
at a boundary maximum of the barrier function the inward derivative is `≤ 0`, but it is `≥ ε > 0`
there. Differences `z − W` of a Neumann function `z` and a smooth `W` with `D W · ν_in ≤ 0` lie in
the class (`IsNeumannSlab.sub_smooth`); this is how supersolutions that are not themselves Neumann
functions enter comparison arguments.

## References

* G. M. Lieberman, *Second Order Parabolic Differential Equations*, World Scientific, 1996,
  Ch. II, Theorem 2.9 (comparison with oblique boundary inequalities).
* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §1, system (1.1).
-/

public section

namespace Dockery.Internal.A2

open Set Filter Topology TauCeti.PDE Dockery.Internal.Bridge
open scoped NNReal Laplacian InnerProductSpace

variable {n : ℕ}

/-- `𝔼` is `EuclideanSpace ℝ (Fin n)` for the ambient `n`. -/
local macro "𝔼" : term => `(EuclideanSpace ℝ (Fin $(Lean.mkIdent `n)))

/-- **Pointwise class with `∂_ν z ≤ 0`.** As `IsNeumannSlab`, with `Dz(t, x) ν_in(x) ≥ 0` on
`∂Ω` in place of `= 0`. -/
@[expose] def IsSubNeumannSlab (a b : ℝ) (Ω : Set 𝔼) (z : ℝ → 𝔼 → ℝ) : Prop :=
  ContinuousOn (fun q : ℝ × 𝔼 ↦ z q.1 q.2) (Icc a b ×ˢ closure Ω) ∧
    (∀ t ∈ Ioo a b, ∀ x ∈ Ω, DifferentiableAt ℝ (fun s ↦ z s x) t) ∧
    (∀ t ∈ Ioo a b, ContDiffOn ℝ 2 (z t) Ω) ∧
    ∀ t ∈ Ioo a b, ∃ Dz : 𝔼 → 𝔼 →L[ℝ] ℝ, ContinuousOn Dz (closure Ω) ∧
      EqOn Dz (fderiv ℝ (z t)) Ω ∧ ∀ x ∈ frontier Ω, 0 ≤ Dz x (inwardUnitNormal Ω x)

/-- A Neumann function minus a smooth function with `D W · ν_in ≤ 0` on `∂Ω`. -/
theorem IsNeumannSlab.sub_smooth {a b : ℝ} {Ω : Set 𝔼} (hΩ : IsOpen Ω) {z W : ℝ → 𝔼 → ℝ}
    (hz : IsNeumannSlab a b Ω z)
    (hWc : ContinuousOn (fun q : ℝ × 𝔼 ↦ W q.1 q.2) (Icc a b ×ˢ closure Ω))
    (hWt : ∀ t ∈ Ioo a b, ∀ x ∈ Ω, DifferentiableAt ℝ (fun s ↦ W s x) t)
    (hW2 : ∀ t ∈ Ioo a b, ContDiff ℝ 2 (W t))
    (hWν : ∀ t ∈ Ioo a b, ∀ x ∈ frontier Ω, fderiv ℝ (W t) x (inwardUnitNormal Ω x) ≤ 0) :
    IsSubNeumannSlab a b Ω (fun t x ↦ z t x - W t x) := by
  refine ⟨hz.1.sub hWc, fun t ht x hx ↦ (hz.2.1 t ht x hx).sub (hWt t ht x hx),
    fun t ht ↦ (hz.2.2.1 t ht).sub (hW2 t ht).contDiffOn, fun t ht ↦ ?_⟩
  obtain ⟨Dz, hDzc, hDzeq, hDzν⟩ := hz.2.2.2 t ht
  refine ⟨fun x ↦ Dz x - fderiv ℝ (W t) x,
    hDzc.sub ((hW2 t ht).continuous_fderiv (by norm_num)).continuousOn, fun x hx ↦ ?_,
    fun x hx ↦ ?_⟩
  · have h1 : DifferentiableAt ℝ (z t) x :=
      ((hz.2.2.1 t ht).differentiableOn (by norm_num)).differentiableAt (hΩ.mem_nhds hx)
    have h2 : DifferentiableAt ℝ (W t) x := (hW2 t ht).differentiable (by norm_num) x
    simp only
    rw [fderiv_fun_sub h1 h2, hDzeq hx]
  · simp only [sub_apply, hDzν x hx, zero_sub, neg_nonneg]
    exact hWν t ht x hx

/-- Main step: on `[a, t₁] × Ω̄` with `t₁ ∈ (a, b)`, the barrier function
`v = e^{-λt} z - εψ - εB'(t - a)` is at most `εA`. -/
theorem barrier_le_sub {hn : 0 < n} {α : ℝ≥0} {Ω : Set 𝔼} (hΩ : IsC2AlphaDomain hn Ω α)
    {a b δ K : ℝ} (hδ : 0 ≤ δ) {c z : ℝ → 𝔼 → ℝ} (hz : IsSubNeumannSlab a b Ω z)
    (hc : ∀ t ∈ Ioo a b, ∀ x ∈ Ω, c t x ≤ K)
    (hsub : ∀ t ∈ Ioo a b, ∀ x ∈ Ω,
      deriv (fun s ↦ z s x) t ≤ δ * Δ (z t) x + c t x * z t x)
    (h0 : ∀ x ∈ closure Ω, z a x ≤ 0) {ψ : 𝔼 → ℝ} (hψ2 : ContDiff ℝ 2 ψ) {A B : ℝ}
    (hA : ∀ x ∈ closure Ω, |ψ x| ≤ A) (hB : ∀ x ∈ Ω, |Δ ψ x| ≤ B)
    (hψν : ∀ x ∈ frontier Ω, fderiv ℝ ψ x (inwardUnitNormal Ω x) ≤ -1) {ε : ℝ} (hε : 0 < ε)
    {t₁ : ℝ} (ht₁ : t₁ ∈ Ioo a b) :
    ∀ t ∈ Icc a t₁, ∀ x ∈ closure Ω, Real.exp (-(|K| + 1) * t) * z t x - ε * ψ x -
      ε * (δ * B + 1) * (t - a) ≤ ε * A := by
  set lam := |K| + 1 with hlam
  set B' := δ * B + 1 with hB'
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
  have hv_slice : ∀ y, v (t₀, y) = e * z t₀ y - ε * ψ y - C := fun y ↦ rfl
  by_cases hx₀Ω : x₀ ∈ Ω
  · -- interior point
    by_contra hgt
    push Not at hgt
    set Z := z t₀ x₀
    have hZ : 0 ≤ Z := by
      by_contra hZ
      push Not at hZ
      have : e * Z < 0 := mul_neg_of_pos_of_neg he hZ
      have hC : 0 ≤ C := by
        have : 0 ≤ B' := by
          have := (abs_nonneg _).trans (hB x' hx')
          positivity
        exact mul_nonneg (mul_nonneg hε.le this) (by linarith [ht₀.1])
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
    -- spatial Laplacian at the maximum
    have hzc2 : ContDiffAt ℝ 2 (z t₀) x₀ :=
      (hz.2.2.1 t₀ ht₀ab).contDiffAt (hΩ.isOpen.mem_nhds hx₀Ω)
    have hloc : IsLocalMax (fun y ↦ e * z t₀ y - ε * ψ y - C) x₀ := by
      filter_upwards [hΩ.isOpen.mem_nhds hx₀Ω] with y hy
      exact hmaxsp y (subset_closure hy)
    have hlap := TauCeti.laplacian_nonpos_of_isLocalMax
      (((contDiffAt_const.mul hzc2).sub (contDiffAt_const.mul hψ2.contDiffAt)).sub
        contDiffAt_const) hloc
    rw [laplacian_comb hzc2 hψ2.contDiffAt] at hlap
    have hsubx := hsub t₀ ht₀ab x₀ hx₀Ω
    have hcx := hc t₀ ht₀ab x₀ hx₀Ω
    have hPB := (le_abs_self _).trans (hB x₀ hx₀Ω)
    have hK : K < lam := by rw [hlam]; linarith [le_abs_self K]
    have k1 := mul_le_mul_of_nonneg_left hsubx he.le
    have k2 := mul_le_mul_of_nonneg_left hlap hδ
    have k3 := mul_le_mul_of_nonneg_left hPB (mul_nonneg hε.le hδ)
    have k4 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg he.le hZ)
      (by linarith : c t₀ x₀ - lam ≤ 0)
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
    simp only [sub_apply, smul_apply, smul_eq_mul] at hsign
    have := hψν x₀ hx₀fr
    nlinarith [mul_nonneg he.le (hDzν x₀ hx₀fr)]

/-- **Weak maximum principle with the boundary inequality `∂_ν z ≤ 0`**, any `n`, given a
barrier. If `∂ₜz ≤ δ Δz + c z` in `(a, b) × Ω` (`δ ≥ 0`, `c ≤ K`), `D z · ν_in ≥ 0` on `∂Ω`,
and `z(a, ·) ≤ 0` on `Ω̄`, then `z ≤ 0` on `[a, b] × Ω̄`. -/
theorem nonpos_of_subNeumann_of_barrier {hn : 0 < n} {α : ℝ≥0} {Ω : Set 𝔼}
    (hΩ : IsC2AlphaDomain hn Ω α) (hbar : HasNeumannBarrier Ω) {a b δ K : ℝ} (hδ : 0 ≤ δ)
    {c z : ℝ → 𝔼 → ℝ} (hz : IsSubNeumannSlab a b Ω z)
    (hc : ∀ t ∈ Ioo a b, ∀ x ∈ Ω, c t x ≤ K)
    (hsub : ∀ t ∈ Ioo a b, ∀ x ∈ Ω,
      deriv (fun s ↦ z s x) t ≤ δ * Δ (z t) x + c t x * z t x)
    (h0 : ∀ x ∈ closure Ω, z a x ≤ 0) :
    ∀ t ∈ Icc a b, ∀ x ∈ closure Ω, z t x ≤ 0 := by
  obtain ⟨ψ, hψ2, ⟨A, hA0, hA⟩, ⟨B, hB0, hB⟩, hψν⟩ := hbar
  have hin : ∀ t ∈ Ioo a b, ∀ x ∈ closure Ω, z t x ≤ 0 := by
    intro t ht x hx
    have hM : 0 ≤ 2 * A + (δ * B + 1) * (t - a) := by
      have := ht.1; have : 0 ≤ δ * B := mul_nonneg hδ hB0; nlinarith
    have hX : Real.exp (-(|K| + 1) * t) * z t x ≤ 0 := by
      refine nonpos_of_forall_le_mul hM fun ε hε ↦ ?_
      have h := barrier_le_sub hΩ hδ hz hc hsub h0 hψ2 hA hB hψν hε ht t ⟨ht.1.le, le_rfl⟩ x hx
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

/-- **Weak maximum principle with `∂_ν z ≤ 0`, `n ≥ 2`.** -/
theorem nonpos_of_subNeumann {hn : 0 < n} (hn2 : 2 ≤ n) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {Ω : Set 𝔼} (hΩ : IsC2AlphaDomain hn Ω α) {a b δ K : ℝ} (hδ : 0 ≤ δ)
    {c z : ℝ → 𝔼 → ℝ} (hz : IsSubNeumannSlab a b Ω z)
    (hc : ∀ t ∈ Ioo a b, ∀ x ∈ Ω, c t x ≤ K)
    (hsub : ∀ t ∈ Ioo a b, ∀ x ∈ Ω,
      deriv (fun s ↦ z s x) t ≤ δ * Δ (z t) x + c t x * z t x)
    (h0 : ∀ x ∈ closure Ω, z a x ≤ 0) :
    ∀ t ∈ Icc a b, ∀ x ∈ closure Ω, z t x ≤ 0 :=
  nonpos_of_subNeumann_of_barrier hΩ (exists_neumann_barrier hn2 hα₀ hα₁ hΩ) hδ hz hc hsub h0

end Dockery.Internal.A2
