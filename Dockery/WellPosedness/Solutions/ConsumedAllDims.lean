/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.WellPosedness.Solutions.Consumed
public import Dockery.WellPosedness.OneDimension.Barrier
public import Dockery.WellPosedness.OneDimension.Annulus.Smoothing
import Mathlib.Topology.ExtendFrom
import PaperLib.Analysis.ParabolicEllipticSchauder.HolderHierarchy
import PaperLib.Analysis.ParabolicEllipticSchauder.TimeShift

/-!
# Input A2 for a given solution: the consumed parts, every `n ≥ 1`

`inputA2_consumed_all` has the conclusion of `Dockery.Internal.A2.inputA2_consumed_of_two_le`
without `2 ≤ n`: for every classical solution `u` of (1.1) with the data of `Dockery.InputA2`,
`u ≥ 0` and `u ≤ C` on `[0, ∞) × Ω̄`, `uᵢ > 0` on `(0, ∞) × Ω̄` when `u₀ᵢ ≢ 0`, and `∂ₜuᵢ`,
`D²_x uᵢ` extend continuously to `(0, ∞) × Ω̄`.

The declarations below are verbatim copies of the `n ≥ 2` chain of `Dockery.WellPosedness`
(`TimeHolder`, `WeakInequality`, `Window`, `Regular`, `Consumed`) with two tools swapped for their
all-dimension versions:
* the Neumann barrier `Dockery.Internal.Bridge.exists_neumann_barrier` (`n ≥ 2`) by
  `Dockery.Internal.N1D.hasNeumannBarrier_all`;
* PaperLib's interior smoothing through `Dockery.Internal.Bridge.exists_paperLib_interior_regular`
  (`n ≥ 2`) by `Dockery.Internal.ANN.interiorSmoothing_all'` (for `n = 1` the annulus lift to
  `n = 2`).

## References

* O. A. Ladyženskaja, V. A. Solonnikov and N. N. Ural'ceva, *Linear and Quasi-linear Equations of
  Parabolic Type*, AMS, 1968, Ch. IV, §10.
* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §1, system (1.1) and the standing assumptions (H)
  (input A2).
-/

public section

namespace Dockery.Internal.A2All

section Mirror_nonpos_of_subNeumann

open Set Filter Topology TauCeti.PDE Dockery.Internal.Bridge
open scoped NNReal Laplacian InnerProductSpace
variable {n : ℕ}
/-- `𝔼` is `EuclideanSpace ℝ (Fin n)` for the ambient `n`. -/
local macro "𝔼" : term => `(EuclideanSpace ℝ (Fin $(Lean.mkIdent `n)))
open Dockery.Internal.A2

/-- **Weak maximum principle with `∂_ν z ≤ 0`, `n ≥ 1`.** -/
theorem nonpos_of_subNeumann_all {hn : 0 < n} {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {Ω : Set 𝔼} (hΩ : IsC2AlphaDomain hn Ω α) {a b δ K : ℝ} (hδ : 0 ≤ δ)
    {c z : ℝ → 𝔼 → ℝ} (hz : IsSubNeumannSlab a b Ω z)
    (hc : ∀ t ∈ Ioo a b, ∀ x ∈ Ω, c t x ≤ K)
    (hsub : ∀ t ∈ Ioo a b, ∀ x ∈ Ω,
      deriv (fun s ↦ z s x) t ≤ δ * Δ (z t) x + c t x * z t x)
    (h0 : ∀ x ∈ closure Ω, z a x ≤ 0) :
    ∀ t ∈ Icc a b, ∀ x ∈ closure Ω, z t x ≤ 0 :=
  nonpos_of_subNeumann_of_barrier hΩ (Dockery.Internal.N1D.hasNeumannBarrier_all hα₀ hα₁ hΩ) hδ hz
      hc hsub h0

end Mirror_nonpos_of_subNeumann

section Mirror_exists_rho_data

open Set Metric Filter Topology TauCeti.PDE Dockery.Internal.Bridge
open scoped NNReal InnerProductSpace Laplacian
variable {n : ℕ}
/-- `𝔼` is `EuclideanSpace ℝ (Fin n)` for the ambient `n`. -/
local macro "𝔼" : term => `(EuclideanSpace ℝ (Fin $(Lean.mkIdent `n)))
open Dockery.Internal.A2

/-- The data of the quadratic distance on `Ω`: `ρ_{x₀} ≥ m ‖x − x₀‖²` on `Ω̄`, `|Δρ_{x₀}| ≤ M`
on `Ω̄`, `Dρ_{x₀} · ν_in ≤ 0` on `∂Ω`, `ρ_{x₀}(x₀) = 0`, `ρ_{x₀}` is `C²`, uniformly in
`x₀ ∈ Ω̄`. -/
theorem exists_rho_data_all {hn : 0 < n} {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {Ω : Set 𝔼} (hΩ : IsC2AlphaDomain hn Ω α) :
    ∃ ρ : 𝔼 → 𝔼 → ℝ, ∃ m M : ℝ, 0 < m ∧ 0 ≤ M ∧ (∀ x₀, ContDiff ℝ 2 (ρ x₀)) ∧
      (∀ x₀, ρ x₀ x₀ = 0) ∧
      (∀ x₀ ∈ closure Ω, ∀ x ∈ closure Ω, m * ‖x - x₀‖ ^ 2 ≤ ρ x₀ x) ∧
      (∀ x₀ ∈ closure Ω, ∀ x ∈ closure Ω, |Δ (ρ x₀) x| ≤ M) ∧
      ∀ x₀ ∈ closure Ω, ∀ x ∈ frontier Ω, fderiv ℝ (ρ x₀) x (inwardUnitNormal Ω x) ≤ 0 := by
  obtain ⟨ψ, hψ2, ⟨A, hA0, hA⟩, -, hψν⟩ := Dockery.Internal.N1D.hasNeumannBarrier_all hα₀ hα₁ hΩ
  obtain ⟨C, hC0, hC⟩ := exists_inner_inwardUnitNormal_ge hΩ
  set B := 2 * C
  obtain ⟨M, hM0, hM⟩ := exists_abs_laplacian_rhoFun_le hΩ.isBounded hψ2 B
  refine ⟨rhoFun B ψ, Real.exp (-(B * A)), M, Real.exp_pos _, hM0,
    fun x₀ ↦ contDiff_rhoFun hψ2 x₀, fun x₀ ↦ rhoFun_self x₀,
    fun x₀ _ x hx ↦ le_rhoFun (by positivity) (hA x hx), hM,
    fun x₀ hx₀ x hx ↦ fderiv_rhoFun_inward_nonpos hC (hψ2.differentiable (by norm_num)) hψν
      le_rfl (by positivity) hx₀ hx⟩

end Mirror_exists_rho_data

section Mirror_le_add_sqrt

open Set Metric Filter Topology TauCeti.PDE Dockery.Internal.Bridge
open scoped NNReal InnerProductSpace Laplacian
variable {n : ℕ}
/-- `𝔼` is `EuclideanSpace ℝ (Fin n)` for the ambient `n`. -/
local macro "𝔼" : term => `(EuclideanSpace ℝ (Fin $(Lean.mkIdent `n)))
open Dockery.Internal.A2

/-- **One-sided time bound.** -/
theorem le_add_sqrt_all {hn : 0 < n} {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {Ω : Set 𝔼} (hΩ : IsC2AlphaDomain hn Ω α) {ρ : 𝔼 → 𝔼 → ℝ} {m M : ℝ} (hm : 0 < m)
    (hρ2 : ∀ x₀, ContDiff ℝ 2 (ρ x₀)) (hρ0 : ∀ x₀, ρ x₀ x₀ = 0)
    (hρm : ∀ x₀ ∈ closure Ω, ∀ x ∈ closure Ω, m * ‖x - x₀‖ ^ 2 ≤ ρ x₀ x)
    (hρM : ∀ x₀ ∈ closure Ω, ∀ x ∈ closure Ω, |Δ (ρ x₀) x| ≤ M)
    (hρν : ∀ x₀ ∈ closure Ω, ∀ x ∈ frontier Ω, fderiv ℝ (ρ x₀) x (inwardUnitNormal Ω x) ≤ 0)
    {d a b F L : ℝ} (hd : 0 < d) (hF : 0 ≤ F) {z f : ℝ → 𝔼 → ℝ}
    (hz : IsNeumannSlab a b Ω z)
    (heq : ∀ t ∈ Ioo a b, ∀ x ∈ Ω, deriv (fun s ↦ z s x) t = d * Δ (z t) x + f t x)
    (hf : ∀ t ∈ Ioo a b, ∀ x ∈ Ω, f t x ≤ F)
    (hlip : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, z a x - z a y ≤ L * ‖x - y‖) :
    ∀ t ∈ Icc a b, ∀ x₀ ∈ closure Ω,
      z t x₀ - z a x₀ ≤ (1 + F * √(b - a) + M / (4 * m) * d * L ^ 2) * √(t - a) := by
  intro t ht x₀ hx₀
  rcases eq_or_lt_of_le ht.1 with hta | hta
  · subst hta; simp
  set ε := √(t - a) with hεdef
  have hε : 0 < ε := Real.sqrt_pos.2 (by linarith)
  have hε2 : ε ^ 2 = t - a := Real.sq_sqrt (by linarith)
  have hεb : ε ≤ √(b - a) := Real.sqrt_le_sqrt (by linarith [ht.2])
  set A := L ^ 2 / (4 * ε * m) with hAdef
  have hA : 0 ≤ A := by positivity
  set Λ := F + d * A * M with hΛdef
  set W : ℝ → 𝔼 → ℝ := fun τ x ↦ A * ρ x₀ x + (z a x₀ + ε + Λ * (τ - a)) with hWdef
  have hW2 : ∀ τ, ContDiff ℝ 2 (W τ) := fun τ ↦ ((hρ2 x₀).const_smul A).add contDiff_const
  have hzt : IsNeumannSlab a t Ω z := hz.mono le_rfl ht.2
  have hsub := IsNeumannSlab.sub_smooth hΩ.isOpen hzt (W := W)
    ((continuous_const.mul ((hρ2 x₀).continuous.comp continuous_snd)).add
      (continuous_const.add
        (continuous_const.mul (continuous_fst.sub continuous_const)))).continuousOn
    (fun τ _ x _ ↦ by fun_prop)
    (fun τ _ ↦ hW2 τ)
    (fun τ _ x hx ↦ by
      have hd' : HasFDerivAt (W τ) (A • fderiv ℝ (ρ x₀) x) x :=
        (((hρ2 x₀).differentiable (by norm_num) x).hasFDerivAt.const_mul A).add_const _
      rw [hd'.fderiv, smul_apply, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos hA (hρν x₀ hx₀ x hx))
  have key := nonpos_of_subNeumann_all hα₀ hα₁ hΩ hd.le (c := fun _ _ ↦ 0) (K := 0) hsub
    (fun _ _ _ _ ↦ le_rfl)
    (fun τ hτ x hx ↦ by
      have hτ' : τ ∈ Ioo a b := ⟨hτ.1, hτ.2.trans_le ht.2⟩
      have hzd := hz.2.1 τ hτ' x hx
      have hWd : HasDerivAt (fun s ↦ W s x) Λ τ := by
        have := (((hasDerivAt_id τ).sub_const a).const_mul Λ).const_add (A * ρ x₀ x + (z a x₀ + ε))
        simpa [hWdef, add_assoc] using this
      have hzc2 : ContDiffAt ℝ 2 (z τ) x :=
        (hz.2.2.1 τ hτ').contDiffAt (hΩ.isOpen.mem_nhds hx)
      have hlapW : Δ (W τ) x = A * Δ (ρ x₀) x := by
        have h1 : W τ = A • ρ x₀ + fun _ ↦ z a x₀ + ε + Λ * (τ - a) := by
          funext y; simp [hWdef]
        rw [h1, ContDiffAt.laplacian_add (f₁ := A • ρ x₀)
          (f₂ := fun _ ↦ z a x₀ + ε + Λ * (τ - a))
          (by exact (hρ2 x₀).contDiffAt.const_smul A) contDiffAt_const,
          InnerProductSpace.laplacian_smul _ (hρ2 x₀).contDiffAt]
        simp
      have hlap : Δ (fun y ↦ z τ y - W τ y) x = Δ (z τ) x - Δ (W τ) x :=
        hzc2.laplacian_sub (hW2 τ).contDiffAt
      have hd2 : HasDerivAt (fun s ↦ z s x - W s x) (deriv (fun s ↦ z s x) τ - Λ) τ :=
        hzd.hasDerivAt.sub hWd
      rw [hd2.deriv, heq τ hτ' x hx, hlap, hlapW]
      have h1 := hf τ hτ' x hx
      have h2 := (le_abs_self _).trans (hρM x₀ hx₀ x (subset_closure hx))
      have h3 : d * A * Δ (ρ x₀) x ≤ d * A * M :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      simp only [hΛdef, zero_mul, add_zero]
      nlinarith)
    (fun x hx ↦ by
      simp only [hWdef, sub_self, mul_zero, add_zero]
      have h1 := hlip x hx x₀ hx₀
      have h2 := hρm x₀ hx₀ x hx
      have h3 := mul_le_add_sq_div (L := L) (r := ‖x - x₀‖) hε
      have h4 : L ^ 2 / (4 * ε) * ‖x - x₀‖ ^ 2 ≤ A * ρ x₀ x := by
        have : L ^ 2 / (4 * ε) = A * m := by rw [hAdef]; field_simp
        rw [this, mul_assoc]
        exact mul_le_mul_of_nonneg_left h2 hA
      linarith)
  have hk := key t ⟨hta.le, le_rfl⟩ x₀ hx₀
  simp only [hWdef, hρ0, mul_zero, zero_add] at hk
  -- `Λ (t - a) = F ε² + (M / (4m)) d L² ε`
  have hΛt : Λ * (t - a) = F * ε * ε + M / (4 * m) * d * L ^ 2 * ε := by
    rw [← hε2, hΛdef, hAdef]; field_simp
  have hFe : F * ε * ε ≤ F * √(b - a) * ε :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hεb hF) hε.le
  nlinarith

end Mirror_le_add_sqrt

section Mirror_abs_sub_le_sqrt

open Set Metric Filter Topology TauCeti.PDE Dockery.Internal.Bridge
open scoped NNReal InnerProductSpace Laplacian
variable {n : ℕ}
/-- `𝔼` is `EuclideanSpace ℝ (Fin n)` for the ambient `n`. -/
local macro "𝔼" : term => `(EuclideanSpace ℝ (Fin $(Lean.mkIdent `n)))
open Dockery.Internal.A2

/-- **Hölder-`1/2` continuity in time** (`n ≥ 1`): there is `Q ≥ 0` depending only on `Ω` with
`|z(t, x) − z(a, x)| ≤ (1 + F √(b − a) + Q d L²) √(t − a)`. -/
theorem abs_sub_le_sqrt_all {hn : 0 < n} {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {Ω : Set 𝔼} (hΩ : IsC2AlphaDomain hn Ω α) :
    ∃ Q, 0 ≤ Q ∧ ∀ {d a b F L : ℝ} {z f : ℝ → 𝔼 → ℝ}, 0 < d → 0 ≤ F → 0 ≤ L →
      IsNeumannSlab a b Ω z →
      (∀ t ∈ Ioo a b, ∀ x ∈ Ω, deriv (fun s ↦ z s x) t = d * Δ (z t) x + f t x) →
      (∀ t ∈ Ioo a b, ∀ x ∈ Ω, |f t x| ≤ F) →
      (∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |z a x - z a y| ≤ L * ‖x - y‖) →
      ∀ t ∈ Icc a b, ∀ x ∈ closure Ω,
        |z t x - z a x| ≤ (1 + F * √(b - a) + Q * d * L ^ 2) * √(t - a) := by
  obtain ⟨ρ, m, M, hm, hM, hρ2, hρ0, hρm, hρM, hρν⟩ := exists_rho_data_all hα₀ hα₁ hΩ
  refine ⟨M / (4 * m), by positivity, fun {d a b F L z f} hd hF _ hz heq hf hlip t ht x hx ↦ ?_⟩
  have hup := le_add_sqrt_all hα₀ hα₁ hΩ hm hρ2 hρ0 hρm hρM hρν hd hF hz heq
    (fun t ht x hx ↦ (le_abs_self _).trans (hf t ht x hx))
    (fun x hx y hy ↦ (le_abs_self _).trans (hlip x hx y hy)) t ht x hx
  have hlo := le_add_sqrt_all hα₀ hα₁ hΩ hm hρ2 hρ0 hρm hρM hρν (L := L) hd hF hz.neg
    (f := fun t x ↦ -f t x)
    (fun t ht x hx ↦ by
      have h1 : deriv (fun s ↦ (-z) s x) t = -deriv (fun s ↦ z s x) t := deriv.neg
      have h2 : Δ ((-z) t) x = -Δ (z t) x := by
        rw [show (-z) t = -(z t) from rfl, InnerProductSpace.laplacian_neg, Pi.neg_apply]
      rw [h1, h2, heq t ht x hx]; ring)
    (fun t ht x hx ↦ (neg_le_abs _).trans (hf t ht x hx))
    (fun x hx y hy ↦ by
      simp only [Pi.neg_apply]
      have := hlip x hx y hy
      rw [abs_le] at this
      linarith [this.1]) t ht x hx
  simp only [Pi.neg_apply] at hlo
  rw [abs_le]
  constructor <;> linarith

end Mirror_abs_sub_le_sqrt

section Mirror_exists_time_holder_window

open Set Filter Topology TauCeti.PDE Dockery.Internal.Bridge
open scoped NNReal Laplacian
variable {n : ℕ}
/-- `𝔼` is `EuclideanSpace ℝ (Fin n)` for the ambient `n`. -/
local macro "𝔼" : term => `(EuclideanSpace ℝ (Fin $(Lean.mkIdent `n)))
variable {hn : 0 < n} {α : ℝ≥0} {Ω : Set 𝔼} {N : ℕ} {m : 𝔼 → ℝ} {d : Fin N → ℝ}
  {u₀ : Fin N → 𝔼 → ℝ} {u : Fin N → ℝ → 𝔼 → ℝ}
open Dockery.Internal.A2

/-- **Hölder-`1/2` continuity in time on a window** (`n ≥ 1`). -/
theorem exists_time_holder_window_all (hα₀ : 0 < α) (hα₁ : α < 1)
    (hΩ : IsC2AlphaDomain hn Ω α) (hm : ∃ K : ℝ≥0, HolderOnWith K α m (closure Ω))
    (hd : ∀ i, 0 < d i) (hu₀c : ∀ i, ContinuousOn (u₀ i) (closure Ω))
    (hu₀ : ∀ i, ∀ x ∈ closure Ω, 0 ≤ u₀ i x) (hu : Dockery.IsClassicalSolution Ω m d u₀ u)
    {a b : ℝ} (ha : 0 < a) :
    ∃ K, 0 ≤ K ∧ ∀ j, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ x ∈ closure Ω,
      |u j t x - u j s x| ≤ K * √|t - s| := by
  obtain ⟨L, hL0, hL⟩ := exists_lipschitz_window hΩ hu (b := b) ha
  obtain ⟨Kc, hKc0, hKc⟩ := exists_abs_coeff_le hα₀ hα₁ hΩ hm hd hu₀c hu₀ hu
  obtain ⟨M, hM0, hM⟩ := exists_abs_le_window hΩ hu b
  obtain ⟨Q, hQ0, hQ⟩ := abs_sub_le_sqrt_all hα₀ hα₁ hΩ
  set F := Kc * M
  set Dsum := ∑ k, d k
  have hdD : ∀ j, d j ≤ Dsum := fun j ↦
    Finset.single_le_sum (f := d) (fun k _ ↦ (hd k).le) (Finset.mem_univ j)
  have hD0 : 0 ≤ Dsum := Finset.sum_nonneg fun k _ ↦ (hd k).le
  have hF0 : 0 ≤ F := mul_nonneg hKc0 hM0
  set K := 1 + F * √(b - a) + Q * Dsum * L ^ 2
  refine ⟨K, add_nonneg (add_nonneg zero_le_one (mul_nonneg hF0 (Real.sqrt_nonneg _)))
    (mul_nonneg (mul_nonneg hQ0 hD0) (sq_nonneg _)), ?_⟩
  -- the ordered case
  have hord : ∀ j, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → ∀ x ∈ closure Ω,
      |u j t x - u j s x| ≤ K * √|t - s| := by
    intro j s hs t ht hst x hx
    have hs0 : 0 ≤ s := ha.le.trans hs.1
    have h := hQ (d := d j) (a := s) (b := b) (F := F) (L := L) (z := u j)
      (f := fun t x ↦ (m x - ∑ k, u k t x) * u j t x) (hd j) hF0 hL0
      (IsNeumannSlab.of_isClassicalSolution hu j hs0)
      (fun t ht x hx ↦ (hu j).2.2.2.2 t (hs0.trans_lt ht.1) x hx)
      (fun t ht x hx ↦ by
        rw [abs_mul]
        exact mul_le_mul (hKc t (hs0.trans ht.1.le) x (subset_closure hx))
          (hM j t ⟨hs0.trans ht.1.le, ht.2.le⟩ x (subset_closure hx)) (abs_nonneg _) hKc0)
      (hL j s hs) t ⟨hst, ht.2⟩ x hx
    rw [abs_of_nonneg (sub_nonneg.2 hst)]
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    have h1 : √(b - s) ≤ √(b - a) := Real.sqrt_le_sqrt (by linarith [hs.1])
    have h2 : F * √(b - s) ≤ F * √(b - a) := mul_le_mul_of_nonneg_left h1 hF0
    have h3 : Q * d j * L ^ 2 ≤ Q * Dsum * L ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hdD j) hQ0) (by positivity)
    linarith
  intro j s hs t ht x hx
  rcases le_total s t with hst | hts
  · exact hord j s hs t ht hst x hx
  · rw [abs_sub_comm, abs_sub_comm t s]
    exact hord j t ht s hs hts x hx

end Mirror_exists_time_holder_window

section Mirror_isOmegaHolder_source

open Set Filter Topology TauCeti.PDE Dockery.Internal.Bridge
open scoped NNReal Laplacian
variable {n : ℕ}
/-- `𝔼` is `EuclideanSpace ℝ (Fin n)` for the ambient `n`. -/
local macro "𝔼" : term => `(EuclideanSpace ℝ (Fin $(Lean.mkIdent `n)))
variable {hn : 0 < n} {α : ℝ≥0} {Ω : Set 𝔼} {N : ℕ} {m : 𝔼 → ℝ} {d : Fin N → ℝ}
  {u₀ : Fin N → 𝔼 → ℝ} {u : Fin N → ℝ → 𝔼 → ℝ}
open Dockery.Internal.A2

/-- **The source `(m − S) uᵢ` is parabolic `α`-Hölder on `[a, b] × Ω̄`** (`n ≥ 1`). -/
theorem isOmegaHolder_source_all (hα₀ : 0 < α) (hα₁ : α < 1)
    (hΩ : IsC2AlphaDomain hn Ω α) (hm : ∃ K : ℝ≥0, HolderOnWith K α m (closure Ω))
    (hd : ∀ i, 0 < d i) (hu₀c : ∀ i, ContinuousOn (u₀ i) (closure Ω))
    (hu₀ : ∀ i, ∀ x ∈ closure Ω, 0 ≤ u₀ i x) (hu : Dockery.IsClassicalSolution Ω m d u₀ u)
    {a b : ℝ} (ha : 0 < a) (i : Fin N) :
    IsOmegaHolder (α : ℝ) (Icc a b ×ˢ closure Ω)
      (fun p ↦ (m p.2 - ∑ j, u j p.1 p.2) * u i p.1 p.2) := by
  obtain ⟨L, hL0, hL⟩ := exists_lipschitz_window hΩ hu (b := b) ha
  obtain ⟨K, hK0, hK⟩ := exists_time_holder_window_all hα₀ hα₁ hΩ hm hd hu₀c hu₀ hu
    (b := b) ha
  obtain ⟨M, -, hM⟩ := exists_abs_le_window hΩ hu b
  obtain ⟨R, hR⟩ := hΩ.isBounded.closure.exists_norm_le
  have hα0 : (0 : ℝ) < α := by exact_mod_cast hα₀
  have hα1 : (α : ℝ) ≤ 1 := by exact_mod_cast hα₁.le
  have huj : ∀ j, IsOmegaHolder (α : ℝ) (Icc a b ×ˢ closure Ω) (fun p ↦ u j p.1 p.2) := by
    intro j
    refine IsOmegaHolder.of_lip_sqrt hα0 hα1 (B := M) (D := 2 * R) (T := b - a) hL0 hK0
      (fun p hp ↦ hM j p.1 ⟨ha.le.trans hp.1.1, hp.1.2⟩ p.2 hp.2)
      (fun p hp q hq ↦ ?_) (fun p hp q hq ↦ ?_) (fun p hp q hq ↦ ?_)
    · have := norm_sub_le p.2 q.2
      have := hR p.2 hp.2; have := hR q.2 hq.2
      linarith
    · rw [abs_le]; constructor <;> linarith [hp.1.1, hp.1.2, hq.1.1, hq.1.2]
    · have e : u j p.1 p.2 - u j q.1 q.2 =
          (u j p.1 p.2 - u j p.1 q.2) + (u j p.1 q.2 - u j q.1 q.2) := by ring
      rw [e]
      exact (abs_add_le _ _).trans (add_le_add (hL j p.1 hp.1 p.2 hp.2 q.2 hq.2)
        (hK j q.1 hq.1 p.1 hp.1 q.2 hq.2))
  obtain ⟨Km, hKm⟩ := hm
  obtain ⟨Mm, -, hMm⟩ := exists_abs_m_le hΩ hα₀ ⟨Km, hKm⟩
  have hmo : IsOmegaHolder (α : ℝ) (Icc a b ×ˢ closure Ω) (fun p ↦ m p.2) :=
    IsOmegaHolder.of_space (B := Mm) (K := Km) Km.2 (fun p hp ↦ hMm p.2 hp.2)
      (fun p hp q hq ↦ by
        have := hKm.dist_le hp.2 hq.2
        rwa [Real.dist_eq, dist_eq_norm] at this)
  exact (hmo.sub (IsOmegaHolder.sum Finset.univ fun j _ ↦ huj j)).mul (huj i)

end Mirror_isOmegaHolder_source

section Mirror_exists_window_rep

open Set Filter Topology TauCeti TauCeti.PDE TauCeti.ParabolicSpaceTime Dockery.Internal.Bridge
open scoped NNReal Laplacian
variable {n : ℕ}
/-- `𝔼` is `EuclideanSpace ℝ (Fin n)` for the ambient `n`. -/
local macro "𝔼" : term => `(EuclideanSpace ℝ (Fin $(Lean.mkIdent `n)))
variable {hn : 0 < n} {α : ℝ≥0} {Ω : Set 𝔼} {N : ℕ} {m : 𝔼 → ℝ} {d : Fin N → ℝ}
  {u₀ : Fin N → 𝔼 → ℝ} {u : Fin N → ℝ → 𝔼 → ℝ}
open Dockery.Internal.A2

/-- **Representation on a window** (`n ≥ 1`): for `0 < a < b`, `δ = dᵢ` and
`τ₀ ∈ (0, δ (b − a))`, `uᵢ(s, y) = V(y, δ (s − a) − τ₀)` on `[a, b] × Ω̄` for a `V` in PaperLib's
`C^{2+α,1+α/2}(Ω̄ × [0, δ (b − a) − τ₀])`. -/
theorem exists_window_rep_all (hα₀ : 0 < α) (hα₁ : α < 1)
    (hΩ : IsC2AlphaDomain hn Ω α) (hm : ∃ K : ℝ≥0, HolderOnWith K α m (closure Ω))
    (hd : ∀ i, 0 < d i) (hu₀c : ∀ i, ContinuousOn (u₀ i) (closure Ω))
    (hu₀ : ∀ i, ∀ x ∈ closure Ω, 0 ≤ u₀ i x) (hu : Dockery.IsClassicalSolution Ω m d u₀ u)
    (i : Fin N) {a b τ₀ : ℝ} (ha : 0 < a) (hab : a < b) (hτ₀ : τ₀ ∈ Ioo 0 (d i * (b - a))) :
    ∃ V : ParabolicSpaceTime 𝔼 → ℝ, MemParabolicC21Holder (α : ℝ) Ω (d i * (b - a) - τ₀) V ∧
      ∀ s ∈ Icc a b, ∀ y ∈ closure Ω, u i s y = V (ofCoords y (d i * (s - a) - τ₀)) := by
  set δ := d i with hδ_def
  have hδ : 0 < δ := hd i
  set T := δ * (b - a) with hT_def
  have hT : 0 < T := mul_pos hδ (sub_pos.2 hab)
  have hα0r : (0 : ℝ) < α := by exact_mod_cast hα₀
  have hα1r : (α : ℝ) < 1 := by exact_mod_cast hα₁
  have hg := isOmegaHolder_source_all hα₀ hα₁ hΩ hm hd hu₀c hu₀ hu (b := b) ha i
  have hF := memParabolicHolder_rescaled hα0r hα1r hab hδ hg
  set z : ℝ → 𝔼 → ℝ := fun τ x ↦ u i (τ / δ + a) x with hz_def
  have hz : IsNeumannSlab 0 T Ω z := by
    have h2 := IsNeumannSlab.rescale hδ (IsNeumannSlab.shift (c := a)
      (IsNeumannSlab.of_isClassicalSolution hu i (a := a) (b := b) ha.le))
    have e : δ * (a - a) = 0 := by ring
    rw [e] at h2
    exact h2
  have heq : ∀ τ ∈ Ioo 0 T, ∀ x ∈ Ω, deriv (fun s ↦ z s x) τ =
      Δ (z τ) x - (fun _ ↦ (0 : ℝ)) (ofCoords x τ) * z τ x +
        (fun P : ParabolicSpaceTime 𝔼 ↦
          (fun p : ℝ × 𝔼 ↦ (m p.2 - ∑ j, u j p.1 p.2) * u i p.1 p.2)
            (P.time / δ + a, P.space) / δ) (ofCoords x τ) := by
    intro τ hτ x hx
    have hs : τ / δ + a > 0 := by have := div_pos hτ.1 hδ; linarith
    have hud := ((hu i).2.2.1.1 _ hs x hx).hasDerivAt
    have hlin : HasDerivAt (fun r : ℝ ↦ r / δ + a) (1 / δ) τ :=
      ((hasDerivAt_id τ).div_const δ).add_const a
    have hcomp := hud.comp τ hlin
    have hcomp' : HasDerivAt (fun s ↦ z s x)
        (deriv (fun s ↦ u i s x) (τ / δ + a) * (1 / δ)) τ := hcomp
    rw [hcomp'.deriv, (hu i).2.2.2.2 _ hs x hx]
    simp only [time_ofCoords, space_ofCoords, zero_mul, sub_zero, z]
    field_simp
    rfl
  have hz0 : ContinuousOn (z 0) (closure Ω) :=
    (hu i).1.comp (continuousOn_const.prodMk continuousOn_id)
      fun y hy ↦ ⟨mem_Ici.2 (by simp only [zero_div, zero_add]; exact ha.le), hy⟩
  have hcoef : IsHolderRegularParabolicCoeffs (α : ℝ) Ω T (fun _ ↦ 0) (fun _ ↦ 0) :=
    isHolderRegularParabolicCoeffs_iff.2
      ⟨fun _ ↦ MemParabolicHolder.of_contDiff hα0r hα1r hT hΩ.isBounded (by exact contDiff_const),
        MemParabolicHolder.of_contDiff hα0r hα1r hT hΩ.isBounded (by exact contDiff_const)⟩
  obtain ⟨_, -, hsol⟩ := Dockery.Internal.ANN.interiorSmoothing_all' n hα₀ hα₁ hΩ hT hα0r
    le_rfl hcoef (K := 0) (fun _ _ _ _ ↦ by simp)
  obtain ⟨U, hUreg, -, hzU⟩ := hsol _ z hF hz heq hz0
  refine ⟨fun P ↦ U (timeShift τ₀ P), (memParabolicInteriorC21Holder_iff.mp hUreg).2.2.2 τ₀ hτ₀,
    fun s hs y hy ↦ ?_⟩
  have h1 : u i s y = z (δ * (s - a)) y := by
    simp only [hz_def]
    congr 1
    field_simp
    ring
  rw [h1, hzU _ ⟨mul_nonneg hδ.le (by linarith [hs.1]),
    mul_le_mul_of_nonneg_left (by linarith [hs.2]) hδ.le⟩ y hy]
  change U _ = U (timeShift τ₀ (ofCoords y (δ * (s - a) - τ₀)))
  rw [timeShift_ofCoords, sub_add_cancel]

end Mirror_exists_window_rep

section Mirror_exists_local_regular

open Set Filter Topology TauCeti TauCeti.PDE TauCeti.ParabolicSpaceTime Dockery.Internal.Bridge
open scoped NNReal Laplacian
variable {n : ℕ}
/-- `𝔼` is `EuclideanSpace ℝ (Fin n)` for the ambient `n`. -/
local macro "𝔼" : term => `(EuclideanSpace ℝ (Fin $(Lean.mkIdent `n)))
variable {hn : 0 < n} {α : ℝ≥0} {Ω : Set 𝔼} {N : ℕ} {m : 𝔼 → ℝ} {d : Fin N → ℝ}
  {u₀ : Fin N → 𝔼 → ℝ} {u : Fin N → ℝ → 𝔼 → ℝ}
open Dockery.Internal.A2

/-- **Local classical regularity up to the boundary** (`n ≥ 1`): near every `t₁ > 0`, `∂ₜuᵢ`
and `D²_x uᵢ` have continuous extensions to `Ω̄`. -/
theorem exists_local_regular_all (hα₀ : 0 < α) (hα₁ : α < 1)
    (hΩ : IsC2AlphaDomain hn Ω α) (hm : ∃ K : ℝ≥0, HolderOnWith K α m (closure Ω))
    (hd : ∀ i, 0 < d i) (hu₀c : ∀ i, ContinuousOn (u₀ i) (closure Ω))
    (hu₀ : ∀ i, ∀ x ∈ closure Ω, 0 ≤ u₀ i x) (hu : Dockery.IsClassicalSolution Ω m d u₀ u)
    (i : Fin N) {t₁ : ℝ} (ht₁ : 0 < t₁) :
    ∃ ε > 0, ε < t₁ ∧ ∃ (G : ℝ → 𝔼 → ℝ)
      (H : ℝ → 𝔼 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ 𝔼) ℝ),
      ContinuousOn (fun q : ℝ × 𝔼 ↦ G q.1 q.2) (Ioo (t₁ - ε) (t₁ + ε) ×ˢ closure Ω) ∧
      ContinuousOn (fun q : ℝ × 𝔼 ↦ H q.1 q.2) (Ioo (t₁ - ε) (t₁ + ε) ×ˢ closure Ω) ∧
      ∀ t ∈ Ioo (t₁ - ε) (t₁ + ε), ∀ x ∈ Ω,
        G t x = deriv (fun s ↦ u i s x) t ∧ H t x = iteratedFDeriv ℝ 2 (u i t) x := by
  set a := t₁ / 2 with ha_def
  set b := t₁ + 1 with hb_def
  set δ := d i with hδ_def
  have hδ : 0 < δ := hd i
  have ha : 0 < a := by positivity
  have hab : a < b := by rw [ha_def, hb_def]; linarith
  set τ₀ := δ * (t₁ / 4) with hτ₀_def
  have hτ₀ : τ₀ ∈ Ioo 0 (δ * (b - a)) := ⟨by positivity, by
    rw [hτ₀_def]; exact mul_lt_mul_of_pos_left (by rw [ha_def, hb_def]; linarith) hδ⟩
  obtain ⟨V, hV, hrep⟩ := exists_window_rep_all hα₀ hα₁ hΩ hm hd hu₀c hu₀ hu i ha hab hτ₀
  obtain ⟨-, -, hTτ, hslice, hdiffV, -, -, hpartc, htdc, -⟩ := memParabolicC21Holder_iff.mp hV
  set ε := min (t₁ / 4) (1 / 2) with hε_def
  have hε : 0 < ε := lt_min (by positivity) (by norm_num)
  have hε4 : ε ≤ t₁ / 4 := min_le_left _ _
  have hε2 : ε ≤ 1 / 2 := min_le_right _ _
  set σ : ℝ → ℝ := fun t ↦ δ * (t - a) - τ₀ with hσ_def
  have hσc : Continuous σ := by fun_prop
  have hσI : ∀ t ∈ Ioo (t₁ - ε) (t₁ + ε), σ t ∈ Ioo 0 (δ * (b - a) - τ₀) := fun t ht ↦ by
    constructor
    · simp only [hσ_def, hτ₀_def, ha_def]
      have : t₁ / 4 < t - t₁ / 2 := by linarith [ht.1]
      nlinarith
    · simp only [hσ_def, hb_def, hτ₀_def, ha_def]
      have : t < t₁ + 1 := by linarith [ht.2]
      nlinarith
  have hwin : ∀ t ∈ Ioo (t₁ - ε) (t₁ + ε), t ∈ Ioo a b := fun t ht ↦
    ⟨by rw [ha_def]; linarith [ht.1], by rw [hb_def]; linarith [ht.2]⟩
  have hmaps : MapsTo (fun q : ℝ × 𝔼 ↦ ofCoords q.2 (σ q.1))
      (Ioo (t₁ - ε) (t₁ + ε) ×ˢ closure Ω)
      (closure (parabolicCylinder Ω (δ * (b - a) - τ₀))) :=
    fun q hq ↦ (mem_closure_parabolicCylinder_iff hTτ).2
      ⟨by rw [space_ofCoords]; exact hq.2,
        by rw [time_ofCoords]; exact Ioo_subset_Icc_self (hσI q.1 hq.1)⟩
  have hcont : Continuous (fun q : ℝ × 𝔼 ↦ ofCoords q.2 (σ q.1)) :=
    continuous_ofCoords.comp (continuous_snd.prodMk (hσc.comp continuous_fst))
  refine ⟨ε, hε, by linarith, fun t x ↦ δ * parabolicTimeDeriv V (ofCoords x (σ t)),
    fun t x ↦ iteratedFDeriv ℝ 2 (fun y ↦ V (ofCoords y (σ t))) x, ?_, ?_, ?_⟩
  · exact continuousOn_const.mul (htdc.comp hcont.continuousOn hmaps)
  · have hpart : ∀ j k : Fin n, ContinuousOn (fun q : ℝ × 𝔼 ↦
        fderiv ℝ (fderiv ℝ (fun y ↦ V (ofCoords y (σ q.1)))) q.2 (EuclideanSpace.single j 1)
          (EuclideanSpace.single k 1)) (Ioo (t₁ - ε) (t₁ + ε) ×ˢ closure Ω) := fun j k ↦ by
      refine ((hpartc j k).comp hcont.continuousOn hmaps).congr fun q hq ↦ ?_
      have hσq := hσI q.1 hq.1
      simp only [Function.comp_apply]
      rw [fderiv_fderiv_apply_eq_spatialSecondPartial (hslice _ (Ioo_subset_Icc_self hσq)),
        parabolicSpatialSecondPartial_apply, space_ofCoords, time_ofCoords]
    have hH := continuousOn_iteratedFDeriv_two (X := ℝ × 𝔼)
      (w := fun q y ↦ V (ofCoords y (σ q.1))) (φ := fun q ↦ q.2) hpart
    beta_reduce at hH
    exact hH
  · intro t ht x hx
    have htw := hwin t ht
    have hσt := hσI t ht
    constructor
    · have hev : (fun s ↦ u i s x) =ᶠ[𝓝 t] (fun s ↦ V (ofCoords x (σ s))) := by
        filter_upwards [Ioo_mem_nhds htw.1 htw.2] with s hs
        exact hrep s (Ioo_subset_Icc_self hs) x (subset_closure hx)
      have hgd : DifferentiableAt ℝ (fun r ↦ V (ofCoords x r)) (σ t) :=
        hdiffV x (subset_closure hx) (σ t) ⟨hσt.1, hσt.2.le⟩
      have hσd : HasDerivAt σ (δ * 1) t :=
        (((hasDerivAt_id t).sub_const a).const_mul δ).sub_const τ₀
      have hc : HasDerivAt (fun s ↦ V (ofCoords x (σ s)))
          (deriv (fun r ↦ V (ofCoords x r)) (σ t) * (δ * 1)) t := hgd.hasDerivAt.comp t hσd
      rw [hev.deriv_eq, hc.deriv]
      simp only [parabolicTimeDeriv_apply, space_ofCoords, time_ofCoords]
      ring
    · have hev : u i t =ᶠ[𝓝 x] (fun y ↦ V (ofCoords y (σ t))) := by
        filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy
        exact hrep t (Ioo_subset_Icc_self htw) y (subset_closure hy)
      exact ((hev.iteratedFDeriv ℝ 2).eq_of_nhds).symm

end Mirror_exists_local_regular

section Mirror_exists_timeDeriv_hessian_ext

open Set Filter Topology TauCeti.PDE
open scoped NNReal Laplacian
variable {n : ℕ}
/-- `𝔼` is `EuclideanSpace ℝ (Fin n)` for the ambient `n`. -/
local macro "𝔼" : term => `(EuclideanSpace ℝ (Fin $(Lean.mkIdent `n)))
variable {hn : 0 < n} {α : ℝ≥0} {Ω : Set 𝔼} {N : ℕ} {m : 𝔼 → ℝ} {d : Fin N → ℝ}
  {u₀ : Fin N → 𝔼 → ℝ} {u : Fin N → ℝ → 𝔼 → ℝ}
open Dockery.Internal.A2

/-- **Continuous extensions of `∂ₜuᵢ` and `D²_x uᵢ` to `(0, ∞) × Ω̄`** (`n ≥ 1`). -/
theorem exists_timeDeriv_hessian_ext_all (hα₀ : 0 < α) (hα₁ : α < 1)
    (hΩ : IsC2AlphaDomain hn Ω α) (hm : ∃ K : ℝ≥0, HolderOnWith K α m (closure Ω))
    (hd : ∀ i, 0 < d i) (hu₀c : ∀ i, ContinuousOn (u₀ i) (closure Ω))
    (hu₀ : ∀ i, ∀ x ∈ closure Ω, 0 ≤ u₀ i x) (hu : Dockery.IsClassicalSolution Ω m d u₀ u)
    (i : Fin N) :
    ∃ (ut : ℝ → 𝔼 → ℝ) (D2 : ℝ → 𝔼 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ 𝔼) ℝ),
      ContinuousOn (fun q : ℝ × 𝔼 ↦ ut q.1 q.2) (Ioi 0 ×ˢ closure Ω) ∧
      ContinuousOn (fun q : ℝ × 𝔼 ↦ D2 q.1 q.2) (Ioi 0 ×ˢ closure Ω) ∧
      ∀ t > (0 : ℝ), ∀ x ∈ Ω,
        ut t x = deriv (fun s ↦ u i s x) t ∧ D2 t x = iteratedFDeriv ℝ 2 (u i t) x := by
  have hloc := fun t₁ (ht₁ : t₁ > (0 : ℝ)) ↦
    exists_local_regular_all hα₀ hα₁ hΩ hm hd hu₀c hu₀ hu i ht₁
  obtain ⟨E₁, hE₁c, hE₁⟩ := exists_continuousOn_extension (Ω := Ω)
    (F := fun q : ℝ × 𝔼 ↦ deriv (fun s ↦ u i s q.2) q.1) fun t₁ ht₁ ↦ by
      obtain ⟨ε, hε, hεt, G, H, hG, -, hGH⟩ := hloc t₁ ht₁
      exact ⟨ε, hε, hεt, fun q ↦ G q.1 q.2, hG, fun q hq ↦ (hGH q.1 hq.1 q.2 hq.2).1⟩
  obtain ⟨E₂, hE₂c, hE₂⟩ := exists_continuousOn_extension (Ω := Ω)
    (F := fun q : ℝ × 𝔼 ↦ iteratedFDeriv ℝ 2 (u i q.1) q.2) fun t₁ ht₁ ↦ by
      obtain ⟨ε, hε, hεt, G, H, -, hH, hGH⟩ := hloc t₁ ht₁
      exact ⟨ε, hε, hεt, fun q ↦ H q.1 q.2, hH, fun q hq ↦ (hGH q.1 hq.1 q.2 hq.2).2⟩
  exact ⟨fun t x ↦ E₁ (t, x), fun t x ↦ E₂ (t, x), hE₁c, hE₂c,
    fun t ht x hx ↦ ⟨hE₁ (t, x) ⟨ht, hx⟩, hE₂ (t, x) ⟨ht, hx⟩⟩⟩

end Mirror_exists_timeDeriv_hessian_ext

section Mirror_inputA2_consumed_of_two_le

open Set Filter Topology TauCeti.PDE
open scoped NNReal Laplacian
variable {n : ℕ}
/-- `𝔼` is `EuclideanSpace ℝ (Fin n)` for the ambient `n`. -/
local macro "𝔼" : term => `(EuclideanSpace ℝ (Fin $(Lean.mkIdent `n)))
variable {hn : 0 < n} {α : ℝ≥0} {Ω : Set 𝔼} {N : ℕ} {m : 𝔼 → ℝ} {d : Fin N → ℝ}
  {u₀ : Fin N → 𝔼 → ℝ} {u : Fin N → ℝ → 𝔼 → ℝ}
open Dockery.Internal.A2

/-- **Input A2, consumed parts, for a given solution** (`n ≥ 1`). For every classical solution
`u` of (1.1) with the data of `Dockery.InputA2`: `u ≥ 0` and `u ≤ C` on `[0, ∞) × Ω̄`;
`uᵢ > 0` on `(0, ∞) × Ω̄` when `u₀ᵢ ≢ 0`; `∂ₜuᵢ` and `D²_x uᵢ` extend continuously to
`(0, ∞) × Ω̄`. -/
theorem inputA2_consumed_all (hα₀ : 0 < α) (hα₁ : α < 1)
    (hΩ : IsC2AlphaDomain hn Ω α) (hΩc : IsConnected Ω)
    (hm : ∃ K : ℝ≥0, HolderOnWith K α m (closure Ω)) (hd : ∀ i, 0 < d i)
    (hu₀c : ∀ i, ContinuousOn (u₀ i) (closure Ω)) (hu₀ : ∀ i, ∀ x ∈ closure Ω, 0 ≤ u₀ i x)
    (hu : Dockery.IsClassicalSolution Ω m d u₀ u) :
    (∀ i, ∀ t ≥ (0 : ℝ), ∀ x ∈ closure Ω, 0 ≤ u i t x) ∧
      (∃ C : ℝ, ∀ i, ∀ t ≥ (0 : ℝ), ∀ x ∈ closure Ω, u i t x ≤ C) ∧
      (∀ i, (∃ x ∈ closure Ω, u₀ i x ≠ 0) → ∀ t > (0 : ℝ), ∀ x ∈ closure Ω, 0 < u i t x) ∧
      ∀ i, ∃ (ut : ℝ → 𝔼 → ℝ) (D2 : ℝ → 𝔼 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ 𝔼) ℝ),
        ContinuousOn (fun q : ℝ × 𝔼 ↦ ut q.1 q.2) (Ioi 0 ×ˢ closure Ω) ∧
        ContinuousOn (fun q : ℝ × 𝔼 ↦ D2 q.1 q.2) (Ioi 0 ×ˢ closure Ω) ∧
        ∀ t > (0 : ℝ), ∀ x ∈ Ω,
          ut t x = deriv (fun s ↦ u i s x) t ∧ D2 t x = iteratedFDeriv ℝ 2 (u i t) x :=
  ⟨nonneg_of_isClassicalSolution hα₀ hα₁ hΩ hm hd hu₀ hu,
    exists_le_of_isClassicalSolution hα₀ hα₁ hΩ hm hd hu₀c hu₀ hu,
    fun i hne ↦ pos_of_isClassicalSolution hα₀ hα₁ hΩ hΩc hm hd hu₀c hu₀ hu i hne,
    fun i ↦ exists_timeDeriv_hessian_ext_all hα₀ hα₁ hΩ hm hd hu₀c hu₀ hu i⟩

end Mirror_inputA2_consumed_of_two_le

end Dockery.Internal.A2All
