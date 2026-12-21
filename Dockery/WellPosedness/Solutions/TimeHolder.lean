/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.WellPosedness.MaxPrinciple.WeakInequality
public import Dockery.WellPosedness.Solutions.Rho
public import Dockery.WellPosedness.Solutions.Geometry

/-!
# Hölder continuity in time from a bounded source and a Lipschitz initial slice

Let `Ω` be a `C^{2,α}` domain (`n ≥ 2`), `d > 0`. There is `Q ≥ 0` depending only on `Ω` such
that every `z ∈ IsNeumannSlab a b Ω` solving `∂ₜz = d Δz + f` in `(a, b) × Ω` with `|f| ≤ F`
and `z(a, ·)` `L`-Lipschitz on `Ω̄` satisfies
`|z(t, x) − z(a, x)| ≤ (1 + F √(b − a) + Q d L²) √(t − a)` on `[a, b] × Ω̄`
(`abs_sub_le_sqrt`).

Proof: comparison with `W(τ, x) = z(a, x₀) + ε + A ρ_{x₀}(x) + Λ (τ − a)`, `ε = √(t − a)`,
`A = L² / (4 ε m)`, `Λ = F + d A M`, where `ρ_{x₀}` is the Neumann-compatible quadratic distance
of `Dockery.WellPosedness.Solutions.Rho` (`ρ_{x₀} ≥ m ‖x − x₀‖²`, `|Δρ_{x₀}| ≤ M`,
`Dρ_{x₀} · ν_in ≤ 0` on `∂Ω`), through the weak maximum principle with the boundary inequality
(`Dockery.Internal.A2.nonpos_of_subNeumann`); `L r ≤ ε + L² r² / (4ε)` handles the initial slice.

## References

* G. M. Lieberman, *Second Order Parabolic Differential Equations*, World Scientific, 1996,
  Ch. IV, Lemma 4.11 and the barrier argument for Hölder continuity in time.
* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §1, (H) (global classical solutions of (1.1);
  classical regularity).
-/

public section

namespace Dockery.Internal.A2

open Set Metric Filter Topology TauCeti.PDE Dockery.Internal.Bridge
open scoped NNReal InnerProductSpace Laplacian

variable {n : ℕ}

/-- `𝔼` is `EuclideanSpace ℝ (Fin n)` for the ambient `n`. -/
local macro "𝔼" : term => `(EuclideanSpace ℝ (Fin $(Lean.mkIdent `n)))

/-- The data of the quadratic distance on `Ω`: `ρ_{x₀} ≥ m ‖x − x₀‖²` on `Ω̄`, `|Δρ_{x₀}| ≤ M`
on `Ω̄`, `Dρ_{x₀} · ν_in ≤ 0` on `∂Ω`, `ρ_{x₀}(x₀) = 0`, `ρ_{x₀}` is `C²`, uniformly in
`x₀ ∈ Ω̄`. -/
theorem exists_rho_data {hn : 0 < n} (hn2 : 2 ≤ n) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {Ω : Set 𝔼} (hΩ : IsC2AlphaDomain hn Ω α) :
    ∃ ρ : 𝔼 → 𝔼 → ℝ, ∃ m M : ℝ, 0 < m ∧ 0 ≤ M ∧ (∀ x₀, ContDiff ℝ 2 (ρ x₀)) ∧
      (∀ x₀, ρ x₀ x₀ = 0) ∧
      (∀ x₀ ∈ closure Ω, ∀ x ∈ closure Ω, m * ‖x - x₀‖ ^ 2 ≤ ρ x₀ x) ∧
      (∀ x₀ ∈ closure Ω, ∀ x ∈ closure Ω, |Δ (ρ x₀) x| ≤ M) ∧
      ∀ x₀ ∈ closure Ω, ∀ x ∈ frontier Ω, fderiv ℝ (ρ x₀) x (inwardUnitNormal Ω x) ≤ 0 := by
  obtain ⟨ψ, hψ2, ⟨A, hA0, hA⟩, -, hψν⟩ := exists_neumann_barrier hn2 hα₀ hα₁ hΩ
  obtain ⟨C, hC0, hC⟩ := exists_inner_inwardUnitNormal_ge hΩ
  set B := 2 * C
  obtain ⟨M, hM0, hM⟩ := exists_abs_laplacian_rhoFun_le hΩ.isBounded hψ2 B
  refine ⟨rhoFun B ψ, Real.exp (-(B * A)), M, Real.exp_pos _, hM0,
    fun x₀ ↦ contDiff_rhoFun hψ2 x₀, fun x₀ ↦ rhoFun_self x₀,
    fun x₀ _ x hx ↦ le_rhoFun (by positivity) (hA x hx), hM,
    fun x₀ hx₀ x hx ↦ fderiv_rhoFun_inward_nonpos hC (hψ2.differentiable (by norm_num)) hψν
      le_rfl (by positivity) hx₀ hx⟩

/-- `L r ≤ ε + L² r² / (4 ε)`. -/
theorem mul_le_add_sq_div {L r ε : ℝ} (hε : 0 < ε) : L * r ≤ ε + L ^ 2 / (4 * ε) * r ^ 2 := by
  have h : 0 ≤ (L * r - 2 * ε) ^ 2 / (4 * ε) := by positivity
  have e : (L * r - 2 * ε) ^ 2 / (4 * ε) = ε + L ^ 2 / (4 * ε) * r ^ 2 - L * r := by
    field_simp; ring
  linarith

/-- **One-sided time bound.** -/
theorem le_add_sqrt {hn : 0 < n} (hn2 : 2 ≤ n) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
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
  have key := nonpos_of_subNeumann hn2 hα₀ hα₁ hΩ hd.le (c := fun _ _ ↦ 0) (K := 0) hsub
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

/-- **Hölder-`1/2` continuity in time** (`n ≥ 2`): there is `Q ≥ 0` depending only on `Ω` with
`|z(t, x) − z(a, x)| ≤ (1 + F √(b − a) + Q d L²) √(t − a)`. -/
theorem abs_sub_le_sqrt {hn : 0 < n} (hn2 : 2 ≤ n) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {Ω : Set 𝔼} (hΩ : IsC2AlphaDomain hn Ω α) :
    ∃ Q, 0 ≤ Q ∧ ∀ {d a b F L : ℝ} {z f : ℝ → 𝔼 → ℝ}, 0 < d → 0 ≤ F → 0 ≤ L →
      IsNeumannSlab a b Ω z →
      (∀ t ∈ Ioo a b, ∀ x ∈ Ω, deriv (fun s ↦ z s x) t = d * Δ (z t) x + f t x) →
      (∀ t ∈ Ioo a b, ∀ x ∈ Ω, |f t x| ≤ F) →
      (∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |z a x - z a y| ≤ L * ‖x - y‖) →
      ∀ t ∈ Icc a b, ∀ x ∈ closure Ω,
        |z t x - z a x| ≤ (1 + F * √(b - a) + Q * d * L ^ 2) * √(t - a) := by
  obtain ⟨ρ, m, M, hm, hM, hρ2, hρ0, hρm, hρM, hρν⟩ := exists_rho_data hn2 hα₀ hα₁ hΩ
  refine ⟨M / (4 * m), by positivity, fun {d a b F L z f} hd hF _ hz heq hf hlip t ht x hx ↦ ?_⟩
  have hup := le_add_sqrt hn2 hα₀ hα₁ hΩ hm hρ2 hρ0 hρm hρM hρν hd hF hz heq
    (fun t ht x hx ↦ (le_abs_self _).trans (hf t ht x hx))
    (fun x hx y hy ↦ (le_abs_self _).trans (hlip x hx y hy)) t ht x hx
  have hlo := le_add_sqrt hn2 hα₀ hα₁ hΩ hm hρ2 hρ0 hρm hρM hρν (L := L) hd hF hz.neg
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

end Dockery.Internal.A2
