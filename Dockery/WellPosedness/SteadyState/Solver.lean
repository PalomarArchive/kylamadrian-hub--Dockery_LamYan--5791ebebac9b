/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.WellPosedness.SteadyState.Comparison
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import PaperLib.Analysis.EllipticPDE.DomainInterpolation
import ReactionDiffusionLib.ObliqueProblem.ExistsUniqueOfLargeShift
import ReactionDiffusionLib.ObliqueProblem.Internal.BaseBridge.NormalField
import ReactionDiffusionLib.ObliqueProblem.Internal.MaximumPrinciple.InteriorBall
import TauCeti.Analysis.PDE.Ellipticity.Basic

/-!
# The linear Neumann solver `(d Δ − μ)⁻¹` with Schauder bounds, and Hölder tools

On a `C^{2,α}` domain `Ω ⊆ ℝⁿ` (`n ≥ 1`, `0 < α < 1`) and for `d > 0`:

* `exists_neumann_solver`: there is `μ₀` such that for every `μ ≥ μ₀` there is `C > 0` with: for
  every `f` with `|f| ≤ M_f` and `[f]_α ≤ M_f` in `Ω`, the problem `d Δu − μ u = f` in `Ω`,
  `∂_ν u = 0` on `∂Ω` has a solution `u ∈ C(Ω̄) ∩ C²(Ω)` with continuous gradient extension and
  `|u|, ‖Du‖, ‖D²u‖, [D²u]_α ≤ C M_f` in `Ω`. This is the sealed
  `ReactionDiffusionLib.ObliqueProblem.exists_unique_of_large_shift` with `a = d • 1`, `b = 0`,
  `c = 0`, `γ = 0`, `φ = 0`, and `β` the `C^{1,α}` extension of the outward normal
  (`ReactionDiffusionLib.ObliqueProblem.BaseBridge.exists_c1Alpha_eq_neg_inwardUnitNormal`).
* `exists_holderOnWith_of_bounds`: the `C¹ → C^α` transfer of PaperLib
  (`TauCeti.PDE.exists_holderOnWith_of_norm_le_of_norm_fderiv_le_on_c2alphaDomain`).
* `exists_norm_fderiv_le_interp`: the interpolation inequality `‖Du‖ ≤ C_ε |u|₀ + ε [D²u]_α` of
  PaperLib (`TauCeti.PDE.exists_norm_fderiv_and_iteratedFDeriv_two_le_on_c2alphaDomain`).
* `holderOnWith_closure_of_continuousOn`: a Hölder bound on `Ω` extends to `Ω̄` for functions
  continuous on `Ω̄`.
* `holderOnWith_rhs`: the Hölder bound of `φ (φ − m − μ)`.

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

/-- **The linear Neumann solver for `d Δ − μ`** with Schauder bounds (all `n ≥ 1`). -/
theorem exists_neumann_solver (hn : 0 < n) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2AlphaDomain hn Ω α) {d : ℝ} (hd : 0 < d) :
    ∃ μ₀ : ℝ, ∀ μ : ℝ, μ₀ ≤ μ → ∃ C : ℝ, 0 < C ∧
      ∀ {f : EuclideanSpace ℝ (Fin n) → ℝ} {Mf : ℝ}, 0 ≤ Mf → (∀ x ∈ Ω, |f x| ≤ Mf) →
        HolderOnWith Mf.toNNReal α f Ω →
        ∃ (u : EuclideanSpace ℝ (Fin n) → ℝ)
          (Du : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ),
          ContinuousOn u (closure Ω) ∧ ContDiffOn ℝ 2 u Ω ∧ ContinuousOn Du (closure Ω) ∧
          EqOn Du (fderiv ℝ u) Ω ∧ (∀ z ∈ frontier Ω, Du z (-inwardUnitNormal Ω z) = 0) ∧
          HolderOnWith (C * Mf).toNNReal α (iteratedFDeriv ℝ 2 u) Ω ∧
          ∀ x ∈ Ω, prin d u x - μ * u x = f x := by
  obtain ⟨β₀, hβC1, ⟨Kβ, hKβ, hKβH⟩, hβeq⟩ :=
    ReactionDiffusionLib.ObliqueProblem.BaseBridge.exists_c1Alpha_eq_neg_inwardUnitNormal
      hα0 hα1.le hΩ
  set Mc : ℝ := d + Kβ with hMc
  have hMc0 : 0 ≤ Mc := by positivity
  have hKβMc : Kβ ≤ Mc.toNNReal := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hMc0]
    linarith
  obtain ⟨μ₀, hμ₀⟩ := ReactionDiffusionLib.ObliqueProblem.exists_unique_of_large_shift hn hα0 hα1
    hΩ hd le_rfl hMc0 one_pos
  refine ⟨μ₀, fun μ hμ ↦ ?_⟩
  obtain ⟨C, hC, hsol⟩ := hμ₀ μ hμ
  refine ⟨C, hC, fun {f Mf} hMf hfb hfH ↦ ?_⟩
  have hzero1 : HolderOnWith (0 : ℝ).toNNReal α
      (fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ))) Ω := by
    rw [fderiv_fun_const]
    exact HolderWith.const.holderOnWith Ω
  have hzeroM : HolderOnWith Mc.toNNReal α
      (fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ))) Ω := by
    rw [fderiv_fun_const]
    exact HolderWith.const.holderOnWith Ω
  obtain ⟨u, Du, ⟨huc, hu2, hDuc, hDueq, -, huH, hueq, hubc⟩, -⟩ :=
    hsol (a := fun _ ↦ d • (1 : Matrix (Fin n) (Fin n) ℝ)) (b := fun _ ↦ 0) (β := β₀)
      (c := fun _ ↦ 0) (γ := fun _ ↦ 0) (f := f) (φ := fun _ ↦ 0) (Mf := Mf) (Mφ := 0)
      (uniformlyEllipticOn_smul_one Ω (fun _ ↦ d) hd le_rfl fun _ _ ↦ ⟨le_rfl, le_rfl⟩)
      (fun i j ↦ ⟨fun x _ ↦ by
          simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
          split_ifs
          · rw [mul_one, abs_of_pos hd, hMc]; linarith [Kβ.coe_nonneg]
          · simp [hMc0],
        HolderWith.const.holderOnWith Ω⟩)
      ⟨fun _ _ ↦ by simp [hMc0], HolderWith.const.holderOnWith Ω⟩
      ⟨fun _ _ ↦ by simp [hMc0], HolderWith.const.holderOnWith Ω⟩
      hβC1.continuous.continuousOn hβC1.contDiffOn
      (fun x _ ↦ ⟨(hKβ x).1.trans (by linarith), (hKβ x).2.trans (by linarith)⟩)
      ((hKβH.holderOnWith Ω).mono_const hKβMc)
      continuousOn_const contDiffOn_const (fun _ _ ↦ by simp [hMc0]) hzeroM
      (fun z hz ↦ by
        rw [hβeq z hz, inner_neg_neg, real_inner_self_eq_norm_sq,
          (ReactionDiffusionLib.ObliqueProblem.exists_ball_subset_of_isC2AlphaDomain hΩ hz).1]
        norm_num)
      hMf le_rfl hfb hfH continuousOn_const contDiffOn_const (fun _ _ ↦ by simp) hzero1
  refine ⟨u, Du, huc, hu2, hDuc, hDueq, fun z hz ↦ ?_, by simpa using huH, fun x hx ↦ ?_⟩
  · have := hubc z hz
    rw [hβeq z hz] at this
    simpa using this
  · have := hueq x hx
    rw [nonDivergenceOp_eq_add] at this
    rw [← this]
    ring

/-- **`C¹ → C^α` transfer** on a `C^{2,α}` domain (PaperLib), for real functions and all
`n ≥ 1`. -/
theorem exists_holderOnWith_of_bounds (hn : 0 < n) {α : ℝ≥0} (hα1 : α ≤ 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2AlphaDomain hn Ω α) :
    ∃ C_Ω : ℝ, 0 < C_Ω ∧
      ∀ {g : EuclideanSpace ℝ (Fin n) → ℝ} {A B : ℝ}, 0 ≤ A → 0 ≤ B → ContDiffOn ℝ 1 g Ω →
        (∀ x ∈ Ω, |g x| ≤ A) → (∀ x ∈ Ω, ‖fderiv ℝ g x‖ ≤ B) →
        HolderOnWith (C_Ω * (A + B)).toNNReal α g Ω := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨C, hC, h⟩ := exists_holderOnWith_of_norm_le_of_norm_fderiv_le_on_c2alphaDomain hα1 hΩ
  exact ⟨C, hC, fun hA hB hg hgA hgB ↦ h (F := ℝ) hA hB hg (fun x hx ↦ by
    simpa [Real.norm_eq_abs] using hgA x hx) hgB⟩

/-- **Interpolation** `‖Du‖ ≤ C_ε |u|₀ + ε [D²u]_α` on a `C^{2,α}` domain (PaperLib), all
`n ≥ 1`. -/
theorem exists_norm_fderiv_le_interp (hn : 0 < n) {α : ℝ≥0} (hα : 0 < α)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2AlphaDomain hn Ω α) {ε : ℝ} (hε : 0 < ε) :
    ∃ C_ε : ℝ, 0 < C_ε ∧
      ∀ {u : EuclideanSpace ℝ (Fin n) → ℝ} {M₀ : ℝ} {H : ℝ≥0},
        0 ≤ M₀ → ContDiffOn ℝ 2 u Ω → (∀ x ∈ Ω, |u x| ≤ M₀) →
        HolderOnWith H α (iteratedFDeriv ℝ 2 u) Ω →
        ∀ x ∈ Ω, ‖fderiv ℝ u x‖ ≤ C_ε * M₀ + ε * (H : ℝ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨C, hC, h⟩ := exists_norm_fderiv_and_iteratedFDeriv_two_le_on_c2alphaDomain hα hΩ hε
  exact ⟨C, hC, fun hM hu hub hH x hx ↦ (h hM hu hub hH x hx).1⟩

/-- A Hölder bound on `s` extends to `closure s` for functions continuous on `closure s`. -/
theorem holderOnWith_closure_of_continuousOn {s : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {K : ℝ≥0} {α : ℝ≥0} (hα : 0 < α)
    (hg : ContinuousOn g (closure s)) (hH : HolderOnWith K α g s) :
    HolderOnWith K α g (closure s) := by
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  have hcl : (x, y) ∈ closure (s ×ˢ s) := by
    rw [closure_prod_eq]; exact ⟨hx, hy⟩
  have hmaps₁ : MapsTo Prod.fst (closure (s ×ˢ s)) (closure s) := fun p hp ↦ by
    rw [closure_prod_eq] at hp; exact hp.1
  have hmaps₂ : MapsTo Prod.snd (closure (s ×ˢ s)) (closure s) := fun p hp ↦ by
    rw [closure_prod_eq] at hp; exact hp.2
  have hf : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      dist (g p.1) (g p.2)) (closure (s ×ˢ s)) :=
    continuous_dist.comp_continuousOn
      ((hg.comp continuousOn_fst hmaps₁).prodMk (hg.comp continuousOn_snd hmaps₂))
  have hk : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      (K : ℝ) * dist p.1 p.2 ^ (α : ℝ)) (closure (s ×ˢ s)) :=
    (continuousOn_const.mul ((Real.continuous_rpow_const (by positivity)).comp_continuousOn
      (continuous_dist.comp_continuousOn (continuousOn_fst.prodMk continuousOn_snd))))
  exact le_on_closure (fun p (hp : p ∈ s ×ˢ s) ↦ hH.dist_le hp.1 hp.2) hf hk hcl

/-- **Hölder bound of the right-hand side** `φ (φ − m − μ)`. -/
theorem holderOnWith_rhs {s : Set (EuclideanSpace ℝ (Fin n))}
    {φ m : EuclideanSpace ℝ (Fin n) → ℝ} {M Kφ Km μ : ℝ} {α : ℝ≥0} (hM : 0 ≤ M) (hKφ : 0 ≤ Kφ)
    (hKm : 0 ≤ Km) (hμ : 0 ≤ μ) (hφb : ∀ x ∈ s, |φ x| ≤ M) (hmb : ∀ x ∈ s, |m x| ≤ M)
    (hφH : HolderOnWith Kφ.toNNReal α φ s) (hmH : HolderOnWith Km.toNNReal α m s) :
    (∀ x ∈ s, |φ x * (φ x - m x - μ)| ≤ M * (2 * M + μ)) ∧
      HolderOnWith (M * (Kφ + Km) + Kφ * (2 * M + μ)).toNNReal α
        (fun x ↦ φ x * (φ x - m x - μ)) s := by
  have hb2 : ∀ x ∈ s, |φ x - m x - μ| ≤ 2 * M + μ := fun x hx ↦ by
    have h1 := hφb x hx
    have h2 := hmb x hx
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith
  have hH2 : HolderOnWith (Kφ + Km).toNNReal α (fun x ↦ φ x - m x - μ) s := by
    refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
    rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
    have h1 : |φ x - φ y| ≤ Kφ * dist x y ^ (α : ℝ) := by
      simpa [Real.dist_eq, Real.coe_toNNReal _ hKφ] using hφH.dist_le hx hy
    have h2 : |m x - m y| ≤ Km * dist x y ^ (α : ℝ) := by
      simpa [Real.dist_eq, Real.coe_toNNReal _ hKm] using hmH.dist_le hx hy
    calc |φ x - m x - μ - (φ y - m y - μ)| = |(φ x - φ y) - (m x - m y)| := by ring_nf
      _ ≤ |φ x - φ y| + |m x - m y| := abs_sub _ _
      _ ≤ (Kφ + Km) * dist x y ^ (α : ℝ) := by linarith
  refine ⟨fun x hx ↦ ?_, holderOnWith_mul_of_le hM hKφ (by positivity) (by positivity) hφb hφH
    hb2 hH2⟩
  rw [abs_mul]
  exact mul_le_mul (hφb x hx) (hb2 x hx) (abs_nonneg _) hM

end Dockery.Internal.A1
