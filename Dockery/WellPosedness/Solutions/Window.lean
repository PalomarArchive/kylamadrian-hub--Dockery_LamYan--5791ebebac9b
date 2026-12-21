/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.WellPosedness.Solutions.Positivity
public import Dockery.WellPosedness.Solutions.TimeHolder
public import Dockery.WellPosedness.Solutions.Holder
import PaperLib.Analysis.EllipticPDE.DomainGeometry

/-!
# Estimates for a solution of (1.1) on a time window `[a, b] ⊂ (0, ∞)`

For a classical solution `u` of (1.1) (`n ≥ 2`):

* `exists_lipschitz_window`: every slice `uⱼ(s, ·)`, `s ∈ [a, b]`, is `L`-Lipschitz on `Ω̄`
  (continuity of `D_x u` up to `∂Ω` on the compact `[a, b] × Ω̄`, quasi-convexity of `Ω`);
* `exists_time_holder_window`: `|uⱼ(t, x) − uⱼ(s, x)| ≤ K √|t − s|` on `[a, b] × Ω̄`
  (`Dockery.Internal.A2.abs_sub_le_sqrt` with the source `(m − S) uⱼ`);
* `isOmegaHolder_source`: the source `(m − S) uᵢ` is parabolic `α`-Hölder on `[a, b] × Ω̄`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §1, (H) (global classical solutions of (1.1);
  classical regularity at positive times).
* O. A. Ladyženskaja, V. A. Solonnikov and N. N. Ural'ceva, *Linear and Quasi-linear Equations of
  Parabolic Type*, AMS, 1968, Ch. IV, §10 (the nonlinearity treated as a Hölder source).
-/

public section

namespace Dockery.Internal.A2

open Set Filter Topology TauCeti.PDE Dockery.Internal.Bridge
open scoped NNReal Laplacian

variable {n : ℕ}

/-- `𝔼` is `EuclideanSpace ℝ (Fin n)` for the ambient `n`. -/
local macro "𝔼" : term => `(EuclideanSpace ℝ (Fin $(Lean.mkIdent `n)))

variable {hn : 0 < n} {α : ℝ≥0} {Ω : Set 𝔼} {N : ℕ} {m : 𝔼 → ℝ} {d : Fin N → ℝ}
  {u₀ : Fin N → 𝔼 → ℝ} {u : Fin N → ℝ → 𝔼 → ℝ}

/-- **Spatial Lipschitz bound on a window.** -/
theorem exists_lipschitz_window (hΩ : IsC2AlphaDomain hn Ω α)
    (hu : Dockery.IsClassicalSolution Ω m d u₀ u) {a b : ℝ} (ha : 0 < a) :
    ∃ L, 0 ≤ L ∧ ∀ j, ∀ s ∈ Icc a b, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |u j s x - u j s y| ≤ L * ‖x - y‖ := by
  obtain ⟨M, hM0, hM⟩ := exists_abs_le_window hΩ hu b
  choose Dz hDzc hDzeq _ using fun j ↦ (hu j).2.2.2.1
  obtain ⟨MD, hMD0, hMD⟩ := exists_abs_le_of_continuousOn
    ((isCompact_Icc (a := a) (b := b)).prod hΩ.isCompact_closure)
    (g := fun j (q : ℝ × 𝔼) ↦ ‖Dz j q.1 q.2‖)
    fun j ↦ ((hDzc j).mono (prod_mono (fun s (hs : s ∈ Icc a b) ↦ mem_Ioi.2 (ha.trans_le hs.1))
      subset_rfl)).norm
  obtain ⟨C, hC, hlip⟩ := exists_lipschitzOnWith_of_contDiffOn_one hΩ
  set M' := max M MD
  refine ⟨C * M', by positivity, fun j s hs x hx y hy ↦ ?_⟩
  have hs0 : s ∈ Ioi (0 : ℝ) := mem_Ioi.2 (ha.trans_le hs.1)
  have hg := hlip (g := u j s) (M := M') (le_max_of_le_left hM0)
    (((hu j).2.2.1.2.1 s hs0).of_le (by norm_num))
    (fun z hz ↦ by
      rw [Real.norm_eq_abs]
      exact (hM j s ⟨hs0.out.le, hs.2⟩ z (subset_closure hz)).trans (le_max_left _ _))
    (fun z hz ↦ by
      rw [← hDzeq j s hs0 hz]
      have := hMD j (s, z) ⟨hs, subset_closure hz⟩
      exact (le_abs_self _).trans (this.trans (le_max_right _ _)))
  have hgc : ContinuousOn (u j s) (closure Ω) :=
    (hu j).1.comp (continuousOn_const.prodMk continuousOn_id)
      fun z hz ↦ ⟨mem_Ici.2 hs0.out.le, hz⟩
  have hd := (hg.closure hgc).dist_le_mul x hx y hy
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (by positivity)] at hd
  exact hd

/-- **Hölder-`1/2` continuity in time on a window** (`n ≥ 2`). -/
theorem exists_time_holder_window (hn2 : 2 ≤ n) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hΩ : IsC2AlphaDomain hn Ω α) (hm : ∃ K : ℝ≥0, HolderOnWith K α m (closure Ω))
    (hd : ∀ i, 0 < d i) (hu₀c : ∀ i, ContinuousOn (u₀ i) (closure Ω))
    (hu₀ : ∀ i, ∀ x ∈ closure Ω, 0 ≤ u₀ i x) (hu : Dockery.IsClassicalSolution Ω m d u₀ u)
    {a b : ℝ} (ha : 0 < a) :
    ∃ K, 0 ≤ K ∧ ∀ j, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ x ∈ closure Ω,
      |u j t x - u j s x| ≤ K * √|t - s| := by
  obtain ⟨L, hL0, hL⟩ := exists_lipschitz_window hΩ hu (b := b) ha
  obtain ⟨Kc, hKc0, hKc⟩ := exists_abs_coeff_le hα₀ hα₁ hΩ hm hd hu₀c hu₀ hu
  obtain ⟨M, hM0, hM⟩ := exists_abs_le_window hΩ hu b
  obtain ⟨Q, hQ0, hQ⟩ := abs_sub_le_sqrt hn2 hα₀ hα₁ hΩ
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

/-- **The source `(m − S) uᵢ` is parabolic `α`-Hölder on `[a, b] × Ω̄`** (`n ≥ 2`). -/
theorem isOmegaHolder_source (hn2 : 2 ≤ n) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hΩ : IsC2AlphaDomain hn Ω α) (hm : ∃ K : ℝ≥0, HolderOnWith K α m (closure Ω))
    (hd : ∀ i, 0 < d i) (hu₀c : ∀ i, ContinuousOn (u₀ i) (closure Ω))
    (hu₀ : ∀ i, ∀ x ∈ closure Ω, 0 ≤ u₀ i x) (hu : Dockery.IsClassicalSolution Ω m d u₀ u)
    {a b : ℝ} (ha : 0 < a) (i : Fin N) :
    IsOmegaHolder (α : ℝ) (Icc a b ×ˢ closure Ω)
      (fun p ↦ (m p.2 - ∑ j, u j p.1 p.2) * u i p.1 p.2) := by
  obtain ⟨L, hL0, hL⟩ := exists_lipschitz_window hΩ hu (b := b) ha
  obtain ⟨K, hK0, hK⟩ := exists_time_holder_window hn2 hα₀ hα₁ hΩ hm hd hu₀c hu₀ hu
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

end Dockery.Internal.A2
