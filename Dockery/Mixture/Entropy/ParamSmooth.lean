/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Partial iterated derivatives of a smooth two-variable function

For `H : Y → E → G` with `H` (uncurried) `C^{m+j}` on `s ×ˢ u`, `u` open, the partial iterated
derivative `(y, q) ↦ D_q^j H(y, q)` is `C^m` on `s ×ˢ u`. If moreover it is `C¹` on `Y × u` and
vanishes at `y = 0`, it is bounded by `L ‖y‖` for `‖y‖ ≤ 1` and `q` in a compact subset of `u`
(mean value inequality in `y`).

These are the generic steps of the domination argument for the `s`-integral of the
exponential-mixture functional (the exponential decay in `s`; joint paper, Lemma 4.1.2).

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §4.1, Lemma 4.1.2 (differentiation under the
  `σ`-integrals).
-/

public section

namespace Dockery.Internal.EIN

open Set Filter Topology Metric

variable {Y E G : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The partial iterated derivative `(y, q) ↦ D_q^j H(y, q)` of a `C^{m+j}` function is `C^m`. -/
theorem contDiffOn_iteratedFDeriv_param {f : Y → E → G} {s : Set Y} {u : Set E}
    (hu : IsOpen u) (j : ℕ) : ∀ m : ℕ,
    ContDiffOn ℝ ((m + j : ℕ) : WithTop ℕ∞) (Function.uncurry f) (s ×ˢ u) →
    ContDiffOn ℝ m (fun x : Y × E ↦ iteratedFDeriv ℝ j (f x.1) x.2) (s ×ˢ u) := by
  induction j with
  | zero =>
    intro m hf
    have h : (fun x : Y × E ↦ iteratedFDeriv ℝ 0 (f x.1) x.2) =
        fun x ↦ (continuousMultilinearCurryFin0 ℝ E G).symm (Function.uncurry f x) := by
      funext x
      rw [iteratedFDeriv_zero_eq_comp]
      rfl
    rw [h]
    exact (continuousMultilinearCurryFin0 ℝ E G).symm.contDiff.comp_contDiffOn
      (by simpa using hf)
  | succ j ih =>
    intro m hf
    have h1 := ih (m + 1) (by rwa [show m + 1 + j = m + (j + 1) by omega])
    have h2 := ContDiffOn.fderiv_right (f := fun y q ↦ iteratedFDeriv ℝ j (f y) q) hu
      (n := (m : WithTop ℕ∞)) (by exact_mod_cast h1)
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ E) G).symm.contDiff
      |>.comp_contDiffOn h2

/-- Mean value bound: a `C¹` function on `Y × u` vanishing at `y = 0` is `O(‖y‖)` on
`closedBall 0 1 × K`, `K ⊆ u` compact. -/
theorem exists_norm_le_mul_norm [ProperSpace Y] {P : Y × E → G} {u : Set E} (hu : IsOpen u)
    (hP : ContDiffOn ℝ 1 P (univ ×ˢ u)) (h0 : ∀ q ∈ u, P (0, q) = 0) {K : Set E}
    (hK : IsCompact K) (hKu : K ⊆ u) :
    ∃ L, ∀ y ∈ closedBall (0 : Y) 1, ∀ q ∈ K, ‖P (y, q)‖ ≤ L * ‖y‖ := by
  have hD : ContinuousOn (fun x : Y × E ↦ fderiv ℝ (fun y ↦ P (y, x.2)) x.1) (univ ×ˢ u) :=
    (ContDiffOn.fderiv_left (f := fun y q ↦ P (y, q)) isOpen_univ (n := 0)
      (by rw [show Function.uncurry (fun y q ↦ P (y, q)) = P from rfl]; simpa using hP))
      |>.continuousOn
  obtain ⟨L, hL⟩ := ((isCompact_closedBall (0 : Y) 1).prod hK).exists_bound_of_continuousOn
    (hD.mono (prod_mono (subset_univ _) hKu))
  refine ⟨L, fun y hy q hq ↦ ?_⟩
  have hdiff : ∀ z ∈ closedBall (0 : Y) 1, DifferentiableAt ℝ (fun y ↦ P (y, q)) z := by
    intro z _
    have hz : ContDiffAt ℝ 1 P (z, q) :=
      hP.contDiffAt ((isOpen_univ.prod hu).mem_nhds ⟨trivial, hKu hq⟩)
    exact (hz.differentiableAt one_ne_zero).comp z
      (differentiableAt_id.prodMk (differentiableAt_const _))
  have := (convex_closedBall (0 : Y) 1).norm_image_sub_le_of_norm_fderiv_le hdiff
    (fun z hz ↦ hL (z, q) ⟨hz, hq⟩) (mem_closedBall_self zero_le_one) hy
  simpa [h0 q (hKu hq)] using this

end Dockery.Internal.EIN
