/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import PaperLib.Analysis.EllipticPDE.RegularDomains
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueClassicalSolution

/-!
# Frozen declaration `Dockery.IsParabolicC21On`

Frozen 2026-12-18, after approval by the author and an independent statement audit. Do not
edit; a defect needs an author ruling and a versioned successor.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026.
-/

@[expose] public section

namespace Dockery

open Set Filter Topology TauCeti.PDE ReactionDiffusionLib.LamLou
open scoped NNReal Laplacian

/-- **`C^{2,1}` regularity on `I × Ω`** (`I ⊆ ℝ` open). `z(t, ·) ∈ C²(Ω)` for `t ∈ I`, `z` is
differentiable in `t`, and `z`, `∂_tz`, `D_x z`, `D²_x z` are jointly continuous on `I × Ω`. -/
def IsParabolicC21On {n : ℕ} (I : Set ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (z : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  (∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ (fun s ↦ z s x) t) ∧
    (∀ t ∈ I, ContDiffOn ℝ 2 (z t) Ω) ∧
    ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ z q.1 q.2) (I ×ˢ Ω) ∧
    ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ deriv (fun s ↦ z s q.2) q.1)
      (I ×ˢ Ω) ∧
    ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ fderiv ℝ (z q.1) q.2) (I ×ˢ Ω) ∧
    ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ iteratedFDeriv ℝ 2 (z q.1) q.2)
      (I ×ˢ Ω)

end Dockery
