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
# Frozen declaration `Dockery.ExclusionLimit`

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

/-- **Selection (S)** (joint paper, §1.1):
`lim_{t→∞} (‖u₁(·,t) − θ‖_∞ + ∑_{i≥2} ‖uᵢ(·,t)‖_∞) = 0`, i.e. `u_{i₁} → θ` and `uᵢ → 0`
(`i ≠ i₁`) uniformly on `Ω̄` as `t → ∞`. -/
def ExclusionLimit {n N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (i₁ : Fin N)
    (u : Fin N → ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (θ : EuclideanSpace ℝ (Fin n) → ℝ) :
    Prop :=
  TendstoUniformlyOn (u i₁) θ atTop (closure Ω) ∧
    ∀ i, i ≠ i₁ → TendstoUniformlyOn (u i) 0 atTop (closure Ω)

end Dockery
