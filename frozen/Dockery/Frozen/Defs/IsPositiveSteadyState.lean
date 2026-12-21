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
# Frozen declaration `Dockery.IsPositiveSteadyState`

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

/-- **Positive classical solution of (1.2)** (joint paper, §1.1): `θ ∈ C²(Ω) ∩ C¹(Ω̄)`,
`d Δθ + θ (m − θ) = 0` in `Ω`, `∂_ν θ = 0` on `∂Ω`, and `θ > 0` on `Ω̄`. Encoded with the sealed
`IsObliqueClassicalSolution` (`a = d • 1`, `b = 0`, `c = m − θ`, `p = ν`, `p₀ = 0`, `μ = 0`). -/
def IsPositiveSteadyState {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (m : EuclideanSpace ℝ (Fin n) → ℝ) (d : ℝ) (θ : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  IsObliqueClassicalSolution Ω (fun _ ↦ d • (1 : Matrix (Fin n) (Fin n) ℝ)) (fun _ ↦ 0)
      (fun x ↦ m x - θ x) (fun x ↦ -inwardUnitNormal Ω x) (fun _ ↦ 0) 0 θ ∧
    ∀ x ∈ closure Ω, 0 < θ x

end Dockery
