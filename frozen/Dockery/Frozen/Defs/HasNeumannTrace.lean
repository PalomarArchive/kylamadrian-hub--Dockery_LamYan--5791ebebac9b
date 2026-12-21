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
# Frozen declaration `Dockery.HasNeumannTrace`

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

/-- **Homogeneous Neumann condition `∂_ν z = 0` on `I × ∂Ω`.** The spatial derivative of `z`
extends continuously from `I × Ω` to `I × Ω̄` (extension `Dz`), and `Dz(t, x) ν(x) = 0` for
`t ∈ I`, `x ∈ ∂Ω`, with `ν = -inwardUnitNormal Ω` the outward unit normal. -/
def HasNeumannTrace {n : ℕ} (I : Set ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (z : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ Dz : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ,
    ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ Dz q.1 q.2) (I ×ˢ closure Ω) ∧
    (∀ t ∈ I, EqOn (Dz t) (fderiv ℝ (z t)) Ω) ∧
    ∀ t ∈ I, ∀ x ∈ frontier Ω, Dz t x (-inwardUnitNormal Ω x) = 0

end Dockery
