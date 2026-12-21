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
public import Dockery.Frozen.Defs.IsParabolicC21On
public import Dockery.Frozen.Defs.HasNeumannTrace

/-!
# Frozen declaration `Dockery.IsClassicalSolution`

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

/-- **Classical solution of (1.1) on `[0, ∞)` with initial data `u₀`** (§1.1). For every
species `i`: `uᵢ` is continuous on `[0, ∞) × Ω̄` with `uᵢ(0, ·) = u₀ᵢ` on `Ω̄`; `uᵢ` is
`C^{2,1}` on `(0, ∞) × Ω`; `∂_ν uᵢ = 0` on `(0, ∞) × ∂Ω` (gradient continuous up to `∂Ω`);
and `∂_tuᵢ = dᵢ Δuᵢ + (m − S) uᵢ`, `S = ∑ⱼ uⱼ`, at every `(t, x) ∈ (0, ∞) × Ω`. -/
def IsClassicalSolution {n N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (m : EuclideanSpace ℝ (Fin n) → ℝ) (d : Fin N → ℝ)
    (u₀ : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (u : Fin N → ℝ → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ i, ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ u i q.1 q.2)
      (Ici 0 ×ˢ closure Ω) ∧
    (∀ x ∈ closure Ω, u i 0 x = u₀ i x) ∧
    IsParabolicC21On (Ioi 0) Ω (u i) ∧ HasNeumannTrace (Ioi 0) Ω (u i) ∧
    ∀ t > 0, ∀ x ∈ Ω,
      deriv (fun s ↦ u i s x) t = d i * Δ (u i t) x + (m x - ∑ j, u j t x) * u i t x

end Dockery
