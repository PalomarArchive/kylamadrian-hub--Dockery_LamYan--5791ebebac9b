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
public import Dockery.Frozen.Defs.IsPositiveSteadyState

/-!
# Frozen declaration `Dockery.InputA1`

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

/-- **Input A1** (sub- and supersolutions `min m`, `max m` of (1.2)).
For `m ∈ C^α(Ω̄)` with `m > 0` on `Ω̄` and `d > 0`, (1.2) has a positive
classical solution `θ`, unique among positive classical solutions, and
`min_{Ω̄} m ≤ θ ≤ max_{Ω̄} m`. -/
def InputA1 : Prop :=
  ∀ {n : ℕ} (hn : 0 < n) {α : ℝ≥0}, 0 < α → α < 1 →
    ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))}, IsC2AlphaDomain hn Ω α → IsConnected Ω →
    ∀ {m : EuclideanSpace ℝ (Fin n) → ℝ}, (∃ K : ℝ≥0, HolderOnWith K α m (closure Ω)) →
    (∀ x ∈ closure Ω, 0 < m x) → ∀ {d : ℝ}, 0 < d →
    ∃ θ : EuclideanSpace ℝ (Fin n) → ℝ, IsPositiveSteadyState Ω m d θ ∧
      (∀ θ' : EuclideanSpace ℝ (Fin n) → ℝ, IsPositiveSteadyState Ω m d θ' →
        EqOn θ' θ (closure Ω)) ∧
      ∀ x ∈ closure Ω, (∃ y ∈ closure Ω, m y ≤ θ x) ∧ ∃ y ∈ closure Ω, θ x ≤ m y

end Dockery
