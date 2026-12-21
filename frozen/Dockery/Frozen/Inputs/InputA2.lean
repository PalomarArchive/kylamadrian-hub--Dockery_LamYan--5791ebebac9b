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
public import Dockery.Frozen.Defs.IsClassicalSolution

/-!
# Frozen declaration `Dockery.InputA2`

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

/-- **Input A2** (global existence, positivity, boundedness and
classical regularity at positive times). For `m ∈ C^α(Ω̄)` (any sign), `dᵢ > 0` and
continuous nonnegative `u₀`: a classical solution of (1.1) exists; it is unique on
`[0, ∞) × Ω̄`; it is nonnegative and bounded on `[0, ∞) × Ω̄`; `uᵢ > 0` on `(0, ∞) × Ω̄` when
`u₀ᵢ ≢ 0`; and `∂_tuᵢ`, `D²_x uᵢ` extend continuously to `(0, ∞) × Ω̄`. -/
def InputA2 : Prop :=
  ∀ {n : ℕ} (hn : 0 < n) {α : ℝ≥0}, 0 < α → α < 1 →
    ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))}, IsC2AlphaDomain hn Ω α → IsConnected Ω →
    ∀ {m : EuclideanSpace ℝ (Fin n) → ℝ}, (∃ K : ℝ≥0, HolderOnWith K α m (closure Ω)) →
    ∀ {N : ℕ} {d : Fin N → ℝ}, (∀ i, 0 < d i) →
    ∀ {u₀ : Fin N → EuclideanSpace ℝ (Fin n) → ℝ}, (∀ i, ContinuousOn (u₀ i) (closure Ω)) →
    (∀ i, ∀ x ∈ closure Ω, 0 ≤ u₀ i x) →
    (∃ u, IsClassicalSolution Ω m d u₀ u) ∧
    ∀ u, IsClassicalSolution Ω m d u₀ u →
      (∀ u', IsClassicalSolution Ω m d u₀ u' →
        ∀ i, ∀ t ≥ (0 : ℝ), ∀ x ∈ closure Ω, u' i t x = u i t x) ∧
      (∀ i, ∀ t ≥ (0 : ℝ), ∀ x ∈ closure Ω, 0 ≤ u i t x) ∧
      (∃ C : ℝ, ∀ i, ∀ t ≥ (0 : ℝ), ∀ x ∈ closure Ω, u i t x ≤ C) ∧
      (∀ i, (∃ x ∈ closure Ω, u₀ i x ≠ 0) → ∀ t > (0 : ℝ), ∀ x ∈ closure Ω, 0 < u i t x) ∧
      ∀ i, ∃ (ut : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
        (D2 : ℝ → EuclideanSpace ℝ (Fin n) →
          ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin n)) ℝ),
        ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ ut q.1 q.2)
          (Ioi 0 ×ˢ closure Ω) ∧
        ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ D2 q.1 q.2)
          (Ioi 0 ×ˢ closure Ω) ∧
        ∀ t > (0 : ℝ), ∀ x ∈ Ω,
          ut t x = deriv (fun s ↦ u i s x) t ∧ D2 t x = iteratedFDeriv ℝ 2 (u i t) x

end Dockery
