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
public import Dockery.Frozen.Defs.IsClassicalSolution

/-!
# Frozen declaration `Dockery.InputA3`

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

/-- **Input A3** (precompactness of time translates by parabolic smoothing).
For a classical solution with nonnegative continuous data and any `t_k → ∞` there are a
subsequence and an entire classical solution `w` of the equations (1.1) on `ℝ × Ω` (Neumann on
`ℝ × ∂Ω`) such that `u(t_{φ k} + ·) → w` and `∇u(t_{φ k} + ·) → ∇w` uniformly on every
`[a, b] × Ω̄` (gradients on `[a, b] × Ω`). -/
def InputA3 : Prop :=
  ∀ {n : ℕ} (hn : 0 < n) {α : ℝ≥0}, 0 < α → α < 1 →
    ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))}, IsC2AlphaDomain hn Ω α → IsConnected Ω →
    ∀ {m : EuclideanSpace ℝ (Fin n) → ℝ}, (∃ K : ℝ≥0, HolderOnWith K α m (closure Ω)) →
    ∀ {N : ℕ} {d : Fin N → ℝ}, (∀ i, 0 < d i) →
    ∀ {u₀ : Fin N → EuclideanSpace ℝ (Fin n) → ℝ}, (∀ i, ContinuousOn (u₀ i) (closure Ω)) →
    (∀ i, ∀ x ∈ closure Ω, 0 ≤ u₀ i x) →
    ∀ u, IsClassicalSolution Ω m d u₀ u →
    ∀ tk : ℕ → ℝ, Tendsto tk atTop atTop →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w : Fin N → ℝ → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ i, ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ w i q.1 q.2)
          (univ ×ˢ closure Ω) ∧
        IsParabolicC21On univ Ω (w i) ∧ HasNeumannTrace univ Ω (w i) ∧
        ∀ t : ℝ, ∀ x ∈ Ω,
          deriv (fun s ↦ w i s x) t = d i * Δ (w i t) x + (m x - ∑ j, w j t x) * w i t x) ∧
      ∀ a b : ℝ, ∀ ε > (0 : ℝ), ∀ᶠ k in atTop, ∀ i, ∀ s ∈ Icc a b,
        (∀ x ∈ closure Ω, |u i (tk (φ k) + s) x - w i s x| < ε) ∧
        ∀ x ∈ Ω, ‖fderiv ℝ (u i (tk (φ k) + s)) x - fderiv ℝ (w i s) x‖ < ε

end Dockery
