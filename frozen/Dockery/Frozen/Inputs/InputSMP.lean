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

/-!
# Frozen declaration `Dockery.InputSMP`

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

/-- **Input SMP: strong maximum principle** (used on a limiting
trajectory).
Interior form for an entire `C^{2,1}` solution: if `z ≥ 0` solves `∂_tz = δ Δz + c z` on
`ℝ × Ω` (`Ω` open connected, `δ > 0`, `c` bounded) and `z(t₀, x₀) = 0` for some `x₀ ∈ Ω`,
then `z = 0` on `(−∞, t₀] × Ω`. -/
def InputSMP : Prop :=
  ∀ {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}, IsOpen Ω → IsConnected Ω →
    ∀ (δ : ℝ), 0 < δ → ∀ (c : ℝ → EuclideanSpace ℝ (Fin n) → ℝ),
    (∃ C : ℝ, ∀ t : ℝ, ∀ x ∈ Ω, |c t x| ≤ C) →
    ∀ (z : ℝ → EuclideanSpace ℝ (Fin n) → ℝ), IsParabolicC21On univ Ω z →
    (∀ t : ℝ, ∀ x ∈ Ω, 0 ≤ z t x) →
    (∀ t : ℝ, ∀ x ∈ Ω, deriv (fun s ↦ z s x) t = δ * Δ (z t) x + c t x * z t x) →
    ∀ t₀ : ℝ, ∀ x₀ ∈ Ω, z t₀ x₀ = 0 → ∀ t ≤ t₀, ∀ x ∈ Ω, z t x = 0

end Dockery
