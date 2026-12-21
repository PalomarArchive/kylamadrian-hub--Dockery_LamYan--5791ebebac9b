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
public import Dockery.Frozen.Defs.IsPositiveSteadyState
public import Dockery.Frozen.Defs.ExclusionLimit
import Dockery.Final.Providers

/-!
# Frozen declaration `Dockery.thm2_1_i`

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

/-- **Theorem A(i)** (joint paper, §1.1; oscillation of the resource). "Assume (H) and `m > 0`.
Then (S) holds provided … (i) `max m ≤ (7/4) min m`."
Standing assumptions (H) as binders; `max m ≤ (7/4) min m` as `4 m(x) ≤ 7 m(y)` on `Ω̄`;
`θ = θ_{d₁}` (the positive steady state (1.2)) is asserted to exist. -/
theorem thm2_1_i {n : ℕ} (hn : 0 < n) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2AlphaDomain hn Ω α)
    (hΩc : IsConnected Ω) {m : EuclideanSpace ℝ (Fin n) → ℝ}
    (hm : ∃ K : ℝ≥0, HolderOnWith K α m (closure Ω)) (hm_nc : ∃ x ∈ Ω, ∃ y ∈ Ω, m x ≠ m y)
    {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ} (hd_pos : ∀ i, 0 < d i) (hd_mono : StrictMono d)
    {u₀ : Fin N → EuclideanSpace ℝ (Fin n) → ℝ} (hu₀_cont : ∀ i, ContinuousOn (u₀ i) (closure Ω))
    (hu₀_nonneg : ∀ i, ∀ x ∈ closure Ω, 0 ≤ u₀ i x) (hu₀_ne : ∀ i, ∃ x ∈ closure Ω, u₀ i x ≠ 0)
    {u : Fin N → ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsClassicalSolution Ω m d u₀ u)
    (hm_pos : ∀ x ∈ closure Ω, 0 < m x)
    (hCm : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, 4 * m x ≤ 7 * m y) :
    ∃ θ : EuclideanSpace ℝ (Fin n) → ℝ, IsPositiveSteadyState Ω m (d ⟨0, by omega⟩) θ ∧
      ExclusionLimit Ω ⟨0, by omega⟩ u θ := by
  exact Dockery.Proof.thm2_1_i_final hn hα₀ hα₁ hΩ hΩc hm hm_nc hN hd_pos hd_mono hu₀_cont
    hu₀_nonneg hu₀_ne hu hm_pos hCm

end Dockery
