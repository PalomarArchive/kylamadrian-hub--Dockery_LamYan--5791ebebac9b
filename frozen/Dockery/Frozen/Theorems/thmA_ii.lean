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
import Dockery.Work.MIX.ThmAii

/-!
# Frozen declaration `Dockery.thmA_ii`

Theorem A(ii) of the joint paper (A. Yan and K.-Y. Lam).
Frozen 2026-12-20, after approval by K.-Y. Lam and an independent statement audit. Do not edit;
a defect needs an author ruling and a versioned successor.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §1.1.
-/

@[expose] public section

namespace Dockery

open Set Filter Topology TauCeti.PDE ReactionDiffusionLib.LamLou
open scoped NNReal Laplacian

/-- **Theorem A(ii)** (joint paper, §1.1; oscillation of the resource). "Assume (H) and
`m > 0`. … (ii) If `max m ≤ 2 min m`, then (S) holds for any set of diffusion rates
`d₁ < ⋯ < d_N` such that `d_N/d₁ ≤ 20.9`."
`max m ≤ 2 min m` as `m(x) ≤ 2 m(y)` on `Ω̄`; `d_N/d₁ ≤ 20.9` as `d_N ≤ 20.9 d₁`; `θ = θ_{d₁}`
(the positive steady state (1.2), (H5)) is asserted to exist, as in the sealed `thm2_1_ii`. -/
theorem thmA_ii {n : ℕ} (hn : 0 < n) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2AlphaDomain hn Ω α)
    (hΩc : IsConnected Ω) {m : EuclideanSpace ℝ (Fin n) → ℝ}
    (hm : ∃ K : ℝ≥0, HolderOnWith K α m (closure Ω)) (hm_nc : ∃ x ∈ Ω, ∃ y ∈ Ω, m x ≠ m y)
    {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ} (hd_pos : ∀ i, 0 < d i) (hd_mono : StrictMono d)
    {u₀ : Fin N → EuclideanSpace ℝ (Fin n) → ℝ} (hu₀_cont : ∀ i, ContinuousOn (u₀ i) (closure Ω))
    (hu₀_nonneg : ∀ i, ∀ x ∈ closure Ω, 0 ≤ u₀ i x) (hu₀_ne : ∀ i, ∃ x ∈ closure Ω, u₀ i x ≠ 0)
    {u : Fin N → ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsClassicalSolution Ω m d u₀ u)
    (hm_pos : ∀ x ∈ closure Ω, 0 < m x)
    (hCm : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, m x ≤ 2 * m y)
    (hd209 : d ⟨N - 1, by omega⟩ ≤ 20.9 * d ⟨0, by omega⟩) :
    ∃ θ : EuclideanSpace ℝ (Fin n) → ℝ, IsPositiveSteadyState Ω m (d ⟨0, by omega⟩) θ ∧
      ExclusionLimit Ω ⟨0, by omega⟩ u θ := by
  exact Dockery.Proof.thmA_ii_final hn hα₀ hα₁ hΩ hΩc hm hm_nc hN hd_pos hd_mono
    hu₀_cont hu₀_nonneg hu₀_ne hu hm_pos hCm hd209

end Dockery
