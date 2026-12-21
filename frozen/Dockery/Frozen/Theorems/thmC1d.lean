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
import Dockery.ThmC.Theorem

/-!
# Frozen declaration `Dockery.thmC1d`

Theorem C (one space dimension) of the joint paper (A. Yan and K.-Y. Lam).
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

/-- **Theorem C** (joint paper, §1.1; one space dimension). "Assume (H) with
`Ω ⊂ ℝ` a bounded open interval and `m ≥ 0`, and let `θ = θ_{d₁}` be the steady state (1.2) of
the slowest species. Then (S) holds provided `log(max θ / min θ) ≤ 0.56`. No bound on
`max(m/θ)` is needed."
`n = 1` (`hn₁`); `m ≥ 0` on `Ω̄`; `log(max θ / min θ) ≤ 0.56` as `θ(x) ≤ e^{0.56} θ(y)` for
`x, y ∈ Ω̄` (`θ > 0` on `Ω̄`). (S): `u₁ → θ` and `uᵢ → 0` (`i ≥ 2`) uniformly on `Ω̄`. -/
theorem thmC1d {n : ℕ} (hn : 0 < n) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2AlphaDomain hn Ω α)
    (hΩc : IsConnected Ω) {m : EuclideanSpace ℝ (Fin n) → ℝ}
    (hm : ∃ K : ℝ≥0, HolderOnWith K α m (closure Ω)) (hm_nc : ∃ x ∈ Ω, ∃ y ∈ Ω, m x ≠ m y)
    {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ} (hd_pos : ∀ i, 0 < d i) (hd_mono : StrictMono d)
    {u₀ : Fin N → EuclideanSpace ℝ (Fin n) → ℝ} (hu₀_cont : ∀ i, ContinuousOn (u₀ i) (closure Ω))
    (hu₀_nonneg : ∀ i, ∀ x ∈ closure Ω, 0 ≤ u₀ i x) (hu₀_ne : ∀ i, ∃ x ∈ closure Ω, u₀ i x ≠ 0)
    {u : Fin N → ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsClassicalSolution Ω m d u₀ u)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθ : IsPositiveSteadyState Ω m (d ⟨0, by omega⟩) θ)
    (hn₁ : n = 1) (hm_nonneg : ∀ x ∈ closure Ω, 0 ≤ m x)
    (hC : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, θ x ≤ Real.exp 0.56 * θ y) :
    ExclusionLimit Ω ⟨0, by omega⟩ u θ := by
  exact Dockery.Proof.thmC1d_final hn hα₀ hα₁ hΩ hΩc hm hm_nc hN hd_pos hd_mono hu₀_cont
    hu₀_nonneg hu₀_ne hu hθ hn₁ hm_nonneg hC

end Dockery
