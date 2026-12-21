/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Dockery.Frozen.Defs.sEntropy

/-!
# Frozen declaration `Dockery.InputE3`

Frozen 2026-12-18, after approval by the author and an independent statement audit. Do not
edit; a defect needs an author ruling and a versioned successor.

## References

* Auxiliary object of the formal proof; it is not defined in A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026.
-/

@[expose] public section

namespace Dockery

open Set Filter MeasureTheory Topology

/-- **Input E3 (proposed cited input)**
(differentiation of `H = ⟨θ² F⟩` in time under `∫_Ω ∫₀^∞`).
For `Ω` bounded open, `β > 0` and a weight `w` continuous on `Ω̄`, and positive
`v(t, x)` with `v`, `∂_tv` continuous on `(0, ∞) × Ω̄`:
`d/dt ∫_Ω w Ψ(β, v(t, ·)) = ∫_Ω w ∂_v Ψ(β, v(t, ·)) [∂_t v(t, ·)]` for `t > 0`. -/
def InputE3 : Prop :=
  ∀ {n N : ℕ} (k : Fin N → ℝ) (i₀ : Fin N), k i₀ = 0 → (∀ i, i ≠ i₀ → 0 < k i) →
    ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))}, IsOpen Ω → Bornology.IsBounded Ω →
    ∀ (β w : EuclideanSpace ℝ (Fin n) → ℝ), ContinuousOn β (closure Ω) →
    (∀ x ∈ closure Ω, 0 < β x) → ContinuousOn w (closure Ω) →
    ∀ (v vt : ℝ → EuclideanSpace ℝ (Fin n) → Fin N → ℝ),
    ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ v q.1 q.2) (Ioi 0 ×ˢ closure Ω) →
    ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ vt q.1 q.2) (Ioi 0 ×ˢ closure Ω) →
    (∀ t > (0 : ℝ), ∀ x ∈ closure Ω, ∀ i, 0 < v t x i) →
    (∀ t > (0 : ℝ), ∀ x ∈ Ω, HasDerivAt (fun τ ↦ v τ x) (vt t x) t) →
    ∀ t > (0 : ℝ), HasDerivAt (fun τ ↦ ∫ x in Ω, w x * sEntropy k (β x) (v τ x))
      (∫ x in Ω, w x * fderiv ℝ (fun y : Fin N → ℝ ↦ sEntropy k (β x) y) (v t x) (vt t x)) t

end Dockery
