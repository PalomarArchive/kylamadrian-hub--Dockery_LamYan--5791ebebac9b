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
public import Dockery.Frozen.Defs.tiltMean
public import Dockery.Frozen.Defs.phiDens
public import Dockery.Frozen.Defs.sEntropy

/-!
# Frozen declaration `Dockery.InputE1`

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

/-- **Input E1 (proposed cited input)**
(differentiation of the `s`-integral `Ψ` under the integral sign).
If `k_{i₀} = 0 < kᵢ` (`i ≠ i₀`), then `Ψ` is `C²`
on `(0, ∞) × (0, ∞)^N`, and for `j ≤ 2` its `j`-th derivative is the `s`-integral of the
`j`-th derivative of the integrand, which is integrable on `(0, ∞)`. -/
def InputE1 : Prop :=
  ∀ {N : ℕ} (k : Fin N → ℝ) (i₀ : Fin N), k i₀ = 0 → (∀ i, i ≠ i₀ → 0 < k i) →
    ContDiffOn ℝ 2 (fun q : ℝ × (Fin N → ℝ) ↦ sEntropy k q.1 q.2)
      (Ioi 0 ×ˢ {v | ∀ i, 0 < v i}) ∧
    ∀ q ∈ Ioi (0 : ℝ) ×ˢ {v : Fin N → ℝ | ∀ i, 0 < v i}, ∀ j ≤ 2,
      Integrable (fun s ↦ iteratedFDeriv ℝ j
        (fun q' : ℝ × (Fin N → ℝ) ↦ phiDens q'.1 (tiltMean k q'.2 s)) q)
        (volume.restrict (Ioi 0)) ∧
      iteratedFDeriv ℝ j (fun q' : ℝ × (Fin N → ℝ) ↦ sEntropy k q'.1 q'.2) q =
        ∫ s in Ioi 0, iteratedFDeriv ℝ j
          (fun q' : ℝ × (Fin N → ℝ) ↦ phiDens q'.1 (tiltMean k q'.2 s)) q

end Dockery
