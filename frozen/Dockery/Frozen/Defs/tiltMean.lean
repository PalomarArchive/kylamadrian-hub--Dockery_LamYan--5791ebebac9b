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
public import Dockery.Frozen.Defs.tiltMass

/-!
# Frozen declaration `Dockery.tiltMean`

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

/-- Tilted mean `M(s) = −∂_s log U = ∑ᵢ kᵢ e^{−s kᵢ} vᵢ / U(s)`. -/
noncomputable def tiltMean {N : ℕ} (k v : Fin N → ℝ) (s : ℝ) : ℝ :=
  (∑ i, k i * Real.exp (-(s * k i)) * v i) / tiltMass k v s

end Dockery
