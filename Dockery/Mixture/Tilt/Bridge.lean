/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Frozen.Defs.sEntropy
public import Dockery.Frozen.Defs.tiltMeanGrad
public import Dockery.Mixture.Tilt.Variations

/-!
# Bridge between the frozen tilted family and the auxiliary definitions

The frozen definitions `Dockery.tiltMass`, `Dockery.tiltMean`, `Dockery.tiltMeanGrad`,
`Dockery.phiDens` (indexed by `Fin N`, weights `e^{-(s kᵢ)}`) coincide with the auxiliary
`tiltU`, `tiltMean`, `varVec`, `phi` over `S = univ` (weights `e^{-s kᵢ}`).

## Main statements

* `Dockery.Proof.tiltMass_eq`, `Dockery.Proof.tiltMean_eq`, `Dockery.Proof.tiltMeanGrad_eq`,
  `Dockery.Proof.phiDens_eq`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §4.1,
  (4.1.3); §4.2, (4.2.1).
-/

public section

namespace Dockery.Proof

open Finset Real

variable {N : ℕ}

theorem tiltMass_eq (k v : Fin N → ℝ) (s : ℝ) :
    Dockery.tiltMass k v s = Internal.ALG2.tiltU univ k v s := by
  simp only [Dockery.tiltMass, Internal.ALG2.tiltU, neg_mul]

theorem tiltMean_eq (k v : Fin N → ℝ) (s : ℝ) :
    Dockery.tiltMean k v s = Internal.ALG2.tiltMean univ k v s := by
  simp only [Dockery.tiltMean, Internal.ALG2.tiltMean, Internal.ALG2.tiltZ, tiltMass_eq,
    pow_one, neg_mul]
  congr 1
  exact sum_congr rfl fun i _ => by ring

theorem tiltMeanGrad_eq {n : ℕ} (k v : Fin N → ℝ) (g : Fin N → EuclideanSpace ℝ (Fin n))
    (s : ℝ) :
    Dockery.tiltMeanGrad k v g s = Internal.ALG7.varVec univ k v s g := by
  simp only [Dockery.tiltMeanGrad, Internal.ALG7.varVec, Internal.ALG7.dMean, tiltMean_eq,
    tiltMass_eq, neg_mul]

theorem phiDens_eq (β m : ℝ) : Dockery.phiDens β m = Internal.ALG7.phi β m := rfl

end Dockery.Proof
