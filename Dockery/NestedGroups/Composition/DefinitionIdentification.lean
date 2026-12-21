/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.NestedGroups.Weights.Calculus
public import Dockery.NestedGroups.Weights.Increments
public import Dockery.NestedGroups.Composition.Terms
public import Dockery.NestedGroups.Composition.EndpointReduction
public import Dockery.NestedGroups.Composition.GradientSplit
public import Dockery.Frozen.Inputs.InputP9
import Mathlib.Tactic.NormNum

/-!
# Glue: identification of the duplicated definitions across lanes

The lanes could not import each other, so several definitions of the paper exist in more than
one copy. This file proves that the copies agree:

* the functions of joint §3.1 (Appendix B.1): `Dockery.Internal.ALG5.{cT, sω, rω, pω, bω, θω, Jj,
  Bf, Hf, Dbarf, ff, Vf, dRate}` are `Dockery.Internal.ALG1.{tConst, sOf, rOf, pOf, bOf, thetaOf,
  jInt, bigB, bigH, dBar, smallF, bigV, smallD}` (`ALG5.Df = ω · ALG1.dBar`).
* the scalar inequality at `η = 0.141`: `lemma41_iff_inputP9 : ALG5.lemma41 ↔ Dockery.InputP9`.
* `ALG5.cumMass`, `ALG5.meanTau` are `ALG2.cumMass`, `ALG2.meanTau`; `ALG4.ellCost` is `ALG5.ell`;
  `ALG5.Gf ω` is `ALG5.gIntegral` of the concrete coefficient functions.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §3.1, (3.3.8),
  (3.3.9), Lemma 3.3.3 and Appendix B (B.1, B.4).
-/

public section

namespace Dockery.Internal.Glue

open Dockery.Internal.ALG5

theorem cT_eq : cT = ALG1.tConst := by norm_num [cT, ALG1.tConst]

theorem sω_eq : sω = ALG1.sOf := by
  funext ω; simp only [sω, ALG1.sOf, cT_eq]

theorem rω_eq : rω = ALG1.rOf := by
  funext ω; simp only [rω, ALG1.rOf, cT_eq, sω_eq]

theorem pω_eq : pω = ALG1.pOf := by
  funext ω; simp only [pω, ALG1.pOf, sω_eq]

theorem bω_eq : bω = ALG1.bOf := by
  funext ω; simp only [bω, ALG1.bOf, cT_eq, rω_eq]

theorem θω_eq : θω = ALG1.thetaOf := by
  funext ω; simp only [θω, ALG1.thetaOf, cT_eq]

theorem Jj_eq : Jj = ALG1.jInt := by
  funext j ω x; simp only [Jj, ALG1.jInt, sω_eq]

theorem Bf_eq : Bf = ALG1.bigB := by
  funext ω l; simp only [Bf, ALG1.bigB, sω_eq, Jj_eq]

theorem Hf_eq : Hf = ALG1.bigH := by
  funext ω l; simp only [Hf, ALG1.bigH, rω_eq, Bf_eq, sω_eq]

theorem Dbarf_eq : Dbarf = ALG1.dBar := by
  funext ω l; simp only [Dbarf, ALG1.dBar, rω_eq, sω_eq, bω_eq, Bf_eq, Jj_eq]

theorem Df_eq (ω l : ℝ) : Df ω l = ω * ALG1.dBar ω l := by
  simp only [Df, Dbarf_eq]

theorem ff_eq : ff = ALG1.smallF := by
  funext ω l; simp only [ff, ALG1.smallF, Hf_eq, Df_eq]

theorem Vf_eq : Vf = ALG1.bigV := by
  funext ω l; simp only [Vf, ALG1.bigV, pω_eq, Jj_eq, sω_eq, Bf_eq]

theorem dRate_eq_smallD : dRate = ALG1.smallD := by
  funext ω l; simp only [dRate, ALG1.smallD, Bf_eq]

/-- ALG5's local restatement of the scalar inequality at `η = 0.141` is the frozen-candidate input
`Dockery.InputP9`. -/
theorem lemma41_iff_inputP9 : lemma41 ↔ Dockery.InputP9 := Iff.rfl

theorem cumMass_eq : ALG5.cumMass = ALG2.cumMass := rfl

theorem meanTau_eq : ALG5.meanTau = ALG2.meanTau := rfl

theorem ellCost_eq_ell (H d p L M : ℝ) : ALG4.ellCost H d p L M = ell H d p L M := by
  simp only [ALG4.ellCost, ell, mul_div_assoc]

theorem Gf_eq_gIntegral (ω L : ℝ) : Gf ω L = gIntegral (ff ω) (cf ω) (d₀f ω) L := rfl

end Dockery.Internal.Glue
