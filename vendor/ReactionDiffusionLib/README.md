# Vendored ReactionDiffusionLib modules

The 131 Lean files under `ReactionDiffusionLib/` are the import closure, inside
ReactionDiffusionLib, of the modules of this repository. They are copied unchanged (byte-identical,
including headers) from ReactionDiffusionLib (Apache-2.0, same author):

- 130 modules are identical to
  [kylamadrian-hub/ReactionDiffusionLib](https://github.com/kylamadrian-hub/ReactionDiffusionLib)
  at commit `0adcb3b1032e0f15b430ead71197efb865092842`;
- `ReactionDiffusionLib.LamLou.Ch01.IsObliqueClassicalSolution` (a definition of the Lam–Lou layer of the same library) is not yet in the public
  repository; it is copied from the same development source.

Why vendored and not required as a Lake dependency: the frozen statements of this repository import
`ReactionDiffusionLib.LamLou.Ch01.IsObliqueClassicalSolution`, a module name that the public package's library glob `ReactionDiffusionLib.+` would claim
(Lake resolves the module inside the dependency and does not find the file). Once that module is
public, this folder can be replaced by a `[[require]]` of ReactionDiffusionLib at a pinned commit.

## Contents

- `ReactionDiffusionLib.GilbargTrudinger.Ch06_Schauder.Lemma6_27`
- `ReactionDiffusionLib.GilbargTrudinger.Ch06_Schauder.Lemma6_28`
- `ReactionDiffusionLib.GilbargTrudinger.Ch06_Schauder.Lemma6_29`
- `ReactionDiffusionLib.GilbargTrudinger.Ch06_Schauder.Thm6_26`
- `ReactionDiffusionLib.GilbargTrudinger.Ch06_Schauder.Thm6_30`
- `ReactionDiffusionLib.LamLou.Ch01.IsObliqueClassicalSolution`
- `ReactionDiffusionLib.ObliqueProblem.ExistsUniqueOfLargeShift`
- `ReactionDiffusionLib.ObliqueProblem.Internal.BaseBridge.Main`
- `ReactionDiffusionLib.ObliqueProblem.Internal.BaseBridge.NormalField`
- `ReactionDiffusionLib.ObliqueProblem.Internal.BaseProblem.Bridge`
- `ReactionDiffusionLib.ObliqueProblem.Internal.BaseProblem.Encoding`
- `ReactionDiffusionLib.ObliqueProblem.Internal.BaseProblem.Existence`
- `ReactionDiffusionLib.ObliqueProblem.Internal.BaseProblem.Statement`
- `ReactionDiffusionLib.ObliqueProblem.Internal.BaseProblem.Uniqueness`
- `ReactionDiffusionLib.ObliqueProblem.Internal.BaseProblemOneDim.Components`
- `ReactionDiffusionLib.ObliqueProblem.Internal.BaseProblemOneDim.Interval`
- `ReactionDiffusionLib.ObliqueProblem.Internal.BaseProblemOneDim.Line`
- `ReactionDiffusionLib.ObliqueProblem.Internal.BaseProblemOneDim.Main`
- `ReactionDiffusionLib.ObliqueProblem.Internal.BoundaryNormal.NormalContinuity`
- `ReactionDiffusionLib.ObliqueProblem.Internal.BoundaryNormal.SignExtension`
- `ReactionDiffusionLib.ObliqueProblem.Internal.BoundaryNormal.SignedCoefficients`
- `ReactionDiffusionLib.ObliqueProblem.Internal.ChartPullback.C1Alpha`
- `ReactionDiffusionLib.ObliqueProblem.Internal.ChartPullback.Coefficients`
- `ReactionDiffusionLib.ObliqueProblem.Internal.ChartPullback.Problem`
- `ReactionDiffusionLib.ObliqueProblem.Internal.DirichletRemoval.Core`
- `ReactionDiffusionLib.ObliqueProblem.Internal.DirichletRemoval.Extension`
- `ReactionDiffusionLib.ObliqueProblem.Internal.DirichletRemoval.HalfBall`
- `ReactionDiffusionLib.ObliqueProblem.Internal.DirichletRemoval.Traces`
- `ReactionDiffusionLib.ObliqueProblem.Internal.DomainBridge.CutoffHolder`
- `ReactionDiffusionLib.ObliqueProblem.Internal.DomainBridge.DefiningFunction`
- `ReactionDiffusionLib.ObliqueProblem.Internal.DomainBridge.GraphCharts`
- `ReactionDiffusionLib.ObliqueProblem.Internal.DomainBridge.Main`
- `ReactionDiffusionLib.ObliqueProblem.Internal.DomainBridge.Normal`
- `ReactionDiffusionLib.ObliqueProblem.Internal.DomainBridge.Perturb`
- `ReactionDiffusionLib.ObliqueProblem.Internal.FlatHarmonicEstimate.Cutoff`
- `ReactionDiffusionLib.ObliqueProblem.Internal.FlatHarmonicEstimate.Estimate`
- `ReactionDiffusionLib.ObliqueProblem.Internal.FlatHarmonicEstimate.FlatPoisson`
- `ReactionDiffusionLib.ObliqueProblem.Internal.FlatHarmonicEstimate.Transport`
- `ReactionDiffusionLib.ObliqueProblem.Internal.HalfSpacePoisson.Derivatives`
- `ReactionDiffusionLib.ObliqueProblem.Internal.HalfSpacePoisson.Holder`
- `ReactionDiffusionLib.ObliqueProblem.Internal.HalfSpacePoisson.NormalDirection`
- `ReactionDiffusionLib.ObliqueProblem.Internal.HalfSpacePoisson.Tangential`
- `ReactionDiffusionLib.ObliqueProblem.Internal.LargeShift.Estimate`
- `ReactionDiffusionLib.ObliqueProblem.Internal.LargeShift.Statement`
- `ReactionDiffusionLib.ObliqueProblem.Internal.LargeShift.SupBound`
- `ReactionDiffusionLib.ObliqueProblem.Internal.LargeShiftExistence.Existence`
- `ReactionDiffusionLib.ObliqueProblem.Internal.LargeShiftExistence.Main`
- `ReactionDiffusionLib.ObliqueProblem.Internal.Lemma627.Conditional`
- `ReactionDiffusionLib.ObliqueProblem.Internal.Lemma627.Geometry`
- `ReactionDiffusionLib.ObliqueProblem.Internal.Lemma628.Calc`
- `ReactionDiffusionLib.ObliqueProblem.Internal.Lemma628.Conditional`
- `ReactionDiffusionLib.ObliqueProblem.Internal.Lemma628.Convert`
- `ReactionDiffusionLib.ObliqueProblem.Internal.Lemma628.Factor`
- `ReactionDiffusionLib.ObliqueProblem.Internal.Lemma628.Lift`
- `ReactionDiffusionLib.ObliqueProblem.Internal.Lemma628.Scale`
- `ReactionDiffusionLib.ObliqueProblem.Internal.Lemma629.Absorb`
- `ReactionDiffusionLib.ObliqueProblem.Internal.Lemma629.Assembly`
- `ReactionDiffusionLib.ObliqueProblem.Internal.Lemma629.BH`
- `ReactionDiffusionLib.ObliqueProblem.Internal.Lemma629.BdrySetup`
- `ReactionDiffusionLib.ObliqueProblem.Internal.Lemma629.Conditional`
- `ReactionDiffusionLib.ObliqueProblem.Internal.Lemma629.Defs`
- `ReactionDiffusionLib.ObliqueProblem.Internal.Lemma629.FreezeF`
- `ReactionDiffusionLib.ObliqueProblem.Internal.Lemma629.FreezePhi`
- `ReactionDiffusionLib.ObliqueProblem.Internal.Lemma629.Grid`
- `ReactionDiffusionLib.ObliqueProblem.Internal.Lemma629.Interp`
- `ReactionDiffusionLib.ObliqueProblem.Internal.Lemma629.Local`
- `ReactionDiffusionLib.ObliqueProblem.Internal.Lemma629.LocalCases`
- `ReactionDiffusionLib.ObliqueProblem.Internal.Lemma629.LocalNum`
- `ReactionDiffusionLib.ObliqueProblem.Internal.Lemma629.LocalPrep`
- `ReactionDiffusionLib.ObliqueProblem.Internal.Lemma629.OfLocal`
- `ReactionDiffusionLib.ObliqueProblem.Internal.Lemma629.Scale`
- `ReactionDiffusionLib.ObliqueProblem.Internal.Lemma629.Shape`
- `ReactionDiffusionLib.ObliqueProblem.Internal.Lemma629.Statement`
- `ReactionDiffusionLib.ObliqueProblem.Internal.Lemma629.Trace`
- `ReactionDiffusionLib.ObliqueProblem.Internal.Lemma629.Unit`
- `ReactionDiffusionLib.ObliqueProblem.Internal.Lemma629.UnitApply`
- `ReactionDiffusionLib.ObliqueProblem.Internal.MaximumPrinciple.BoundaryDerivative`
- `ReactionDiffusionLib.ObliqueProblem.Internal.MaximumPrinciple.GTForm`
- `ReactionDiffusionLib.ObliqueProblem.Internal.MaximumPrinciple.InteriorBall`
- `ReactionDiffusionLib.ObliqueProblem.Internal.MaximumPrinciple.LargeShift`
- `ReactionDiffusionLib.ObliqueProblem.Internal.MaximumPrinciple.ObliqueWeight`
- `ReactionDiffusionLib.ObliqueProblem.Internal.MaximumPrinciple.Uniqueness`
- `ReactionDiffusionLib.ObliqueProblem.Internal.MaximumPrinciple.Weighted`
- `ReactionDiffusionLib.ObliqueProblem.Internal.MeanValueIBP.HalfSpaceIBP`
- `ReactionDiffusionLib.ObliqueProblem.Internal.MeanValueIBP.RadialMeanValue`
- `ReactionDiffusionLib.ObliqueProblem.Internal.NormalLift.Composition`
- `ReactionDiffusionLib.ObliqueProblem.Internal.NormalLift.Data`
- `ReactionDiffusionLib.ObliqueProblem.Internal.NormalLift.Geometry`
- `ReactionDiffusionLib.ObliqueProblem.Internal.NormalLift.Lift`
- `ReactionDiffusionLib.ObliqueProblem.Internal.NormalLift.LiftA`
- `ReactionDiffusionLib.ObliqueProblem.Internal.NormalLift.LiftB`
- `ReactionDiffusionLib.ObliqueProblem.Internal.NormalLift.Main`
- `ReactionDiffusionLib.ObliqueProblem.Internal.NormalLift.Partition`
- `ReactionDiffusionLib.ObliqueProblem.Internal.NormalLift.ScaledAvgA`
- `ReactionDiffusionLib.ObliqueProblem.Internal.NormalLift.ScaledAvgB`
- `ReactionDiffusionLib.ObliqueProblem.Internal.NormalLift.Trace`
- `ReactionDiffusionLib.ObliqueProblem.Internal.NormalLift.Unconditional`
- `ReactionDiffusionLib.ObliqueProblem.Internal.RemainderBound.Basic`
- `ReactionDiffusionLib.ObliqueProblem.Internal.SchwarzReflection.Harmonic`
- `ReactionDiffusionLib.ObliqueProblem.Internal.SchwarzReflection.OddExtension`
- `ReactionDiffusionLib.ObliqueProblem.Internal.Thm626.ClaimB`
- `ReactionDiffusionLib.ObliqueProblem.Internal.Thm626.Covering`
- `ReactionDiffusionLib.ObliqueProblem.Internal.Thm626.Interior`
- `ReactionDiffusionLib.ObliqueProblem.Internal.Thm626.Pieces`
- `ReactionDiffusionLib.ObliqueProblem.Internal.Thm626.Regularity`
- `ReactionDiffusionLib.ObliqueProblem.Internal.Thm626.Scaling`
- `ReactionDiffusionLib.ObliqueProblem.Internal.Thm630.ChartInput`
- `ReactionDiffusionLib.ObliqueProblem.Internal.Thm630.ChartLocal`
- `ReactionDiffusionLib.ObliqueProblem.Internal.Thm630.Composition`
- `ReactionDiffusionLib.ObliqueProblem.Internal.Thm630.Entries`
- `ReactionDiffusionLib.ObliqueProblem.Internal.Thm630.FlatGeometry`
- `ReactionDiffusionLib.ObliqueProblem.Internal.Thm630.Global`
- `ReactionDiffusionLib.ObliqueProblem.Internal.Thm630.Helpers`
- `ReactionDiffusionLib.ObliqueProblem.Internal.Thm630.Main`
- `ReactionDiffusionLib.ObliqueProblem.Internal.Thm630.Statement`
- `ReactionDiffusionLib.ObliqueProblem.Internal.Thm630.Trace`
- `ReactionDiffusionLib.ObliqueProblem.Internal.Thm630.Transport`
- `ReactionDiffusionLib.ObliqueProblem.Internal.Thm631.BoundaryOp`
- `ReactionDiffusionLib.ObliqueProblem.Internal.Thm631.C1Space`
- `ReactionDiffusionLib.ObliqueProblem.Internal.Thm631.Continuity`
- `ReactionDiffusionLib.ObliqueProblem.Internal.Thm631.Estimate`
- `ReactionDiffusionLib.ObliqueProblem.Internal.Thm631.Operator`
- `ReactionDiffusionLib.ObliqueProblem.Internal.Thm631.Space`
- `ReactionDiffusionLib.ObliqueProblem.Internal.Thm631.Stages`
- `ReactionDiffusionLib.ObliqueProblem.Internal.Thm631.Statement`
- `ReactionDiffusionLib.Proof.ExistsUniqueOfLargeShift`
- `ReactionDiffusionLib.Proof.Lemma6_27`
- `ReactionDiffusionLib.Proof.Lemma6_28`
- `ReactionDiffusionLib.Proof.Lemma6_29`
- `ReactionDiffusionLib.Proof.Thm6_26`
- `ReactionDiffusionLib.Proof.Thm6_30`
