# Vendored PaperLib modules

The 104 Lean files under `PaperLib/` are copied **unchanged** (byte-identical, including their
original headers) from PaperLib, the shared library of
[google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers), released under
the Apache License, Version 2.0 (copy in `LICENSE`, taken from the same commit).

Upstream commit: 73c76b4ba5589d4214cc55baeacc7d3984d29c86 (the same files are vendored by
ReactionDiffusionLib).

They are the import closure, inside PaperLib, of the modules of this repository and of the vendored
ReactionDiffusionLib modules. They are built as the `PaperLib` library of this package
(`lakefile.toml`) with the Lean options of PaperLib's own lakefile at that commit. Their
requirements (Mathlib `v4.36.0` = fc4f59e577feb1a4956671bc04ac18aaaf8cd842, Tau Ceti
d91980bdc255e6e50506be147ad9bcb88eb9fcc0) are required directly.

## Contents

- `PaperLib.Analysis.Calculus.FullSpaceDivergence`
- `PaperLib.Analysis.Convolution.HalfSpaceMollifier`
- `PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity`
- `PaperLib.Analysis.EllipticPDE.BoundaryFlattening`
- `PaperLib.Analysis.EllipticPDE.BoundarySchauder`
- `PaperLib.Analysis.EllipticPDE.C11BoundaryGeometry`
- `PaperLib.Analysis.EllipticPDE.ChartBootstrap`
- `PaperLib.Analysis.EllipticPDE.DirichletHolderSpace`
- `PaperLib.Analysis.EllipticPDE.DirichletLaplacian`
- `PaperLib.Analysis.EllipticPDE.DomainGeometry`
- `PaperLib.Analysis.EllipticPDE.DomainInterpolation`
- `PaperLib.Analysis.EllipticPDE.HalfBallTaylor`
- `PaperLib.Analysis.EllipticPDE.HalfSpaceGeometry`
- `PaperLib.Analysis.EllipticPDE.HalfSpacePerturbation`
- `PaperLib.Analysis.EllipticPDE.HalfSpaceReflection`
- `PaperLib.Analysis.EllipticPDE.HalfSpaceResolvent`
- `PaperLib.Analysis.EllipticPDE.HalfSpaceSchauder`
- `PaperLib.Analysis.EllipticPDE.LaplacianBoundaryHolder`
- `PaperLib.Analysis.EllipticPDE.MaximumPrinciple`
- `PaperLib.Analysis.EllipticPDE.NonDivergence`
- `PaperLib.Analysis.EllipticPDE.RegularDomains`
- `PaperLib.Analysis.EllipticPDE.Schauder`
- `PaperLib.Analysis.EllipticPDE.SchauderBoundaryEstimate`
- `PaperLib.Analysis.EllipticPDE.SchauderBoundaryPullback`
- `PaperLib.Analysis.EllipticPDE.SchauderDirichletExistence`
- `PaperLib.Analysis.EllipticPDE.WholeSpaceResolvent`
- `PaperLib.Analysis.FreeBoundary.SmoothDomain`
- `PaperLib.Analysis.Harmonic.KelvinTransform`
- `PaperLib.Analysis.Holder.BoundaryC1Holder`
- `PaperLib.Analysis.Holder.BoundaryRescaling`
- `PaperLib.Analysis.Holder.BoundaryTrace`
- `PaperLib.Analysis.Holder.CkDomainNormal`
- `PaperLib.Analysis.Holder.ClosureC1Holder`
- `PaperLib.Analysis.Holder.DomainOperations`
- `PaperLib.Analysis.Holder.Equiv`
- `PaperLib.Analysis.Holder.HarmonicC1Holder`
- `PaperLib.Analysis.Holder.TwoBoundaryGluing`
- `PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart`
- `PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.GaussGreen`
- `PaperLib.Analysis.NonlinearParabolicRegularity.FullyNonlinear.Pucci`
- `PaperLib.Analysis.NonlinearParabolicRegularity.FullyNonlinear.Viscosity`
- `PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain`
- `PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainCharts`
- `PaperLib.Analysis.PDE.HalfSpaceLaplacian`
- `PaperLib.Analysis.PDE.HalfSpaceLift`
- `PaperLib.Analysis.PDE.HarmonicLayerPotential.Defs`
- `PaperLib.Analysis.PDE.SchauderLayerFoundation.ChartGeometry`
- `PaperLib.Analysis.PDE.SchauderLayerFoundation.ChartSurfaceIntegration`
- `PaperLib.Analysis.PDE.SchauderLayerFoundation.CkHolderGreen`
- `PaperLib.Analysis.PDE.SchauderLayerFoundation.EpigraphDivergence`
- `PaperLib.Analysis.PDE.SchauderLayerFoundation.ParabolicDomainBridge`
- `PaperLib.Analysis.PDE.SemilinearNeumannProof.DefiningCharts`
- `PaperLib.Analysis.ParabolicEllipticSchauder.BoundaryCutoff`
- `PaperLib.Analysis.ParabolicEllipticSchauder.BoundaryExtension`
- `PaperLib.Analysis.ParabolicEllipticSchauder.BoundaryLift`
- `PaperLib.Analysis.ParabolicEllipticSchauder.BoundaryNormal`
- `PaperLib.Analysis.ParabolicEllipticSchauder.BoundaryStraightening`
- `PaperLib.Analysis.ParabolicEllipticSchauder.ChartAssembly`
- `PaperLib.Analysis.ParabolicEllipticSchauder.ConormalChart`
- `PaperLib.Analysis.ParabolicEllipticSchauder.CutoffExtension`
- `PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary`
- `PaperLib.Analysis.ParabolicEllipticSchauder.DetiltIsometry`
- `PaperLib.Analysis.ParabolicEllipticSchauder.EllipticIsomorphism.Basic`
- `PaperLib.Analysis.ParabolicEllipticSchauder.EllipticIsomorphism.DampedHeat`
- `PaperLib.Analysis.ParabolicEllipticSchauder.EvenHeatPotential`
- `PaperLib.Analysis.ParabolicEllipticSchauder.EvenReflection`
- `PaperLib.Analysis.ParabolicEllipticSchauder.GlobalDiffeoInverse`
- `PaperLib.Analysis.ParabolicEllipticSchauder.HolderCalc`
- `PaperLib.Analysis.ParabolicEllipticSchauder.HolderCalculus`
- `PaperLib.Analysis.ParabolicEllipticSchauder.HolderHierarchy`
- `PaperLib.Analysis.ParabolicEllipticSchauder.HolderMollifier`
- `PaperLib.Analysis.ParabolicEllipticSchauder.InteriorLift`
- `PaperLib.Analysis.ParabolicEllipticSchauder.LocalGradientHolder`
- `PaperLib.Analysis.ParabolicEllipticSchauder.NeumannApprox`
- `PaperLib.Analysis.ParabolicEllipticSchauder.NeumannEnergy`
- `PaperLib.Analysis.ParabolicEllipticSchauder.NeumannNormal`
- `PaperLib.Analysis.ParabolicEllipticSchauder.NeumannPartition`
- `PaperLib.Analysis.ParabolicEllipticSchauder.NeumannRegularity`
- `PaperLib.Analysis.ParabolicEllipticSchauder.NeumannSchauder`
- `PaperLib.Analysis.ParabolicEllipticSchauder.NeumannSchauderProof.InitialApprox`
- `PaperLib.Analysis.ParabolicEllipticSchauder.NeumannSchauderProof.InteriorBootstrap`
- `PaperLib.Analysis.ParabolicEllipticSchauder.NeumannSchauderProof.InteriorSmoothing`
- `PaperLib.Analysis.ParabolicEllipticSchauder.NeumannSchauderProof.MaximumPrinciple`
- `PaperLib.Analysis.ParabolicEllipticSchauder.NeumannSchauderProof.ParabolicInterpolation`
- `PaperLib.Analysis.ParabolicEllipticSchauder.NeumannSchauderProof.TemporalGluing`
- `PaperLib.Analysis.ParabolicEllipticSchauder.NeumannSpaces`
- `PaperLib.Analysis.ParabolicEllipticSchauder.NeumannWeak`
- `PaperLib.Analysis.ParabolicEllipticSchauder.NormalExtension`
- `PaperLib.Analysis.ParabolicEllipticSchauder.NormalLift`
- `PaperLib.Analysis.ParabolicEllipticSchauder.ParabolicPullback`
- `PaperLib.Analysis.ParabolicEllipticSchauder.ParabolicRegularizer`
- `PaperLib.Analysis.ParabolicEllipticSchauder.ParabolicStepping`
- `PaperLib.Analysis.ParabolicEllipticSchauder.ReflectedCoeffs`
- `PaperLib.Analysis.ParabolicEllipticSchauder.ScaledAvg`
- `PaperLib.Analysis.ParabolicEllipticSchauder.ScreenedNormExt`
- `PaperLib.Analysis.ParabolicEllipticSchauder.SlabBridge`
- `PaperLib.Analysis.ParabolicEllipticSchauder.Stationary`
- `PaperLib.Analysis.ParabolicEllipticSchauder.StraightenedCutoff`
- `PaperLib.Analysis.ParabolicEllipticSchauder.TimeShift`
- `PaperLib.Analysis.ParabolicEllipticSchauder.UnitBallDomain`
- `PaperLib.Analysis.ParabolicEllipticSchauder.UnitBallWitness`
- `PaperLib.Analysis.ParabolicEllipticSchauder.VerticalAntiderivative`
- `PaperLib.Analysis.ParabolicEllipticSchauder.WholeSpaceUniqueness`
- `PaperLib.Meta.Megatheorem`
