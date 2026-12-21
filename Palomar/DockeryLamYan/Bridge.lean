/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Palomar.DockeryLamYan.Definitions
public import Dockery.Frozen.Defs.IsClassicalSolution
public import Dockery.Frozen.Defs.IsPositiveSteadyState
public import Dockery.Frozen.Defs.ExclusionLimit

/-!
# The Palomar definitions agree with the library's

Each definition of `Palomar.DockeryLamYan.Definitions` equals the definition of the same name
used by the library and by the frozen statements of `Dockery_LamYan`. The four PaperLib
definitions are compared through PaperLib's own unfolding lemmas (`nonDivergenceOp_def`,
`hasInwardUnitNormalAt_iff`, `inwardUnitNormal_def`, `isC2AlphaDomain_def`); the others by
unfolding both sides.
-/

public section

namespace DockeryLamYan

theorem nonDivergenceOp_eq : @nonDivergenceOp = @TauCeti.PDE.nonDivergenceOp := by
  funext n a b c u x
  rw [TauCeti.PDE.nonDivergenceOp_def]
  rfl

theorem hasInwardUnitNormalAt_eq :
    @HasInwardUnitNormalAt = @TauCeti.PDE.HasInwardUnitNormalAt := by
  funext n Ω ν x₀
  exact propext TauCeti.PDE.hasInwardUnitNormalAt_iff.symm

theorem inwardUnitNormal_eq : @inwardUnitNormal = @TauCeti.PDE.inwardUnitNormal := by
  funext d Ω z
  rw [TauCeti.PDE.inwardUnitNormal_def, inwardUnitNormal, hasInwardUnitNormalAt_eq]

theorem isC2AlphaDomain_eq : @IsC2AlphaDomain = @TauCeti.PDE.IsC2AlphaDomain := by
  funext n hn Ω α
  rw [TauCeti.PDE.isC2AlphaDomain_def]
  rfl

theorem isObliqueClassicalSolution_eq :
    @IsObliqueClassicalSolution = @ReactionDiffusionLib.LamLou.IsObliqueClassicalSolution := by
  funext N Ω a b c p p0 μ w
  simp only [IsObliqueClassicalSolution, ReactionDiffusionLib.LamLou.IsObliqueClassicalSolution,
    nonDivergenceOp_eq]

theorem isParabolicC21On_eq : @IsParabolicC21On = @Dockery.IsParabolicC21On := rfl

theorem hasNeumannTrace_eq : @HasNeumannTrace = @Dockery.HasNeumannTrace := by
  funext n I Ω z
  simp only [HasNeumannTrace, Dockery.HasNeumannTrace, inwardUnitNormal_eq]

theorem isClassicalSolution_eq : @IsClassicalSolution = @Dockery.IsClassicalSolution := by
  funext n N Ω m d u₀ u
  simp only [IsClassicalSolution, Dockery.IsClassicalSolution, isParabolicC21On_eq,
    hasNeumannTrace_eq]

theorem isPositiveSteadyState_eq :
    @IsPositiveSteadyState = @Dockery.IsPositiveSteadyState := by
  funext n Ω m d θ
  simp only [IsPositiveSteadyState, Dockery.IsPositiveSteadyState,
    isObliqueClassicalSolution_eq, inwardUnitNormal_eq]

theorem exclusionLimit_eq : @ExclusionLimit = @Dockery.ExclusionLimit := rfl

end DockeryLamYan

end
