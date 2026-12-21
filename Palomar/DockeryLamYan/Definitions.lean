/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Definitions of the Palomar statement surface

The definitions used by the statements of Theorems A, B and C of A. Yan and K.-Y. Lam,
*Selection for slow dispersal in multispecies competition: A computer-assisted proof*, in the
namespace `DockeryLamYan`, importing only Mathlib. The block between the markers
`BEGIN DEFINITIONS` and `END DEFINITIONS` is byte-identical to the same block of
`Palomar.DockeryLamYan.Challenge` (checked by `scripts/check_palomar_entry.py`), so that the
Solution, which imports this module, contains the Challenge's definitions exactly.

`Palomar.DockeryLamYan.Bridge` proves that each definition here equals the one used by the
library: `TauCeti.PDE.nonDivergenceOp`, `TauCeti.PDE.HasInwardUnitNormalAt`,
`TauCeti.PDE.inwardUnitNormal`, `TauCeti.PDE.IsC2AlphaDomain` (PaperLib),
`ReactionDiffusionLib.LamLou.IsObliqueClassicalSolution` (ReactionDiffusionLib), and the frozen
definitions `Dockery.IsParabolicC21On`, `Dockery.HasNeumannTrace`, `Dockery.IsClassicalSolution`,
`Dockery.IsPositiveSteadyState` and `Dockery.ExclusionLimit`.
-/

-- BEGIN DEFINITIONS
@[expose] public section

namespace DockeryLamYan

open Set Filter Topology
open scoped NNReal Laplacian

/-- Classical second-order linear operator in non-divergence form on `ℝⁿ`,
`(ℒ_{a,b,c} u)(x) = ∑ᵢ ∑ⱼ aᵢⱼ(x) D²u(x)(eᵢ, eⱼ) + Du(x)(b(x)) + c(x) u(x)`. -/
noncomputable def nonDivergenceOp {n : ℕ} (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n) → ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i, ∑ j, a x i j *
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
    fderiv ℝ u x (b x) + c x * u x

/-- `ν` is an inward unit normal to `Ω` at `x₀` if `x₀ ∈ ∂Ω`, `‖ν‖ = 1`, the inward ray
`x₀ + r • ν` (`0 < r < ε`) lies in `Ω`, and every `τ` orthogonal to `ν` is tangent to a curve
in `∂Ω` passing through `x₀` at parameter `0`. -/
def HasInwardUnitNormalAt {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (ν x₀ : EuclideanSpace ℝ (Fin n)) : Prop :=
  x₀ ∈ frontier Ω ∧ ‖ν‖ = 1 ∧
    (∃ ε > 0, ∀ r ∈ Set.Ioo (0 : ℝ) ε, x₀ + r • ν ∈ Ω) ∧
    ∀ τ : EuclideanSpace ℝ (Fin n), inner ℝ τ ν = 0 →
      ∃ γ : ℝ → EuclideanSpace ℝ (Fin n),
        γ 0 = x₀ ∧ HasDerivAt γ τ 0 ∧ ∀ᶠ r in 𝓝 (0 : ℝ), γ r ∈ frontier Ω

/-- The inward unit normal to `Ω` at `z`: a vector `ν` with `HasInwardUnitNormalAt Ω ν z` when
one exists, and `0` otherwise. It is used only at boundary points of a `C^{2,α}` domain, where
the inward unit normal exists and is unique. -/
noncomputable def inwardUnitNormal {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (z : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := by
  classical
  exact if h : ∃ ν, HasInwardUnitNormalAt Ω ν z then Classical.choose h else 0

/-- A bounded nonempty open set `Ω ⊆ ℝⁿ` (`n ≥ 1`) is a `C^{2,α}` domain if every boundary point
`x₀ ∈ ∂Ω` admits a local `C^{2,α}` boundary-flattening diffeomorphism `(Φ, Ψ)` between open
neighbourhoods `U ∋ x₀` and `V` mapping `Ω ∩ U` onto `{y ∈ V | 0 < y₀}`. -/
def IsC2AlphaDomain {n : ℕ} (hn : 0 < n) (Ω : Set (EuclideanSpace ℝ (Fin n))) (α : ℝ≥0) : Prop :=
  IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty ∧
    ∀ x₀ ∈ frontier Ω,
      ∃ (U V : Set (EuclideanSpace ℝ (Fin n)))
        (Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (K : ℝ≥0),
        IsOpen U ∧ IsOpen V ∧ x₀ ∈ U ∧ MapsTo Φ U V ∧ MapsTo Ψ V U ∧
        LeftInvOn Ψ Φ U ∧ RightInvOn Ψ Φ V ∧
        ContDiffOn ℝ 2 Φ U ∧ ContDiffOn ℝ 2 Ψ V ∧
        HolderOnWith K α (iteratedFDeriv ℝ 2 Φ) U ∧ HolderOnWith K α (iteratedFDeriv ℝ 2 Ψ) V ∧
        ∀ x ∈ U, x ∈ Ω ↔ 0 < Φ x ⟨0, hn⟩

/-- Classical solution of the oblique boundary-value problem `L w = μ w` in `Ω`,
`p · Dw + p₀ w = 0` on `∂Ω`, with `L w = −a_{ij} D_{ij} w − b_i D_i w − c w`:
`w ∈ C²(Ω) ∩ C(Ω̄)`, `Dw` extends continuously to `Ω̄` (extension `Dw`), the equation holds at
every point of `Ω` and the boundary condition at every point of `∂Ω`. -/
def IsObliqueClassicalSolution {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (a : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (c : EuclideanSpace ℝ (Fin N) → ℝ)
    (p : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (p0 : EuclideanSpace ℝ (Fin N) → ℝ) (μ : ℝ) (w : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ContDiffOn ℝ 2 w Ω ∧ ContinuousOn w (closure Ω) ∧
    ∃ Dw : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ,
      ContinuousOn Dw (closure Ω) ∧ Set.EqOn Dw (fderiv ℝ w) Ω ∧
      (∀ x ∈ Ω, -nonDivergenceOp a b c w x = μ * w x) ∧
      ∀ x ∈ frontier Ω, Dw x (p x) + p0 x * w x = 0

/-- **`C^{2,1}` regularity on `I × Ω`** (`I ⊆ ℝ` open). `z(t, ·) ∈ C²(Ω)` for `t ∈ I`, `z` is
differentiable in `t`, and `z`, `∂_tz`, `D_x z`, `D²_x z` are jointly continuous on `I × Ω`. -/
def IsParabolicC21On {n : ℕ} (I : Set ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (z : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  (∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ (fun s ↦ z s x) t) ∧
    (∀ t ∈ I, ContDiffOn ℝ 2 (z t) Ω) ∧
    ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ z q.1 q.2) (I ×ˢ Ω) ∧
    ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ deriv (fun s ↦ z s q.2) q.1)
      (I ×ˢ Ω) ∧
    ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ fderiv ℝ (z q.1) q.2) (I ×ˢ Ω) ∧
    ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ iteratedFDeriv ℝ 2 (z q.1) q.2)
      (I ×ˢ Ω)

/-- **Homogeneous Neumann condition `∂_ν z = 0` on `I × ∂Ω`.** The spatial derivative of `z`
extends continuously from `I × Ω` to `I × Ω̄` (extension `Dz`), and `Dz(t, x) ν(x) = 0` for
`t ∈ I`, `x ∈ ∂Ω`, with `ν = -inwardUnitNormal Ω` the outward unit normal. -/
def HasNeumannTrace {n : ℕ} (I : Set ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (z : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ Dz : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ,
    ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ Dz q.1 q.2) (I ×ˢ closure Ω) ∧
    (∀ t ∈ I, EqOn (Dz t) (fderiv ℝ (z t)) Ω) ∧
    ∀ t ∈ I, ∀ x ∈ frontier Ω, Dz t x (-inwardUnitNormal Ω x) = 0

/-- **Classical solution of (1.1) on `[0, ∞)` with initial data `u₀`** (§1.1). For every
species `i`: `uᵢ` is continuous on `[0, ∞) × Ω̄` with `uᵢ(0, ·) = u₀ᵢ` on `Ω̄`; `uᵢ` is
`C^{2,1}` on `(0, ∞) × Ω`; `∂_ν uᵢ = 0` on `(0, ∞) × ∂Ω` (gradient continuous up to `∂Ω`);
and `∂_tuᵢ = dᵢ Δuᵢ + (m − S) uᵢ`, `S = ∑ⱼ uⱼ`, at every `(t, x) ∈ (0, ∞) × Ω`. -/
def IsClassicalSolution {n N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (m : EuclideanSpace ℝ (Fin n) → ℝ) (d : Fin N → ℝ)
    (u₀ : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (u : Fin N → ℝ → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ i, ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ u i q.1 q.2)
      (Ici 0 ×ˢ closure Ω) ∧
    (∀ x ∈ closure Ω, u i 0 x = u₀ i x) ∧
    IsParabolicC21On (Ioi 0) Ω (u i) ∧ HasNeumannTrace (Ioi 0) Ω (u i) ∧
    ∀ t > 0, ∀ x ∈ Ω,
      deriv (fun s ↦ u i s x) t = d i * Δ (u i t) x + (m x - ∑ j, u j t x) * u i t x

/-- **Positive classical solution of (1.2)** (§1.1): `θ ∈ C²(Ω) ∩ C¹(Ω̄)`,
`d Δθ + θ (m − θ) = 0` in `Ω`, `∂_ν θ = 0` on `∂Ω`, and `θ > 0` on `Ω̄`. Encoded with
`IsObliqueClassicalSolution` (`a = d • 1`, `b = 0`, `c = m − θ`, `p = ν`, `p₀ = 0`, `μ = 0`). -/
def IsPositiveSteadyState {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (m : EuclideanSpace ℝ (Fin n) → ℝ) (d : ℝ) (θ : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  IsObliqueClassicalSolution Ω (fun _ ↦ d • (1 : Matrix (Fin n) (Fin n) ℝ)) (fun _ ↦ 0)
      (fun x ↦ m x - θ x) (fun x ↦ -inwardUnitNormal Ω x) (fun _ ↦ 0) 0 θ ∧
    ∀ x ∈ closure Ω, 0 < θ x

/-- **Selection (S)** (§1.1):
`lim_{t→∞} (‖u₁(·,t) − θ‖_∞ + ∑_{i≥2} ‖uᵢ(·,t)‖_∞) = 0`, i.e. `u_{i₁} → θ` and `uᵢ → 0`
(`i ≠ i₁`) uniformly on `Ω̄` as `t → ∞`. -/
def ExclusionLimit {n N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (i₁ : Fin N)
    (u : Fin N → ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (θ : EuclideanSpace ℝ (Fin n) → ℝ) :
    Prop :=
  TendstoUniformlyOn (u i₁) θ atTop (closure Ω) ∧
    ∀ i, i ≠ i₁ → TendstoUniformlyOn (u i) 0 atTop (closure Ω)
-- END DEFINITIONS

end DockeryLamYan

end
