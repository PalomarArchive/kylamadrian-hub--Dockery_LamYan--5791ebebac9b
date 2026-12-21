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
# Palomar Challenge: Theorems A, B and C of Yan and Lam

Statements of Theorems A(i), A(ii), B and C of A. Yan and K.-Y. Lam, *Selection for slow
dispersal in multispecies competition: A computer-assisted proof* (manuscript, version of
21 December 2026, §1.1), for the competition–diffusion system (1.1)

`∂_t uᵢ = dᵢ Δuᵢ + (m(x) − ∑ⱼ uⱼ) uᵢ` in `(0, ∞) × Ω`, `∂_ν uᵢ = 0` on `(0, ∞) × ∂Ω`,
`i = 1, …, N`, with `0 < d₁ < ⋯ < d_N`.

Each theorem gives a condition under which the slowest disperser wins: (S) `u₁ → θ` and
`uᵢ → 0` (`i ≥ 2`) uniformly on `Ω̄`, where `θ = θ_{d₁}` is the positive steady state (1.2)
`d₁ Δθ + θ(m − θ) = 0`, `∂_ν θ = 0`. The standing assumptions (H) are the first binders of each
theorem; the theorems hold for every classical solution (existence of classical solutions is
classical and not part of the statements).

The definitions are those of the formalization `Dockery_LamYan`, copied into the namespace
`DockeryLamYan` so that this file imports only Mathlib; the Solution proves (in
`Palomar.DockeryLamYan.Bridge`) that each copy equals the library's definition, and derives the
four theorems from the sealed theorems `Dockery.thm2_1_i`, `Dockery.thmA_ii`, `Dockery.thmB`,
`Dockery.thmC1d`.

Conventions: `Ω̄ = closure Ω`, `∂Ω = frontier Ω`; maxima and minima over `Ω̄` in the paper are
encoded by pointwise inequalities on `Ω̄` (for instance `max m ≤ 2 min m` as `m(x) ≤ 2 m(y)` for
all `x, y ∈ Ω̄`); the species are indexed by `Fin N`, species 1 being `⟨0, _⟩` and species `N`
being `⟨N - 1, _⟩` (the bounds `0 < N` and `N - 1 < N` are written as explicit proof terms from
`hN : 2 ≤ N`, so that the statements elaborate identically in the Challenge and the Solution).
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

/-- **Theorem A(i)** (§1.1; oscillation of the resource). "Assume (H) and `m > 0`.
Then (S) holds provided … (i) `max m ≤ (7/4) min m`."
Standing assumptions (H) as binders; `max m ≤ (7/4) min m` as `4 m(x) ≤ 7 m(y)` on `Ω̄`;
`θ = θ_{d₁}` (the positive steady state (1.2)) is asserted to exist. -/
theorem theorem_A_i {n : ℕ} (hn : 0 < n) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2AlphaDomain hn Ω α)
    (hΩc : IsConnected Ω) {m : EuclideanSpace ℝ (Fin n) → ℝ}
    (hm : ∃ K : ℝ≥0, HolderOnWith K α m (closure Ω)) (hm_nc : ∃ x ∈ Ω, ∃ y ∈ Ω, m x ≠ m y)
    {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ} (hd_pos : ∀ i, 0 < d i) (hd_mono : StrictMono d)
    {u₀ : Fin N → EuclideanSpace ℝ (Fin n) → ℝ} (hu₀_cont : ∀ i, ContinuousOn (u₀ i) (closure Ω))
    (hu₀_nonneg : ∀ i, ∀ x ∈ closure Ω, 0 ≤ u₀ i x) (hu₀_ne : ∀ i, ∃ x ∈ closure Ω, u₀ i x ≠ 0)
    {u : Fin N → ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsClassicalSolution Ω m d u₀ u)
    (hm_pos : ∀ x ∈ closure Ω, 0 < m x)
    (hCm : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, 4 * m x ≤ 7 * m y) :
    ∃ θ : EuclideanSpace ℝ (Fin n) → ℝ,
      IsPositiveSteadyState Ω m (d ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hN⟩) θ ∧
        ExclusionLimit Ω ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hN⟩ u θ :=
  sorry

/-- **Theorem A(ii)** (§1.1; oscillation of the resource). "Assume (H) and `m > 0`. …
(ii) If `max m ≤ 2 min m`, then (S) holds for any set of diffusion rates `d₁ < ⋯ < d_N` such
that `d_N/d₁ ≤ 20.9`."
`max m ≤ 2 min m` as `m(x) ≤ 2 m(y)` on `Ω̄`; `d_N/d₁ ≤ 20.9` as `d_N ≤ 20.9 d₁`; `θ = θ_{d₁}`
(the positive steady state (1.2)) is asserted to exist. -/
theorem theorem_A_ii {n : ℕ} (hn : 0 < n) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2AlphaDomain hn Ω α)
    (hΩc : IsConnected Ω) {m : EuclideanSpace ℝ (Fin n) → ℝ}
    (hm : ∃ K : ℝ≥0, HolderOnWith K α m (closure Ω)) (hm_nc : ∃ x ∈ Ω, ∃ y ∈ Ω, m x ≠ m y)
    {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ} (hd_pos : ∀ i, 0 < d i) (hd_mono : StrictMono d)
    {u₀ : Fin N → EuclideanSpace ℝ (Fin n) → ℝ} (hu₀_cont : ∀ i, ContinuousOn (u₀ i) (closure Ω))
    (hu₀_nonneg : ∀ i, ∀ x ∈ closure Ω, 0 ≤ u₀ i x) (hu₀_ne : ∀ i, ∃ x ∈ closure Ω, u₀ i x ≠ 0)
    {u : Fin N → ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsClassicalSolution Ω m d u₀ u)
    (hm_pos : ∀ x ∈ closure Ω, 0 < m x)
    (hCm : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, m x ≤ 2 * m y)
    (hd209 : d ⟨N - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hN) Nat.one_pos⟩ ≤
      20.9 * d ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hN⟩) :
    ∃ θ : EuclideanSpace ℝ (Fin n) → ℝ,
      IsPositiveSteadyState Ω m (d ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hN⟩) θ ∧
        ExclusionLimit Ω ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hN⟩ u θ :=
  sorry

/-- **Theorem B** (§1.1; sign-changing `m`). "Assume (H). Given the diffusion rates
`d₁ < ⋯ < d_N`, let `θ = θ_{d₁}` be the steady state (1.2) of the slowest species, and put
`Θ = log(max θ / min θ)` and `M = max(m/θ)`. If `Θ ≤ 0.56` and `(M − 1)Θ < 1.128` (1.3), then
(S) holds. `m` may change sign."
(S): `u₁ → θ` and `uᵢ → 0` (`i ≥ 2`) uniformly on `Ω̄`. `M`, `Θ` as upper bounds:
`m(x) ≤ M θ(x)` and `θ(x) ≤ e^Θ θ(y)` for `x, y ∈ Ω̄` (`θ > 0` on `Ω̄`). -/
theorem theorem_B {n : ℕ} (hn : 0 < n) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2AlphaDomain hn Ω α)
    (hΩc : IsConnected Ω) {m : EuclideanSpace ℝ (Fin n) → ℝ}
    (hm : ∃ K : ℝ≥0, HolderOnWith K α m (closure Ω)) (hm_nc : ∃ x ∈ Ω, ∃ y ∈ Ω, m x ≠ m y)
    {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ} (hd_pos : ∀ i, 0 < d i) (hd_mono : StrictMono d)
    {u₀ : Fin N → EuclideanSpace ℝ (Fin n) → ℝ} (hu₀_cont : ∀ i, ContinuousOn (u₀ i) (closure Ω))
    (hu₀_nonneg : ∀ i, ∀ x ∈ closure Ω, 0 ≤ u₀ i x) (hu₀_ne : ∀ i, ∃ x ∈ closure Ω, u₀ i x ≠ 0)
    {u : Fin N → ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsClassicalSolution Ω m d u₀ u)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hθ : IsPositiveSteadyState Ω m (d ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hN⟩) θ)
    {M Θ : ℝ} (hM : ∀ x ∈ closure Ω, m x ≤ M * θ x)
    (hΘ : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, θ x ≤ Real.exp Θ * θ y)
    (h13a : Θ ≤ 0.56) (h13b : (M - 1) * Θ < 1.128) :
    ExclusionLimit Ω ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hN⟩ u θ :=
  sorry

/-- **Theorem C** (§1.1; one space dimension). "Assume (H) with `Ω ⊂ ℝ` a bounded open
interval and `m ≥ 0`, and let `θ = θ_{d₁}` be the steady state (1.2) of the slowest species.
Then (S) holds provided `log(max θ / min θ) ≤ 0.56`. No bound on `max(m/θ)` is needed."
`n = 1` (`hn₁`); `m ≥ 0` on `Ω̄`; `log(max θ / min θ) ≤ 0.56` as `θ(x) ≤ e^{0.56} θ(y)` for
`x, y ∈ Ω̄` (`θ > 0` on `Ω̄`). (S): `u₁ → θ` and `uᵢ → 0` (`i ≥ 2`) uniformly on `Ω̄`. -/
theorem theorem_C {n : ℕ} (hn : 0 < n) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2AlphaDomain hn Ω α)
    (hΩc : IsConnected Ω) {m : EuclideanSpace ℝ (Fin n) → ℝ}
    (hm : ∃ K : ℝ≥0, HolderOnWith K α m (closure Ω)) (hm_nc : ∃ x ∈ Ω, ∃ y ∈ Ω, m x ≠ m y)
    {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ} (hd_pos : ∀ i, 0 < d i) (hd_mono : StrictMono d)
    {u₀ : Fin N → EuclideanSpace ℝ (Fin n) → ℝ} (hu₀_cont : ∀ i, ContinuousOn (u₀ i) (closure Ω))
    (hu₀_nonneg : ∀ i, ∀ x ∈ closure Ω, 0 ≤ u₀ i x) (hu₀_ne : ∀ i, ∃ x ∈ closure Ω, u₀ i x ≠ 0)
    {u : Fin N → ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsClassicalSolution Ω m d u₀ u)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hθ : IsPositiveSteadyState Ω m (d ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hN⟩) θ)
    (hn₁ : n = 1) (hm_nonneg : ∀ x ∈ closure Ω, 0 ≤ m x)
    (hC : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, θ x ≤ Real.exp 0.56 * θ y) :
    ExclusionLimit Ω ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hN⟩ u θ :=
  sorry

end DockeryLamYan

end
