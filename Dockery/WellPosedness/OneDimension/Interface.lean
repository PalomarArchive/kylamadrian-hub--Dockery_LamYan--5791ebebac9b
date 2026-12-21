/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.WellPosedness.Neumann.PaperLibBridge

/-!
# Interior-in-time Neumann smoothing in every dimension: the dispatch interface

`Dockery.Internal.Bridge.exists_paperLib_interior_regular` gives, for `n ≥ 2`, interior-in-time
`C^{2+δ,1+δ/2}` regularity of a pointwise Neumann solution of `∂ₜz = Δz - c z + f` with Hölder
`c`, `f` and continuous `z(0)`, by identification with PaperLib's solution. This file states the
same conclusion as a `Prop` for a fixed dimension (`InteriorSmoothing n`), with the constant
`C_int` chosen **before** the data `f`, `z` (as in PaperLib's
`TauCeti.PDE.parabolic_neumann_interior_smoothing`; uniformity is what the compactness argument
of A3 needs), proves it for `n ≥ 2`, and reduces every `n ≥ 1` to the case `n = 1`.

The PaperLib-bundle clause (`IsClassicalParabolicNeumannSolution`) of the Bridge lemma is
dropped: it has no meaning for `n = 1`, and the identification `z = u` on `[0, T] × Ω̄` is kept.
All norms and predicates (`MemParabolicHolder`, `MemParabolicInteriorC21Holder`,
`parabolicC21HolderNorm`, …) are PaperLib's, defined for every `n`.

## Main statements

* `Dockery.Internal.N1D.InteriorSmoothing` (definition, dimension `n`).
* `Dockery.Internal.N1D.interiorSmoothing_of_two_le`.
* `Dockery.Internal.N1D.interiorSmoothing_all` (every `n`, relative to `InteriorSmoothing 1`).

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, the system (1.1)
  and (H) (regularity of solutions, input A2/A3).
* O. A. Ladyženskaja, V. A. Solonnikov, N. N. Ural'ceva, *Linear and Quasi-linear Equations of
  Parabolic Type*, AMS, 1968, Ch. IV (Schauder estimates).
-/

public section

namespace Dockery.Internal.N1D

open Set TauCeti TauCeti.PDE TauCeti.ParabolicSpaceTime Dockery.Internal.Bridge
open scoped NNReal Laplacian

/-- **Uniform interior-in-time Neumann smoothing in dimension `n`.** For a `C^{2,α}` domain
`Ω ⊆ ℝⁿ`, `0 < δ ≤ α`, `T > 0` and a PaperLib-Hölder coefficient `c` with `-c ≤ K` there is
`C_int(τ) ≥ 0` such that every `z` in `IsNeumannSlab 0 T Ω` solving `∂ₜz = Δz - c z + f` with
PaperLib-Hölder `f` and continuous `z(0)` agrees on `[0, T] × Ω̄` with some `u` in
`C^{2+δ,1+δ/2}(Ω̄ × [τ, T])` for every `τ ∈ (0, T)`, with
`‖u(· + τ)‖ ≤ C_int(τ) (‖z(0)‖_{C⁰(Ω̄)} + ‖f‖_{C^{δ,δ/2}})`. -/
@[expose] def InteriorSmoothing (n : ℕ) : Prop :=
  ∀ {hn : 0 < n} {α : ℝ≥0}, 0 < α → α < 1 → ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))},
    IsC2AlphaDomain hn Ω α → ∀ {T δ : ℝ}, 0 < T → 0 < δ → δ ≤ α →
    ∀ {c : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ},
    IsHolderRegularParabolicCoeffs δ Ω T (fun _ ↦ 0) c → ∀ {K : ℝ},
    (∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, -c (ofCoords x t) ≤ K) →
    ∃ C_int : ℝ → ℝ, (∀ τ ∈ Ioo 0 T, 0 ≤ C_int τ) ∧
      ∀ (f : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ)
        (z : ℝ → EuclideanSpace ℝ (Fin n) → ℝ),
        MemParabolicHolder δ Ω T f → IsNeumannSlab 0 T Ω z →
        (∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, deriv (fun s ↦ z s x) t =
          Δ (z t) x - c (ofCoords x t) * z t x + f (ofCoords x t)) →
        ContinuousOn (z 0) (closure Ω) →
        ∃ u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ,
          MemParabolicInteriorC21Holder δ Ω T u ∧
          (∀ τ ∈ Ioo 0 T, parabolicC21HolderNorm δ Ω (T - τ) (fun p ↦ u (timeShift τ p)) ≤
            C_int τ * (spatialC0Norm Ω (z 0) + parabolicHolderNorm δ Ω T f)) ∧
          ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω, z t x = u (ofCoords x t)

/-- `InteriorSmoothing n` for `n ≥ 2`: PaperLib's interior smoothing and the Bridge
identification `eq_paperLib_solution`. -/
theorem interiorSmoothing_of_two_le {n : ℕ} (hn2 : 2 ≤ n) : InteriorSmoothing n := by
  intro hn α hα₀ hα₁ Ω hΩ T δ hT hδ0 hδα c hcoef K hc
  have hmain := parabolic_neumann_interior_smoothing
    (isSmoothNeumannDomain_neumannBundle hn2 hα₀ hα₁ hΩ) hδ0 (by exact_mod_cast hδα) hT
    (by rw [neumannBundle_interiorSet]; exact hcoef)
  simp only [neumannBundle_interiorSet] at hmain
  obtain ⟨C_int, hC, hsol⟩ := hmain
  refine ⟨C_int, hC, fun f z hf hz heq hz0 ↦ ?_⟩
  obtain ⟨u, hureg, husol, hest⟩ := hsol f (z 0) hf hz0
  exact ⟨u, hureg, hest, eq_paperLib_solution hn2 hα₀ hα₁ hΩ husol hc hz heq fun _ _ ↦ rfl⟩

/-- **Dispatcher.** `InteriorSmoothing n` for every `n`, given the one-dimensional case. -/
theorem interiorSmoothing_all (h1 : InteriorSmoothing 1) (n : ℕ) : InteriorSmoothing n := by
  rcases Nat.lt_or_ge n 2 with h | h
  · intro hn
    obtain rfl : n = 1 := by omega
    exact h1
  · exact interiorSmoothing_of_two_le h

end Dockery.Internal.N1D
