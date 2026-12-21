/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Passing to the limit in a continuous function of the point values

If `Φ` is continuous on a compact set `K` and `a_k → b` uniformly on `S` with all values in `K`,
then `Φ ∘ a_k → Φ ∘ b` uniformly on `S` (Heine–Cantor). Used in the limit argument of
the rate-ratio criterion (passing to the limit in `Y_s = −∇M` on bounded `s`-intervals and in
`B`), with `K` a compact box of point values
`(θ, ∇θ, u, ∇u)` on which `∑ u` is bounded below.

## Main statements

* `Dockery.Proof.uniform_comp_of_compact`, `Dockery.Proof.pointBox`,
  `Dockery.Proof.isCompact_pointBox`.

-/

public section

namespace Dockery.Proof

open Set Filter Topology Metric

/-- **Uniform convergence through a function continuous on a compact set.** -/
theorem uniform_comp_of_compact {X P : Type*} [PseudoMetricSpace P] {K : Set P}
    (hK : IsCompact K) {Φ : P → ℝ} (hΦ : ContinuousOn Φ K) {S : Set X} {a : ℕ → X → P}
    {b : X → P} (hb : ∀ x ∈ S, b x ∈ K) (ha : ∀ᶠ k in atTop, ∀ x ∈ S, a k x ∈ K)
    (hconv : ∀ δ > (0 : ℝ), ∀ᶠ k in atTop, ∀ x ∈ S, dist (a k x) (b x) < δ) :
    ∀ ε > (0 : ℝ), ∀ᶠ k in atTop, ∀ x ∈ S, |Φ (a k x) - Φ (b x)| < ε := by
  intro ε hε
  obtain ⟨δ, hδ, hU⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hΦ) ε hε
  filter_upwards [ha, hconv δ hδ] with k hk1 hk2 x hx
  have := hU (a k x) (hk1 x hx) (b x) (hb x hx) (hk2 x hx)
  rwa [Real.dist_eq] at this

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The box `θ ∈ [θ₁, θ₂]`, `|∇θ| ≤ G`, `0 ≤ uᵢ ≤ C`, `∑ uᵢ ≥ σ`, `|∇uᵢ| ≤ G` of point values. -/
@[expose] def pointBox (θ₁ θ₂ G C σ : ℝ) : Set (ℝ × E × (Fin N → ℝ) × (Fin N → E)) :=
  (Icc θ₁ θ₂ ×ˢ closedBall (0 : E) G ×ˢ (univ.pi fun _ : Fin N ↦ Icc (0 : ℝ) C) ×ˢ
    (univ.pi fun _ : Fin N ↦ closedBall (0 : E) G)) ∩ {p | σ ≤ ∑ i, p.2.2.1 i}

theorem isCompact_pointBox (θ₁ θ₂ G C σ : ℝ) :
    IsCompact (pointBox (N := N) (E := E) θ₁ θ₂ G C σ) := by
  refine IsCompact.inter_right (isCompact_Icc.prod (isCompact_closedBall _ _ |>.prod
    ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      (isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _)))) ?_
  exact isClosed_le continuous_const (continuous_finsetSum _ fun i _ ↦
    (continuous_apply i).comp (continuous_fst.comp (continuous_snd.comp continuous_snd)))

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem mem_pointBox {θ₁ θ₂ G C σ : ℝ} {p : ℝ × E × (Fin N → ℝ) × (Fin N → E)}
    (h1 : θ₁ ≤ p.1) (h2 : p.1 ≤ θ₂) (h3 : ‖p.2.1‖ ≤ G) (h4 : ∀ i, 0 ≤ p.2.2.1 i)
    (h5 : ∀ i, p.2.2.1 i ≤ C) (h6 : σ ≤ ∑ i, p.2.2.1 i) (h7 : ∀ i, ‖p.2.2.2 i‖ ≤ G) :
    p ∈ pointBox θ₁ θ₂ G C σ :=
  ⟨⟨⟨h1, h2⟩, by simpa using h3, fun i _ ↦ ⟨h4 i, h5 i⟩, fun i _ ↦ by simpa using h7 i⟩, h6⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Distance of two point values with the same `θ`, `∇θ`. -/
theorem dist_pointValue_lt {a : ℝ} {A : E} {z z' : Fin N → ℝ} {Z Z' : Fin N → E} {δ : ℝ}
    (hδ : 0 < δ) (hz : ∀ i, |z i - z' i| < δ) (hZ : ∀ i, ‖Z i - Z' i‖ < δ) :
    dist ((a, A, z, Z) : ℝ × E × (Fin N → ℝ) × (Fin N → E)) (a, A, z', Z') < δ := by
  simp only [Prod.dist_eq, dist_self]
  refine max_lt hδ (max_lt hδ (max_lt ?_ ?_))
  · exact (dist_pi_lt_iff hδ).2 fun i ↦ by rw [Real.dist_eq]; exact hz i
  · exact (dist_pi_lt_iff hδ).2 fun i ↦ by rw [dist_eq_norm]; exact hZ i

end Dockery.Proof
