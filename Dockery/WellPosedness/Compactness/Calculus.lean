/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Calculus helpers for limits of `C²` functions

* `bilinTrace`: the trace `A ↦ ∑ᵢ A eᵢ eᵢ` of a bilinear map, and `Δ f x = bilinTrace (D²f x)`
  (`laplacian_eq_bilinTrace`).
* `norm_iteratedFDeriv_two_sub_le`, `continuousOn_iteratedFDeriv_two_of_eq`: the second iterated
  derivative is controlled by `fderiv (fderiv f)`.
* `contDiffOn_two_of_hasFDerivAt`, `fderiv_fderiv_eq`: `C²` regularity from explicit first and
  second derivatives.
* `tendstoUniformlyOn_comp_of_norm_le`: uniform convergence is preserved by a continuous map on
  bounded sets (values in a proper space).

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §1, (1.1); §2.1, proof of Proposition 2.1
  (passing to the limit in the equation).
-/

public section

namespace Dockery.Internal.A3

open Set Filter Topology
open scoped Laplacian

section Trace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The trace `A ↦ ∑ᵢ A eᵢ eᵢ` of a bilinear map (standard orthonormal basis). -/
noncomputable def bilinTrace (A : E →L[ℝ] E →L[ℝ] ℝ) : ℝ :=
  ∑ i, A (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E i)

theorem continuous_bilinTrace : Continuous (bilinTrace (E := E)) :=
  continuous_finsetSum _ fun _ _ ↦
    (continuous_id.clm_apply continuous_const).clm_apply continuous_const

/-- `Δ f x = ∑ᵢ D²f(x) eᵢ eᵢ`. -/
theorem laplacian_eq_bilinTrace (f : E → ℝ) (x : E) :
    Δ f x = bilinTrace (fderiv ℝ (fderiv ℝ f) x) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp [bilinTrace, iteratedFDeriv_two_apply]

omit [FiniteDimensional ℝ E] in
/-- The second iterated derivative is `1`-Lipschitz in `fderiv (fderiv f)`. -/
theorem norm_iteratedFDeriv_two_sub_le (f g : E → ℝ) (x y : E) :
    ‖iteratedFDeriv ℝ 2 f x - iteratedFDeriv ℝ 2 g y‖ ≤
      ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ g) y‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound
    (norm_nonneg (fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ g) y)) fun v ↦ ?_
  rw [sub_apply, iteratedFDeriv_two_apply, iteratedFDeriv_two_apply,
    Fin.prod_univ_two, ← mul_assoc]
  have := (fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ g) y).le_opNorm₂ (v 0) (v 1)
  simpa using this

omit [FiniteDimensional ℝ E] in
/-- Continuity of `q ↦ D²(f q)(p q)` from continuity of a function equal to
`fderiv (fderiv (f q)) (p q)`. -/
theorem continuousOn_iteratedFDeriv_two_of_eq {X : Type*} [PseudoMetricSpace X] {S : Set X}
    {f : X → E → ℝ} {p : X → E} {D2 : X → E →L[ℝ] E →L[ℝ] ℝ} (hD : ContinuousOn D2 S)
    (heq : ∀ q ∈ S, fderiv ℝ (fderiv ℝ (f q)) (p q) = D2 q) :
    ContinuousOn (fun q ↦ iteratedFDeriv ℝ 2 (f q) (p q)) S := by
  intro q hq
  have h :=
    (tendsto_iff_norm_sub_tendsto_zero (f := D2) (b := D2 q)).1 (hD q hq).tendsto
  unfold ContinuousWithinAt
  refine (tendsto_iff_norm_sub_tendsto_zero
    (f := fun q ↦ iteratedFDeriv ℝ 2 (f q) (p q)) (b := iteratedFDeriv ℝ 2 (f q) (p q))).2
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h)
  filter_upwards [self_mem_nhdsWithin] with q' hq'
  refine (norm_iteratedFDeriv_two_sub_le _ _ _ _).trans ?_
  rw [heq q' hq', heq q hq]

omit [FiniteDimensional ℝ E] in
/-- `fderiv (fderiv f) x = D2` when `f` has derivative `Df` near `x` and `Df` has derivative
`D2` at `x`. -/
theorem fderiv_fderiv_eq {Ω : Set E} (hΩ : IsOpen Ω) {f : E → ℝ} {Df : E → E →L[ℝ] ℝ}
    (h1 : ∀ x ∈ Ω, HasFDerivAt f (Df x) x) {x : E} (hx : x ∈ Ω)
    {D2 : E →L[ℝ] E →L[ℝ] ℝ} (h2 : HasFDerivAt Df D2 x) : fderiv ℝ (fderiv ℝ f) x = D2 := by
  have h : fderiv ℝ f =ᶠ[𝓝 x] Df :=
    eventually_of_mem (hΩ.mem_nhds hx) fun y hy ↦ (h1 y hy).fderiv
  rw [h.fderiv_eq]
  exact h2.fderiv

omit [FiniteDimensional ℝ E] in
/-- `f ∈ C²(Ω)` from explicit derivatives `Df`, `D2f` with `D2f` continuous. -/
theorem contDiffOn_two_of_hasFDerivAt {Ω : Set E} (hΩ : IsOpen Ω) {f : E → ℝ}
    {Df : E → E →L[ℝ] ℝ} {D2f : E → E →L[ℝ] E →L[ℝ] ℝ}
    (h1 : ∀ x ∈ Ω, HasFDerivAt f (Df x) x) (h2 : ∀ x ∈ Ω, HasFDerivAt Df (D2f x) x)
    (h3 : ContinuousOn D2f Ω) : ContDiffOn ℝ 2 f Ω := by
  have hD1 : ContDiffOn ℝ 1 Df Ω := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen hΩ]
    refine ⟨fun x hx ↦ (h2 x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    exact h3.congr fun x hx ↦ (h2 x hx).fderiv
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen hΩ]
  exact ⟨fun x hx ↦ (h1 x hx).differentiableAt.differentiableWithinAt, by simp,
    hD1.congr fun x hx ↦ (h1 x hx).fderiv⟩

end Trace

/-- A continuous map preserves uniform convergence of functions with values in a fixed closed
ball of a proper normed group. -/
theorem tendstoUniformlyOn_comp_of_norm_le {ι X V W : Type*} [NormedAddCommGroup V]
    [ProperSpace V] [PseudoMetricSpace W] {l : Filter ι} {S : Set X}
    {Fn : ι → X → V} {f : X → V} {Ψ : V → W} (hΨ : Continuous Ψ) {R : ℝ}
    (hFn : ∀ᶠ k in l, ∀ p ∈ S, ‖Fn k p‖ ≤ R) (hf : ∀ p ∈ S, ‖f p‖ ≤ R)
    (h : TendstoUniformlyOn Fn f l S) :
    TendstoUniformlyOn (fun k p ↦ Ψ (Fn k p)) (fun p ↦ Ψ (f p)) l S := by
  have hU := (isCompact_closedBall (0 : V) R).uniformContinuousOn_of_continuous
    hΨ.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hU
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  obtain ⟨δ, hδ, hU⟩ := hU ε hε
  filter_upwards [h δ hδ, hFn] with k hk hk' p hp
  exact hU _ (mem_closedBall_zero_iff.2 (hf p hp)) _ (mem_closedBall_zero_iff.2 (hk' p hp))
    (hk p hp)

/-- A `1`-Lipschitz map preserves uniform convergence. -/
theorem tendstoUniformlyOn_of_norm_sub_le {ι X V W : Type*} [SeminormedAddCommGroup V]
    [SeminormedAddCommGroup W] {l : Filter ι} {S : Set X} {Fn : ι → X → V} {f : X → V}
    {π : V → W} (hπ : ∀ v w, ‖π v - π w‖ ≤ ‖v - w‖) (h : TendstoUniformlyOn Fn f l S) :
    TendstoUniformlyOn (fun k p ↦ π (Fn k p)) (fun p ↦ π (f p)) l S := by
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  filter_upwards [h ε hε] with k hk p hp
  have := hk p hp
  rw [dist_eq_norm] at this ⊢
  exact (hπ _ _).trans_lt this

end Dockery.Internal.A3
