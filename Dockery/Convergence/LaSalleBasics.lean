/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Frozen.Defs.ExclusionLimit
public import Dockery.Frozen.Defs.IsPositiveSteadyState

/-!
# Two ingredients of the limit argument for the convergence (S)

* Subsequence principle: (S) holds as soon as every sequence of times `t_k → ∞` has a
  subsequence along which `u(t_k)` converges uniformly on `Ω̄` to `(θ, 0, …, 0)`.
* A positive steady state for a nonconstant `m` has a point of `Ω` where `Dθ ≠ 0` (otherwise
  `θ` is constant on the connected `Ω` and the equation gives `m = θ` there).

## Main statements

* `Dockery.Proof.tendstoUniformlyOn_of_subseq`, `Dockery.Proof.exclusionLimit_of_subseq`.
* `Dockery.Proof.exists_fderiv_ne_zero_of_nonconstant`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, proof of
  Proposition 2.1.
-/

public section

namespace Dockery.Proof

open Set Filter Topology TauCeti.PDE ReactionDiffusionLib.LamLou

/-- If along every sequence `t_k → ∞` some subsequence of `f(t_k)` converges uniformly on `s` to
`g`, then `f(t) → g` uniformly on `s` as `t → ∞`. -/
theorem tendstoUniformlyOn_of_subseq {X : Type*} {f : ℝ → X → ℝ} {g : X → ℝ} {s : Set X}
    (h : ∀ tk : ℕ → ℝ, Tendsto tk atTop atTop → ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ ε > (0 : ℝ), ∀ᶠ k in atTop, ∀ x ∈ s, |f (tk (φ k)) x - g x| < ε) :
    TendstoUniformlyOn f g atTop s := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_contra hne
  rw [not_eventually] at hne
  have hex : ∀ k : ℕ, ∃ t : ℝ, (k : ℝ) ≤ t ∧ ¬∀ x ∈ s, dist (g x) (f t x) < ε :=
    fun k ↦ (frequently_atTop.1 hne) k
  choose tk htk hP using hex
  have hlim : Tendsto tk atTop atTop := tendsto_atTop_mono htk tendsto_natCast_atTop_atTop
  obtain ⟨φ, -, hconv⟩ := h tk hlim
  obtain ⟨k, hk⟩ := (hconv ε hε).exists
  refine hP (φ k) fun x hx ↦ ?_
  rw [Real.dist_eq, abs_sub_comm]
  exact hk x hx

/-- **Subsequence principle for (S).** If every sequence of times `t_k → ∞` has a subsequence
along which `u_{i₁}(t_k) → θ` and `u_i(t_k) → 0` (`i ≠ i₁`) uniformly on `Ω̄`, then (S)
holds. -/
theorem exclusionLimit_of_subseq {n N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} {i₁ : Fin N}
    {u : Fin N → ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {θ : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : ∀ tk : ℕ → ℝ, Tendsto tk atTop atTop → ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ ε > (0 : ℝ), ∀ᶠ k in atTop, ∀ i, ∀ x ∈ closure Ω,
        |u i (tk (φ k)) x - (if i = i₁ then θ x else 0)| < ε) :
    Dockery.ExclusionLimit Ω i₁ u θ := by
  refine ⟨tendstoUniformlyOn_of_subseq fun tk htk ↦ ?_, fun i hi ↦
    tendstoUniformlyOn_of_subseq fun tk htk ↦ ?_⟩
  · obtain ⟨φ, hφ, hc⟩ := h tk htk
    exact ⟨φ, hφ, fun ε hε ↦ (hc ε hε).mono fun k hk x hx ↦ by simpa using hk i₁ x hx⟩
  · obtain ⟨φ, hφ, hc⟩ := h tk htk
    exact ⟨φ, hφ, fun ε hε ↦ (hc ε hε).mono fun k hk x hx ↦ by simpa [hi] using hk i x hx⟩

/-- **A nonconstant resource gives `Dθ ≠ 0` somewhere**. If `θ` is a positive steady state on
a connected open `Ω` and `m` is not constant on `Ω`, then `Dθ(x₀) ≠ 0` for some `x₀ ∈ Ω`. -/
theorem exists_fderiv_ne_zero_of_nonconstant {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : IsOpen Ω) (hΩc : IsPreconnected Ω) {m θ : EuclideanSpace ℝ (Fin n) → ℝ} {d : ℝ}
    (hθ : Dockery.IsPositiveSteadyState Ω m d θ) (hm_nc : ∃ x ∈ Ω, ∃ y ∈ Ω, m x ≠ m y) :
    ∃ x₀ ∈ Ω, fderiv ℝ θ x₀ ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨hC2, -, -, -, -, heq, -⟩, hpos⟩ := hθ
  have hdiff : DifferentiableOn ℝ θ Ω := hC2.differentiableOn (by norm_num)
  have hmθ : ∀ x ∈ Ω, m x = θ x := by
    intro x hx
    have hev : fderiv ℝ θ =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [hΩo.mem_nhds hx] with y hy
      exact hcon y hy
    have h2 : fderiv ℝ (fderiv ℝ θ) x = 0 := by
      rw [hev.fderiv_eq]
      exact fderiv_const_apply _
    have h := heq x hx
    rw [nonDivergenceOp_apply, h2, hcon x hx] at h
    simp only [zero_apply, mul_zero, Finset.sum_const_zero, zero_add,
      zero_mul] at h
    have hθx : 0 < θ x := hpos x (subset_closure hx)
    have : (m x - θ x) * θ x = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h'
    · linarith
    · linarith
  obtain ⟨x, hx, y, hy, hxy⟩ := hm_nc
  apply hxy
  rw [hmθ x hx, hmθ y hy]
  exact hΩo.is_const_of_fderiv_eq_zero hΩc hdiff (fun z hz ↦ hcon z hz) hx hy

end Dockery.Proof
