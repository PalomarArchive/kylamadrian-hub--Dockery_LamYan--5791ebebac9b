/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Frozen.Defs.IsClassicalSolution
public import Dockery.Frozen.Defs.IsPositiveSteadyState
public import Dockery.Frozen.Defs.ExclusionLimit

/-!
# The rescaling of the normalisation step

Divide `m`, all densities, `θ` and all diffusion rates by the same positive constant and multiply
time by that constant (joint §3.1.1). For `κ > 0` set
`ũᵢ(t, x) = κ⁻¹ uᵢ(κ⁻¹ t, x)`, `m̃ = κ⁻¹ m`, `d̃ᵢ = κ⁻¹ dᵢ`, `θ̃ = κ⁻¹ θ`. Then `ũ` is a classical
solution of (1.1) with data `(m̃, d̃, κ⁻¹ u₀)`, `θ̃` is a positive solution of (1.2) with
`(m̃, d̃₁)`, and the convergence (S) for `(ũ, θ̃)` gives (S) for `(u, θ)`.

## Main statements

* `Dockery.Proof.isClassicalSolution_rescale`
* `Dockery.Proof.isPositiveSteadyState_rescale`
* `Dockery.Proof.exclusionLimit_of_rescale`
* `Dockery.Proof.holderOnWith_const_mul`

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §3.1.1.
-/

public section

namespace Dockery.Proof

open Set Filter Topology TauCeti.PDE ReactionDiffusionLib.LamLou
open scoped NNReal Laplacian

variable {n N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- The rescaled time-dependent function `t ↦ κ⁻¹ z(κ⁻¹ t)`. -/
@[expose] noncomputable def rescaleFn (κ : ℝ) (z : ℝ → E → ℝ) : ℝ → E → ℝ :=
  fun t ↦ κ⁻¹ • z (κ⁻¹ * t)

theorem rescaleFn_apply (κ : ℝ) (z : ℝ → E → ℝ) (t : ℝ) (x : E) :
    rescaleFn κ z t x = κ⁻¹ * z (κ⁻¹ * t) x := rfl

theorem hasDerivAt_rescaleFn {κ : ℝ} {z : ℝ → E → ℝ} {x : E} {t v : ℝ}
    (h : HasDerivAt (fun s ↦ z s x) v (κ⁻¹ * t)) :
    HasDerivAt (fun s ↦ rescaleFn κ z s x) (κ⁻¹ * (κ⁻¹ * v)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ κ⁻¹ * s) κ⁻¹ t := by
    simpa using (hasDerivAt_id t).const_mul κ⁻¹
  have h2 := (h.comp t h1).const_mul κ⁻¹
  simp only [Function.comp_def] at h2
  have he : (fun s ↦ rescaleFn κ z s x) = fun y ↦ κ⁻¹ * z (κ⁻¹ * y) x := rfl
  rw [he]
  convert h2 using 1
  ring

theorem continuousOn_comp_rescale {κ : ℝ} {I : Set ℝ}
    (hI : ∀ t ∈ I, κ⁻¹ * t ∈ I) {s : Set E} {β : Type*} [TopologicalSpace β] {G : ℝ → E → β}
    (hG : ContinuousOn (fun q : ℝ × E ↦ G q.1 q.2) (I ×ˢ s)) :
    ContinuousOn (fun q : ℝ × E ↦ G (κ⁻¹ * q.1) q.2) (I ×ˢ s) := by
  have hφ : Continuous fun q : ℝ × E ↦ (κ⁻¹ * q.1, q.2) :=
    (continuous_const.mul continuous_fst).prodMk continuous_snd
  have := hG.comp hφ.continuousOn fun q hq ↦ ⟨hI q.1 (mem_prod.1 hq).1, (mem_prod.1 hq).2⟩
  simpa [Function.comp_def] using this

theorem mem_Ioi_rescale {κ : ℝ} (hκ : 0 < κ) : ∀ t ∈ Ioi (0 : ℝ), κ⁻¹ * t ∈ Ioi 0 :=
  fun _ ht ↦ mul_pos (inv_pos.2 hκ) ht

theorem mem_Ici_rescale {κ : ℝ} (hκ : 0 < κ) : ∀ t ∈ Ici (0 : ℝ), κ⁻¹ * t ∈ Ici 0 :=
  fun _ ht ↦ mul_nonneg (inv_pos.2 hκ).le ht

/-- `C^{2,1}` regularity is preserved by the rescaling. -/
theorem isParabolicC21On_rescale {κ : ℝ} (hκ : 0 < κ) {Ω : Set E} (hΩo : IsOpen Ω)
    {z : ℝ → E → ℝ} (h : Dockery.IsParabolicC21On (Ioi 0) Ω z) :
    Dockery.IsParabolicC21On (Ioi 0) Ω (rescaleFn κ z) := by
  obtain ⟨hdiff, hcd, hcont, hdcont, hfcont, h2cont⟩ := h
  have hI := mem_Ioi_rescale hκ
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Ω, deriv (fun s ↦ rescaleFn κ z s x) t =
      κ⁻¹ * (κ⁻¹ * deriv (fun s ↦ z s x) (κ⁻¹ * t)) := fun t ht x hx ↦
    (hasDerivAt_rescaleFn (hdiff _ (hI t ht) x hx).hasDerivAt).deriv
  have hf : ∀ t, fderiv ℝ (rescaleFn κ z t) = κ⁻¹ • fderiv ℝ (z (κ⁻¹ * t)) := fun t ↦
    fderiv_const_smul_field κ⁻¹
  refine ⟨fun t ht x hx ↦ (hasDerivAt_rescaleFn (hdiff _ (hI t ht) x hx).hasDerivAt)
    |>.differentiableAt, fun t ht ↦ (hcd _ (hI t ht)).const_smul κ⁻¹, ?_, ?_, ?_, ?_⟩
  · exact continuousOn_const.mul (continuousOn_comp_rescale hI hcont)
  · refine ContinuousOn.congr (f := fun q : ℝ × E ↦
      κ⁻¹ * (κ⁻¹ * deriv (fun s ↦ z s q.2) (κ⁻¹ * q.1))) ?_ fun q hq ↦
        hderiv q.1 (mem_prod.1 hq).1 q.2 (mem_prod.1 hq).2
    exact continuousOn_const.mul (continuousOn_const.mul
      (continuousOn_comp_rescale (G := fun t x ↦ deriv (fun s ↦ z s x) t) hI hdcont))
  · simp only [hf, Pi.smul_apply]
    exact (continuousOn_comp_rescale (G := fun t x ↦ fderiv ℝ (z t) x) hI hfcont).const_smul
      κ⁻¹
  · refine ContinuousOn.congr (f := fun q : ℝ × E ↦
      κ⁻¹ • iteratedFDeriv ℝ 2 (z (κ⁻¹ * q.1)) q.2) ?_ fun q hq ↦ ?_
    · exact (continuousOn_comp_rescale
        (G := fun t x ↦ iteratedFDeriv ℝ 2 (z t) x) hI h2cont).const_smul κ⁻¹
    · obtain ⟨hq1, hq2⟩ := mem_prod.1 hq
      exact iteratedFDeriv_const_smul_apply
        ((hcd _ (hI _ hq1)).contDiffAt (hΩo.mem_nhds hq2))

/-- The Neumann condition is preserved by the rescaling. -/
theorem hasNeumannTrace_rescale {κ : ℝ} (hκ : 0 < κ) {Ω : Set E} {z : ℝ → E → ℝ}
    (h : Dockery.HasNeumannTrace (Ioi 0) Ω z) :
    Dockery.HasNeumannTrace (Ioi 0) Ω (rescaleFn κ z) := by
  obtain ⟨Dz, hc, heq, hb⟩ := h
  have hI := mem_Ioi_rescale hκ
  refine ⟨fun t x ↦ κ⁻¹ • Dz (κ⁻¹ * t) x, ?_, fun t ht x hx ↦ ?_, fun t ht x hx ↦ ?_⟩
  · exact (continuousOn_comp_rescale (G := Dz) hI hc).const_smul κ⁻¹
  · simp only [rescaleFn, fderiv_const_smul_field, Pi.smul_apply, heq _ (hI t ht) hx]
  · simp [hb _ (hI t ht) x hx]

/-- **Rescaling of a classical solution of (1.1).** -/
theorem isClassicalSolution_rescale {κ : ℝ} (hκ : 0 < κ) {Ω : Set E} (hΩo : IsOpen Ω)
    {m : E → ℝ} {d : Fin N → ℝ} {u₀ : Fin N → E → ℝ} {u : Fin N → ℝ → E → ℝ}
    (hu : Dockery.IsClassicalSolution Ω m d u₀ u) :
    Dockery.IsClassicalSolution Ω (fun x ↦ κ⁻¹ * m x) (fun i ↦ κ⁻¹ * d i)
      (fun i x ↦ κ⁻¹ * u₀ i x) (fun i ↦ rescaleFn κ (u i)) := by
  intro i
  obtain ⟨hc, h0, hp, hN, heq⟩ := hu i
  have hI := mem_Ioi_rescale hκ
  refine ⟨continuousOn_const.mul
    (continuousOn_comp_rescale (G := u i) (mem_Ici_rescale hκ) hc),
    fun x hx ↦ by simp [rescaleFn_apply, h0 x hx], isParabolicC21On_rescale hκ hΩo hp,
    hasNeumannTrace_rescale hκ hN, fun t ht x hx ↦ ?_⟩
  have ht' : κ⁻¹ * t > 0 := hI t ht
  rw [(hasDerivAt_rescaleFn (hp.1 _ ht' x hx).hasDerivAt).deriv, heq _ ht' x hx]
  have hΔ : Δ (rescaleFn κ (u i) t) x = κ⁻¹ * Δ (u i (κ⁻¹ * t)) x :=
    InnerProductSpace.laplacian_smul κ⁻¹ ((hp.2.1 _ ht').contDiffAt (hΩo.mem_nhds hx))
  have hS : ∑ j, rescaleFn κ (u j) t x = κ⁻¹ * ∑ j, u j (κ⁻¹ * t) x := by
    simp only [rescaleFn_apply, Finset.mul_sum]
  rw [hΔ, hS]
  simp only [rescaleFn_apply]
  ring

/-- `κ⁻¹ θ` solves (1.2) with `(κ⁻¹ m, κ⁻¹ d)`. -/
theorem isPositiveSteadyState_rescale {κ : ℝ} (hκ : 0 < κ) {Ω : Set E} {m : E → ℝ} {d : ℝ}
    {θ : E → ℝ} (hθ : Dockery.IsPositiveSteadyState Ω m d θ) :
    Dockery.IsPositiveSteadyState Ω (fun x ↦ κ⁻¹ * m x) (κ⁻¹ * d) (fun x ↦ κ⁻¹ * θ x) := by
  obtain ⟨⟨hcd, hcont, Dθ, hDc, hDeq, hpde, hbdry⟩, hpos⟩ := hθ
  have hfun : (fun x ↦ κ⁻¹ * θ x) = κ⁻¹ • θ := rfl
  refine ⟨⟨?_, ?_, fun x ↦ κ⁻¹ • Dθ x, hDc.const_smul κ⁻¹, fun x hx ↦ ?_,
    fun x hx ↦ ?_, fun x hx ↦ ?_⟩, fun x hx ↦ mul_pos (inv_pos.2 hκ) (hpos x hx)⟩
  · rw [hfun]; exact hcd.const_smul κ⁻¹
  · exact continuousOn_const.mul hcont
  · simp only [hfun, fderiv_const_smul_field, Pi.smul_apply, hDeq hx]
  · have h := hpde x hx
    rw [hfun, nonDivergenceOp_smul, nonDivergenceOp_apply]
    rw [nonDivergenceOp_apply] at h
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, mul_ite, mul_one, mul_zero,
      map_zero, add_zero, zero_mul, Pi.smul_apply] at h ⊢
    have hsum : ∀ g : Fin n → Fin n → ℝ, (∑ i, ∑ j, (if i = j then κ⁻¹ * d else 0) * g i j) =
        κ⁻¹ * ∑ i, ∑ j, (if i = j then d else 0) * g i j := fun g ↦ by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> ring
    rw [hsum]
    have : -(κ⁻¹ * (κ⁻¹ * ∑ i, ∑ j, (if i = j then d else 0) *
        fderiv ℝ (fderiv ℝ θ) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        (κ⁻¹ * m x - κ⁻¹ * θ x) * θ x)) = κ⁻¹ * κ⁻¹ * -(∑ i, ∑ j, (if i = j then d else 0) *
        fderiv ℝ (fderiv ℝ θ) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        (m x - θ x) * θ x) := by ring
    rw [this, h]
    ring
  · have h := hbdry x hx
    simp only [smul_apply, smul_eq_mul, zero_mul, add_zero] at h ⊢
    rw [h, mul_zero]

/-- Hölder continuity of `c m` from that of `m`. -/
theorem holderOnWith_const_mul {α : ℝ≥0} {s : Set E} {m : E → ℝ} {K : ℝ≥0}
    (hm : HolderOnWith K α m s) (c : ℝ) :
    HolderOnWith (K * ‖c‖₊) α (fun x ↦ c * m x) s := by
  intro x hx y hy
  calc edist (c * m x) (c * m y) = ‖c‖₊ * edist (m x) (m y) := by
        rw [← smul_eq_mul, ← smul_eq_mul (a := c), edist_smul₀, ENNReal.smul_def, smul_eq_mul]
    _ ≤ ‖c‖₊ * (K * edist x y ^ (α : ℝ)) := by gcongr; exact hm x hx y hy
    _ = (K * ‖c‖₊ : ℝ≥0) * edist x y ^ (α : ℝ) := by
        rw [ENNReal.coe_mul]; ring

/-- **The convergence (S) is invariant under the rescaling.** If `ũ = rescaleFn κ u` converges to
`(κ⁻¹ θ, 0, …, 0)` uniformly on `Ω̄`, then `u` converges to `(θ, 0, …, 0)`. -/
theorem exclusionLimit_of_rescale {κ : ℝ} (hκ : 0 < κ) {Ω : Set E} {i₁ : Fin N}
    {u : Fin N → ℝ → E → ℝ} {θ : E → ℝ}
    (h : Dockery.ExclusionLimit Ω i₁ (fun i ↦ rescaleFn κ (u i)) (fun x ↦ κ⁻¹ * θ x)) :
    Dockery.ExclusionLimit Ω i₁ u θ := by
  have hκt : Tendsto (fun t : ℝ ↦ κ * t) atTop atTop :=
    tendsto_id.const_mul_atTop hκ
  have key : ∀ (z : ℝ → E → ℝ) (g : E → ℝ),
      TendstoUniformlyOn (rescaleFn κ z) (fun x ↦ κ⁻¹ * g x) atTop (closure Ω) →
      TendstoUniformlyOn z g atTop (closure Ω) := by
    intro z g hz
    rw [Metric.tendstoUniformlyOn_iff] at hz ⊢
    intro ε hε
    filter_upwards [hκt.eventually (hz (ε / κ) (div_pos hε hκ))] with t ht x hx
    have h1 := ht x hx
    rw [rescaleFn_apply, inv_mul_cancel_left₀ hκ.ne', Real.dist_eq, ← mul_sub, abs_mul,
      abs_of_pos (inv_pos.2 hκ), lt_div_iff₀ hκ] at h1
    rw [Real.dist_eq]
    calc |g x - z t x| = κ⁻¹ * |g x - z t x| * κ := by field_simp
      _ < ε := h1
  refine ⟨key _ _ h.1, fun i hi ↦ key _ 0 ?_⟩
  have h2 := h.2 i hi
  have h0 : (fun x : E ↦ κ⁻¹ * (0 : E → ℝ) x) = 0 := by funext x; simp
  rwa [h0]

end Dockery.Proof
