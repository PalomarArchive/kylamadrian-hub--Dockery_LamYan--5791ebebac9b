/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.NestedGroups.Entropy.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Order.Interval.Finset.Fin

/-!
# The cumulative entropy: time derivative and lower bound

With spatial weights `wᵢ > 0`, coefficients `fᵢ ≥ 0` and the weighted group totals
`Uᵢ = ∑_{j ≤ i} wⱼ uⱼ`, the nested-group functional is `ℰ(t) = ∫_Ω (S − ∑ᵢ fᵢ log Uᵢ)` (joint
paper (3.1.5), (3.1.11)). For `t > 0` all `Uᵢ` are strictly positive; since `Uᵢ ≤ e^r S` and
`∑ᵢ fᵢ = θ`, the functional is bounded below.

Here the weights and coefficients are arbitrary continuous functions on `Ω̄` (the choice of
joint §3.1 is made by the consumer), and the species are indexed by `Fin N` (Lean `0` = paper `1`).

## Main statements

* `Dockery.Proof.hasDerivAt_cumEntropy`: `ℰ'(t) = ∫_Ω (∑ⱼ ∂ₜuⱼ − ∑ᵢ fᵢ ∂ₜUᵢ/Uᵢ)` for `t > 0`.
* `Dockery.Proof.cumEntropy_ge`: `ℰ(t) ≥ −N F |log K| |Ω|` when `0 ≤ fᵢ ≤ F` and `Uᵢ ≤ K`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §3.1, (3.1.5)–(3.1.11).
-/

public section

namespace Dockery.Proof

open Set Filter Topology MeasureTheory

variable {n N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- Partial weighted masses `Uᵢ = ∑_{j ≤ i} wⱼ vⱼ` (joint paper (3.1.3), with `m*ⱼ = wⱼ uⱼ`). -/
@[expose] def cumMassFn (w v : Fin N → E → ℝ) (i : Fin N) (x : E) : ℝ :=
  ∑ j ∈ Finset.Iic i, w j x * v j x

/-- The entropy density `S − ∑ᵢ fᵢ log Uᵢ`. -/
@[expose] noncomputable def entropyDensity (w f v : Fin N → E → ℝ) (x : E) : ℝ :=
  ∑ j, v j x - ∑ i, f i x * Real.log (cumMassFn w v i x)

/-- The cumulative entropy `ℰ(t) = ∫_Ω (S − ∑ᵢ fᵢ log Uᵢ)` (joint paper (3.1.11)). -/
@[expose] noncomputable def cumEntropy (Ω : Set E) (w f : Fin N → E → ℝ)
    (u : Fin N → ℝ → E → ℝ) (t : ℝ) : ℝ :=
  ∫ x in Ω, entropyDensity w f (fun j ↦ u j t) x

/-- The time derivative of the entropy density, `∑ⱼ ∂ₜvⱼ − ∑ᵢ fᵢ (∑_{j≤i} wⱼ ∂ₜvⱼ)/Uᵢ`. -/
@[expose] noncomputable def entropyRate (w f v vt : Fin N → E → ℝ) (x : E) : ℝ :=
  ∑ j, vt j x - ∑ i, f i x * (cumMassFn w vt i x / cumMassFn w v i x)

theorem cumMassFn_pos {w v : Fin N → E → ℝ} {x : E} (hw : ∀ j, 0 < w j x)
    (hv : ∀ j, 0 < v j x) (i : Fin N) : 0 < cumMassFn w v i x :=
  Finset.sum_pos (fun j _ ↦ mul_pos (hw j) (hv j)) ⟨i, Finset.mem_Iic.2 le_rfl⟩

/-- Continuity of `(t, x) ↦ Uᵢ(t, x)` on `I × Ω̄`. -/
theorem continuousOn_cumMassFn {Ω : Set E} {I : Set ℝ} {w : Fin N → E → ℝ}
    (hw : ∀ j, ContinuousOn (w j) (closure Ω)) {u : Fin N → ℝ → E → ℝ}
    (hu : ∀ j, ContinuousOn (fun q : ℝ × E ↦ u j q.1 q.2) (I ×ˢ closure Ω)) (i : Fin N) :
    ContinuousOn (fun q : ℝ × E ↦ cumMassFn w (fun j ↦ u j q.1) i q.2) (I ×ˢ closure Ω) := by
  unfold cumMassFn
  refine continuousOn_finsetSum _ fun j _ ↦ ContinuousOn.mul ?_ (hu j)
  exact (hw j).comp continuous_snd.continuousOn fun _ hq ↦ (mem_prod.1 hq).2

/-- **Time derivative of the cumulative entropy.** For `t > 0`, with `uⱼ > 0` on `(0, ∞) × Ω̄`,
`uⱼ` and `∂ₜuⱼ` (extension `ut`) jointly continuous on `(0, ∞) × Ω̄`, weights `w > 0` and
coefficients `f` continuous on `Ω̄`:
`ℰ'(t) = ∫_Ω (∑ⱼ ∂ₜuⱼ − ∑ᵢ fᵢ (∑_{j≤i} wⱼ ∂ₜuⱼ)/Uᵢ)`. -/
theorem hasDerivAt_cumEntropy {Ω : Set E} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {w f : Fin N → E → ℝ} (hw : ∀ j, ContinuousOn (w j) (closure Ω))
    (hw_pos : ∀ j, ∀ x ∈ closure Ω, 0 < w j x) (hf : ∀ i, ContinuousOn (f i) (closure Ω))
    {u ut : Fin N → ℝ → E → ℝ}
    (hu : ∀ j, ContinuousOn (fun q : ℝ × E ↦ u j q.1 q.2) (Ioi 0 ×ˢ closure Ω))
    (hu_pos : ∀ j, ∀ t > (0 : ℝ), ∀ x ∈ closure Ω, 0 < u j t x)
    (hut : ∀ j, ContinuousOn (fun q : ℝ × E ↦ ut j q.1 q.2) (Ioi 0 ×ˢ closure Ω))
    (hderiv : ∀ j, ∀ t > (0 : ℝ), ∀ x ∈ Ω, HasDerivAt (fun s ↦ u j s x) (ut j t x) t)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (cumEntropy Ω w f u)
      (∫ x in Ω, entropyRate w f (fun j ↦ u j t) (fun j ↦ ut j t) x) t := by
  have hU_pos : ∀ i, ∀ q ∈ Ioi (0 : ℝ) ×ˢ closure Ω,
      0 < cumMassFn w (fun j ↦ u j q.1) i q.2 := fun i q hq ↦
    cumMassFn_pos (fun j ↦ hw_pos j q.2 hq.2) (fun j ↦ hu_pos j q.1 hq.1 q.2 hq.2) i
  have hfq : ∀ i, ContinuousOn (fun q : ℝ × E ↦ f i q.2) (Ioi 0 ×ˢ closure Ω) := fun i ↦
    (hf i).comp continuous_snd.continuousOn fun _ hq ↦ (mem_prod.1 hq).2
  -- joint continuity of the density and of its time derivative
  have hGq : ContinuousOn (fun q : ℝ × E ↦ entropyDensity w f (fun j ↦ u j q.1) q.2)
      (Ioi 0 ×ˢ closure Ω) := by
    unfold entropyDensity
    refine (continuousOn_finsetSum _ fun j _ ↦ hu j).sub
      (continuousOn_finsetSum _ fun i _ ↦ (hfq i).mul ?_)
    exact (continuousOn_cumMassFn hw hu i).log fun q hq ↦ (hU_pos i q hq).ne'
  have hGtq : ContinuousOn
      (fun q : ℝ × E ↦ entropyRate w f (fun j ↦ u j q.1) (fun j ↦ ut j q.1) q.2)
      (Ioi 0 ×ˢ closure Ω) := by
    unfold entropyRate
    refine (continuousOn_finsetSum _ fun j _ ↦ hut j).sub
      (continuousOn_finsetSum _ fun i _ ↦ (hfq i).mul ?_)
    exact (continuousOn_cumMassFn hw hut i).div (continuousOn_cumMassFn hw hu i)
      fun q hq ↦ (hU_pos i q hq).ne'
  refine hasDerivAt_setIntegral_of_continuousOn_prod (G := fun t x ↦
      entropyDensity w f (fun j ↦ u j t) x)
    (Gt := fun t x ↦ entropyRate w f (fun j ↦ u j t) (fun j ↦ ut j t) x) hΩo hΩb isOpen_Ioi
    (fun s hs ↦ continuousOn_slice_of_continuousOn_prod
      (G := fun t x ↦ entropyDensity w f (fun j ↦ u j t) x) hGq hs) hGtq ?_ ht
  intro s hs x hx
  have hxc : x ∈ closure Ω := subset_closure hx
  have hUi : ∀ i, HasDerivAt (fun s ↦ cumMassFn w (fun j ↦ u j s) i x)
      (cumMassFn w (fun j ↦ ut j s) i x) s := fun i ↦ by
    unfold cumMassFn
    exact HasDerivAt.fun_sum fun j _ ↦ (hderiv j s hs x hx).const_mul (w j x)
  unfold entropyDensity entropyRate
  refine (HasDerivAt.fun_sum fun j _ ↦ hderiv j s hs x hx).sub
    (HasDerivAt.fun_sum fun i _ ↦ ?_)
  have hpos : 0 < cumMassFn w (fun j ↦ u j s) i x := hU_pos i (s, x) ⟨hs, hxc⟩
  exact ((hUi i).log hpos.ne').const_mul (f i x)

/-- **The entropy is bounded below**. If `uⱼ ≥ 0` on `Ω`, `0 ≤ fᵢ ≤ F` on `Ω`,
`0 < Uᵢ ≤ K` on `Ω`, and the density is integrable on `Ω`, then `ℰ(t) ≥ −N F |log K| |Ω|`. -/
theorem cumEntropy_ge {Ω : Set E} (hΩo : IsOpen Ω) {w f : Fin N → E → ℝ}
    {u : Fin N → ℝ → E → ℝ} {t F K : ℝ}
    (hint : IntegrableOn (entropyDensity w f (fun j ↦ u j t)) Ω)
    (hfin : volume Ω < ⊤)
    (hu : ∀ j, ∀ x ∈ Ω, 0 ≤ u j t x) (hf : ∀ i, ∀ x ∈ Ω, 0 ≤ f i x ∧ f i x ≤ F)
    (hU : ∀ i, ∀ x ∈ Ω, 0 < cumMassFn w (fun j ↦ u j t) i x ∧
      cumMassFn w (fun j ↦ u j t) i x ≤ K) :
    -(N * F * |Real.log K| * volume.real Ω) ≤ cumEntropy Ω w f u t := by
  have hpt : ∀ x ∈ Ω, -(N * F * |Real.log K|) ≤ entropyDensity w f (fun j ↦ u j t) x := by
    intro x hx
    unfold entropyDensity
    have hS : 0 ≤ ∑ j, u j t x := Finset.sum_nonneg fun j _ ↦ hu j x hx
    have hterm : ∀ i, f i x * Real.log (cumMassFn w (fun j ↦ u j t) i x) ≤ F * |Real.log K| := by
      intro i
      obtain ⟨hf0, hfF⟩ := hf i x hx
      obtain ⟨hU0, hUK⟩ := hU i x hx
      have hlog : Real.log (cumMassFn w (fun j ↦ u j t) i x) ≤ |Real.log K| :=
        (Real.log_le_log hU0 hUK).trans (le_abs_self _)
      calc f i x * Real.log (cumMassFn w (fun j ↦ u j t) i x) ≤ f i x * |Real.log K| :=
            mul_le_mul_of_nonneg_left hlog hf0
        _ ≤ F * |Real.log K| := mul_le_mul_of_nonneg_right hfF (abs_nonneg _)
    have hsum : ∑ i, f i x * Real.log (cumMassFn w (fun j ↦ u j t) i x) ≤
        N * (F * |Real.log K|) := by
      calc _ ≤ ∑ _i : Fin N, F * |Real.log K| := Finset.sum_le_sum fun i _ ↦ hterm i
        _ = N * (F * |Real.log K|) := by simp
    nlinarith
  have hconst := setIntegral_mono_on (μ := volume) (integrableOn_const hfin.ne) hint
    hΩo.measurableSet hpt
  rw [setIntegral_const, smul_eq_mul] at hconst
  unfold cumEntropy
  linarith [hconst]

end Dockery.Proof
