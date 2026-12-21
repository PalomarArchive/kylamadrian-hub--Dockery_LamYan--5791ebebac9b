/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Frozen.Defs.IsClassicalSolution
public import Dockery.Frozen.Defs.IsPositiveSteadyState
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# A pointwise Neumann class for the weak maximum principle

The weak maximum principle only uses pointwise information: continuity on `[a, b] × Ω̄`,
differentiability in `t` and `C²` regularity in `x` inside the cylinder, and a Neumann trace
slice by slice. `IsNeumannSlab a b Ω z` records exactly this; it contains the frozen class
(`IsParabolicC21On` + `HasNeumannTrace` + continuity up to the bottom), every species of an
`IsClassicalSolution`, and differences of such functions. `IsNeumannFn Ω w` is the elliptic
analogue (it contains `IsPositiveSteadyState`).

## Main declarations

* `Dockery.Internal.Bridge.IsNeumannSlab`, `Dockery.Internal.Bridge.IsNeumannFn`.
* `IsNeumannSlab.of_frozen`, `IsNeumannSlab.of_isClassicalSolution`, `IsNeumannSlab.sub`,
  `IsNeumannSlab.sub_time`, `IsNeumannSlab.mono`.
* `IsNeumannFn.of_isPositiveSteadyState`, `IsNeumannFn.sub`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, (1.1)–(1.2).
* G. M. Lieberman, *Second Order Parabolic Differential Equations*, World Scientific, 1996,
  Ch. II, Section 1.
-/

public section

namespace Dockery.Internal.Bridge

open Set Filter Topology TauCeti.PDE ReactionDiffusionLib.LamLou
open scoped NNReal Laplacian

variable {n : ℕ}

/-- `𝔼` is `EuclideanSpace ℝ (Fin n)` for the ambient `n`. -/
local macro "𝔼" : term => `(EuclideanSpace ℝ (Fin $(Lean.mkIdent `n)))

/-- **Pointwise Neumann class on `[a, b] × Ω̄`.** `z` is continuous on `[a, b] × Ω̄`; for
`t ∈ (a, b)`: `z(·, x)` is differentiable at `t` (`x ∈ Ω`), `z(t, ·) ∈ C²(Ω)`, and `D_x z(t, ·)`
extends continuously to `Ω̄` with `D_x z(t, x) ν(x) = 0` on `∂Ω`. -/
@[expose] def IsNeumannSlab (a b : ℝ) (Ω : Set 𝔼) (z : ℝ → 𝔼 → ℝ) : Prop :=
  ContinuousOn (fun q : ℝ × 𝔼 ↦ z q.1 q.2) (Icc a b ×ˢ closure Ω) ∧
    (∀ t ∈ Ioo a b, ∀ x ∈ Ω, DifferentiableAt ℝ (fun s ↦ z s x) t) ∧
    (∀ t ∈ Ioo a b, ContDiffOn ℝ 2 (z t) Ω) ∧
    ∀ t ∈ Ioo a b, ∃ Dz : 𝔼 → 𝔼 →L[ℝ] ℝ, ContinuousOn Dz (closure Ω) ∧
      EqOn Dz (fderiv ℝ (z t)) Ω ∧ ∀ x ∈ frontier Ω, Dz x (inwardUnitNormal Ω x) = 0

/-- **Pointwise elliptic Neumann class.** `w ∈ C(Ω̄) ∩ C²(Ω)` and `Dw` extends continuously to
`Ω̄` with `Dw(x) ν(x) = 0` on `∂Ω`. -/
@[expose] def IsNeumannFn (Ω : Set 𝔼) (w : 𝔼 → ℝ) : Prop :=
  ContinuousOn w (closure Ω) ∧ ContDiffOn ℝ 2 w Ω ∧
    ∃ Dw : 𝔼 → 𝔼 →L[ℝ] ℝ, ContinuousOn Dw (closure Ω) ∧
      EqOn Dw (fderiv ℝ w) Ω ∧ ∀ x ∈ frontier Ω, Dw x (inwardUnitNormal Ω x) = 0

namespace IsNeumannSlab

variable {a b : ℝ} {Ω : Set 𝔼} {z w : ℝ → 𝔼 → ℝ}

/-- The frozen class (`C^{2,1}` and Neumann trace on an open time set `I ⊇ (a, b)`, continuity
on `[a, b] × Ω̄`) is contained in `IsNeumannSlab`. -/
theorem of_frozen {I : Set ℝ} (hI : Ioo a b ⊆ I)
    (hzc : ContinuousOn (fun q : ℝ × 𝔼 ↦ z q.1 q.2) (Icc a b ×ˢ closure Ω))
    (hz : Dockery.IsParabolicC21On I Ω z) (hzN : Dockery.HasNeumannTrace I Ω z) :
    IsNeumannSlab a b Ω z := by
  obtain ⟨Dz, hDc, hDeq, hDν⟩ := hzN
  refine ⟨hzc, fun t ht x hx ↦ hz.1 t (hI ht) x hx, fun t ht ↦ hz.2.1 t (hI ht),
    fun t ht ↦ ⟨Dz t, ?_, hDeq t (hI ht), fun x hx ↦ ?_⟩⟩
  · have hmap : MapsTo (fun x : 𝔼 ↦ (t, x)) (closure Ω) (I ×ˢ closure Ω) :=
      fun x hx ↦ ⟨hI ht, hx⟩
    exact hDc.comp (continuousOn_const.prodMk continuousOn_id) hmap
  · have h := hDν t (hI ht) x hx
    rw [map_neg] at h
    exact neg_eq_zero.mp h

/-- Every species of a classical solution of (1.1) is in `IsNeumannSlab a b` for `0 ≤ a`. -/
theorem of_isClassicalSolution {N : ℕ} {m : 𝔼 → ℝ} {d : Fin N → ℝ} {u₀ : Fin N → 𝔼 → ℝ}
    {u : Fin N → ℝ → 𝔼 → ℝ} (hu : Dockery.IsClassicalSolution Ω m d u₀ u) (i : Fin N)
    (ha : 0 ≤ a) : IsNeumannSlab a b Ω (u i) := by
  obtain ⟨hc, -, hreg, hN, -⟩ := hu i
  refine of_frozen (fun t ht ↦ (mem_Ioi.2 (ha.trans_lt ht.1))) ?_ hreg hN
  exact hc.mono (prod_mono (fun t ht ↦ mem_Ici.2 (ha.trans ht.1)) subset_rfl)

/-- Restriction to a smaller time interval. -/
theorem mono {a' b' : ℝ} (hz : IsNeumannSlab a b Ω z) (ha : a ≤ a') (hb : b' ≤ b) :
    IsNeumannSlab a' b' Ω z := by
  have hsub : Ioo a' b' ⊆ Ioo a b := Ioo_subset_Ioo ha hb
  exact ⟨hz.1.mono (prod_mono (Icc_subset_Icc ha hb) subset_rfl),
    fun t ht ↦ hz.2.1 t (hsub ht), fun t ht ↦ hz.2.2.1 t (hsub ht),
    fun t ht ↦ hz.2.2.2 t (hsub ht)⟩

/-- Differences stay in the class (needs `Ω` open). -/
theorem sub (hΩ : IsOpen Ω) (hz : IsNeumannSlab a b Ω z) (hw : IsNeumannSlab a b Ω w) :
    IsNeumannSlab a b Ω (z - w) := by
  refine ⟨?_, fun t ht x hx ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · exact hz.1.sub hw.1
  · exact (hz.2.1 t ht x hx).sub (hw.2.1 t ht x hx)
  · exact (hz.2.2.1 t ht).sub (hw.2.2.1 t ht)
  · obtain ⟨Dz, hDzc, hDzeq, hDzν⟩ := hz.2.2.2 t ht
    obtain ⟨Dw, hDwc, hDweq, hDwν⟩ := hw.2.2.2 t ht
    refine ⟨fun x ↦ Dz x - Dw x, hDzc.sub hDwc, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have h1 : DifferentiableAt ℝ (z t) x :=
        ((hz.2.2.1 t ht).differentiableOn (by norm_num)).differentiableAt (hΩ.mem_nhds hx)
      have h2 : DifferentiableAt ℝ (w t) x :=
        ((hw.2.2.1 t ht).differentiableOn (by norm_num)).differentiableAt (hΩ.mem_nhds hx)
      simp only [Pi.sub_apply]
      rw [fderiv_sub h1 h2]
      simp [hDzeq hx, hDweq hx]
    · simp [hDzν x hx, hDwν x hx]

/-- Negation stays in the class. -/
theorem neg (hz : IsNeumannSlab a b Ω z) : IsNeumannSlab a b Ω (-z) := by
  refine ⟨hz.1.neg, fun t ht x hx ↦ (hz.2.1 t ht x hx).neg, fun t ht ↦ (hz.2.2.1 t ht).neg,
    fun t ht ↦ ?_⟩
  obtain ⟨Dz, hDzc, hDzeq, hDzν⟩ := hz.2.2.2 t ht
  refine ⟨fun x ↦ -Dz x, hDzc.neg, fun x hx ↦ ?_, fun x hx ↦ by simp [hDzν x hx]⟩
  simp only [Pi.neg_apply]
  rw [fderiv_neg, hDzeq hx]

/-- Subtracting a function of time only (differentiable on `(a, b)`, continuous on `[a, b]`)
stays in the class. -/
theorem sub_time {φ : ℝ → ℝ} (hz : IsNeumannSlab a b Ω z) (hφc : ContinuousOn φ (Icc a b))
    (hφd : ∀ t ∈ Ioo a b, DifferentiableAt ℝ φ t) :
    IsNeumannSlab a b Ω (fun t x ↦ z t x - φ t) := by
  refine ⟨?_, fun t ht x hx ↦ (hz.2.1 t ht x hx).sub (hφd t ht), fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · exact hz.1.sub (hφc.comp continuousOn_fst fun q hq ↦ hq.1)
  · exact (hz.2.2.1 t ht).sub contDiffOn_const
  · obtain ⟨Dz, hDzc, hDzeq, hDzν⟩ := hz.2.2.2 t ht
    refine ⟨Dz, hDzc, fun x hx ↦ ?_, hDzν⟩
    rw [hDzeq hx, fderiv_sub_const]

end IsNeumannSlab

namespace IsNeumannFn

variable {Ω : Set 𝔼} {v w : 𝔼 → ℝ}

/-- A positive steady state (1.2) is in the elliptic class. -/
theorem of_isPositiveSteadyState {m : 𝔼 → ℝ} {d : ℝ}
    (hθ : Dockery.IsPositiveSteadyState Ω m d w) : IsNeumannFn Ω w := by
  obtain ⟨⟨h2, hc, Dw, hDc, hDeq, -, hbc⟩, -⟩ := hθ
  refine ⟨hc, h2, Dw, hDc, hDeq, fun x hx ↦ ?_⟩
  have h := hbc x hx
  simp only [map_neg, zero_mul, add_zero] at h
  exact neg_eq_zero.mp h

/-- Differences stay in the class (needs `Ω` open). -/
theorem sub (hΩ : IsOpen Ω) (hv : IsNeumannFn Ω v) (hw : IsNeumannFn Ω w) :
    IsNeumannFn Ω (v - w) := by
  obtain ⟨hvc, hv2, Dv, hDvc, hDveq, hDvν⟩ := hv
  obtain ⟨hwc, hw2, Dw, hDwc, hDweq, hDwν⟩ := hw
  refine ⟨hvc.sub hwc, hv2.sub hw2, fun x ↦ Dv x - Dw x, hDvc.sub hDwc, fun x hx ↦ ?_,
    fun x hx ↦ by simp [hDvν x hx, hDwν x hx]⟩
  have h1 : DifferentiableAt ℝ v x :=
    (hv2.differentiableOn (by norm_num)).differentiableAt (hΩ.mem_nhds hx)
  have h2 : DifferentiableAt ℝ w x :=
    (hw2.differentiableOn (by norm_num)).differentiableAt (hΩ.mem_nhds hx)
  rw [fderiv_sub h1 h2]
  simp [hDveq hx, hDweq hx]

end IsNeumannFn

end Dockery.Internal.Bridge
