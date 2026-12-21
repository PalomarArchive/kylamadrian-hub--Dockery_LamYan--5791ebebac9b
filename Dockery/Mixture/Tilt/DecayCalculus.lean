/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# A small calculus of exponential decay at `+∞`

The exponential-mixture argument integrates expressions in `M, V, Y, Y_s, Y_ss` over
`s ∈ (0, ∞)`, which is justified by their exponential decay (joint paper, Lemma 4.1.2). We
record, for a fixed rate `κ`, which functions are `O(e^{-κs})` (`ExpDecayAt`) and which are
`O(1)` (`EventuallyBdd`) at `+∞`, closure under the algebraic operations used in the
`s`-integrals of `−ℋ'`, and the two consequences used there: integrability on `(0, ∞)` of
continuous decaying functions and their limit `0` at `+∞`.

## Main statements

* `Dockery.Proof.ExpDecayAt`, `Dockery.Proof.EventuallyBdd`.
* `Dockery.Proof.ExpDecayAt.integrableOn`, `Dockery.Proof.ExpDecayAt.tendsto_zero`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §4.1,
  Lemma 4.1.2; Appendix C, (C.4)–(C.10).
-/

public section

namespace Dockery.Proof

open Filter Asymptotics Real Set MeasureTheory Topology
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {κ : ℝ}

/-- `f = O(e^{-κs})` as `s → +∞`. -/
abbrev ExpDecayAt (κ : ℝ) {F : Type*} [Norm F] (f : ℝ → F) : Prop :=
  f =O[atTop] fun s => exp (-κ * s)

/-- `f = O(1)` as `s → +∞`. -/
abbrev EventuallyBdd {F : Type*} [Norm F] (f : ℝ → F) : Prop :=
  f =O[atTop] fun _ => (1 : ℝ)

theorem eventuallyBdd_const {F : Type*} [NormedAddCommGroup F] (c : F) :
    EventuallyBdd fun _ : ℝ => c :=
  isBigO_const_const c one_ne_zero atTop

theorem ExpDecayAt.eventuallyBdd {F : Type*} [Norm F] {f : ℝ → F} (hκ : 0 ≤ κ)
    (hf : ExpDecayAt κ f) : EventuallyBdd f := by
  refine hf.trans (IsBigO.of_bound 1 ?_)
  filter_upwards [eventually_ge_atTop 0] with s hs
  rw [Real.norm_of_nonneg (exp_pos _).le, norm_one, one_mul, exp_le_one_iff]
  nlinarith

theorem ExpDecayAt.mul_bdd {f g : ℝ → ℝ} (hf : ExpDecayAt κ f) (hg : EventuallyBdd g) :
    ExpDecayAt κ fun s => f s * g s := by
  have h := IsBigO.mul hf hg
  simp only [mul_one] at h
  exact h

theorem EventuallyBdd.mul_dec {f g : ℝ → ℝ} (hf : EventuallyBdd f) (hg : ExpDecayAt κ g) :
    ExpDecayAt κ fun s => f s * g s := by
  have h := IsBigO.mul hf hg
  simp only [one_mul] at h
  exact h

theorem EventuallyBdd.mul {f g : ℝ → ℝ} (hf : EventuallyBdd f) (hg : EventuallyBdd g) :
    EventuallyBdd fun s => f s * g s := by
  have h := IsBigO.mul hf hg
  simp only [mul_one] at h
  exact h

theorem ExpDecayAt.smul_bdd {f : ℝ → ℝ} {g : ℝ → E} (hf : ExpDecayAt κ f)
    (hg : EventuallyBdd g) : ExpDecayAt κ fun s => f s • g s := by
  have h := IsBigO.smul hf hg
  simp only [smul_eq_mul, mul_one] at h
  exact h

theorem EventuallyBdd.smul_dec {f : ℝ → ℝ} {g : ℝ → E} (hf : EventuallyBdd f)
    (hg : ExpDecayAt κ g) : ExpDecayAt κ fun s => f s • g s := by
  have h := IsBigO.smul hf hg
  simp only [smul_eq_mul, one_mul] at h
  exact h

theorem EventuallyBdd.smul {f : ℝ → ℝ} {g : ℝ → E} (hf : EventuallyBdd f)
    (hg : EventuallyBdd g) : EventuallyBdd fun s => f s • g s := by
  have h := IsBigO.smul hf hg
  simp only [smul_eq_mul, mul_one] at h
  exact h

/-- The inner product is dominated by the product of the norms. -/
theorem isBigO_inner (f g : ℝ → E) :
    (fun s => ⟪f s, g s⟫) =O[atTop] fun s => ‖f s‖ * ‖g s‖ := by
  refine IsBigO.of_bound 1 (Eventually.of_forall fun s => ?_)
  rw [one_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  exact abs_real_inner_le_norm _ _

theorem ExpDecayAt.inner_bdd {f g : ℝ → E} (hf : ExpDecayAt κ f) (hg : EventuallyBdd g) :
    ExpDecayAt κ fun s => ⟪f s, g s⟫ :=
  (isBigO_inner f g).trans (ExpDecayAt.mul_bdd hf.norm_left hg.norm_left)

theorem EventuallyBdd.inner_dec {f g : ℝ → E} (hf : EventuallyBdd f) (hg : ExpDecayAt κ g) :
    ExpDecayAt κ fun s => ⟪f s, g s⟫ :=
  (isBigO_inner f g).trans (EventuallyBdd.mul_dec hf.norm_left hg.norm_left)

theorem EventuallyBdd.inner {f g : ℝ → E} (hf : EventuallyBdd f) (hg : EventuallyBdd g) :
    EventuallyBdd fun s => ⟪f s, g s⟫ :=
  (isBigO_inner f g).trans (EventuallyBdd.mul hf.norm_left hg.norm_left)

omit [InnerProductSpace ℝ E] in
theorem ExpDecayAt.norm_sq {f : ℝ → E} (hf : ExpDecayAt κ f) (hb : EventuallyBdd f) :
    ExpDecayAt κ fun s => ‖f s‖ ^ 2 := by
  simpa only [pow_two] using ExpDecayAt.mul_bdd hf.norm_left hb.norm_left

omit [InnerProductSpace ℝ E] in
theorem EventuallyBdd.norm_sq {f : ℝ → E} (hf : EventuallyBdd f) :
    EventuallyBdd fun s => ‖f s‖ ^ 2 := by
  simpa only [pow_two] using EventuallyBdd.mul hf.norm_left hf.norm_left

/-- A continuous real function that is `O(e^{-κs})`, `κ > 0`, is integrable on `(0, ∞)`. -/
theorem ExpDecayAt.integrableOn {f : ℝ → ℝ} (hκ : 0 < κ) (hf : ExpDecayAt κ f)
    (hc : ContinuousOn f (Ici 0)) : IntegrableOn f (Ioi 0) :=
  integrable_of_isBigO_exp_neg hκ hc hf

/-- A function that is `O(e^{-κs})`, `κ > 0`, tends to `0` at `+∞`. -/
theorem ExpDecayAt.tendsto_zero {F : Type*} [NormedAddCommGroup F] {f : ℝ → F} (hκ : 0 < κ)
    (hf : ExpDecayAt κ f) : Tendsto f atTop (𝓝 0) := by
  refine hf.trans_tendsto ?_
  have h : Tendsto (fun s : ℝ => -κ * s) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (by linarith)
  exact tendsto_exp_atBot.comp h

end Dockery.Proof
