/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Mixture.Tilt.Variations
public import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Exponential decay of the tilted family (cf. joint paper, Lemma 4.1.2)

For the exponentially tilted family (joint paper, §4.1) at one spatial point (finite index set `S`,
positive masses `vᵢ`, rates `0 ≤ kᵢ ≤ q`, some rate `k_{i₀} = 0`, every nonzero rate `≥ κ > 0`),
the tilted mass stays above `v_{i₀}`, and `M`, `V`, `Y_s = -δ_{∇v}M` and `Y_ss` are
`O(e^{-κs})` as `s → ∞`, while `Y` stays bounded. All these quantities are continuous in `s`.

## Main statements

* `Dockery.Proof.varVecS`: `∂_s δ_gM = ∑ e^{-skᵢ}(V - (kᵢ - M)²)/U · gᵢ`.
* `Dockery.Proof.hasDerivAt_varVec`: that derivative.
* `Dockery.Proof.TiltData`: the standing hypotheses on the family.
* `Dockery.Proof.TiltData.isBigO_tiltMean`, `isBigO_tiltVar`, `isBigO_varVec`,
  `isBigO_varVecS` (`O(e^{-κs})`), `isBigO_tiltVec` (`O(1)`).

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §4.1,
  Lemma 4.1.2 (decay in `σ`, (4.1.8)).
-/

public section

namespace Dockery.Proof

open Finset Real Filter Asymptotics Dockery.Internal.ALG2 Dockery.Internal.ALG7

variable {ι : Type*} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `∂_s δ_gM = ∑ᵢ e^{-skᵢ}(V - (kᵢ - M)²)/U · gᵢ` (so `Y_ss = -varVecS`). -/
@[expose] noncomputable def varVecS (S : Finset ι) (k v : ι → ℝ) (s : ℝ) (g : ι → E) : E :=
  ∑ i ∈ S, (exp (-s * k i) * (tiltVar S k v s - (k i - tiltMean S k v s) ^ 2) /
    tiltU S k v s) • g i

/-- The coefficient `∂M/∂vᵢ = e^{-skᵢ}(kᵢ - M)/U` has `s`-derivative
`e^{-skᵢ}(V - (kᵢ - M)²)/U`. -/
theorem hasDerivAt_dMean (S : Finset ι) (k v : ι → ℝ) {s : ℝ} (hU : tiltU S k v s ≠ 0)
    (i : ι) :
    HasDerivAt (fun s => dMean S k v s i)
      (exp (-s * k i) * (tiltVar S k v s - (k i - tiltMean S k v s) ^ 2) / tiltU S k v s)
      s := by
  have he : HasDerivAt (fun s => exp (-s * k i)) (exp (-s * k i) * (-k i)) s := by
    have h1 : HasDerivAt (fun s => -s * k i) (-k i) s := by
      simpa using (hasDerivAt_neg s).mul_const (k i)
    exact h1.exp
  have hM := hasDerivAt_tiltMean S k v hU
  have hUd := hasDerivAt_tiltU S k v s
  have h := (he.fun_mul (hM.const_sub (k i))).fun_div hUd hU
  refine h.congr_deriv ?_
  have hMdef : tiltMean S k v s = tiltZ S k v 1 s / tiltU S k v s := rfl
  rw [hMdef]
  field_simp
  ring

/-- `∂_s δ_gM = varVecS`. -/
theorem hasDerivAt_varVec (S : Finset ι) (k v : ι → ℝ) (g : ι → E) {s : ℝ}
    (hU : tiltU S k v s ≠ 0) :
    HasDerivAt (fun s => varVec S k v s g) (varVecS S k v s g) s := by
  unfold varVec varVecS
  exact HasDerivAt.fun_sum fun i _ => (hasDerivAt_dMean S k v hU i).smul_const (g i)

/-- Standing hypotheses on the tilted family at one spatial point: positive masses, rates in
`[0, q]`, a zero rate at `i₀`, and every nonzero rate at least `κ > 0`. -/
structure TiltData (S : Finset ι) (k v : ι → ℝ) (q κ : ℝ) (i₀ : ι) : Prop where
  pos : ∀ i ∈ S, 0 < v i
  nonneg : ∀ i ∈ S, 0 ≤ k i
  le_q : ∀ i ∈ S, k i ≤ q
  mem : i₀ ∈ S
  zero : k i₀ = 0
  kappa_pos : 0 < κ
  kappa_le : ∀ i ∈ S, k i ≠ 0 → κ ≤ k i

namespace TiltData

variable {S : Finset ι} {k v : ι → ℝ} {q κ : ℝ} {i₀ : ι}

theorem v_nonneg (hT : TiltData S k v q κ i₀) : ∀ i ∈ S, 0 ≤ v i :=
  fun i hi => (hT.pos i hi).le

/-- `U(s) ≥ v_{i₀}` for every `s`. -/
theorem le_tiltU (hT : TiltData S k v q κ i₀) (s : ℝ) : v i₀ ≤ tiltU S k v s := by
  have h := single_le_sum (f := fun i => exp (-s * k i) * v i)
    (fun i hi => mul_nonneg (exp_pos _).le (hT.v_nonneg i hi)) hT.mem
  rw [hT.zero, mul_zero, exp_zero, one_mul] at h
  exact h

theorem tiltU_pos (hT : TiltData S k v q κ i₀) (s : ℝ) : 0 < tiltU S k v s :=
  (hT.pos i₀ hT.mem).trans_le (hT.le_tiltU s)

theorem tiltU_ne (hT : TiltData S k v q κ i₀) (s : ℝ) : tiltU S k v s ≠ 0 :=
  (hT.tiltU_pos s).ne'

theorem q_nonneg (hT : TiltData S k v q κ i₀) : 0 ≤ q :=
  (hT.nonneg i₀ hT.mem).trans (hT.le_q i₀ hT.mem)

theorem bounds (hT : TiltData S k v q κ i₀) (s : ℝ) :
    (0 ≤ tiltMean S k v s ∧ tiltMean S k v s ≤ q) ∧
      (0 ≤ tiltVar S k v s ∧ tiltVar S k v s ≤ tiltMean S k v s * (q - tiltMean S k v s)) :=
  tiltMean_tiltVar_bounds S hT.v_nonneg (hT.tiltU_pos s) hT.nonneg hT.le_q

/-- `e^{-skᵢ} ≤ e^{-κs}` for `s ≥ 0` and `kᵢ ≠ 0`. -/
theorem exp_le (hT : TiltData S k v q κ i₀) {i : ι} (hi : i ∈ S) (hki : k i ≠ 0) {s : ℝ}
    (hs : 0 ≤ s) : exp (-s * k i) ≤ exp (-κ * s) := by
  have := hT.kappa_le i hi hki
  exact exp_le_exp.mpr (by nlinarith)

/-- Decay of `M`: `M(s) ≤ (∑ kᵢvᵢ / v_{i₀}) e^{-κs}` for `s ≥ 0`. -/
theorem tiltMean_le (hT : TiltData S k v q κ i₀) {s : ℝ} (hs : 0 ≤ s) :
    tiltMean S k v s ≤ (∑ i ∈ S, k i * v i) / v i₀ * exp (-κ * s) := by
  have hv0 := hT.pos i₀ hT.mem
  have hZ : tiltZ S k v 1 s ≤ (∑ i ∈ S, k i * v i) * exp (-κ * s) := by
    rw [tiltZ, sum_mul]
    refine sum_le_sum fun i hi => ?_
    rcases eq_or_ne (k i) 0 with h | h
    · simp [h]
    · have := hT.exp_le hi h hs
      have hkv : 0 ≤ k i * v i := mul_nonneg (hT.nonneg i hi) (hT.v_nonneg i hi)
      rw [pow_one]
      nlinarith
  have hZ0 : 0 ≤ tiltZ S k v 1 s := sum_nonneg fun i hi =>
    mul_nonneg (mul_nonneg (exp_pos _).le (hT.v_nonneg i hi)) (pow_nonneg (hT.nonneg i hi) _)
  rw [tiltMean, div_mul_eq_mul_div, div_le_div_iff₀ (hT.tiltU_pos s) hv0]
  calc tiltZ S k v 1 s * v i₀ ≤ tiltZ S k v 1 s * tiltU S k v s :=
        mul_le_mul_of_nonneg_left (hT.le_tiltU s) hZ0
    _ ≤ (∑ i ∈ S, k i * v i) * exp (-κ * s) * tiltU S k v s :=
        mul_le_mul_of_nonneg_right hZ (hT.tiltU_pos s).le

/-- A function bounded by `C e^{-κs}` on `[0, ∞)` is `O(e^{-κs})` at `+∞`. -/
theorem isBigO_of_le_exp {F : Type*} [Norm F] {f : ℝ → F} {C : ℝ}
    (h : ∀ s, 0 ≤ s → ‖f s‖ ≤ C * exp (-κ * s)) :
    f =O[atTop] fun s => exp (-κ * s) := by
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop 0] with s hs
  rw [Real.norm_of_nonneg (exp_pos _).le]
  exact h s hs

/-- A bounded function is `O(1)` at `+∞`. -/
theorem isBigO_one_of_le {F : Type*} [Norm F] {f : ℝ → F} {C : ℝ}
    (h : ∀ s, ‖f s‖ ≤ C) : f =O[atTop] fun _ => (1 : ℝ) := by
  refine IsBigO.of_bound C (Eventually.of_forall fun s => ?_)
  simpa using h s

theorem isBigO_tiltMean (hT : TiltData S k v q κ i₀) :
    (fun s => tiltMean S k v s) =O[atTop] fun s => exp (-κ * s) := by
  refine isBigO_of_le_exp (C := (∑ i ∈ S, k i * v i) / v i₀) fun s hs => ?_
  rw [Real.norm_of_nonneg (hT.bounds s).1.1]
  exact hT.tiltMean_le hs

theorem isBigO_one_tiltMean (hT : TiltData S k v q κ i₀) :
    (fun s => tiltMean S k v s) =O[atTop] fun _ => (1 : ℝ) :=
  isBigO_one_of_le (C := q) fun s => by
    rw [Real.norm_of_nonneg (hT.bounds s).1.1]; exact (hT.bounds s).1.2

theorem isBigO_tiltVar (hT : TiltData S k v q κ i₀) :
    (fun s => tiltVar S k v s) =O[atTop] fun s => exp (-κ * s) := by
  refine isBigO_of_le_exp (C := q * ((∑ i ∈ S, k i * v i) / v i₀)) fun s hs => ?_
  obtain ⟨⟨hM0, hMq⟩, hV0, hV⟩ := hT.bounds s
  rw [Real.norm_of_nonneg hV0]
  have hq := hT.q_nonneg
  have h1 := hT.tiltMean_le hs
  calc tiltVar S k v s ≤ tiltMean S k v s * (q - tiltMean S k v s) := hV
    _ ≤ q * tiltMean S k v s := by nlinarith
    _ ≤ q * ((∑ i ∈ S, k i * v i) / v i₀ * exp (-κ * s)) := mul_le_mul_of_nonneg_left h1 hq
    _ = _ := by ring

theorem isBigO_one_tiltVar (hT : TiltData S k v q κ i₀) :
    (fun s => tiltVar S k v s) =O[atTop] fun _ => (1 : ℝ) :=
  isBigO_one_of_le (C := q * q) fun s => by
    obtain ⟨⟨hM0, hMq⟩, hV0, hV⟩ := hT.bounds s
    rw [Real.norm_of_nonneg hV0]
    have := hT.q_nonneg
    nlinarith

/-- `Y = ∑ e^{-skᵢ}gᵢ/U` is bounded by `∑‖gᵢ‖/v_{i₀}` for `s ≥ 0`. -/
theorem norm_tiltVec_le (hT : TiltData S k v q κ i₀) (g : ι → E) {s : ℝ} (hs : 0 ≤ s) :
    ‖tiltVec S k v g s‖ ≤ (∑ i ∈ S, ‖g i‖) / v i₀ := by
  have hv0 := hT.pos i₀ hT.mem
  have hU := hT.tiltU_pos s
  rw [tiltVec, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hU).le, inv_mul_eq_div,
    div_le_div_iff₀ hU hv0]
  have hsum : ‖∑ i ∈ S, exp (-s * k i) • g i‖ ≤ ∑ i ∈ S, ‖g i‖ := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
    rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le]
    have : exp (-s * k i) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [hT.nonneg i hi])
    exact mul_le_of_le_one_left (norm_nonneg _) this
  calc ‖∑ i ∈ S, exp (-s * k i) • g i‖ * v i₀ ≤ (∑ i ∈ S, ‖g i‖) * v i₀ :=
        mul_le_mul_of_nonneg_right hsum hv0.le
    _ ≤ (∑ i ∈ S, ‖g i‖) * tiltU S k v s :=
        mul_le_mul_of_nonneg_left (hT.le_tiltU s) (sum_nonneg fun i _ => norm_nonneg _)

theorem isBigO_tiltVec (hT : TiltData S k v q κ i₀) (g : ι → E) :
    (fun s => tiltVec S k v g s) =O[atTop] fun _ => (1 : ℝ) := by
  refine IsBigO.of_bound ((∑ i ∈ S, ‖g i‖) / v i₀) ?_
  filter_upwards [eventually_ge_atTop 0] with s hs
  simpa using hT.norm_tiltVec_le g hs

/-- A per-coefficient bound gives a bound on `∑ cᵢ(s) gᵢ`. -/
theorem norm_sum_smul_le {c : ι → ℝ → ℝ} (g : ι → E) {s B : ℝ}
    (hc : ∀ i ∈ S, |c i s| ≤ B) : ‖∑ i ∈ S, c i s • g i‖ ≤ B * ∑ i ∈ S, ‖g i‖ := by
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hc i hi) (norm_nonneg _)

/-- `|∂M/∂vᵢ| ≤ (q + C₁)e^{-κs}/v_{i₀}` for `s ≥ 0`, `C₁ = ∑ kᵢvᵢ/v_{i₀}`. -/
theorem abs_dMean_le (hT : TiltData S k v q κ i₀) {s : ℝ} (hs : 0 ≤ s) {i : ι} (hi : i ∈ S) :
    |dMean S k v s i| ≤
      (q + (∑ i ∈ S, k i * v i) / v i₀) / v i₀ * exp (-κ * s) := by
  have hv0 := hT.pos i₀ hT.mem
  have hU := hT.tiltU_pos s
  obtain ⟨⟨hM0, hMq⟩, -, -⟩ := hT.bounds s
  have hM := hT.tiltMean_le hs
  set C₁ := (∑ i ∈ S, k i * v i) / v i₀
  have hC₁ : 0 ≤ C₁ := div_nonneg (sum_nonneg fun i hi =>
    mul_nonneg (hT.nonneg i hi) (hT.v_nonneg i hi)) hv0.le
  have hq := hT.q_nonneg
  have hex := (exp_pos (-κ * s)).le
  have hnum : exp (-s * k i) * |k i - tiltMean S k v s| ≤ (q + C₁) * exp (-κ * s) := by
    rcases eq_or_ne (k i) 0 with h | h
    · rw [h, zero_sub, abs_neg, abs_of_nonneg hM0]
      simp only [mul_zero, exp_zero, one_mul]
      nlinarith
    · have he := hT.exp_le hi h hs
      have hk := hT.nonneg i hi
      have hkq := hT.le_q i hi
      have hab : |k i - tiltMean S k v s| ≤ q := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      calc exp (-s * k i) * |k i - tiltMean S k v s| ≤ exp (-κ * s) * q :=
            mul_le_mul he hab (abs_nonneg _) hex
        _ ≤ (q + C₁) * exp (-κ * s) := by nlinarith
  rw [dMean, abs_div, abs_mul, abs_of_pos (exp_pos _), abs_of_pos hU, div_le_iff₀ hU]
  calc exp (-s * k i) * |k i - tiltMean S k v s| ≤ (q + C₁) * exp (-κ * s) := hnum
    _ = (q + C₁) / v i₀ * exp (-κ * s) * v i₀ := by field_simp
    _ ≤ (q + C₁) / v i₀ * exp (-κ * s) * tiltU S k v s :=
        mul_le_mul_of_nonneg_left (hT.le_tiltU s) (by positivity)

theorem isBigO_varVec (hT : TiltData S k v q κ i₀) (g : ι → E) :
    (fun s => varVec S k v s g) =O[atTop] fun s => exp (-κ * s) := by
  refine isBigO_of_le_exp (C := (q + (∑ i ∈ S, k i * v i) / v i₀) / v i₀ *
    ∑ i ∈ S, ‖g i‖) fun s hs => ?_
  rw [varVec, mul_right_comm]
  exact norm_sum_smul_le (c := fun i s => dMean S k v s i) g fun i hi => hT.abs_dMean_le hs hi

/-- `|e^{-skᵢ}(V - (kᵢ - M)²)/U| ≤ 2q(q + C₁)e^{-κs}/v_{i₀}` for `s ≥ 0`. -/
theorem abs_dMeanS_le (hT : TiltData S k v q κ i₀) {s : ℝ} (hs : 0 ≤ s) {i : ι} (hi : i ∈ S) :
    |exp (-s * k i) * (tiltVar S k v s - (k i - tiltMean S k v s) ^ 2) / tiltU S k v s| ≤
      2 * q * (q + (∑ i ∈ S, k i * v i) / v i₀) / v i₀ * exp (-κ * s) := by
  have hv0 := hT.pos i₀ hT.mem
  have hU := hT.tiltU_pos s
  obtain ⟨⟨hM0, hMq⟩, hV0, hV⟩ := hT.bounds s
  have hM := hT.tiltMean_le hs
  set C₁ := (∑ i ∈ S, k i * v i) / v i₀
  have hC₁ : 0 ≤ C₁ := div_nonneg (sum_nonneg fun i hi =>
    mul_nonneg (hT.nonneg i hi) (hT.v_nonneg i hi)) hv0.le
  have hq := hT.q_nonneg
  have hex := (exp_pos (-κ * s)).le
  set M := tiltMean S k v s
  set V := tiltVar S k v s
  have hVq : V ≤ q * M := by nlinarith
  have hnum : exp (-s * k i) * |V - (k i - M) ^ 2| ≤ 2 * q * (q + C₁) * exp (-κ * s) := by
    rcases eq_or_ne (k i) 0 with h | h
    · rw [h]
      simp only [mul_zero, exp_zero, one_mul, zero_sub, neg_sq]
      have h1 : |V - M ^ 2| ≤ V + M ^ 2 := by
        rw [abs_le]; constructor <;> nlinarith
      have h2 : V + M ^ 2 ≤ 2 * q * M := by nlinarith
      have h3 : 2 * q * M ≤ 2 * q * (C₁ * exp (-κ * s)) := by nlinarith
      nlinarith [mul_nonneg (mul_nonneg hq hq) hex]
    · have he := hT.exp_le hi h hs
      have hk := hT.nonneg i hi
      have hkq := hT.le_q i hi
      have hab : |V - (k i - M) ^ 2| ≤ 2 * q * q := by
        rw [abs_le]; constructor <;> nlinarith
      calc exp (-s * k i) * |V - (k i - M) ^ 2| ≤ exp (-κ * s) * (2 * q * q) :=
            mul_le_mul he hab (abs_nonneg _) hex
        _ ≤ 2 * q * (q + C₁) * exp (-κ * s) := by nlinarith
  rw [abs_div, abs_mul, abs_of_pos (exp_pos _), abs_of_pos hU, div_le_iff₀ hU]
  calc exp (-s * k i) * |V - (k i - M) ^ 2| ≤ 2 * q * (q + C₁) * exp (-κ * s) := hnum
    _ = 2 * q * (q + C₁) / v i₀ * exp (-κ * s) * v i₀ := by field_simp
    _ ≤ 2 * q * (q + C₁) / v i₀ * exp (-κ * s) * tiltU S k v s :=
        mul_le_mul_of_nonneg_left (hT.le_tiltU s) (by positivity)

theorem isBigO_varVecS (hT : TiltData S k v q κ i₀) (g : ι → E) :
    (fun s => varVecS S k v s g) =O[atTop] fun s => exp (-κ * s) := by
  refine isBigO_of_le_exp (C := 2 * q * (q + (∑ i ∈ S, k i * v i) / v i₀) / v i₀ *
    ∑ i ∈ S, ‖g i‖) fun s hs => ?_
  rw [varVecS, mul_right_comm]
  exact norm_sum_smul_le (c := fun i s => exp (-s * k i) *
    (tiltVar S k v s - (k i - tiltMean S k v s) ^ 2) / tiltU S k v s) g
    fun i hi => hT.abs_dMeanS_le hs hi

/-! ### Continuity in `s` -/

theorem continuous_tiltU (S : Finset ι) (k v : ι → ℝ) : Continuous fun s => tiltU S k v s :=
  continuous_iff_continuousAt.mpr fun s => (hasDerivAt_tiltU S k v s).continuousAt

theorem continuous_tiltMean (hT : TiltData S k v q κ i₀) :
    Continuous fun s => tiltMean S k v s :=
  continuous_iff_continuousAt.mpr fun s =>
    (hasDerivAt_tiltMean S k v (hT.tiltU_ne s)).continuousAt

theorem continuous_tiltVar (hT : TiltData S k v q κ i₀) :
    Continuous fun s => tiltVar S k v s :=
  continuous_iff_continuousAt.mpr fun s =>
    (hasDerivAt_tiltVar S k v (hT.tiltU_ne s)).continuousAt

theorem continuous_tiltVec (hT : TiltData S k v q κ i₀) (g : ι → E) :
    Continuous fun s => tiltVec S k v g s :=
  continuous_iff_continuousAt.mpr fun s =>
    (hasDerivAt_tiltVec S k v g (hT.tiltU_ne s)).continuousAt

theorem continuous_varVec (hT : TiltData S k v q κ i₀) (g : ι → E) :
    Continuous fun s => varVec S k v s g :=
  continuous_iff_continuousAt.mpr fun s =>
    (hasDerivAt_varVec S k v g (hT.tiltU_ne s)).continuousAt

theorem continuous_varVecS (hT : TiltData S k v q κ i₀) (g : ι → E) :
    Continuous fun s => varVecS S k v s g := by
  unfold varVecS
  refine continuous_finsetSum _ fun i _ => Continuous.smul ?_ continuous_const
  refine Continuous.div ?_ (continuous_tiltU S k v) hT.tiltU_ne
  exact (continuous_exp.comp (continuous_neg.mul continuous_const)).mul
    ((hT.continuous_tiltVar).sub ((continuous_const.sub hT.continuous_tiltMean).pow 2))

end TiltData

end Dockery.Proof
