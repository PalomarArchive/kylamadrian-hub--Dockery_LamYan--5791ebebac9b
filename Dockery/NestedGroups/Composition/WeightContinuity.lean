/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.NestedGroups.Weights.Calculus
public import Dockery.NestedGroups.Composition.EndpointReduction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuity of the coefficients in `λ`

The integrands of the composition estimate (joint paper, (3.3.4)–(3.3.10)) are products of step
functions with the coefficient functions of the joint paper's (B.1). This file proves that these
coefficients are continuous in `λ` on `[0, 1]`, hence interval integrable there, for every
`ω ∈ [0, .56]`.

* Bridge: the concrete functions of `Dockery.Internal.ALG5` (written as in `Dockery.InputP9`)
  agree with those of `Dockery.Internal.ALG1` (`cT_eq`, `sω_eq`, `rω_eq`, `bω_eq`, `Jj_eq`,
  `Bf_eq`, `Hf_eq`, `Dbarf_eq`, `ff_eq`).
* `continuous_dBar`, `continuousOn_smallF`: `D = ωD̄` and `f` are continuous on `[0, ∞)`.
* `hasDerivAt_tOf`: `t' = r t`, `tDeriv_nonneg`; `theta_mul_tDeriv`: `C = θ t' = ω C̄` with
  `C̄ = b e^{rλ}/(1 + s)` (`Cbarf`), `continuous_Cbarf`.
* `zf_pos`, `zf_lt_one`, `Af_pos`: `0 < z < 1` and `A = (1 - z)D̄ > 0` on `[0, .56] × [0, 1]`
  (the joint paper requires `z ∈ (0, 1)` in (3.3.5); here it is proved).
* `continuousOn_costDensity`, `continuousOn_costDensity₁`: `ωC̄²/(2A)` is continuous on
  `[0, 1]`, and so is `ωC̄²/(2A₁)` where `A₁ > 0` (`lemma41`).
* `continuousOn_gIntegrand`: the integrand of `G = Î₂` ((3.3.9)) is continuous on `[0, L]` for
  `L ∈ [0, 1]`. At `ω = 0` one has `d₀ ≡ 0`, and at `L = 1` the fraction
  `(1 - c)²d₀²/(d₀ + 1 - L)²` is then `0/0`; the convention that the fraction is zero there,
  including at `L = 1`, is Lean's `x / 0 = 0`,
  and the fraction vanishes identically in `λ`, so no integrability problem arises at an
  endpoint. For `ω > 0`, `d₀ > 0` and the denominator is positive on `[0, L]`.
* `intervalIntegrable_*`: the corresponding interval integrability on `[0, 1]`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §3.1 (the weights), §3.3.2–§3.3.3 ((3.3.3)–(3.3.10),
  `C = θ∂_λt_λ = ωC̄`), Appendix B.1.
-/

public section

namespace Dockery.Internal.ALG8

open Set MeasureTheory Real
open Dockery.Internal.ALG1 Dockery.Internal.ALG5

/-! ### The two sets of concrete definitions agree -/

theorem cT_eq : cT = tConst := by norm_num [cT, tConst]

theorem sω_eq (ω : ℝ) : sω ω = sOf ω := by rw [sω, sOf, cT_eq]

theorem rω_eq (ω : ℝ) : rω ω = rOf ω := by rw [rω, rOf, sω_eq, cT_eq]

theorem bω_eq (ω : ℝ) : bω ω = bOf ω := by rw [bω, bOf, rω_eq, cT_eq]

theorem θω_eq (ω : ℝ) : θω ω = thetaOf ω := by rw [θω, thetaOf, cT_eq]

theorem Jj_eq (j : ℕ) (ω x : ℝ) : Jj j ω x = jInt j ω x := by
  simp only [Jj, jInt, sω_eq]

theorem Bf_eq (ω l : ℝ) : Bf ω l = bigB ω l := by rw [Bf, bigB, sω_eq, Jj_eq]

theorem Hf_eq (ω l : ℝ) : Hf ω l = bigH ω l := by rw [Hf, bigH, rω_eq, Bf_eq, sω_eq]

theorem Dbarf_eq (ω l : ℝ) : Dbarf ω l = dBar ω l := by
  rw [Dbarf, dBar, rω_eq, sω_eq, bω_eq, Bf_eq, Jj_eq, Jj_eq]

theorem ff_eq (ω l : ℝ) : ff ω l = smallF ω l := by
  rw [ff, smallF, Hf_eq, Df, Dbarf_eq]

/-! ### Continuity of `D`, `f`, `t'`, `C̄` -/

theorem continuous_dBar (ω : ℝ) : Continuous fun l => dBar ω l := by
  have h0 := continuous_jInt 0 ω
  have h1 := continuous_jInt 1 ω
  have hB := continuous_bigB ω
  have h0' : Continuous fun l : ℝ => jInt 0 ω (l * ω) := h0.comp (by fun_prop)
  have h1' : Continuous fun l : ℝ => jInt 1 ω (l * ω) := h1.comp (by fun_prop)
  unfold dBar
  fun_prop

theorem continuous_bigH (ω : ℝ) : Continuous fun l => bigH ω l := by
  have hB := continuous_bigB ω
  unfold bigH
  fun_prop

/-- `f` is continuous on `[0, ∞)`. -/
theorem continuousOn_smallF (ω : ℝ) : ContinuousOn (fun l => smallF ω l) (Ici 0) := by
  have hH := continuous_bigH ω
  have hD := continuous_dBar ω
  unfold smallF
  refine ContinuousOn.add ?_ ?_
  · exact hH.continuousOn.div (by fun_prop) fun l hl => by
      have : (0 : ℝ) ≤ l := hl
      positivity
  · exact (by fun_prop : Continuous fun l => l * (ω * dBar ω l)).continuousOn.div
      (by fun_prop) fun l hl => by
        have : (0 : ℝ) ≤ l := hl
        positivity

/-- `t' = r t`, `t(λ) = e^{-r(1-λ)}`. -/
theorem hasDerivAt_tOf (ω l : ℝ) : HasDerivAt (fun l => tOf ω l) (rOf ω * tOf ω l) l := by
  have h := (((hasDerivAt_id' l).const_mul (rOf ω)).sub_const (rOf ω)).exp
  unfold tOf
  convert h using 1
  · funext y; congr 1; ring
  · rw [show -(rOf ω * (1 - l)) = rOf ω * l - rOf ω by ring]; ring

theorem rOf_nonneg {ω : ℝ} (h0 : 0 ≤ ω) (h1 : ω ≤ 14 / 25) : 0 ≤ rOf ω := by
  have hs := sOf_bounds h0 h1
  have := rOf_ge (show ω < 1 + tConst by unfold tConst; linarith)
  have : 0 ≤ ω * sOf ω / (1 + sOf ω) := by
    apply div_nonneg (mul_nonneg h0 (by linarith)) (by linarith)
  linarith

/-- `t' ≥ 0`. -/
theorem tDeriv_nonneg {ω : ℝ} (h0 : 0 ≤ ω) (h1 : ω ≤ 14 / 25) (l : ℝ) :
    0 ≤ rOf ω * tOf ω l :=
  mul_nonneg (rOf_nonneg h0 h1) (exp_pos _).le

theorem continuous_tDeriv (ω : ℝ) : Continuous fun l => rOf ω * tOf ω l := by
  unfold tOf
  fun_prop

/-- `C = θ t' = ω C̄`, `C̄ = b e^{rλ}/(1 + s)` (joint paper, (3.3.3), (3.3.5)). -/
theorem theta_mul_tDeriv {ω : ℝ} (h : ω < 1 + tConst) (l : ℝ) :
    thetaOf ω * (rOf ω * tOf ω l) = ω * Cbarf ω l := by
  have hs := one_add_sOf_pos h
  rw [thetaOf_eq h, Cbarf, bω_eq, rω_eq, sω_eq, tOf]
  have e : exp (rOf ω) * exp (-(rOf ω * (1 - l))) = exp (rOf ω * l) := by
    rw [← exp_add]; ring_nf
  rw [rOf_eq_bOf_mul] at e ⊢
  field_simp
  linear_combination (bOf ω * ω) * e

theorem continuous_Cbarf (ω : ℝ) : Continuous fun l => Cbarf ω l := by
  unfold Cbarf
  fun_prop

/-! ### `z`, `A` and the cost densities -/

theorem zf_pos {ω l : ℝ} (hω : ω ∈ Icc (0 : ℝ) 0.56) (hl : l ∈ Icc (0 : ℝ) 1) :
    0 < zf ω l := by
  simp only [zf, sω, cT]
  norm_num
  nlinarith [hω.1, hω.2, hl.1, hl.2]

theorem zf_lt_one {ω l : ℝ} (hω : ω ∈ Icc (0 : ℝ) 0.56) (hl : l ∈ Icc (0 : ℝ) 1) :
    zf ω l < 1 := by
  simp only [zf, sω, cT]
  norm_num
  nlinarith [hω.1, hω.2, hl.1, hl.2]

theorem Af_pos {ω l : ℝ} (hω : ω ∈ Icc (0 : ℝ) 0.56) (hl : l ∈ Icc (0 : ℝ) 1) :
    0 < Af ω l := by
  rw [Af, Dbarf_eq]
  have h1 : ω ≤ 14 / 25 := by have := hω.2; norm_num at this ⊢; linarith
  exact mul_pos (by linarith [zf_lt_one hω hl]) (dBar_pos hω.1 h1 hl.1)

theorem continuous_zf (ω : ℝ) : Continuous fun l => zf ω l := by
  unfold zf
  fun_prop

theorem continuous_Af (ω : ℝ) : Continuous fun l => Af ω l := by
  have hz := continuous_zf ω
  have hD := continuous_dBar ω
  simp only [Af, Dbarf_eq]
  fun_prop

/-- The cost density `ωC̄²/(2A)` (`-Î₃`, (3.3.10)) is continuous on `[0, 1]`. -/
theorem continuousOn_costDensity {ω : ℝ} (hω : ω ∈ Icc (0 : ℝ) 0.56) :
    ContinuousOn (fun l => ω * Cbarf ω l ^ 2 / (2 * Af ω l)) (Icc 0 1) := by
  have hC := continuous_Cbarf ω
  have hA := continuous_Af ω
  exact (by fun_prop : Continuous fun l => ω * Cbarf ω l ^ 2).continuousOn.div
    (by fun_prop : Continuous fun l => 2 * Af ω l).continuousOn
    fun l hl => by have := Af_pos hω hl; positivity

/-- The cost density `ωC̄²/(2A₁)` (in `B_*`, (3.3.10)) is continuous on `[0, 1]` where `A₁ > 0`. -/
theorem continuousOn_costDensity₁ {ω : ℝ} (hA₁ : ∀ l ∈ Icc (0 : ℝ) 1, 0 < A₁f ω l) :
    ContinuousOn (fun l => ω * Cbarf ω l ^ 2 / (2 * A₁f ω l)) (Icc 0 1) := by
  have hC := continuous_Cbarf ω
  have hA := continuous_Af ω
  have hA₁c : Continuous fun l => A₁f ω l := by unfold A₁f; fun_prop
  exact (by fun_prop : Continuous fun l => ω * Cbarf ω l ^ 2).continuousOn.div
    (by fun_prop : Continuous fun l => 2 * A₁f ω l).continuousOn
    fun l hl => by have := hA₁ l hl; positivity

theorem ff_pos {ω l : ℝ} (hω : ω ∈ Icc (0 : ℝ) 0.56) (hl : 0 ≤ l) : 0 < ff ω l := by
  rw [ff_eq]
  exact smallF_pos hω.1 (by have := hω.2; norm_num at this ⊢; linarith) hl

theorem continuousOn_ff (ω : ℝ) : ContinuousOn (fun l => ff ω l) (Ici 0) := by
  simp only [ff_eq]
  exact continuousOn_smallF ω

theorem continuousOn_σf {ω : ℝ} (hω : ω ∈ Icc (0 : ℝ) 0.56) :
    ContinuousOn (fun l => σf ω l) (Ici 0) := by
  have hD : Continuous fun l => Df ω l := by
    simp only [Df, Dbarf_eq]; have := continuous_dBar ω; fun_prop
  exact hD.continuousOn.div (continuousOn_ff ω) fun l hl => (ff_pos hω hl).ne'

theorem d₀f_nonneg {ω l : ℝ} (hω : ω ∈ Icc (0 : ℝ) 0.56) (hl : l ∈ Icc (0 : ℝ) 1) :
    0 ≤ d₀f ω l := by
  have h1 : ω ≤ 14 / 25 := by have := hω.2; norm_num at this ⊢; linarith
  rw [d₀f, σf, Df, Dbarf_eq]
  have := dBar_pos hω.1 h1 hl.1
  have := ff_pos hω hl.1
  have := zf_pos hω hl
  have := hω.1
  positivity

/-- The integrand `f[(1 - c)²d₀²/(d₀ + 1 - L)² - c²]` of `G = Î₂` is continuous on `[0, L]` for
`ω ∈ [0, .56]`, `L ∈ [0, 1]`. -/
theorem continuousOn_gIntegrand {ω L : ℝ} (hω : ω ∈ Icc (0 : ℝ) 0.56)
    (hL : L ∈ Icc (0 : ℝ) 1) :
    ContinuousOn (fun l => ff ω l * ((1 - cf ω l) ^ 2 * d₀f ω l ^ 2 / (d₀f ω l + 1 - L) ^ 2 -
      cf ω l ^ 2)) (Icc 0 L) := by
  have hsub : Icc 0 L ⊆ Ici (0 : ℝ) := fun l hl => hl.1
  have hσ := (continuousOn_σf hω).mono hsub
  have hf := (continuousOn_ff ω).mono hsub
  have hz := (continuous_zf ω).continuousOn (s := Icc 0 L)
  have hc : ContinuousOn (fun l => cf ω l) (Icc 0 L) := by
    simp only [cf]
    exact continuousOn_const.mul (continuousOn_const.sub hσ).abs
  have hd : ContinuousOn (fun l => d₀f ω l) (Icc 0 L) := by
    simp only [d₀f]; exact hz.mul hσ
  rcases eq_or_lt_of_le hω.1 with h0 | h0
  · -- `ω = 0`: `d₀ ≡ 0`, the fraction vanishes identically
    have e : ∀ l, d₀f ω l = 0 := fun l => by simp [d₀f, σf, Df, ← h0]
    simp only [e]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
      zero_sub]
    exact hf.mul (hc.pow 2).neg
  · refine hf.mul (ContinuousOn.sub (ContinuousOn.div
      ((continuousOn_const.sub hc).pow 2 |>.mul (hd.pow 2))
      ((hd.add continuousOn_const).sub continuousOn_const |>.pow 2) fun l hl => ?_) (hc.pow 2))
    have hl' : l ∈ Icc (0 : ℝ) 1 := ⟨hl.1, hl.2.trans hL.2⟩
    have h1 : ω ≤ 14 / 25 := by have := hω.2; norm_num at this ⊢; linarith
    have : 0 < d₀f ω l := by
      rw [d₀f, σf, Df, Dbarf_eq]
      have := dBar_pos hω.1 h1 hl'.1
      have := ff_pos hω hl'.1
      have := zf_pos hω hl'
      positivity
    have : 0 < d₀f ω l + 1 - L := by linarith [hL.2]
    positivity

/-! ### Interval integrability on `[0, 1]` -/

theorem intervalIntegrable_D (ω : ℝ) : IntervalIntegrable (fun l => ω * dBar ω l) volume 0 1 :=
  (by have := continuous_dBar ω; fun_prop : Continuous fun l => ω * dBar ω l).intervalIntegrable
    0 1

theorem intervalIntegrable_f (ω : ℝ) : IntervalIntegrable (fun l => smallF ω l) volume 0 1 :=
  ((continuousOn_smallF ω).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc zero_le_one

theorem intervalIntegrable_tDeriv (ω : ℝ) :
    IntervalIntegrable (fun l => rOf ω * tOf ω l) volume 0 1 :=
  (continuous_tDeriv ω).intervalIntegrable 0 1

theorem intervalIntegrable_C (ω : ℝ) :
    IntervalIntegrable (fun l => ω * Cbarf ω l) volume 0 1 :=
  (by have := continuous_Cbarf ω; fun_prop : Continuous fun l => ω * Cbarf ω l).intervalIntegrable
    0 1

theorem intervalIntegrable_costDensity {ω : ℝ} (hω : ω ∈ Icc (0 : ℝ) 0.56) :
    IntervalIntegrable (fun l => ω * Cbarf ω l ^ 2 / (2 * Af ω l)) volume 0 1 :=
  (continuousOn_costDensity hω).intervalIntegrable_of_Icc zero_le_one

theorem intervalIntegrable_costDensity₁ {ω : ℝ} (hA₁ : ∀ l ∈ Icc (0 : ℝ) 1, 0 < A₁f ω l) :
    IntervalIntegrable (fun l => ω * Cbarf ω l ^ 2 / (2 * A₁f ω l)) volume 0 1 :=
  (continuousOn_costDensity₁ hA₁).intervalIntegrable_of_Icc zero_le_one

theorem intervalIntegrable_gIntegrand {ω L : ℝ} (hω : ω ∈ Icc (0 : ℝ) 0.56)
    (hL : L ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun l => ff ω l * ((1 - cf ω l) ^ 2 * d₀f ω l ^ 2 /
      (d₀f ω l + 1 - L) ^ 2 - cf ω l ^ 2)) volume 0 L :=
  (continuousOn_gIntegrand hω hL).intervalIntegrable_of_Icc hL.1

end Dockery.Internal.ALG8
