/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Mixture.Tilt.FiniteMoments
public import Dockery.Mixture.Entropy.SIdentities
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Variations of the tilted mean

The tilted family of the joint paper's (4.1.3) at one spatial point: species in a finite set `S`,
rates `k`, densities `v`, weights `e^{-s k_i}`, `U = ∑ e^{-s k_i} v_i`, `M = Z₁/U`, `V`
(`Dockery.Internal.ALG2.tiltU`, `tiltMean`, `tiltVar`). Gradients are vectors in a real inner
product space `E`; for a direction `z : ι → E` the tilted average is
`Y_z = ∑ e^{-s k_i} z_i / U` (`tiltVec`), so `Y = Y_{∇v}` and `T = Y_{D∇v}`.

Variations of `M` in `v` (at fixed `s`) are directional derivatives `t ↦ M(v + t z)` at `t = 0`:

* `hasDerivAt_tiltMean_dir`: `δ_z M = ∑ z_i ∂_{v_i}M`, `∂_{v_i}M = e^{-s k_i}(k_i - M)/U`
  (`dMean`); `hasDerivAt_dMean_dir`: second derivatives `d2Mean`.
* scale invariance (joint paper, before (C.2)): `sum_v_dMean` (`∑ v_i ∂_{v_i}M = 0`) and
  `sum_kv_dMean` (`∑ k_i v_i ∂_{v_i}M = V`); hence the pointwise forms `sum_v_mul_F_integrand`,
  `sum_kv_mul_F_integrand` (with `hasDerivAt_neg_phi_comp`, FTC-ready) and the `μ`-parts
  `sum_v_mul_muPart`, `sum_kv_mul_muPart` of `∑ v_i F_i = μR`, `∑ k_i v_i F_i = μnR + φ(y, n)`
  (joint paper, (C.2)).
* variations (joint paper, §C.3): `hasDerivAt_tiltVec` (`δ_z M = -∂_s Y_z`) and
  `sum_sum_d2Mean_inner`, `hasDerivAt_inner_tiltVec` (`δ_w δ_z M = ∂_s(Y_z·Y_w)`).
* the Hessian term `𝒬` of (C.3), before the integration by parts in `s`: `qRaw_eq` (the Hessian
  `F_vv[∇v, D∇v]` of `∫ φ(y, M(s)) ds`, pointwise in `s`, equals `φ''Y_s·∂_sT + φ'∂_s(Y·T)`),
  `tiltVec_one_add_mul` (`T = (1 + M)Y - Y_s`), `tVecS_eq` (`∂_sT = (1 + M)Y_s - VY - Y_ss`),
  `qRaw_eq_qInt`, and the `μ`-part `muPart_Q`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, (4.1.3), (4.2.2), Appendix C ((C.2)–(C.4)).
-/

public section

namespace Dockery.Internal.ALG7

open Finset Real Dockery.Internal.ALG2
open scoped RealInnerProductSpace

variable {ι : Type*} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `∂M/∂v_j = e^{-s k_j}(k_j - M)/U`. -/
@[expose] noncomputable def dMean (S : Finset ι) (k v : ι → ℝ) (s : ℝ) (j : ι) : ℝ :=
  exp (-s * k j) * (k j - tiltMean S k v s) / tiltU S k v s

/-- `∂²M/∂v_i∂v_j = -e^{-s k_i}e^{-s k_j}(k_i + k_j - 2M)/U²`. -/
@[expose] noncomputable def d2Mean (S : Finset ι) (k v : ι → ℝ) (s : ℝ) (i j : ι) : ℝ :=
  -(exp (-s * k i) * exp (-s * k j) * (k i + k j - 2 * tiltMean S k v s)) / tiltU S k v s ^ 2

/-- `δ_z M = ∑ z_i ∂M/∂v_i` (scalar directions). -/
@[expose] noncomputable def varMean (S : Finset ι) (k v : ι → ℝ) (s : ℝ) (z : ι → ℝ) : ℝ :=
  ∑ i ∈ S, z i * dMean S k v s i

/-- `δ_z M = ∑ (∂M/∂v_i) z_i` for vector directions (e.g. `z = ∇v`). -/
@[expose] noncomputable def varVec (S : Finset ι) (k v : ι → ℝ) (s : ℝ) (z : ι → E) : E :=
  ∑ i ∈ S, dMean S k v s i • z i

/-- `Y_z = ∑ e^{-s k_i} z_i / U`. -/
@[expose] noncomputable def tiltVec (S : Finset ι) (k v : ι → ℝ) (z : ι → E) (s : ℝ) : E :=
  (tiltU S k v s)⁻¹ • ∑ i ∈ S, exp (-s * k i) • z i

/-! ### Linearity in `v` -/

theorem tiltZ_add_smul (S : Finset ι) (k v z : ι → ℝ) (n : ℕ) (s t : ℝ) :
    tiltZ S k (v + t • z) n s = tiltZ S k v n s + t * tiltZ S k z n s := by
  simp only [tiltZ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem tiltU_add_smul (S : Finset ι) (k v z : ι → ℝ) (s t : ℝ) :
    tiltU S k (v + t • z) s = tiltU S k v s + t * tiltU S k z s := by
  simp only [← tiltZ_zero, tiltZ_add_smul]

theorem varMean_eq (S : Finset ι) (k v : ι → ℝ) (s : ℝ) (z : ι → ℝ) :
    varMean S k v s z =
      (tiltZ S k z 1 s - tiltMean S k v s * tiltU S k z s) / tiltU S k v s := by
  simp only [varMean, dMean, tiltZ, tiltU, pow_one, mul_sum, ← sum_sub_distrib, sum_div]
  exact sum_congr rfl fun i _ => by ring

/-! ### First and second variations in `v` -/

theorem hasDerivAt_affine (a b x : ℝ) : HasDerivAt (fun t : ℝ => a + t * b) b x := by
  simpa using ((hasDerivAt_id x).mul_const b).const_add a

/-- `δ_z M`: the derivative of `t ↦ M(v + t z)` at `0` is `∑ z_i ∂M/∂v_i`. -/
theorem hasDerivAt_tiltMean_dir (S : Finset ι) (k v z : ι → ℝ) {s : ℝ}
    (hU : tiltU S k v s ≠ 0) :
    HasDerivAt (fun t : ℝ => tiltMean S k (v + t • z) s) (varMean S k v s z) 0 := by
  simp only [tiltMean, tiltZ_add_smul, tiltU_add_smul]
  have h1 := hasDerivAt_affine (tiltZ S k v 1 s) (tiltZ S k z 1 s) 0
  have h2 := hasDerivAt_affine (tiltU S k v s) (tiltU S k z s) 0
  refine (h1.fun_div h2 (by simpa using hU)).congr_deriv ?_
  rw [varMean_eq, tiltMean]
  simp only [zero_mul, add_zero]
  field_simp

/-- `∑_j w_j ∂²M/∂v_i∂v_j`, explicitly. -/
theorem sum_mul_d2Mean (S : Finset ι) (k v w : ι → ℝ) (s : ℝ) (i : ι) :
    ∑ j ∈ S, w j * d2Mean S k v s i j =
      -(exp (-s * k i) * ((k i - tiltMean S k v s) * tiltU S k w s + tiltZ S k w 1 s -
        tiltMean S k v s * tiltU S k w s)) / tiltU S k v s ^ 2 := by
  simp only [d2Mean, tiltZ, tiltU, pow_one, mul_sum, ← sum_sub_distrib, ← sum_add_distrib,
    sum_div, ← sum_neg_distrib]
  exact sum_congr rfl fun j _ => by ring

/-- Second variation: the derivative of `t ↦ ∂M/∂v_i (v + t w)` at `0` is
`∑_j w_j ∂²M/∂v_i∂v_j`. -/
theorem hasDerivAt_dMean_dir (S : Finset ι) (k v w : ι → ℝ) {s : ℝ} (i : ι)
    (hU : tiltU S k v s ≠ 0) :
    HasDerivAt (fun t : ℝ => dMean S k (v + t • w) s i) (∑ j ∈ S, w j * d2Mean S k v s i j) 0 := by
  have hM := hasDerivAt_tiltMean_dir S k v w hU
  have h2 : HasDerivAt (fun t : ℝ => tiltU S k (v + t • w) s) (tiltU S k w s) 0 := by
    simp only [tiltU_add_smul]
    exact hasDerivAt_affine _ _ 0
  have h := ((hM.const_sub (k i)).const_mul (exp (-s * k i))).fun_div h2 (by simpa using hU)
  refine h.congr_deriv ?_
  rw [sum_mul_d2Mean, varMean_eq]
  simp only [zero_smul, add_zero]
  field_simp
  ring

/-! ### Scale invariance -/

/-- Scale invariance: `∑ v_i ∂M/∂v_i = 0`. -/
theorem sum_v_dMean (S : Finset ι) (k v : ι → ℝ) {s : ℝ} (hU : tiltU S k v s ≠ 0) :
    varMean S k v s v = 0 := by
  rw [varMean_eq, tiltMean]
  field_simp
  ring

/-- `∑ k_i v_i ∂M/∂v_i = V` (the variation `δM = V` for `δv_i = k_i v_i`). -/
theorem sum_kv_dMean (S : Finset ι) (k v : ι → ℝ) {s : ℝ} (hU : tiltU S k v s ≠ 0) :
    varMean S k v s (fun i => k i * v i) = tiltVar S k v s := by
  have e1 : tiltZ S k (fun i => k i * v i) 1 s = tiltZ S k v 2 s := by
    simp only [tiltZ]; exact sum_congr rfl fun i _ => by ring
  have e2 : tiltU S k (fun i => k i * v i) s = tiltZ S k v 1 s := by
    simp only [tiltU, tiltZ]; exact sum_congr rfl fun i _ => by ring
  rw [varMean_eq, e1, e2, tiltVar_eq, tiltMean]
  field_simp

/-- The `s`-integrand of `F_i = ∂F/∂v_i` (beyond the `μ`-part) is `φ'(M) ∂M/∂v_i`; its
`v`-weighted sum vanishes for every `s`: the integral part of `∑ v_i F_i = μR`. -/
theorem sum_v_mul_F_integrand (S : Finset ι) (k v : ι → ℝ) (β : ℝ) {s : ℝ}
    (hU : tiltU S k v s ≠ 0) :
    ∑ i ∈ S, v i * (phi1 β (tiltMean S k v s) * dMean S k v s i) = 0 := by
  have := sum_v_dMean S k v hU
  rw [varMean] at this
  calc ∑ i ∈ S, v i * (phi1 β (tiltMean S k v s) * dMean S k v s i)
      = phi1 β (tiltMean S k v s) * ∑ i ∈ S, v i * dMean S k v s i := by
        rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    _ = 0 := by rw [this, mul_zero]

/-- The integral part of `∑ k_i v_i F_i = μnR + φ(y, n)`: pointwise in `s` the integrand is
`φ'(M) V = ∂_s[-φ(M(s))]` (`hasDerivAt_neg_phi_comp`), so its integral over `(0, ∞)` is
`φ(n)` when `M(∞) = 0`. -/
theorem sum_kv_mul_F_integrand (S : Finset ι) (k v : ι → ℝ) {β s : ℝ} (hβ : β ≠ 0)
    (hU : tiltU S k v s ≠ 0) (hl : 1 + β * tiltMean S k v s ≠ 0) :
    ∑ i ∈ S, k i * v i * (phi1 β (tiltMean S k v s) * dMean S k v s i) =
        phi1 β (tiltMean S k v s) * tiltVar S k v s ∧
      HasDerivAt (fun s => -phi β (tiltMean S k v s))
        (∑ i ∈ S, k i * v i * (phi1 β (tiltMean S k v s) * dMean S k v s i)) s := by
  have e : ∑ i ∈ S, k i * v i * (phi1 β (tiltMean S k v s) * dMean S k v s i) =
      phi1 β (tiltMean S k v s) * tiltVar S k v s := by
    rw [← sum_kv_dMean S k v hU, varMean, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  refine ⟨e, ?_⟩
  rw [e]
  exact hasDerivAt_neg_phi_comp hβ hl (hasDerivAt_tiltMean S k v hU)

/-- The `μ`-part `μ(ρ - 1 - log ρ)` of the functional (joint paper, (4.2.2)), `ρ = ∑ v_i`: its
derivative in the direction `z` is `∑ z_i μ(1 - 1/ρ)`. -/
theorem hasDerivAt_muPart_dir (S : Finset ι) (v z : ι → ℝ) (μ : ℝ)
    (hρ : ∑ i ∈ S, v i ≠ 0) :
    HasDerivAt (fun t : ℝ => μ * (∑ i ∈ S, (v + t • z) i - 1 - log (∑ i ∈ S, (v + t • z) i)))
      (∑ i ∈ S, z i * (μ * (1 - 1 / ∑ i ∈ S, v i))) 0 := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]
  have h1 := hasDerivAt_affine (∑ i ∈ S, v i) (∑ i ∈ S, z i) 0
  have h := ((h1.sub_const 1).fun_sub (h1.log (by simpa using hρ))).const_mul μ
  refine h.congr_deriv ?_
  simp only [zero_mul, add_zero, ← sum_mul]
  field_simp

/-- `∑ v_i μ(1 - 1/ρ) = μR`, `R = ρ - 1`. -/
theorem sum_v_mul_muPart (S : Finset ι) (v : ι → ℝ) (μ : ℝ) (hρ : ∑ i ∈ S, v i ≠ 0) :
    ∑ i ∈ S, v i * (μ * (1 - 1 / ∑ i ∈ S, v i)) = μ * (∑ i ∈ S, v i - 1) := by
  rw [← sum_mul]
  field_simp

/-- `∑ k_i v_i μ(1 - 1/ρ) = μnR`, `n = M(0) = ∑ k_i v_i/ρ`. -/
theorem sum_kv_mul_muPart (S : Finset ι) (k v : ι → ℝ) (μ : ℝ) (hρ : ∑ i ∈ S, v i ≠ 0) :
    ∑ i ∈ S, k i * v i * (μ * (1 - 1 / ∑ i ∈ S, v i)) =
      μ * ((∑ i ∈ S, k i * v i) / ∑ i ∈ S, v i) * (∑ i ∈ S, v i - 1) := by
  rw [← sum_mul]
  field_simp

/-! ### Variations as `s`-derivatives -/

/-- `δ_z M = -∂_s Y_z` (joint paper, §C.3), i.e. `∂_s Y_z = -∑ (∂M/∂v_i) z_i`. -/
theorem hasDerivAt_tiltVec (S : Finset ι) (k v : ι → ℝ) (z : ι → E) {s : ℝ}
    (hU : tiltU S k v s ≠ 0) :
    HasDerivAt (fun s => tiltVec S k v z s) (-varVec S k v s z) s := by
  have hN : HasDerivAt (fun s => ∑ i ∈ S, exp (-s * k i) • z i)
      (∑ i ∈ S, (exp (-s * k i) * (-k i)) • z i) s := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    have h1 : HasDerivAt (fun s => -s * k i) (-k i) s := by
      simpa using (hasDerivAt_neg s).mul_const (k i)
    exact h1.exp.smul_const (z i)
  have h := ((hasDerivAt_tiltU S k v s).inv hU).fun_smul hN
  refine h.congr_deriv ?_
  simp only [varVec, dMean, tiltMean, Pi.inv_apply, smul_sum, smul_smul,
    ← sum_neg_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← neg_smul, ← add_smul]
  congr 1
  field_simp
  ring

/-- `δ_w δ_z M = ∂_s(Y_z·Y_w)`, algebraic form:
`∑_{i,j} ∂²M/∂v_i∂v_j z_i·w_j = (∂_sY_z)·Y_w + Y_z·∂_sY_w`. -/
theorem sum_sum_d2Mean_inner (S : Finset ι) (k v : ι → ℝ) (z w : ι → E) (s : ℝ) :
    ∑ i ∈ S, ∑ j ∈ S, d2Mean S k v s i j * ⟪z i, w j⟫ =
      ⟪-varVec S k v s z, tiltVec S k v w s⟫ + ⟪tiltVec S k v z s, -varVec S k v s w⟫ := by
  simp only [varVec, tiltVec, inner_neg_left, inner_neg_right, real_inner_smul_left,
    real_inner_smul_right]
  simp only [sum_inner]
  simp only [inner_sum, real_inner_smul_left, real_inner_smul_right, mul_sum,
    ← sum_neg_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [d2Mean, dMean]
  ring

/-- `δ_w δ_z M = ∂_s(Y_z·Y_w)` as an `s`-derivative. -/
theorem hasDerivAt_inner_tiltVec (S : Finset ι) (k v : ι → ℝ) (z w : ι → E) {s : ℝ}
    (hU : tiltU S k v s ≠ 0) :
    HasDerivAt (fun s => ⟪tiltVec S k v z s, tiltVec S k v w s⟫)
      (∑ i ∈ S, ∑ j ∈ S, d2Mean S k v s i j * ⟪z i, w j⟫) s := by
  have h := (hasDerivAt_tiltVec S k v z hU).inner ℝ (hasDerivAt_tiltVec S k v w hU)
  refine h.congr_deriv ?_
  rw [sum_sum_d2Mean_inner, add_comm]

/-! ### The Hessian term before the integration by parts in `s` -/

/-- `Y_{(1+k)z} = (1 + M)Y_z + δ_z M`, i.e. `T = (1 + M)Y - Y_s` with `Y_s = -δ_{∇v}M`. -/
theorem tiltVec_one_add_mul (S : Finset ι) (k v : ι → ℝ) (z : ι → E) {s : ℝ}
    (hU : tiltU S k v s ≠ 0) :
    tiltVec S k v (fun i => (1 + k i) • z i) s =
      tVec (tiltMean S k v s) (tiltVec S k v z s) (-varVec S k v s z) := by
  simp only [tVec, tiltVec, varVec, dMean, tiltMean, sub_neg_eq_add,
    smul_sum, smul_smul, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← add_smul]
  congr 1
  field_simp
  ring

/-- The `s`-integrand of `Q = F_vv[∇v, D∇v]` (`𝒬` of (C.3), `D = diag(1 + k_i)`): the true Hessian
`∑_{i,j} ∂²[φ(y, M)]/∂v_i∂v_j ∇v_i·a_j∇v_j` equals `φ''Y_s·∂_sT + φ'∂_s(Y·T)`, with
`Y = Y_g`, `Y_s = -δ_g M`, `T = Y_{ag}`, `∂_sT = -δ_{ag} M`. -/
theorem qRaw_eq (S : Finset ι) (k v : ι → ℝ) (g : ι → E) (β s : ℝ) :
    ∑ i ∈ S, ∑ j ∈ S, (phi2 β (tiltMean S k v s) * dMean S k v s i * dMean S k v s j +
        phi1 β (tiltMean S k v s) * d2Mean S k v s i j) * ⟪g i, (1 + k j) • g j⟫ =
      phi2 β (tiltMean S k v s) *
          ⟪-varVec S k v s g, -varVec S k v s (fun j => (1 + k j) • g j)⟫ +
        phi1 β (tiltMean S k v s) *
          (⟪-varVec S k v s g, tiltVec S k v (fun j => (1 + k j) • g j) s⟫ +
            ⟪tiltVec S k v g s, -varVec S k v s (fun j => (1 + k j) • g j)⟫) := by
  rw [← sum_sum_d2Mean_inner S k v g (fun j => (1 + k j) • g j) s]
  simp only [varVec, inner_neg_left, inner_neg_right, neg_neg]
  simp only [sum_inner]
  simp only [inner_sum, real_inner_smul_left, real_inner_smul_right, mul_sum,
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

/-- The `t`-derivative of `∂[φ(y, M)]/∂v_i` along `v + t w` is `∑_j w_j` times the Hessian
entry used in `qRaw_eq` (chain rule). -/
theorem hasDerivAt_phi_dMean_dir (S : Finset ι) (k v w : ι → ℝ) {β s : ℝ} (i : ι)
    (hU : tiltU S k v s ≠ 0) (hl : 1 + β * tiltMean S k v s ≠ 0) :
    HasDerivAt (fun t : ℝ => phi1 β (tiltMean S k (v + t • w) s) * dMean S k (v + t • w) s i)
      (∑ j ∈ S, w j * (phi2 β (tiltMean S k v s) * dMean S k v s i * dMean S k v s j +
        phi1 β (tiltMean S k v s) * d2Mean S k v s i j)) 0 := by
  have hM := hasDerivAt_tiltMean_dir S k v w hU
  have h1 : HasDerivAt (fun t : ℝ => phi1 β (tiltMean S k (v + t • w) s))
      (phi2 β (tiltMean S k v s) * varMean S k v s w) 0 := by
    have := (hasDerivAt_phi1 (β := β) (m := tiltMean S k (v + (0 : ℝ) • w) s)
      (by simpa using hl)).comp (0 : ℝ) hM
    rw [zero_smul, add_zero] at this
    exact this
  have h := h1.fun_mul (hasDerivAt_dMean_dir S k v w i hU)
  refine h.congr_deriv ?_
  simp only [zero_smul, add_zero, varMean, mul_sum, sum_mul, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by ring

/-- `∂_sT = (1 + M)Y_s - VY - Y_ss` for the tilted family: if `U ≠ 0` everywhere and
`Y_s = -δ_{∇v}M` has derivative `Y_ss` at `s`, then `-δ_{D∇v}M = tVecS M V Y Y_s Y_ss`. -/
theorem tVecS_eq (S : Finset ι) (k v : ι → ℝ) (g : ι → E) {s : ℝ} {Yss : E}
    (hU : ∀ s, tiltU S k v s ≠ 0)
    (hYs : HasDerivAt (fun s => -varVec S k v s g) Yss s) :
    -varVec S k v s (fun j => (1 + k j) • g j) =
      tVecS (tiltMean S k v s) (tiltVar S k v s) (tiltVec S k v g s) (-varVec S k v s g)
        Yss := by
  have h1 := hasDerivAt_tiltVec S k v (fun j => (1 + k j) • g j) (hU s)
  have h2 := hasDerivAt_tVec (M := fun s => tiltMean S k v s) (V := fun s => tiltVar S k v s)
    (Ys := fun s => -varVec S k v s g) (Yss := fun _ => Yss)
    (hasDerivAt_tiltMean S k v (hU s)) (hasDerivAt_tiltVec S k v g (hU s)) hYs
  have hfun : (fun s => tiltVec S k v (fun j => (1 + k j) • g j) s) =
      fun s => tVec (tiltMean S k v s) (tiltVec S k v g s) (-varVec S k v s g) :=
    funext fun s => tiltVec_one_add_mul S k v g (hU s)
  rw [hfun] at h1
  exact h1.unique h2

/-- The same, in the notation of `qInt`: the Hessian integrand is
`qInt β M V Y Y_s Y_ss`. -/
theorem qRaw_eq_qInt (S : Finset ι) (k v : ι → ℝ) (g : ι → E) {β s : ℝ} {Yss : E}
    (hU : ∀ s, tiltU S k v s ≠ 0)
    (hYs : HasDerivAt (fun s => -varVec S k v s g) Yss s) :
    ∑ i ∈ S, ∑ j ∈ S, (phi2 β (tiltMean S k v s) * dMean S k v s i * dMean S k v s j +
        phi1 β (tiltMean S k v s) * d2Mean S k v s i j) * ⟪g i, (1 + k j) • g j⟫ =
      qInt β (tiltMean S k v s) (tiltVar S k v s) (tiltVec S k v g s) (-varVec S k v s g)
        Yss := by
  rw [qRaw_eq, tVecS_eq S k v g hU hYs, tiltVec_one_add_mul S k v g (hU s), qInt]

/-- The `μ`-part of `Q`: `∑_{i,j} (μ/ρ²) ∇v_i·a_j∇v_j = μ W·T₀`, `W = ρ⁻¹∑∇v_i`,
`T₀ = ρ⁻¹∑a_j∇v_j` (`∂²[μ(ρ - 1 - log ρ)]/∂v_i∂v_j = μ/ρ²`). -/
theorem muPart_Q (S : Finset ι) (a : ι → ℝ) (g : ι → E) (μ ρ : ℝ) :
    ∑ i ∈ S, ∑ j ∈ S, μ / ρ ^ 2 * ⟪g i, a j • g j⟫ =
      μ * ⟪ρ⁻¹ • ∑ i ∈ S, g i, ρ⁻¹ • ∑ j ∈ S, a j • g j⟫ := by
  simp only [real_inner_smul_left, real_inner_smul_right]
  simp only [sum_inner]
  simp only [inner_sum, real_inner_smul_right, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

end Dockery.Internal.ALG7
