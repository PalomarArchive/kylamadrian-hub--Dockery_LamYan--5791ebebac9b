/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Mixture.Dissipation.GradientsBasic
public import Dockery.Mixture.Dissipation.IbpAlgebra
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The pointwise integrand of `−ℋ'` at a point of `Ω`

At a fixed time, with densities `wᵢ = uᵢ(t, ·) > 0` and the steady state `θ > 0`, put
`vᵢ = wᵢ/θ`, `ρ = ∑ vᵢ`, `β = θ/m₊`, `q = (β, v)`, `Ψᵢ = ∂_{vᵢ}Ψ(q)` and
`θGᵢ = c₀m₊(1 − 1/ρ) + θΨᵢ(q)` (`gTil`). After the integrations by parts in `−ℋ'` (joint paper,
(C.3) and §C.4), the integrand at a point is
`∑ᵢ aᵢ ∇(θGᵢ)·∇wᵢ − c₀m₊∇R·∇θ`, and it equals `θ²` times the left side of the pointwise
exact identity for `−ℋ'` (`lhs64`; cf. joint paper, (C.6), (C.12)–(C.13)), whose `s`-integrals
come from Input E1.

## Main statements

* `Dockery.Proof.qMap`, `Dockery.Proof.rhoMap`, `Dockery.Proof.gTil`, `Dockery.Proof.gradV`,
  `Dockery.Proof.lhs64`.
* `Dockery.Proof.pointwise_ibp`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, Appendix C
  (§§C.1–C.4).
-/

public section

namespace Dockery.Proof

open Set Finset Real Filter Topology MeasureTheory InnerProductSpace
  Dockery.Internal.ALG2 Dockery.Internal.ALG7
open scoped Gradient RealInnerProductSpace

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- `q(y) = (θ(y)/m₊, (wᵢ(y)/θ(y))ᵢ)`. -/
@[expose] noncomputable def qMap (mp : ℝ) (θ : E → ℝ) (w : Fin N → E → ℝ) (y : E) :
    ℝ × (Fin N → ℝ) :=
  (θ y / mp, fun i ↦ w i y / θ y)

/-- `ρ = ∑ wᵢ/θ`. -/
@[expose] noncomputable def rhoMap (θ : E → ℝ) (w : Fin N → E → ℝ) (y : E) : ℝ :=
  ∑ i, w i y / θ y

/-- `θGᵢ = c₀m₊(1 − 1/ρ) + θΨᵢ(q)` (`cm = c₀m₊`). -/
@[expose] noncomputable def gTil (cm mp : ℝ) (k : Fin N → ℝ) (θ : E → ℝ) (w : Fin N → E → ℝ)
    (i : Fin N) (y : E) : ℝ :=
  cm * (1 - (rhoMap θ w y)⁻¹) + θ y * psiI k (qMap mp θ w y) i

/-- `∇vᵢ = θ⁻¹∇wᵢ − (wᵢ/θ²)∇θ` at `x`. -/
@[expose] noncomputable def gradV (θ : E → ℝ) (w : Fin N → E → ℝ) (x : E) (i : Fin N) : E :=
  (θ x)⁻¹ • ∇ (w i) x - (w i x / θ x ^ 2) • ∇ θ x

/-- The left side of the pointwise exact identity for `−ℋ'`
(`SIntegrated.sIntegrated_identity`, `S = univ`). -/
@[expose] noncomputable def lhs64 (k : Fin N → ℝ) (β c₀ ρ : ℝ) (v : Fin N → ℝ) (g : Fin N → E)
    (h : E) : ℝ :=
  c₀ / β * ⟪tiltVec univ k v g 0,
      (1 + Internal.ALG2.tiltMean univ k v 0) • tiltVec univ k v g 0 + varVec univ k v 0 g⟫ +
    (∫ s in Ioi 0, qInt β (Internal.ALG2.tiltMean univ k v s) (tiltVar univ k v s)
      (tiltVec univ k v g s) (-varVec univ k v s g) (-varVecS univ k v s g)) +
    ⟪h, (-(c₀ / β) * (ρ - 1)) •
      ((1 + Internal.ALG2.tiltMean univ k v 0) • tiltVec univ k v g 0 + varVec univ k v 0 g)⟫ +
    (∫ s in Ioi 0, ⟪h, jInt β (Internal.ALG2.tiltMean univ k v s) (tiltVar univ k v s)
      (tiltVec univ k v g s) (-varVec univ k v s g) (-varVecS univ k v s g)⟫) +
    c₀ / β * ⟪h, (Internal.ALG2.tiltMean univ k v 0 * ρ) • tiltVec univ k v g 0 +
      (ρ - 1) • varVec univ k v 0 g⟫ +
    (phi β (Internal.ALG2.tiltMean univ k v 0) + phiY β (Internal.ALG2.tiltMean univ k v 0)) *
      ‖h‖ ^ 2 +
    phi1 β (Internal.ALG2.tiltMean univ k v 0) * ⟪h, varVec univ k v 0 g⟫

/-- `∑ aᵢvᵢΨᵢ = φ(β, n)` for `v > 0` (`∑ vᵢΨᵢ = 0`, `∑ kᵢvᵢΨᵢ = φ(β, n)`). -/
theorem sum_one_add_mul_psiI (hE1 : Dockery.InputE1) {k : Fin N → ℝ} {κ : ℝ} {i₀ : Fin N}
    (hk : RateData k κ i₀) {β : ℝ} (hβ : 0 < β) {v : Fin N → ℝ} (hv : ∀ i, 0 < v i) :
    ∑ i, (1 + k i) * (v i * psiI k (β, v) i) = phi β (Internal.ALG2.tiltMean univ k v 0) := by
  have hq : (β, v) ∈ posDom N := ⟨hβ, hv⟩
  have e : ∑ i, (1 + k i) * (v i * psiI k (β, v) i) =
      ∑ i, v i * psiI k (β, v) i + ∑ i, (k i * v i) * psiI k (β, v) i := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun i _ ↦ by ring
  rw [e, sum_mul_psiI, sum_mul_psiI]
  have h0 := fderiv_psiFun_apply_self hE1 hk.zero hk.pos hq
  have h1 := fderiv_psiFun_apply_kv hE1 hk.zero hk.pos hq (hk.tiltData hv)
  simp only at h0 h1
  rw [h0, h1, zero_add]

/-- **The integrand after the integrations by parts, at a point** (joint paper, §C.4). -/
theorem pointwise_ibp (hE1 : Dockery.InputE1) {k : Fin N → ℝ} {κ : ℝ} {i₀ : Fin N}
    (hk : RateData k κ i₀) {mp c₀ : ℝ} (hmp : 0 < mp) (hc₀ : c₀ ≠ 0) {Ω : Set E}
    (hΩo : IsOpen Ω) {θ : E → ℝ} {w : Fin N → E → ℝ} (hθpos : ∀ y ∈ Ω, 0 < θ y)
    (hwpos : ∀ i, ∀ y ∈ Ω, 0 < w i y) {x : E} (hx : x ∈ Ω) (hθd : DifferentiableAt ℝ θ x)
    (hwd : ∀ i, DifferentiableAt ℝ (w i) x) (hβ₀ : 1 / 2 ≤ θ x / mp) (hβ₁ : θ x / mp ≤ 1) :
    ∑ i, (1 + k i) * ⟪∇ (gTil (c₀ * mp) mp k θ w i) x, ∇ (w i) x⟫ -
        c₀ * mp * ⟪∇ (fun y ↦ rhoMap θ w y - 1) x, ∇ θ x⟫ =
      θ x ^ 2 * lhs64 k (θ x / mp) c₀ (rhoMap θ w x) (fun i ↦ w i x / θ x) (gradV θ w x)
        ((θ x)⁻¹ • ∇ θ x) := by
  classical
  have hNe : Nonempty (Fin N) := ⟨i₀⟩
  have hθx : 0 < θ x := hθpos x hx
  have hθ0 : θ x ≠ 0 := hθx.ne'
  have hβ : 0 < θ x / mp := div_pos hθx hmp
  set β : ℝ := θ x / mp with hβdef
  set v : Fin N → ℝ := fun i ↦ w i x / θ x with hv
  set g : Fin N → E := gradV θ w x with hg
  set ρ : ℝ := rhoMap θ w x with hρdef
  have hvpos : ∀ i, 0 < v i := fun i ↦ div_pos (hwpos i x hx) hθx
  have hρpos : 0 < ρ := sum_pos (fun i _ ↦ hvpos i) univ_nonempty
  have hρ0 : ρ ≠ 0 := hρpos.ne'
  have hqx : qMap mp θ w x = (β, v) := rfl
  have hq : qMap mp θ w x ∈ posDom N := ⟨hβ, hvpos⟩
  have hTD := hk.tiltData hvpos
  -- first derivatives
  have hθ' : HasFDerivAt θ (toDual ℝ E (∇ θ x)) x := hasFDerivAt_toDual_gradient hθd
  have hw' : ∀ i, HasFDerivAt (w i) (toDual ℝ E (∇ (w i) x)) x := fun i ↦
    hasFDerivAt_toDual_gradient (hwd i)
  have hv' : ∀ i, HasFDerivAt (fun y ↦ w i y / θ y) (toDual ℝ E (g i)) x := fun i ↦
    HasFDerivAt.toDual_div (hw' i) hθ' hθ0
  have hρ' : HasFDerivAt (rhoMap θ w) (toDual ℝ E (∑ i, g i)) x :=
    HasFDerivAt.toDual_sum _ fun i _ ↦ hv' i
  have hβ' : HasFDerivAt (fun y ↦ θ y / mp) (toDual ℝ E (mp⁻¹ • ∇ θ x)) x := by
    have := HasFDerivAt.toDual_const_mul hθ' mp⁻¹
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
    simp only [div_eq_inv_mul]
  set Q' : E →L[ℝ] ℝ × (Fin N → ℝ) :=
    (toDual ℝ E (mp⁻¹ • ∇ θ x)).prod (ContinuousLinearMap.pi fun i ↦ toDual ℝ E (g i)) with hQ'
  have hq' : HasFDerivAt (qMap mp θ w) Q' x := hβ'.prodMk (hasFDerivAt_pi.2 hv')
  set A := fderiv ℝ (fderiv ℝ (psiFun k)) (qMap mp θ w x) with hA
  set DΨ : Fin N → E := fun i ↦
    (toDual ℝ E).symm ((A.comp Q').flip ((0 : ℝ), Pi.single i 1)) with hDΨ
  have hΨ' : ∀ i, HasFDerivAt (fun y ↦ psiI k (qMap mp θ w y) i) (toDual ℝ E (DΨ i)) x := by
    intro i
    simp only [hDΨ, LinearIsometryEquiv.apply_symm_apply]
    exact hasFDerivAt_fderiv_psiFun_apply hE1 hk.zero hk.pos hq' hq _
  have hDΨi : ∀ i ξ, ⟪DΨ i, ξ⟫ = A (Q' ξ) ((0 : ℝ), Pi.single i 1) := fun i ξ ↦ by
    simp only [hDΨ, toDual_symm_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.comp_apply]
  -- gradients of `θGᵢ`, `R`, `wᵢ`
  have hG' : ∀ i, ∇ (gTil (c₀ * mp) mp k θ w i) x =
      (c₀ * mp / ρ ^ 2) • ∑ j, g j + psiI k (β, v) i • ∇ θ x + θ x • DΨ i := by
    intro i
    have h1 := HasFDerivAt.toDual_add (HasFDerivAt.toDual_const_mul (HasFDerivAt.toDual_sub
      (hasFDerivAt_toDual_const 1 x) (HasFDerivAt.toDual_inv hρ' hρ0)) (c₀ * mp))
      (HasFDerivAt.toDual_mul hθ' (hΨ' i))
    refine (gradient_eq_of_hasFDerivAt h1).trans ?_
    rw [hqx, ← hρdef]
    match_scalars <;> field_simp
  have hR' : ∇ (fun y ↦ rhoMap θ w y - 1) x = ∑ i, g i := by
    refine (gradient_eq_of_hasFDerivAt
      (HasFDerivAt.toDual_sub hρ' (hasFDerivAt_toDual_const 1 x))).trans ?_
    rw [sub_zero]
  have hu : ∀ i, ∇ (w i) x = v i • ∇ θ x + θ x • g i := by
    intro i
    simp only [hv, hg, gradV, smul_sub, smul_smul]
    rw [mul_inv_cancel₀ hθ0, one_smul]
    match_scalars
    · field_simp
    · field_simp; ring
  -- the sum identities at `x`
  have hU0 : tiltU univ k v 0 = ρ := by
    simp only [tiltU, neg_zero, zero_mul, exp_zero, one_mul, hρdef, rhoMap, hv]
  set nn : ℝ := Internal.ALG2.tiltMean univ k v 0 with hnn
  set gn : E := varVec univ k v 0 g with hgn
  have hkv : ∑ i, k i * v i = nn * ρ := by
    simp only [hnn, Internal.ALG2.tiltMean, hU0, tiltZ, neg_zero, zero_mul, exp_zero, one_mul,
      pow_one]
    rw [div_mul_cancel₀ _ hρ0]
    exact sum_congr rfl fun i _ ↦ by ring
  have hkg : ∑ i, k i • g i = ρ • gn + nn • ∑ i, g i := by
    simp only [hgn, varVec, dMean, hU0, neg_zero, zero_mul, exp_zero, one_mul, smul_sum,
      smul_smul, ← sum_add_distrib, ← hnn]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← add_smul]
    congr 1
    field_simp
    ring
  -- `∑ aᵢvᵢΨᵢ = φ(β, n)` near `x` and its gradient
  have hS1y : ∀ y ∈ Ω, ∑ i, (1 + k i) * (w i y / θ y * psiI k (qMap mp θ w y) i) =
      phi (θ y / mp) (Internal.ALG2.tiltMean univ k (fun i ↦ w i y / θ y) 0) := fun y hy ↦
    sum_one_add_mul_psiI hE1 hk (div_pos (hθpos y hy) hmp)
      (fun i ↦ div_pos (hwpos i y hy) (hθpos y hy))
  have hF' : HasFDerivAt (fun y ↦ ∑ i, (1 + k i) * (w i y / θ y * psiI k (qMap mp θ w y) i))
      (toDual ℝ E (∑ i, (1 + k i) • (v i • DΨ i + psiI k (β, v) i • g i))) x :=
    HasFDerivAt.toDual_sum _ fun i _ ↦
      HasFDerivAt.toDual_const_mul (HasFDerivAt.toDual_mul (hv' i) (hΨ' i)) _
  have hn' := hasFDerivAt_tiltMean_comp k (v := fun y i ↦ w i y / θ y) hv' (s := 0)
    (by rw [hU0]; exact hρ0)
  have hl : 1 + β * nn ≠ 0 := by
    have := (hTD.bounds 0).1.1; positivity
  have hH' := hasFDerivAt_phi_comp hβ' hn' hβ.ne' hl
  have hS2 : ∑ i, (1 + k i) • (v i • DΨ i + psiI k (β, v) i • g i) =
      (phiY β nn / β) • (mp⁻¹ • ∇ θ x) + phi1 β nn • gn := by
    refine (toDual ℝ E).injective (hF'.unique (hH'.congr_of_eventuallyEq ?_))
    filter_upwards [hΩo.mem_nhds hx] with y hy
    exact hS1y y hy
  -- the Hessian term
  have hQg : ∀ i, Q' (g i) = (β * ⟪(θ x)⁻¹ • ∇ θ x, g i⟫, fun l ↦ ⟪g l, g i⟫) := by
    intro i
    simp only [hQ', ContinuousLinearMap.prod_apply, toDual_apply_apply, real_inner_smul_left, hβdef]
    congr 1
    field_simp
  have hX : ∑ i, (1 + k i) * ⟪DΨ i, g i⟫ =
      ∫ s in Ioi 0, (qInt β (Internal.ALG2.tiltMean univ k v s) (tiltVar univ k v s)
          (tiltVec univ k v g s) (-varVec univ k v s g) (-varVecS univ k v s g) +
        ⟪(θ x)⁻¹ • ∇ θ x, jInt β (Internal.ALG2.tiltMean univ k v s) (tiltVar univ k v s)
          (tiltVec univ k v g s) (-varVec univ k v s g) (-varVecS univ k v s g)⟫) := by
    rw [← sum_hess_psiFun_eq hE1 hk.zero hk.pos (hqx ▸ hq) g ((θ x)⁻¹ • ∇ θ x)]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [hDΨi, hQg, hA, hqx, fderiv_fderiv_psiFun_apply_eq]
  obtain ⟨hIq, hIj, -⟩ := sIntegrated_identity g ((θ x)⁻¹ • ∇ θ x) hTD hk.exists_pos hβ₀ hβ₁ hc₀
    (ρ := ρ)
  rw [integral_add hIq hIj] at hX
  -- assemble
  have hS1x : ∑ i, (1 + k i) * v i * psiI k (β, v) i = phi β nn := by
    rw [← sum_one_add_mul_psiI hE1 hk hβ hvpos]
    exact sum_congr rfl fun i _ ↦ by ring
  have hS2' : ∑ i, (1 + k i) • (psiI k (β, v) i • g i + v i • DΨ i) =
      phiY β nn • ((θ x)⁻¹ • ∇ θ x) + phi1 β nn • gn := by
    have e1 : ∑ i, (1 + k i) • (psiI k (β, v) i • g i + v i • DΨ i) =
        ∑ i, (1 + k i) • (v i • DΨ i + psiI k (β, v) i • g i) :=
      sum_congr rfl fun i _ ↦ by rw [add_comm (psiI k (β, v) i • g i)]
    rw [e1, hS2, hβdef]
    match_scalars <;> field_simp
  have hmain := ibp_integrand_eq (fun i ↦ 1 + k i) k v (fun i ↦ psiI k (β, v) i) g DΨ
    (c₀ * mp) nn (phi β nn) (phiY β nn) (phi1 β nn) _ (∇ θ x) gn hθ0 hρ0 (fun i ↦ rfl) rfl hkv
    hkg hS1x hS2' hX
  have hW : ρ⁻¹ • ∑ j, g j = tiltVec univ k v g 0 := by
    simp only [tiltVec, hU0, neg_zero, zero_mul, exp_zero, one_smul]
  have hT : ρ⁻¹ • ∑ i, (1 + k i) • g i =
      (1 + nn) • tiltVec univ k v g 0 + gn := by
    have := tiltVec_one_add_mul univ k v g (s := 0) (by rw [hU0]; exact hρ0)
    simp only [tiltVec, hU0, neg_zero, zero_mul, exp_zero, one_smul, tVec, sub_neg_eq_add]
      at this
    rw [this, ← hW]
  have hμ : c₀ * mp / θ x = c₀ / β := by rw [hβdef]; field_simp
  simp only [hG', hR', hu]
  rw [hmain, hW, hT, hμ]
  unfold lhs64
  ring

end Dockery.Proof
