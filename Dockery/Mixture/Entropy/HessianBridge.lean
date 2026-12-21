/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Mixture.Tilt.Bridge
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

/-!
# First and second derivatives of the `s`-integrand of `Ψ`

For fixed `s`, the integrand of `Ψ(β, v) = ∫₀^∞ φ(β, M_v(s)) ds` (joint paper, (4.2.2)) is
the function
`f_s(β, v) = φ(β, M_v(s))` on `(0, ∞) × (0, ∞)^N`. Input E1 expresses the first and second
derivatives of `Ψ` as `s`-integrals of those of `f_s`. Here we identify them with the explicit
expressions of the weighted Hessian (joint paper, §C.3; `Dockery.ALG7`):

* `fderiv f_s (β, v) (0, w) = φ'(M) δ_wM`;
* `D²f_s(β, v)[(b, z), (0, w)] = (φ''(M) δ_zM - b M²φ''(M)) δ_wM + φ'(M) ∑_j w_j ∑_i z_i ∂_j∂_iM`.

The `b`-coefficient `-M²φ''` is `∂_β φ'`; with `∇β = βh` it gives `φ'_y = β ∂_β φ'`, the
coefficient of `J` in (C.4) of the joint paper.

## Main statements

* `Dockery.Proof.fS`, `Dockery.Proof.contDiffAt_fS`,
* `Dockery.Proof.fderiv_fS_apply`, `Dockery.Proof.iteratedFDeriv_two_fS_apply`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §4.2,
  (4.2.1)–(4.2.2); Appendix C, (C.4)–(C.5).
-/

public section

namespace Dockery.Proof

open Finset Real Filter Topology Dockery.Internal.ALG2 Dockery.Internal.ALG7

variable {N : ℕ}

/-- The `s`-integrand `f_s(β, v) = φ(β, M_v(s))` of `Ψ`. -/
@[expose] noncomputable def fS (k : Fin N → ℝ) (s : ℝ) (q : ℝ × (Fin N → ℝ)) : ℝ :=
  phi q.1 (Internal.ALG2.tiltMean univ k q.2 s)

theorem fS_eq_frozen (k : Fin N → ℝ) (s : ℝ) :
    (fun q : ℝ × (Fin N → ℝ) ↦ Dockery.phiDens q.1 (Dockery.tiltMean k q.2 s)) = fS k s :=
  funext fun q ↦ by simp only [fS, phiDens_eq, tiltMean_eq]

/-- The open domain `(0, ∞) × (0, ∞)^N`. -/
@[expose] def posDom (N : ℕ) : Set (ℝ × (Fin N → ℝ)) := Set.Ioi 0 ×ˢ {v | ∀ i, 0 < v i}

theorem isOpen_posDom : IsOpen (posDom N) := by
  refine isOpen_Ioi.prod ?_
  have : {v : Fin N → ℝ | ∀ i, 0 < v i} = ⋂ i, {v | 0 < v i} := by ext; simp
  rw [this]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i)

theorem tiltU_pos_of_pos {k v : Fin N → ℝ} (hv : ∀ i, 0 < v i) (hN : Nonempty (Fin N))
    (s : ℝ) : 0 < tiltU univ k v s := by
  obtain ⟨i⟩ := hN
  exact sum_pos (fun j _ ↦ mul_pos (exp_pos _) (hv j)) ⟨i, mem_univ _⟩

theorem tiltMean_nonneg_of_pos {k v : Fin N → ℝ} (hk : ∀ i, 0 ≤ k i) (hv : ∀ i, 0 ≤ v i)
    (s : ℝ) : 0 ≤ Internal.ALG2.tiltMean univ k v s := by
  unfold Internal.ALG2.tiltMean tiltZ tiltU
  exact div_nonneg (sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg (exp_pos _).le (hv i))
    (pow_nonneg (hk i) _)) (sum_nonneg fun i _ ↦ mul_nonneg (exp_pos _).le (hv i))

/-- `f_s` is `C²` near every point of `(0, ∞) × (0, ∞)^N` (rates `kᵢ ≥ 0`, `N ≥ 1`). -/
theorem contDiffAt_fS {k : Fin N → ℝ} (hk : ∀ i, 0 ≤ k i) (hN : Nonempty (Fin N)) (s : ℝ)
    {q : ℝ × (Fin N → ℝ)} (hq : q ∈ posDom N) : ContDiffAt ℝ 2 (fS k s) q := by
  obtain ⟨hβ, hv⟩ := hq
  have hβ' : 0 < q.1 := hβ
  have hU : ContDiffAt ℝ 2 (fun q : ℝ × (Fin N → ℝ) ↦ tiltU univ k q.2 s) q := by
    unfold tiltU; fun_prop
  have hZ : ContDiffAt ℝ 2 (fun q : ℝ × (Fin N → ℝ) ↦ tiltZ univ k q.2 1 s) q := by
    unfold tiltZ; fun_prop
  have hM : ContDiffAt ℝ 2 (fun q : ℝ × (Fin N → ℝ) ↦ Internal.ALG2.tiltMean univ k q.2 s) q :=
    hZ.div hU (tiltU_pos_of_pos hv hN s).ne'
  have hfst : ContDiffAt ℝ 2 (fun q : ℝ × (Fin N → ℝ) ↦ q.1) q := contDiffAt_fst
  have hM0 := tiltMean_nonneg_of_pos hk (fun i ↦ (hv i).le) (k := k) s
  have hlog : 1 + q.1 * Internal.ALG2.tiltMean univ k q.2 s ≠ 0 := by positivity
  unfold fS phi
  exact ((hfst.mul hM).sub ((contDiffAt_const.add (hfst.mul hM)).log hlog)).div
    (hfst.pow 2) (by positivity)

/-- `∂_t φ'(β + tb, M(t)) = φ''(β, M)M' - b M²φ''(β, M)` at `t = 0`. -/
theorem hasDerivAt_phi1_line {M : ℝ → ℝ} {M' β b : ℝ} (hM : HasDerivAt M M' 0)
    (hl : 1 + β * M 0 ≠ 0) :
    HasDerivAt (fun t ↦ phi1 (β + t * b) (M t))
      (phi2 β (M 0) * M' - b * (M 0 ^ 2 * phi2 β (M 0))) 0 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ β + t * b) b 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add β
  have hden : HasDerivAt (fun t ↦ 1 + (β + t * b) * M t) (b * M 0 + (β + 0 * b) * M') 0 :=
    (h1.mul hM).const_add 1
  have hl' : 1 + (β + 0 * b) * M 0 ≠ 0 := by simpa using hl
  have h := hM.div hden hl'
  unfold phi1
  refine h.congr_deriv ?_
  simp only [phi2, zero_mul, add_zero]
  field_simp
  ring

theorem fS_line_zero (k : Fin N → ℝ) (s : ℝ) (q : ℝ × (Fin N → ℝ)) (w : Fin N → ℝ) (r : ℝ) :
    fS k s (q + r • ((0 : ℝ), w)) = phi q.1 (Internal.ALG2.tiltMean univ k (q.2 + r • w) s) := by
  simp [fS]

/-- **First derivative**: `fderiv f_s (β, v) (0, w) = φ'(M) δ_wM`. -/
theorem fderiv_fS_apply {k : Fin N → ℝ} (hk : ∀ i, 0 ≤ k i) (hN : Nonempty (Fin N)) (s : ℝ)
    {q : ℝ × (Fin N → ℝ)} (hq : q ∈ posDom N) (w : Fin N → ℝ) :
    fderiv ℝ (fS k s) q ((0 : ℝ), w) =
      phi1 q.1 (Internal.ALG2.tiltMean univ k q.2 s) * varMean univ k q.2 s w := by
  have hd := (contDiffAt_fS hk hN s hq).differentiableAt (by norm_num)
  have hline : HasDerivAt (fun r : ℝ ↦ q + r • ((0 : ℝ), w)) ((0 : ℝ), w) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((0 : ℝ), w)).const_add q
  have h1 := hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  obtain ⟨hβ, hv⟩ := hq
  have hβ' : 0 < q.1 := hβ
  have hU := tiltU_pos_of_pos hv hN (k := k) s
  have hM0 := tiltMean_nonneg_of_pos hk (fun i ↦ (hv i).le) (k := k) s
  have hl : 1 + q.1 * Internal.ALG2.tiltMean univ k q.2 s ≠ 0 := by positivity
  have hMd := hasDerivAt_tiltMean_dir univ k q.2 w hU.ne' (s := s)
  have h2 := (hasDerivAt_phi (β := q.1) hβ'.ne' (by simpa using hl)).comp (0 : ℝ) hMd
  rw [zero_smul, add_zero] at h2
  have h2' : HasDerivAt (fun r : ℝ ↦ fS k s (q + r • ((0 : ℝ), w)))
      (phi1 q.1 (Internal.ALG2.tiltMean univ k q.2 s) * varMean univ k q.2 s w) 0 := by
    simp only [fS_line_zero]
    exact h2
  exact h1.unique h2'

/-- **Second derivative**: `D²f_s(β, v)[(b, z), (0, w)] =
(φ''δ_zM - b M²φ'') δ_wM + φ' ∑_j w_j ∑_i z_i ∂_j∂_iM`. -/
theorem iteratedFDeriv_two_fS_apply {k : Fin N → ℝ} (hk : ∀ i, 0 ≤ k i)
    (hN : Nonempty (Fin N)) (s : ℝ) {q : ℝ × (Fin N → ℝ)} (hq : q ∈ posDom N) (b : ℝ)
    (z w : Fin N → ℝ) :
    iteratedFDeriv ℝ 2 (fS k s) q ![(b, z), ((0 : ℝ), w)] =
      (phi2 q.1 (Internal.ALG2.tiltMean univ k q.2 s) * varMean univ k q.2 s z -
          b * (Internal.ALG2.tiltMean univ k q.2 s ^ 2 *
            phi2 q.1 (Internal.ALG2.tiltMean univ k q.2 s))) * varMean univ k q.2 s w +
        phi1 q.1 (Internal.ALG2.tiltMean univ k q.2 s) *
          ∑ j, w j * ∑ i, z i * d2Mean univ k q.2 s j i := by
  rw [iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hC := contDiffAt_fS hk hN s hq
  have hdf : DifferentiableAt ℝ (fderiv ℝ (fS k s)) q :=
    (hC.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hline : HasDerivAt (fun t : ℝ ↦ q + t • (b, z)) (b, z) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b, z)).const_add q
  have h1 := (hdf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)).clm_apply
    (hasDerivAt_const (0 : ℝ) ((0 : ℝ), w))
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), q + t • (b, z) ∈ posDom N :=
    hline.continuousAt.preimage_mem_nhds (by
      rw [zero_smul, add_zero]; exact isOpen_posDom.mem_nhds hq)
  obtain ⟨hβ, hv⟩ := hq
  have hβ' : 0 < q.1 := hβ
  have hU := tiltU_pos_of_pos hv hN (k := k) s
  have hM0 := tiltMean_nonneg_of_pos hk (fun i ↦ (hv i).le) (k := k) s
  have hl : 1 + q.1 * Internal.ALG2.tiltMean univ k q.2 s ≠ 0 := by positivity
  have heq : (fun t : ℝ ↦ fderiv ℝ (fS k s) (q + t • (b, z)) ((0 : ℝ), w)) =ᶠ[𝓝 0]
      fun t ↦ phi1 (q.1 + t * b) (Internal.ALG2.tiltMean univ k (q.2 + t • z) s) *
        varMean univ k (q.2 + t • z) s w := by
    filter_upwards [hev] with t ht
    rw [fderiv_fS_apply hk hN s ht w]
    simp
  have hMd := hasDerivAt_tiltMean_dir univ k q.2 z hU.ne' (s := s)
  have hp := hasDerivAt_phi1_line (β := q.1) (b := b) hMd (by rw [zero_smul, add_zero]; exact hl)
  rw [zero_smul, add_zero] at hp
  have hvm : HasDerivAt (fun t : ℝ ↦ varMean univ k (q.2 + t • z) s w)
      (∑ j, w j * ∑ i, z i * d2Mean univ k q.2 s j i) 0 := by
    unfold varMean
    exact HasDerivAt.fun_sum fun j _ ↦
      (hasDerivAt_dMean_dir univ k q.2 z j hU.ne').const_mul (w j)
  have h3 := (hp.mul hvm).congr_of_eventuallyEq heq
  have h4 := h1.unique h3
  rw [zero_smul, add_zero, map_zero, add_zero, zero_mul, add_zero] at h4
  exact h4

end Dockery.Proof
