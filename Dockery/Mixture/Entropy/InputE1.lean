/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Mixture.Entropy.ParamIntegral
public import Dockery.Frozen.Inputs.InputE1
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# Input E1: `C²` regularity of the `s`-integral `Ψ`, derivatives under the integral

Proof of the frozen cited input `Dockery.InputE1` (joint paper, Lemma 4.1.2: the `s`-integrals
may be differentiated under the integral sign; the derivatives `Ψᵢ`, `Ψᵢⱼ`, `∂_yΨⱼ` of
(C.2)–(C.3)).

Route. With `y(s)ᵢ = e^{−s kᵢ/2}` for `i ≠ i₀` and `y(s)_{i₀} = 0` (so `e^{−s kᵢ} = yᵢ² + δ_{i i₀}`
because `k_{i₀} = 0`), the integrand is `φ(β, M_v(s)) = H(y(s), (β, v))` with
`H(y, (β, v)) = φ(β, ∑ kᵢ yᵢ² vᵢ / (v_{i₀} + ∑ yᵢ² vᵢ))`. `H` is smooth on
`ℝᴺ × ((0, ∞) × (0, ∞)ᴺ)` (the denominator is `≥ v_{i₀} > 0`, `1 + βM ≥ 1`), `H(0, ·) = 0`, and
`‖y(s)‖ ≤ ∑_{i ≠ i₀} e^{−s kᵢ/2}` is integrable: this is the exponential decay in `s` (joint paper,
Lemma 4.1.2). `param_integral_contDiffOn` then gives E1.

## Main statements

* `Dockery.Internal.EIN.inputE1_holds : Dockery.InputE1`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §4.1–§4.2 (Lemma 4.1.2, (4.2.1)–(4.2.2)),
  Appendix C ((C.2)–(C.3)).
-/

public section

namespace Dockery.Internal.EIN

open Set Filter Topology Metric MeasureTheory

variable {N : ℕ}

/-- The integrand `φ(β, M)` written in the compactified variable `y` (`yᵢ² = e^{−s kᵢ}`). -/
noncomputable def tiltIntegrand (k : Fin N → ℝ) (i₀ : Fin N) (y : Fin N → ℝ)
    (q : ℝ × (Fin N → ℝ)) : ℝ :=
  phiDens q.1 ((∑ i, k i * y i ^ 2 * q.2 i) / (q.2 i₀ + ∑ i, y i ^ 2 * q.2 i))

/-- The compactified variable: `y(s)ᵢ = e^{−s kᵢ/2}` for `i ≠ i₀`, `y(s)_{i₀} = 0`. -/
noncomputable def tiltVar (k : Fin N → ℝ) (i₀ : Fin N) (s : ℝ) : Fin N → ℝ :=
  fun i ↦ if i = i₀ then 0 else Real.exp (-(s * k i) / 2)

theorem tiltIntegrand_zero (k : Fin N → ℝ) (i₀ : Fin N) (q : ℝ × (Fin N → ℝ)) :
    tiltIntegrand k i₀ 0 q = 0 := by
  simp [tiltIntegrand, phiDens]

theorem phiDens_tiltMean_eq {k : Fin N → ℝ} {i₀ : Fin N} (hk0 : k i₀ = 0) (s : ℝ)
    (q : ℝ × (Fin N → ℝ)) :
    phiDens q.1 (tiltMean k q.2 s) = tiltIntegrand k i₀ (tiltVar k i₀ s) q := by
  have hsq : ∀ i, Real.exp (-(s * k i)) = tiltVar k i₀ s i ^ 2 + if i = i₀ then 1 else 0 := by
    intro i
    by_cases h : i = i₀
    · subst h
      simp [tiltVar, hk0]
    · simp only [tiltVar, h, ↓reduceIte, add_zero]
      rw [sq, ← Real.exp_add]
      congr 1
      ring
  unfold tiltIntegrand tiltMean tiltMass
  congr 2
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hsq i]
    by_cases h : i = i₀
    · subst h
      simp [hk0]
    · simp [h]
  · simp only [hsq, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring

theorem contDiffAt_tiltIntegrand {k : Fin N → ℝ} (i₀ : Fin N) (hk : ∀ i, 0 ≤ k i)
    {p : (Fin N → ℝ) × (ℝ × (Fin N → ℝ))} (hβ : 0 < p.2.1) (hv : ∀ i, 0 < p.2.2 i) :
    ContDiffAt ℝ 4 (Function.uncurry (tiltIntegrand k i₀)) p := by
  set num := fun p : (Fin N → ℝ) × (ℝ × (Fin N → ℝ)) ↦ ∑ i, k i * p.1 i ^ 2 * p.2.2 i
  set den := fun p : (Fin N → ℝ) × (ℝ × (Fin N → ℝ)) ↦ p.2.2 i₀ + ∑ i, p.1 i ^ 2 * p.2.2 i
  have hnum : ContDiff ℝ 4 num := by fun_prop
  have hden : ContDiff ℝ 4 den := by fun_prop
  have hden_pos : 0 < den p := add_pos_of_pos_of_nonneg (hv i₀)
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (hv i).le)
  have hnum_nn : 0 ≤ num p :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg (hk i) (sq_nonneg _)) (hv i).le
  have hM := hnum.contDiffAt.div hden.contDiffAt hden_pos.ne'
  have hβc : ContDiffAt ℝ 4 (fun p : (Fin N → ℝ) × (ℝ × (Fin N → ℝ)) ↦ p.2.1) p := by fun_prop
  have hBM := hβc.mul hM
  have h1 : 1 + p.2.1 * (num p / den p) ≠ 0 := by
    have : 0 ≤ p.2.1 * (num p / den p) := mul_nonneg hβ.le (div_nonneg hnum_nn hden_pos.le)
    linarith
  have hlog := (contDiffAt_const (c := (1 : ℝ))).add hBM |>.log h1
  exact (hBM.sub hlog).div (hβc.pow 2) (pow_ne_zero 2 hβ.ne')

theorem continuous_tiltVar (k : Fin N → ℝ) (i₀ : Fin N) : Continuous (tiltVar k i₀) := by
  refine continuous_pi fun i ↦ ?_
  by_cases h : i = i₀
  · simp only [tiltVar, h, ↓reduceIte]
    exact continuous_const
  · simp only [tiltVar, h, ↓reduceIte]
    fun_prop

theorem norm_tiltVar_le (k : Fin N → ℝ) (i₀ : Fin N) (s : ℝ) :
    ‖tiltVar k i₀ s‖ ≤ ∑ i ∈ Finset.univ.erase i₀, Real.exp (-(k i / 2) * s) := by
  have hg : 0 ≤ ∑ i ∈ Finset.univ.erase i₀, Real.exp (-(k i / 2) * s) :=
    Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
  refine (pi_norm_le_iff_of_nonneg hg).2 fun i ↦ ?_
  by_cases h : i = i₀
  · simpa [tiltVar, h] using hg
  · have : ‖tiltVar k i₀ s i‖ = Real.exp (-(k i / 2) * s) := by
      simp only [tiltVar, h, ↓reduceIte, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      congr 1
      ring
    rw [this]
    exact Finset.single_le_sum (f := fun i ↦ Real.exp (-(k i / 2) * s))
      (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_erase.2 ⟨h, Finset.mem_univ i⟩)

theorem norm_tiltVar_le_one {k : Fin N → ℝ} {i₀ : Fin N} (hpos : ∀ i, i ≠ i₀ → 0 < k i)
    {s : ℝ} (hs : 0 < s) : ‖tiltVar k i₀ s‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ ?_
  by_cases h : i = i₀
  · simp [tiltVar, h]
  · simp only [tiltVar, h, ↓reduceIte, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      Real.exp_le_one_iff]
    have := mul_pos hs (hpos i h)
    linarith

theorem integrableOn_norm_tiltVar {k : Fin N → ℝ} {i₀ : Fin N}
    (hpos : ∀ i, i ≠ i₀ → 0 < k i) :
    IntegrableOn (fun s ↦ ‖tiltVar k i₀ s‖) (Ioi 0) := by
  have hg : IntegrableOn (fun s ↦ ∑ i ∈ Finset.univ.erase i₀, Real.exp (-(k i / 2) * s))
      (Ioi 0) :=
    integrable_finsetSum _ fun i hi ↦
      exp_neg_integrableOn_Ioi 0 (half_pos (hpos i (Finset.ne_of_mem_erase hi)))
  refine hg.mono' (continuous_tiltVar k i₀).norm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [norm_norm]
  exact norm_tiltVar_le k i₀ s

/-- **Input E1** (joint paper, Lemma 4.1.2): `Ψ` is `C²` on
`(0, ∞) × (0, ∞)ᴺ`, and its derivatives of order `j ≤ 2` are the `s`-integrals of the
(integrable) derivatives of the integrand. -/
theorem inputE1_holds : Dockery.InputE1 := by
  intro N k i₀ hk0 hpos
  have hk : ∀ i, 0 ≤ k i := fun i ↦ by
    by_cases h : i = i₀
    · rw [h, hk0]
    · exact (hpos i h).le
  have hS : IsOpen (Ioi (0 : ℝ) ×ˢ {v : Fin N → ℝ | ∀ i, 0 < v i}) := by
    refine isOpen_Ioi.prod ?_
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i)
  have hH : ContDiffOn ℝ 4 (Function.uncurry (tiltIntegrand k i₀))
      (univ ×ˢ (Ioi (0 : ℝ) ×ˢ {v : Fin N → ℝ | ∀ i, 0 < v i})) :=
    fun p hp ↦ (contDiffAt_tiltIntegrand i₀ hk hp.2.1 hp.2.2).contDiffWithinAt
  have main := param_integral_contDiffOn hS hH (tiltIntegrand_zero k i₀)
    (continuous_tiltVar k i₀) (fun s hs ↦ norm_tiltVar_le_one hpos hs)
    (integrableOn_norm_tiltVar hpos)
  simp only [sEntropy, phiDens_tiltMean_eq hk0]
  exact main

end Dockery.Internal.EIN
