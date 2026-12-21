/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Mixture.Dissipation.LowerBound
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The dissipated quantity as a continuous function of the point values

For the limit argument of the rate-ratio criterion (passing to the limit in `Y_s = −∇M` on
bounded `s`-intervals and in `B`), the quantity
`θ²[(f/2)|B + (L/f)W|² + c∗β⁻²∫₀¹|Y_s|² ds]` is written as a function `phiTwo` of
`p = (θ, ∇θ, u, ∇u)` (point values). It is continuous on the region where `θ > 0`, `u ≥ 0` and
`∑ u > 0` (then `U(s) > 0` for every `s`), and bounded by `θ² qLow`.

## Main statements

* `Dockery.Proof.phiTwo`, `Dockery.Proof.posReg`, `Dockery.Proof.continuousOn_phiTwo`,
  `Dockery.Proof.phiTwo_nonneg`, `Dockery.Proof.phiTwo_le`.

-/

public section

namespace Dockery.Proof

open Set Finset Filter Topology MeasureTheory Dockery.Internal.ALG2 Dockery.Internal.ALG7
open scoped RealInnerProductSpace

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section Comp

variable {X : Type*} [TopologicalSpace X] {T : Set X} (k : Fin N → ℝ) {v : X → Fin N → ℝ}
  {s : X → ℝ}

theorem continuousOn_tiltU_comp (hv : ContinuousOn v T) (hs : ContinuousOn s T) :
    ContinuousOn (fun x ↦ tiltU univ k (v x) (s x)) T := by
  unfold tiltU
  exact continuousOn_finsetSum _ fun i _ ↦
    (((hs.neg.mul continuousOn_const).rexp).mul ((continuous_apply i).comp_continuousOn hv))

theorem continuousOn_tiltMean_comp (hv : ContinuousOn v T) (hs : ContinuousOn s T)
    (hU : ∀ x ∈ T, tiltU univ k (v x) (s x) ≠ 0) :
    ContinuousOn (fun x ↦ Internal.ALG2.tiltMean univ k (v x) (s x)) T := by
  unfold Internal.ALG2.tiltMean
  refine ContinuousOn.div ?_ (continuousOn_tiltU_comp k hv hs) hU
  unfold tiltZ
  exact continuousOn_finsetSum _ fun i _ ↦
    (((hs.neg.mul continuousOn_const).rexp).mul
      ((continuous_apply i).comp_continuousOn hv)).mul continuousOn_const

theorem continuousOn_varVec_comp {g : X → Fin N → E} (hv : ContinuousOn v T)
    (hs : ContinuousOn s T) (hg : ContinuousOn g T)
    (hU : ∀ x ∈ T, tiltU univ k (v x) (s x) ≠ 0) :
    ContinuousOn (fun x ↦ varVec univ k (v x) (s x) (g x)) T := by
  unfold varVec dMean
  exact continuousOn_finsetSum _ fun i _ ↦
    ((((hs.neg.mul continuousOn_const).rexp).mul (continuousOn_const.sub
      (continuousOn_tiltMean_comp k hv hs hU))).div (continuousOn_tiltU_comp k hv hs) hU).smul
      ((continuous_apply i).comp_continuousOn hg)

theorem continuousOn_tiltVec_comp {g : X → Fin N → E} (hv : ContinuousOn v T)
    (hs : ContinuousOn s T) (hg : ContinuousOn g T)
    (hU : ∀ x ∈ T, tiltU univ k (v x) (s x) ≠ 0) :
    ContinuousOn (fun x ↦ tiltVec univ k (v x) (g x) (s x)) T := by
  unfold tiltVec
  exact ((continuousOn_tiltU_comp k hv hs).inv₀ hU).smul (continuousOn_finsetSum _ fun i _ ↦
    ((hs.neg.mul continuousOn_const).rexp).smul ((continuous_apply i).comp_continuousOn hg))

end Comp

/-- `U(s) > 0` when `v ≥ 0` and `∑ v > 0`. -/
theorem tiltU_pos_of_nonneg (k : Fin N → ℝ) {v : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i)
    (hρ : 0 < ∑ i, v i) (s : ℝ) : 0 < tiltU univ k v s := by
  obtain ⟨j, hj⟩ : ∃ j, 0 < v j := by
    by_contra h
    push Not at h
    have := Finset.sum_nonpos (s := univ) fun i _ ↦ h i
    linarith
  exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (Real.exp_pos _).le (hv i))
    ⟨j, mem_univ _, mul_pos (Real.exp_pos _) hj⟩

/-- The point values `p = (θ, ∇θ, u, ∇u)` and the derived quantities. -/
@[expose] noncomputable def vP (p : ℝ × E × (Fin N → ℝ) × (Fin N → E)) (i : Fin N) : ℝ :=
  p.2.2.1 i / p.1

@[expose] noncomputable def gP (p : ℝ × E × (Fin N → ℝ) × (Fin N → E)) (i : Fin N) : E :=
  p.1⁻¹ • p.2.2.2 i - (p.2.2.1 i / p.1 ^ 2) • p.2.1

@[expose] noncomputable def hP (p : ℝ × E × (Fin N → ℝ) × (Fin N → E)) : E := p.1⁻¹ • p.2.1

/-- `θ²[(f/2)|B + (L/f)W|² + c∗β⁻²∫₀¹|Y_s|² ds]` in terms of `p = (θ, ∇θ, u, ∇u)`
(`c₀ = 199/200`, `β = θ/m₊`). -/
@[expose] noncomputable def phiTwo (k : Fin N → ℝ) (mp : ℝ)
    (p : ℝ × E × (Fin N → ℝ) × (Fin N → E)) : ℝ :=
  p.1 ^ 2 * (phi2 (p.1 / mp) (Internal.ALG2.tiltMean univ k (vP p) 0) / 2 *
      ‖varVec univ k (vP p) 0 (gP p) + Internal.ALG2.tiltMean univ k (vP p) 0 • hP p +
        ((Internal.ALG6.cZero / (p.1 / mp) -
            phi1 (p.1 / mp) (Internal.ALG2.tiltMean univ k (vP p) 0)) /
          phi2 (p.1 / mp) (Internal.ALG2.tiltMean univ k (vP p) 0)) •
          tiltVec univ k (vP p) (gP p) 0‖ ^ 2 +
    (∫ s in (0 : ℝ)..1, ‖varVec univ k (vP p) s (gP p)‖ ^ 2) / 4000000 / (p.1 / mp) ^ 2)

/-- The region `θ > 0`, `u ≥ 0`, `∑ u > 0`. -/
@[expose] def posReg (N : ℕ) (E : Type*) : Set (ℝ × E × (Fin N → ℝ) × (Fin N → E)) :=
  {p | 0 < p.1 ∧ (∀ i, 0 ≤ p.2.2.1 i) ∧ 0 < ∑ i, p.2.2.1 i}

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem vP_nonneg {p : ℝ × E × (Fin N → ℝ) × (Fin N → E)} (hp : p ∈ posReg N E) (i : Fin N) :
    0 ≤ vP p i := div_nonneg (hp.2.1 i) hp.1.le

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem sum_vP_pos {p : ℝ × E × (Fin N → ℝ) × (Fin N → E)} (hp : p ∈ posReg N E) :
    0 < ∑ i, vP p i := by
  simp only [vP, ← sum_div]; exact div_pos hp.2.2 hp.1

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem tiltU_vP_ne (k : Fin N → ℝ) {p : ℝ × E × (Fin N → ℝ) × (Fin N → E)}
    (hp : p ∈ posReg N E) (s : ℝ) : tiltU univ k (vP p) s ≠ 0 :=
  (tiltU_pos_of_nonneg k (vP_nonneg hp) (sum_vP_pos hp) s).ne'

omit [InnerProductSpace ℝ E] in
theorem continuousOn_vP :ContinuousOn (fun p : ℝ × E × (Fin N → ℝ) × (Fin N → E) ↦ vP p)
    (posReg N E) :=
  continuousOn_pi.2 fun i ↦ (((continuous_apply i).comp (continuous_fst.comp
    (continuous_snd.comp continuous_snd))).continuousOn).div continuous_fst.continuousOn
    fun _ hp ↦ hp.1.ne'

theorem continuousOn_gP : ContinuousOn (fun p : ℝ × E × (Fin N → ℝ) × (Fin N → E) ↦ gP p)
    (posReg N E) := by
  refine continuousOn_pi.2 fun i ↦ ?_
  have ha : ContinuousOn (fun p : ℝ × E × (Fin N → ℝ) × (Fin N → E) ↦ p.1) (posReg N E) :=
    continuous_fst.continuousOn
  have hne : ∀ p ∈ posReg N E, p.1 ≠ 0 := fun _ hp ↦ hp.1.ne'
  exact ((ha.inv₀ hne).smul ((continuous_apply i).comp (continuous_snd.comp
    (continuous_snd.comp continuous_snd))).continuousOn).sub
    ((((continuous_apply i).comp (continuous_fst.comp (continuous_snd.comp
      continuous_snd))).continuousOn.div (ha.pow 2) fun p hp ↦ pow_ne_zero 2 (hne p hp)).smul
      (continuous_fst.comp continuous_snd).continuousOn)

theorem continuousOn_hP : ContinuousOn (fun p : ℝ × E × (Fin N → ℝ) × (Fin N → E) ↦ hP p)
    (posReg N E) :=
  (continuous_fst.continuousOn.inv₀ fun (p : ℝ × E × (Fin N → ℝ) × (Fin N → E))
    (hp : p ∈ posReg N E) ↦ hp.1.ne').smul
    (continuous_fst.comp continuous_snd).continuousOn

/-- The `s`-integral `∫₀¹ |Y_s|² ds` is continuous on the region. -/
theorem continuousOn_integral_varVec (k : Fin N → ℝ) :
    ContinuousOn (fun p : ℝ × E × (Fin N → ℝ) × (Fin N → E) ↦
      ∫ s in (0 : ℝ)..1, ‖varVec univ k (vP p) s (gP p)‖ ^ 2) (posReg N E) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hF : Continuous (Function.uncurry fun (p : posReg N E) (s : ℝ) ↦
      ‖varVec univ k (vP p.1) s (gP p.1)‖ ^ 2) := by
    rw [← continuousOn_univ]
    have hv : ContinuousOn (fun q : posReg N E × ℝ ↦ vP q.1.1) univ :=
      continuousOn_vP.comp_continuous (continuous_subtype_val.comp continuous_fst)
        (fun q ↦ q.1.2) |>.continuousOn
    have hg : ContinuousOn (fun q : posReg N E × ℝ ↦ gP q.1.1) univ :=
      continuousOn_gP.comp_continuous (continuous_subtype_val.comp continuous_fst)
        (fun q ↦ q.1.2) |>.continuousOn
    exact ((continuousOn_varVec_comp k hv continuous_snd.continuousOn hg
      fun q _ ↦ tiltU_vP_ne k q.1.2 q.2).norm).pow 2
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF 0 1

theorem continuousOn_phiTwo (k : Fin N → ℝ) {mp : ℝ} (hmp : 0 < mp) (hk : ∀ i, 0 ≤ k i) :
    ContinuousOn (phiTwo (E := E) k mp) (posReg N E) := by
  have ha : ContinuousOn (fun p : ℝ × E × (Fin N → ℝ) × (Fin N → E) ↦ p.1) (posReg N E) :=
    continuous_fst.continuousOn
  have hβ : ContinuousOn (fun p : ℝ × E × (Fin N → ℝ) × (Fin N → E) ↦ p.1 / mp)
      (posReg N E) := ha.div_const mp
  have hβ0 : ∀ p ∈ posReg N E, p.1 / mp ≠ 0 := fun p hp ↦ (div_pos hp.1 hmp).ne'
  have hU : ∀ p ∈ posReg N E, tiltU univ k (vP p) 0 ≠ 0 := fun p hp ↦ tiltU_vP_ne k hp 0
  have hn := continuousOn_tiltMean_comp k continuousOn_vP continuousOn_const hU
  have hl : ∀ p ∈ posReg N E, 1 + p.1 / mp * Internal.ALG2.tiltMean univ k (vP p) 0 ≠ 0 :=
    fun p hp ↦ by
      have h1 := div_pos hp.1 hmp
      have h2 := tiltMean_nonneg_of_pos hk (vP_nonneg hp) 0
      positivity
  have hφ1 : ContinuousOn (fun p : ℝ × E × (Fin N → ℝ) × (Fin N → E) ↦
      phi1 (p.1 / mp) (Internal.ALG2.tiltMean univ k (vP p) 0)) (posReg N E) := by
    unfold phi1; exact hn.div (continuousOn_const.add (hβ.mul hn)) hl
  have hφ2 : ContinuousOn (fun p : ℝ × E × (Fin N → ℝ) × (Fin N → E) ↦
      phi2 (p.1 / mp) (Internal.ALG2.tiltMean univ k (vP p) 0)) (posReg N E) := by
    unfold phi2
    exact continuousOn_const.div ((continuousOn_const.add (hβ.mul hn)).pow 2)
      fun p hp ↦ pow_ne_zero 2 (hl p hp)
  have hφ2ne : ∀ p ∈ posReg N E, phi2 (p.1 / mp) (Internal.ALG2.tiltMean univ k (vP p) 0) ≠ 0 :=
    fun p hp ↦ (phi2_pos (div_pos hp.1 hmp).le (tiltMean_nonneg_of_pos hk (vP_nonneg hp) 0)).ne'
  have hgn := continuousOn_varVec_comp k continuousOn_vP continuousOn_const continuousOn_gP hU
  have hW := continuousOn_tiltVec_comp k continuousOn_vP continuousOn_const continuousOn_gP hU
  unfold phiTwo
  refine (ha.pow 2).mul (((hφ2.div_const 2).mul ((((hgn.add (hn.smul continuousOn_hP)).add
    ((((continuousOn_const.div hβ hβ0).sub hφ1).div hφ2 hφ2ne).smul hW)).norm).pow 2)).add
    ((((continuousOn_integral_varVec k).div_const _).div (hβ.pow 2)
      fun p hp ↦ pow_ne_zero 2 (hβ0 p hp))))

theorem phiTwo_nonneg (k : Fin N → ℝ) {mp : ℝ} (hmp : 0 < mp)
    {p : ℝ × E × (Fin N → ℝ) × (Fin N → E)} (hk : ∀ i, 0 ≤ k i) (hp : p ∈ posReg N E) :
    0 ≤ phiTwo k mp p := by
  have hf := phi2_pos (div_pos hp.1 hmp).le (tiltMean_nonneg_of_pos hk (vP_nonneg hp) 0)
  have hI : 0 ≤ ∫ s in (0 : ℝ)..1, ‖varVec univ k (vP p) s (gP p)‖ ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun s _ ↦ sq_nonneg _
  unfold phiTwo
  positivity

/-- `phiTwo ≤ θ² qLow` (`∫₀¹ ≤ ∫₀^∞`) for positive densities. -/
theorem phiTwo_le {k : Fin N → ℝ} {κ : ℝ} {i₀ : Fin N} (hk : RateData k κ i₀) {mp : ℝ}
    {p : ℝ × E × (Fin N → ℝ) × (Fin N → E)} (hv : ∀ i, 0 < vP p i)
    (hβ₀ : 1 / 2 ≤ p.1 / mp) (hβ₁ : p.1 / mp ≤ 1) :
    phiTwo k mp p ≤ p.1 ^ 2 * qLow k (p.1 / mp) Internal.ALG6.cZero (vP p) (gP p) (hP p) := by
  have hI := (lemma61_integrated (gP p) (hP p) (hk.tiltData hv) hk.exists_pos hβ₀ hβ₁).1
  have hle : (∫ s in (0 : ℝ)..1, ‖varVec univ k (vP p) s (gP p)‖ ^ 2) ≤
      ∫ s in Ioi 0, ‖varVec univ k (vP p) s (gP p)‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_mono_set hI (ae_of_all _ fun s ↦ sq_nonneg _)
      (Eventually.of_forall Ioc_subset_Ioi_self)
  unfold phiTwo qLow
  have hb : 0 < (p.1 / mp) ^ 2 := by
    have : (0 : ℝ) < p.1 / mp := by linarith
    positivity
  gcongr

end Dockery.Proof
