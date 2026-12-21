/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Mixture.VarianceCorrection.Lemma451Integrated
public import Dockery.Mixture.Dissipation.SIntegrated
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The `σ`-integrals of the dissipation and the pointwise form of (4.3.5)

Copies of `Dockery.Proof.sIntegrated_identity` and `Dockery.Proof.sIntegrated_lower_bound`
(the `q = 18` version) for rates in `[0, q]`, `q = 199/10`: the
integrability of `Λ · i58` now comes from decay alone (`integrable_l_i58_q`), and the lower
bound from Lemma 4.5.1 (`lemma451_integrated`, `c* = 1/2400000`) for a correction `p` with
`CorrHyp p p'`. At one point, the `μ`-parts of `Q` and `h·J`, the `σ`-integrals of the
`φ`-parts and the scalar-Laplacian contribution add up to
`μ(c|W|² - R h·W) + (f/2)|B̃ + (L/f)W|² + β⁻² ∫ Λ·i58 dσ` ((4.3.5), Appendix C).

## Main statements

* `Dockery.Internal.MIX.sIntegrated_identity_q`,
  `Dockery.Internal.MIX.sIntegrated_lower_bound_q`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §4.3 (Lemma 4.3.1, (4.3.5)), §4.5 (Lemma 4.5.1)
  and Appendix C.
-/

public section

namespace Dockery.Internal.MIX

open Finset Real Filter Set MeasureTheory Topology Asymptotics Dockery.Internal.ALG2
  Dockery.Internal.ALG7 Dockery.Proof
open scoped RealInnerProductSpace

variable {ι : Type*} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The pointwise form of (4.3.5)**: for the tilted family with rates
`0 ≤ ρᵢ ≤ q = 199/10` (a zero rate at `i₀`, a positive rate, nonzero rates `≥ κ > 0`),
`1/2 ≤ β ≤ 1`, `μ = c₀/β`,
`n = M(0)`, `W = Y(0)`, `∇n = δ_{∇v}M(0)`, `T₀ = (1 + n)W + ∇n`, `R = ρ - 1`:
the `s`-integrands of the `φ`-parts of `Q` and `h·J` are integrable, and
`μW·T₀ + ∫Q-part - μR h·T₀ + ∫ h·J-part + μh·(nρW + R∇n) + (φ + φ_y)(n)|h|² + φ'(n)h·∇n
 = μ(c|W|² - R h·W) + (f/2)|B + (L/f)W|² + β⁻² ∫ l·i58 ds`, `B = ∇n + nh`. -/
theorem sIntegrated_identity_q {S : Finset ι} {k v : ι → ℝ} (g : ι → E) (h : E)
    {β κ c₀ ρ : ℝ} {i₀ : ι} (hT : TiltData S k v qMix κ i₀)
    (hβ₀ : 1 / 2 ≤ β) (hβ₁ : β ≤ 1) (hc₀ : c₀ ≠ 0) :
    IntegrableOn (fun s => qInt β (tiltMean S k v s) (tiltVar S k v s) (tiltVec S k v g s)
      (-varVec S k v s g) (-varVecS S k v s g)) (Ioi 0) ∧
    IntegrableOn (fun s => ⟪h, jInt β (tiltMean S k v s) (tiltVar S k v s)
      (tiltVec S k v g s) (-varVec S k v s g) (-varVecS S k v s g)⟫) (Ioi 0) ∧
    c₀ / β * ⟪tiltVec S k v g 0,
        (1 + tiltMean S k v 0) • tiltVec S k v g 0 + varVec S k v 0 g⟫ +
      (∫ s in Ioi 0, qInt β (tiltMean S k v s) (tiltVar S k v s) (tiltVec S k v g s)
        (-varVec S k v s g) (-varVecS S k v s g)) +
      ⟪h, (-(c₀ / β) * (ρ - 1)) •
        ((1 + tiltMean S k v 0) • tiltVec S k v g 0 + varVec S k v 0 g)⟫ +
      (∫ s in Ioi 0, ⟪h, jInt β (tiltMean S k v s) (tiltVar S k v s) (tiltVec S k v g s)
        (-varVec S k v s g) (-varVecS S k v s g)⟫) +
      c₀ / β * ⟪h, (tiltMean S k v 0 * ρ) • tiltVec S k v g 0 +
        (ρ - 1) • varVec S k v 0 g⟫ +
      (phi β (tiltMean S k v 0) + phiY β (tiltMean S k v 0)) * ‖h‖ ^ 2 +
      phi1 β (tiltMean S k v 0) * ⟪h, varVec S k v 0 g⟫ =
    c₀ / β * (cOf β c₀ (tiltMean S k v 0) * ‖tiltVec S k v g 0‖ ^ 2 -
        (ρ - 1) * ⟪h, tiltVec S k v g 0⟫) +
      phi2 β (tiltMean S k v 0) / 2 * ‖varVec S k v 0 g + tiltMean S k v 0 • h +
        ((c₀ / β - phi1 β (tiltMean S k v 0)) / phi2 β (tiltMean S k v 0)) •
          tiltVec S k v g 0‖ ^ 2 +
      (∫ s in Ioi 0, lOf β (tiltMean S k v s) * i58 β (tiltMean S k v s) (tiltVar S k v s)
        (tiltVec S k v g s) (-varVec S k v s g) h) / β ^ 2 := by
  have hκ := hT.kappa_pos
  have hβ0 : 0 < β := by linarith
  have hb := hT.bounds
  have hB := fun s => lOf_xOf_bounds_q hβ₀ hβ₁ (hb s).1.1 (hb s).1.2
  have hl : ∀ s, 1 + β * tiltMean S k v s ≠ 0 := fun s => by
    have := (hb s).1.1; positivity
  -- derivatives in `s`
  have hMd : ∀ s, HasDerivAt (fun s => tiltMean S k v s) (-tiltVar S k v s) s :=
    fun s => hasDerivAt_tiltMean S k v (hT.tiltU_ne s)
  have hYd : ∀ s, HasDerivAt (fun s => tiltVec S k v g s) (-varVec S k v s g) s :=
    fun s => hasDerivAt_tiltVec S k v g (hT.tiltU_ne s)
  have hYsd : ∀ s, HasDerivAt (fun s => -varVec S k v s g) (-varVecS S k v s g) s :=
    fun s => (hasDerivAt_varVec S k v g (hT.tiltU_ne s)).neg
  -- continuity
  have hMc := hT.continuous_tiltMean
  have hVc := hT.continuous_tiltVar
  have hYc := hT.continuous_tiltVec g
  have hvvc := hT.continuous_varVec g
  have hvvSc := hT.continuous_varVecS g
  have hlc : Continuous fun s => 1 + β * tiltMean S k v s := by fun_prop
  have hφ1c : Continuous fun s => phi1 β (tiltMean S k v s) := hMc.div hlc hl
  have hφ2c : Continuous fun s => phi2 β (tiltMean S k v s) :=
    continuous_const.div (hlc.pow 2) fun s => pow_ne_zero 2 (hl s)
  have hφ1Yc : Continuous fun s => phi1Y β (tiltMean S k v s) := by unfold phi1Y; fun_prop
  -- decay
  have hMD : ExpDecayAt κ fun s => tiltMean S k v s := hT.isBigO_tiltMean
  have hMB : EventuallyBdd fun s => tiltMean S k v s := hT.isBigO_one_tiltMean
  have hVD : ExpDecayAt κ fun s => tiltVar S k v s := hT.isBigO_tiltVar
  have hYB : EventuallyBdd fun s => tiltVec S k v g s := hT.isBigO_tiltVec g
  have hYsD : ExpDecayAt κ fun s => -varVec S k v s g := (hT.isBigO_varVec g).neg_left
  have hYsB := hYsD.eventuallyBdd hκ.le
  have hYssD : ExpDecayAt κ fun s => -varVecS S k v s g := (hT.isBigO_varVecS g).neg_left
  have hofM : ∀ {f : ℝ → ℝ} (C : ℝ), (∀ s, |f s| ≤ C * tiltMean S k v s) →
      ExpDecayAt κ f := fun {f} C hf => by
    refine IsBigO.trans (IsBigO.of_bound C (Eventually.of_forall fun s => ?_)) hMD
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (hb s).1.1]; exact hf s
  have hφ1D : ExpDecayAt κ fun s => phi1 β (tiltMean S k v s) :=
    hofM 1 fun s => by rw [one_mul]; exact abs_phi1_le hβ0 (hb s).1.1
  have hφ2B : EventuallyBdd fun s => phi2 β (tiltMean S k v s) :=
    TiltData.isBigO_one_of_le (C := 1) fun s => by
      rw [Real.norm_eq_abs]; exact abs_phi2_le hβ0 (hb s).1.1
  have hφ3B : EventuallyBdd fun s => phi3 β (tiltMean S k v s) :=
    TiltData.isBigO_one_of_le (C := 2) fun s => by
      rw [Real.norm_eq_abs]; exact abs_phi3_le hβ0 hβ₁ (hb s).1.1
  have hφ1YD : ExpDecayAt κ fun s => phi1Y β (tiltMean S k v s) :=
    hofM 2 fun s => abs_phi1Y_le hβ0 (hb s).1.1
  have hφ2YD : ExpDecayAt κ fun s => phi2Y β (tiltMean S k v s) :=
    hofM 2 fun s => abs_phi2Y_le hβ0 hβ₁ (hb s).1.1
  have hψD : ExpDecayAt κ fun s => psi β (tiltMean S k v s) :=
    hofM 42 fun s => by
      have h1 := abs_psi_le hβ₀ (hb s).1.1
      have h2 := (hb s).1.1; have h3 := (hb s).1.2
      unfold qMix at h3
      nlinarith
  have hxD : ExpDecayAt κ fun s => xOf β (tiltMean S k v s) :=
    hofM 1 fun s => by
      rw [one_mul, abs_of_nonneg (hB s).2.2.1]; exact (hB s).2.2.2.1
  have hxB := hxD.eventuallyBdd hκ.le
  have h1MB : EventuallyBdd fun s => 1 + tiltMean S k v s :=
    IsBigO.add (eventuallyBdd_const 1) hMB
  have hTB : EventuallyBdd fun s => tVec (tiltMean S k v s) (tiltVec S k v g s)
      (-varVec S k v s g) := by
    unfold tVec; exact IsBigO.sub (EventuallyBdd.smul h1MB hYB) hYsB
  have hTSD : ExpDecayAt κ fun s => tVecS (tiltMean S k v s) (tiltVar S k v s)
      (tiltVec S k v g s) (-varVec S k v s g) (-varVecS S k v s g) := by
    unfold tVecS
    exact IsBigO.sub (IsBigO.sub (EventuallyBdd.smul_dec h1MB hYsD)
      (ExpDecayAt.smul_bdd hVD hYB)) hYssD
  have hTSB := hTSD.eventuallyBdd hκ.le
  have hqD : ExpDecayAt κ fun s => qInt β (tiltMean S k v s) (tiltVar S k v s)
      (tiltVec S k v g s) (-varVec S k v s g) (-varVecS S k v s g) := by
    unfold qInt
    exact IsBigO.add (EventuallyBdd.mul_dec hφ2B (ExpDecayAt.inner_bdd hYsD hTSB))
      (ExpDecayAt.mul_bdd hφ1D (IsBigO.add (EventuallyBdd.inner hYsB hTB)
        (EventuallyBdd.inner hYB hTSB)))
  have hjD : ExpDecayAt κ fun s => ⟪h, jInt β (tiltMean S k v s) (tiltVar S k v s)
      (tiltVec S k v g s) (-varVec S k v s g) (-varVecS S k v s g)⟫ := by
    unfold jInt
    exact EventuallyBdd.inner_dec (eventuallyBdd_const h)
      (EventuallyBdd.smul_dec (hφ1YD.eventuallyBdd hκ.le).neg_left hTSD)
  have hM2B : EventuallyBdd fun s => tiltMean S k v s ^ 2 :=
    TiltData.isBigO_one_of_le (C := 400) fun s => by
      have h2 := (hb s).1.1; have h3 := (hb s).1.2
      unfold qMix at h3
      rw [Real.norm_of_nonneg (by positivity)]; nlinarith
  have hiD : ExpDecayAt κ fun s => iInt β (tiltMean S k v s) (tiltVar S k v s)
      (tiltVec S k v g s) (-varVec S k v s g) h := by
    unfold iInt qLine3
    refine IsBigO.add (IsBigO.sub (EventuallyBdd.mul_dec hφ2B (IsBigO.sub
      (EventuallyBdd.mul_dec h1MB (IsBigO.add (hYsD.norm_sq hYsB)
        (ExpDecayAt.mul_bdd hVD hYB.norm_sq)))
      (ExpDecayAt.mul_bdd (EventuallyBdd.mul_dec (eventuallyBdd_const 2) hVD)
        (EventuallyBdd.inner hYB hYsB))))
      (ExpDecayAt.div_const' (ExpDecayAt.mul_bdd (EventuallyBdd.mul_dec hφ3B hVD)
        hYsB.norm_sq) 2)) (ExpDecayAt.mul_bdd hVD (IsBigO.sub
      (EventuallyBdd.mul (hφ2YD.eventuallyBdd hκ.le).neg_left
        (EventuallyBdd.inner (eventuallyBdd_const h) hTB))
      (EventuallyBdd.div_const' (EventuallyBdd.mul (EventuallyBdd.mul hφ3B hM2B)
        (eventuallyBdd_const (‖h‖ ^ 2))) 2)))
  -- continuity of the integrands
  have hφ3c : Continuous fun s => phi3 β (tiltMean S k v s) :=
    continuous_const.div (hlc.pow 3) fun s => pow_ne_zero 3 (hl s)
  have hφ2Yc : Continuous fun s => phi2Y β (tiltMean S k v s) := by unfold phi2Y; fun_prop
  have hqc : Continuous fun s => qInt β (tiltMean S k v s) (tiltVar S k v s)
      (tiltVec S k v g s) (-varVec S k v s g) (-varVecS S k v s g) := by
    unfold qInt tVec tVecS; fun_prop
  have hjc : Continuous fun s => ⟪h, jInt β (tiltMean S k v s) (tiltVar S k v s)
      (tiltVec S k v g s) (-varVec S k v s g) (-varVecS S k v s g)⟫ := by
    unfold jInt tVecS; fun_prop
  have hic : Continuous fun s => iInt β (tiltMean S k v s) (tiltVar S k v s)
      (tiltVec S k v g s) (-varVec S k v s g) h := by
    unfold iInt qLine3 tVec; fun_prop
  have hIq := hqD.integrableOn hκ hqc.continuousOn
  have hIj := hjD.integrableOn hκ hjc.continuousOn
  have hIi := hiD.integrableOn hκ hic.continuousOn
  obtain ⟨-, hI58⟩ := integrable_l_i58_q g h hT hβ₀ hβ₁
  refine ⟨hIq, hIj, ?_⟩
  -- boundary term at `σ = 0`: `∫(qInt + h·jInt - iInt) = -C(0)`, `C(∞) = 0`
  have hCD : ExpDecayAt κ fun s => cPrim β (tiltMean S k v s) (tiltVec S k v g s)
      (-varVec S k v s g) h := by
    unfold cPrim qPrim
    exact IsBigO.add (IsBigO.sub (IsBigO.sub
      (ExpDecayAt.mul_bdd hφ1D (EventuallyBdd.inner hYB hTB))
      (ExpDecayAt.div_const' (EventuallyBdd.mul_dec hφ2B (hYsD.norm_sq hYsB)) 2))
      (ExpDecayAt.mul_bdd hφ1YD (EventuallyBdd.inner (eventuallyBdd_const h) hTB)))
      (ExpDecayAt.mul_bdd hψD (eventuallyBdd_const (‖h‖ ^ 2)))
  have e1 := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0)
    (f' := fun s => qInt β (tiltMean S k v s) (tiltVar S k v s) (tiltVec S k v g s)
      (-varVec S k v s g) (-varVecS S k v s g) + ⟪h, jInt β (tiltMean S k v s)
      (tiltVar S k v s) (tiltVec S k v g s) (-varVec S k v s g) (-varVecS S k v s g)⟫ -
      iInt β (tiltMean S k v s) (tiltVar S k v s) (tiltVec S k v g s) (-varVec S k v s g) h)
    (fun s _ => hasDerivAt_cPrim (M := fun s => tiltMean S k v s)
      (V := fun s => tiltVar S k v s) (Y := fun s => tiltVec S k v g s)
      (Ys := fun s => -varVec S k v s g) (Yss := fun s => -varVecS S k v s g) h hβ0.ne'
      (hl s) (hMd s) (hYd s) (hYsd s))
    ((hIq.add hIj).sub hIi) (hCD.tendsto_zero hκ)
  have hIqj : IntegrableOn (fun s => qInt β (tiltMean S k v s) (tiltVar S k v s)
      (tiltVec S k v g s) (-varVec S k v s g) (-varVecS S k v s g) + ⟪h, jInt β
      (tiltMean S k v s) (tiltVar S k v s) (tiltVec S k v g s) (-varVec S k v s g)
      (-varVecS S k v s g)⟫) (Ioi 0) := hIq.add hIj
  rw [integral_sub hIqj hIi, integral_add hIq hIj] at e1
  -- change of variable `dψ = Λ dσ`: `β² ∫ iInt - ∫ l·i58 = -G(0)`, `G(∞) = 0`
  have hGPD : ExpDecayAt κ fun s => (1 - β) * xOf β (tiltMean S k v s) *
      (‖tiltVec S k v g s‖ ^ 2 + xOf β (tiltMean S k v s) * ⟪h, tiltVec S k v g s⟫) :=
    ExpDecayAt.mul_bdd (EventuallyBdd.mul_dec (eventuallyBdd_const (1 - β)) hxD)
      (IsBigO.add hYB.norm_sq (EventuallyBdd.mul hxB
        (EventuallyBdd.inner (eventuallyBdd_const h) hYB)))
  have e2 := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0)
    (f' := fun s => β ^ 2 * iInt β (tiltMean S k v s) (tiltVar S k v s) (tiltVec S k v g s)
      (-varVec S k v s g) h - lOf β (tiltMean S k v s) * i58 β (tiltMean S k v s)
      (tiltVar S k v s) (tiltVec S k v g s) (-varVec S k v s g) h)
    (fun s _ => (hasDerivAt_gPrim (M := fun s => tiltMean S k v s)
      (V := fun s => tiltVar S k v s) (Y := fun s => tiltVec S k v g s)
      (Ys := fun s => -varVec S k v s g) h hβ0.ne' (hl s) (hMd s) (hYd s)).congr_deriv
      (by rw [mul_sub, ← iInt_change_of_variable hβ0.ne' (hl s)]))
    (((hIi.const_mul (β ^ 2)).sub hI58).congr (Eventually.of_forall fun s => rfl))
    (hGPD.tendsto_zero hκ)
  rw [integral_sub (hIi.const_mul (β ^ 2)) hI58, integral_const_mul] at e2
  -- endpoint algebra
  have e55 := endpoint_55 β (c₀ / β) (tiltMean S k v 0) ρ (tiltVec S k v g 0)
    (varVec S k v 0 g) h
  have e64 := assembly_64 (ρ := ρ) hβ0.ne' hc₀ (hl 0) (tiltVec S k v g 0)
    (varVec S k v 0 g + tiltMean S k v 0 • h) h
  have hβ2 : β ^ 2 ≠ 0 := by positivity
  have hI : (∫ s in Ioi 0, iInt β (tiltMean S k v s) (tiltVar S k v s) (tiltVec S k v g s)
      (-varVec S k v s g) h) =
      ((∫ s in Ioi 0, lOf β (tiltMean S k v s) * i58 β (tiltMean S k v s) (tiltVar S k v s)
        (tiltVec S k v g s) (-varVec S k v s g) h) -
        (1 - β) * xOf β (tiltMean S k v 0) * (‖tiltVec S k v g 0‖ ^ 2 +
          xOf β (tiltMean S k v 0) * ⟪h, tiltVec S k v g 0⟫)) / β ^ 2 := by
    field_simp
    linarith
  linear_combination e55 + e1 + e64 + hI

/-- **Pointwise (4.3.5) with Lemma 4.5.1**: under the hypotheses of `sIntegrated_identity`, the
left side of the pointwise (4.3.5) is at least
`μ(c|W|² - R h·W) + (f/2)|B + (L/f)W|² + β⁻² (∫₀^∞ |Y_s|² ds)/2400000`. -/
theorem sIntegrated_lower_bound_q {p p' : ℝ → ℝ → ℝ} (hp : CorrHyp p p') {S : Finset ι}
    {k v : ι → ℝ} (g : ι → E) (h : E)
    {β κ c₀ ρ : ℝ} {i₀ : ι} (hT : TiltData S k v qMix κ i₀) (hi₁ : ∃ i ∈ S, 0 < k i)
    (hβ₀ : 1 / 2 ≤ β) (hβ₁ : β ≤ 1) (hc₀ : c₀ ≠ 0) :
    c₀ / β * (cOf β c₀ (tiltMean S k v 0) * ‖tiltVec S k v g 0‖ ^ 2 -
        (ρ - 1) * ⟪h, tiltVec S k v g 0⟫) +
      phi2 β (tiltMean S k v 0) / 2 * ‖varVec S k v 0 g + tiltMean S k v 0 • h +
        ((c₀ / β - phi1 β (tiltMean S k v 0)) / phi2 β (tiltMean S k v 0)) •
          tiltVec S k v g 0‖ ^ 2 +
      (∫ s in Ioi 0, ‖varVec S k v s g‖ ^ 2) / 2400000 / β ^ 2 ≤
    c₀ / β * ⟪tiltVec S k v g 0,
        (1 + tiltMean S k v 0) • tiltVec S k v g 0 + varVec S k v 0 g⟫ +
      (∫ s in Ioi 0, qInt β (tiltMean S k v s) (tiltVar S k v s) (tiltVec S k v g s)
        (-varVec S k v s g) (-varVecS S k v s g)) +
      ⟪h, (-(c₀ / β) * (ρ - 1)) •
        ((1 + tiltMean S k v 0) • tiltVec S k v g 0 + varVec S k v 0 g)⟫ +
      (∫ s in Ioi 0, ⟪h, jInt β (tiltMean S k v s) (tiltVar S k v s) (tiltVec S k v g s)
        (-varVec S k v s g) (-varVecS S k v s g)⟫) +
      c₀ / β * ⟪h, (tiltMean S k v 0 * ρ) • tiltVec S k v g 0 +
        (ρ - 1) • varVec S k v 0 g⟫ +
      (phi β (tiltMean S k v 0) + phiY β (tiltMean S k v 0)) * ‖h‖ ^ 2 +
      phi1 β (tiltMean S k v 0) * ⟪h, varVec S k v 0 g⟫ := by
  rw [(sIntegrated_identity_q g h hT hβ₀ hβ₁ hc₀ (ρ := ρ)).2.2]
  have h61 := (lemma451_integrated hp g h hT hi₁ hβ₀ hβ₁).2.2
  have hβ2 : 0 < β ^ 2 := pow_pos (by linarith) 2
  have := div_le_div_of_nonneg_right h61 hβ2.le
  linarith

end Dockery.Internal.MIX
