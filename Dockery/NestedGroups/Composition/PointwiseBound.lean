/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.NestedGroups.Weights.TotalDensity
public import Dockery.NestedGroups.Composition.ConcreteForms
public import Dockery.NestedGroups.Composition.DefinitionIdentification
public import Dockery.NestedGroups.Composition.Signs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# The pointwise composition inequality

The composition inequality (joint paper (3.3.1), §3.3), here with the reserve `η = 0.141`: for
the nested-group data at one point (`0 ≤ ω ≤ 0.56`, rates `1 = λ_0 > λ_1 > ⋯ > λ_M > 0`, positive
weighted masses, arbitrary vectors `q_i`, `h`), `Q + h·L ≥ 10⁻⁴ P|h|² + ηθ|W°|²`: the integral
lower bound (`PointwiseCells`, compare Lemma 3.3.1), the gain `Î_2` (3.3.9), the omitted-mass
cost `Î_3`, the density reserve and the cost `B_*` (3.3.10), the completed square at `W_N`, the
telescoping identities after (3.3.2), and the scalar inequality (3.3.13) at `η = 0.141` (joint
Appendix B.4; input P9).

## Main statements

* `Dockery.Internal.KEY.pointwise_bound`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §3.3 and
  Appendix B.
-/

public section

namespace Dockery.Internal.KEY

open Set MeasureTheory Dockery.Internal.ALG2 Real

/-- The summation step (compare joint paper (3.3.12)): if every coefficient of `δ_k` is at least
`10⁻⁴`, with `∑ δ_k = P` and `∑ 2M_kδ_k = P²`, then
`10⁻⁴ P a ≤ -a∑δℓ + pPa + a∑δG - a∑δK - B_* P² a` (`a ≥ 0`). -/
theorem sum_reduction {n : ℕ} (δ G K ℓ μk : ℕ → ℝ) {p Bst P a : ℝ}
    (hδ : ∀ k < n, 0 ≤ δ k)
    (hred : ∀ k < n, 1 / 10000 ≤ p + G k - K k - ℓ k - 2 * μk k * Bst)
    (h1 : ∑ k ∈ Finset.range n, δ k = P)
    (h2 : ∑ k ∈ Finset.range n, 2 * μk k * δ k = P ^ 2) (ha : 0 ≤ a) :
    1 / 10000 * P * a ≤ -(a * ∑ k ∈ Finset.range n, δ k * ℓ k) + p * P * a +
      a * ∑ k ∈ Finset.range n, δ k * G k - a * ∑ k ∈ Finset.range n, δ k * K k -
      Bst * P ^ 2 * a := by
  have hle : ∑ k ∈ Finset.range n, 1 / 10000 * δ k ≤
      ∑ k ∈ Finset.range n, δ k * (p + G k - K k - ℓ k - 2 * μk k * Bst) :=
    Finset.sum_le_sum fun k hk => by
      have := mul_le_mul_of_nonneg_left (hred k (Finset.mem_range.1 hk))
        (hδ k (Finset.mem_range.1 hk))
      linarith
  have e : ∀ k, δ k * (p + G k - K k - ℓ k - 2 * μk k * Bst) =
      p * δ k + δ k * G k - δ k * K k - δ k * ℓ k - Bst * (2 * μk k * δ k) := fun k => by ring
  rw [Finset.sum_congr rfl fun k _ => e k, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, h1, h2] at hle
  have := mul_le_mul_of_nonneg_left hle ha
  nlinarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The integrand of the first integral of the integral lower bound. -/
noncomputable def ig1 (ω : ℝ) (M : ℕ) (lam mm : ℕ → ℝ) (q : ℕ → E) (h : E) (l : ℝ) : ℝ :=
  ω * ALG1.dBar ω l / 2 * ‖ALG8.stepFn M (lamExt M lam) (fun i ↦ q i - h) l‖ ^ 2 +
    ALG1.smallF ω l / 2 * ALG8.stepFn M (lamExt M lam) (meanTau lam mm) l *
      ‖ALG8.stepFn M (lamExt M lam) q l‖ ^ 2 +
    ALG1.pOf ω * (ω * ALG1.dBar ω l - ALG1.smallF ω l) *
      ALG8.stepFn M (lamExt M lam) (meanTau lam mm) l *
      inner ℝ h (ALG8.stepFn M (lamExt M lam) q l)

/-- The integrand of the second integral of the integral lower bound. -/
noncomputable def ig2 (ω tbar : ℝ) (M : ℕ) (lam mm : ℕ → ℝ) (q : ℕ → E) (h : E) (l : ℝ) : ℝ :=
  ALG1.thetaOf ω * (ALG1.rOf ω * ALG1.tOf ω l) *
    (1 - ALG8.stepFn M (lamExt M lam) (fun i ↦ massRatio mm i M) l -
      ALG8.stepFn M (lamExt M lam) (fun i ↦ massRatio mm i M) l * (1 / tbar - 1)) *
    inner ℝ h (ALG8.stepFn M (lamExt M lam) (fun i ↦ q i - h) l)

/-- The integrand of the gain `Î_2` (joint paper (3.3.9)). -/
noncomputable def ig3 (ω : ℝ) (M : ℕ) (lam mm : ℕ → ℝ) (q : ℕ → E) (h : E) (l : ℝ) : ℝ :=
  ALG5.zf ω l * ALG5.Df ω l / 2 * ‖ALG8.stepFn M (lamExt M lam) (fun i ↦ q i - h) l‖ ^ 2 +
    ALG5.ff ω l / 2 * ALG8.stepFn M (lamExt M lam) (meanTau lam mm) l *
      ‖ALG8.stepFn M (lamExt M lam) q l‖ ^ 2 +
    ALG5.pω ω * (ALG5.Df ω l - ALG5.ff ω l) * ALG8.stepFn M (lamExt M lam) (meanTau lam mm) l *
      inner ℝ h (ALG8.stepFn M (lamExt M lam) q l)

/-- The integrand of the omitted-mass cost `−Î_3` (joint paper (3.3.10)). -/
noncomputable def ig4 (ω : ℝ) (M : ℕ) (lam mm : ℕ → ℝ) (q : ℕ → E) (h : E) (l : ℝ) : ℝ :=
  ω * ALG5.Af ω l * (1 - ALG8.stepFn M (lamExt M lam) (fun i ↦ massRatio mm i M) l) *
      ‖ALG8.stepFn M (lamExt M lam) (fun i ↦ q i - h) l‖ ^ 2 / 2 +
    ω * ALG5.Cbarf ω l * (1 - ALG8.stepFn M (lamExt M lam) (fun i ↦ massRatio mm i M) l) *
      inner ℝ h (ALG8.stepFn M (lamExt M lam) (fun i ↦ q i - h) l)

/-- The integrand of the integral in `B_*` (joint paper (3.3.10)). -/
noncomputable def ig5 (ω tbar : ℝ) (M : ℕ) (lam mm : ℕ → ℝ) (q : ℕ → E) (h : E) (l : ℝ) : ℝ :=
  (ω * ALG5.Af ω l * ALG8.stepFn M (lamExt M lam) (fun i ↦ massRatio mm i M) l / 2 -
      ALG5.cη * exp (ALG5.rω ω) * (ω * ALG5.Cbarf ω l) *
        ALG8.stepFn M (lamExt M lam) (fun i ↦ massRatio mm i M) l) *
      ‖ALG8.stepFn M (lamExt M lam) (fun i ↦ q i - h) l‖ ^ 2 -
    ω * ALG5.Cbarf ω l * ALG8.stepFn M (lamExt M lam) (fun i ↦ massRatio mm i M) l *
      (1 / tbar - 1) * inner ℝ h (ALG8.stepFn M (lamExt M lam) (fun i ↦ q i - h) l)

/-- The integrand of the density reserve. -/
noncomputable def ig6 (ω : ℝ) (M : ℕ) (lam mm : ℕ → ℝ) (q : ℕ → E) (h : E) (l : ℝ) : ℝ :=
  ALG1.thetaOf ω * (ALG1.rOf ω * ALG1.tOf ω l) *
    ALG8.stepFn M (lamExt M lam) (fun i ↦ massRatio mm i M) l *
    ‖ALG8.stepFn M (lamExt M lam) (fun i ↦ q i - h) l‖ ^ 2

/-- The pointwise identity behind the bookkeeping of the composition estimates (joint Lemma 3.3.2):
`D = zD + (1 - z)D`, `(1 - z)D = ωA = ωA(1 - X) + ωAX`, `θt' = ωC̄`. -/
theorem ig_pointwise {ω : ℝ} (hω1 : ω ≤ 14 / 25) (tbar : ℝ) (M : ℕ) (lam mm : ℕ → ℝ)
    (q : ℕ → E) (h : E) (l : ℝ) :
    ig1 ω M lam mm q h l + ig2 ω tbar M lam mm q h l =
      ig3 ω M lam mm q h l + ig4 ω M lam mm q h l + ig5 ω tbar M lam mm q h l +
        0.141 * exp (ALG1.rOf ω) * ig6 ω M lam mm q h l := by
  have e1 := ALG8.theta_mul_tDeriv (Glue.lt_one_add_tConst hω1) l
  have e2 := ALG8.oneSub_zf_mul_Df ω l
  rw [Glue.Df_eq] at e2
  simp only [ig1, ig2, ig3, ig4, ig5, ig6, Glue.Df_eq, Glue.ff_eq, Glue.pω_eq, Glue.rω_eq,
    ALG5.cη]
  set a := ‖ALG8.stepFn M (lamExt M lam) (fun i ↦ q i - h) l‖ ^ 2
  set b := inner ℝ h (ALG8.stepFn M (lamExt M lam) (fun i ↦ q i - h) l)
  set X := ALG8.stepFn M (lamExt M lam) (fun i ↦ massRatio mm i M) l
  linear_combination (a / 2) * e2 + ((1 - X - X * (1 / tbar - 1)) * b - 0.141 *
    exp (ALG1.rOf ω) * X * a) * e1

section Integrability

variable {ω : ℝ} {M : ℕ} {lam : ℕ → ℝ}

/-- `g · v_λ` is interval integrable on `[0, 1]` (the extended rates). -/
theorem ii_step (hlam : ∀ k ≤ M, 0 < lam k) (hlam0 : lam 0 = 1)
    (hanti : ∀ k, k + 1 ≤ M → lam (k + 1) < lam k) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 1)) (v : ℕ → ℝ) :
    IntervalIntegrable (fun l ↦ g l * ALG8.stepFn M (lamExt M lam) v l) volume 0 1 :=
  ALG8.intervalIntegrable_mul_stepFn v (by rw [lamExt_of_le (Nat.zero_le _), hlam0])
    (lamExt_succ M lam) (lamExt_anti hlam hanti) (hg.intervalIntegrable_of_Icc zero_le_one)

theorem continuousOn_smallF_Icc (ω : ℝ) : ContinuousOn (fun l ↦ ALG1.smallF ω l) (Icc 0 1) :=
  (Glue.continuousOn_smallF ω).mono Icc_subset_Ici_self

theorem continuousOn_ff_Icc (ω : ℝ) : ContinuousOn (fun l ↦ ALG5.ff ω l) (Icc 0 1) :=
  (ALG8.continuousOn_ff ω).mono Icc_subset_Ici_self

variable (hlam : ∀ k ≤ M, 0 < lam k) (hlam0 : lam 0 = 1)
  (hanti : ∀ k, k + 1 ≤ M → lam (k + 1) < lam k) (mm : ℕ → ℝ) (q : ℕ → E) (h : E)
include hlam hlam0 hanti

theorem ii1 : IntervalIntegrable (ig1 ω M lam mm q h) volume 0 1 := by
  have hD : Continuous fun l ↦ ω * ALG1.dBar ω l := continuous_const.mul (Glue.continuous_dBar ω)
  have := ((ii_step hlam hlam0 hanti (g := fun l ↦ ω * ALG1.dBar ω l / 2)
    (hD.div_const _).continuousOn (fun i ↦ ‖q i - h‖ ^ 2)).add
    (ii_step hlam hlam0 hanti (g := fun l ↦ ALG1.smallF ω l / 2)
      ((continuousOn_smallF_Icc ω).div_const _) (fun i ↦ meanTau lam mm i * ‖q i‖ ^ 2))).add
    (ii_step hlam hlam0 hanti (g := fun l ↦ ALG1.pOf ω * (ω * ALG1.dBar ω l - ALG1.smallF ω l))
      (continuousOn_const.mul (hD.continuousOn.sub (continuousOn_smallF_Icc ω)))
      (fun i ↦ meanTau lam mm i * inner ℝ h (q i)))
  convert this using 1
  funext l; simp only [ig1, ALG8.stepFn]; ring

theorem ii2 (tbar : ℝ) : IntervalIntegrable (ig2 ω tbar M lam mm q h) volume 0 1 := by
  have := ii_step hlam hlam0 hanti
    (g := fun l ↦ ALG1.thetaOf ω * (ALG1.rOf ω * ALG1.tOf ω l))
    (continuous_const.mul (ALG8.continuous_tDeriv ω)).continuousOn
    (fun i ↦ (1 - massRatio mm i M - massRatio mm i M * (1 / tbar - 1)) * inner ℝ h (q i - h))
  convert this using 1
  funext l; simp only [ig2, ALG8.stepFn]; ring

theorem ii3 : IntervalIntegrable (ig3 ω M lam mm q h) volume 0 1 := by
  have hD := ALG8.continuous_Df ω
  have := ((ii_step hlam hlam0 hanti (g := fun l ↦ ALG5.zf ω l * ALG5.Df ω l / 2)
    (((ALG8.continuous_zf ω).mul hD).div_const _).continuousOn (fun i ↦ ‖q i - h‖ ^ 2)).add
    (ii_step hlam hlam0 hanti (g := fun l ↦ ALG5.ff ω l / 2)
      ((continuousOn_ff_Icc ω).div_const _) (fun i ↦ meanTau lam mm i * ‖q i‖ ^ 2))).add
    (ii_step hlam hlam0 hanti (g := fun l ↦ ALG5.pω ω * (ALG5.Df ω l - ALG5.ff ω l))
      (continuousOn_const.mul (hD.continuousOn.sub (continuousOn_ff_Icc ω)))
      (fun i ↦ meanTau lam mm i * inner ℝ h (q i)))
  convert this using 1
  funext l; simp only [ig3, ALG8.stepFn]; ring

theorem ii4 : IntervalIntegrable (ig4 ω M lam mm q h) volume 0 1 := by
  have hA := ALG8.continuous_Af ω
  have hC := ALG8.continuous_Cbarf ω
  have := (ii_step hlam hlam0 hanti (g := fun l ↦ ω * ALG5.Af ω l / 2)
    ((continuous_const.mul hA).div_const _).continuousOn
    (fun i ↦ (1 - massRatio mm i M) * ‖q i - h‖ ^ 2)).add
    (ii_step hlam hlam0 hanti (g := fun l ↦ ω * ALG5.Cbarf ω l)
      (continuous_const.mul hC).continuousOn
      (fun i ↦ (1 - massRatio mm i M) * inner ℝ h (q i - h)))
  convert this using 1
  funext l; simp only [ig4, ALG8.stepFn]; ring

theorem ii5 (tbar : ℝ) : IntervalIntegrable (ig5 ω tbar M lam mm q h) volume 0 1 := by
  have hA := ALG8.continuous_Af ω
  have hC := ALG8.continuous_Cbarf ω
  have := ((ii_step hlam hlam0 hanti (g := fun l ↦ ω * ALG5.Af ω l / 2)
    ((continuous_const.mul hA).div_const _).continuousOn
    (fun i ↦ massRatio mm i M * ‖q i - h‖ ^ 2)).sub
    (ii_step hlam hlam0 hanti
      (g := fun l ↦ ALG5.cη * exp (ALG5.rω ω) * (ω * ALG5.Cbarf ω l))
      (continuous_const.mul (continuous_const.mul hC)).continuousOn
      (fun i ↦ massRatio mm i M * ‖q i - h‖ ^ 2))).sub
    (ii_step hlam hlam0 hanti (g := fun l ↦ ω * ALG5.Cbarf ω l)
      (continuous_const.mul hC).continuousOn
      (fun i ↦ massRatio mm i M * (1 / tbar - 1) * inner ℝ h (q i - h)))
  convert this using 1
  funext l; simp only [ig5, ALG8.stepFn]; ring

omit [InnerProductSpace ℝ E] in
theorem ii6 : IntervalIntegrable (ig6 ω M lam mm q h) volume 0 1 := by
  have := ii_step hlam hlam0 hanti
    (g := fun l ↦ ALG1.thetaOf ω * (ALG1.rOf ω * ALG1.tOf ω l))
    (continuous_const.mul (ALG8.continuous_tDeriv ω)).continuousOn
    (fun i ↦ massRatio mm i M * ‖q i - h‖ ^ 2)
  convert this using 1
  funext l; simp only [ig6, ALG8.stepFn]; ring

/-- The integrals of the lower bound split into those of `Î_2`, `Î_3`, `B_*` and the reserve. -/
theorem integral_ig_eq (hω1 : ω ≤ 14 / 25) (tbar : ℝ) :
    (∫ l in (0 : ℝ)..1, ig1 ω M lam mm q h l) + (∫ l in (0 : ℝ)..1, ig2 ω tbar M lam mm q h l) =
      (∫ l in (0 : ℝ)..1, ig3 ω M lam mm q h l) + (∫ l in (0 : ℝ)..1, ig4 ω M lam mm q h l) +
        (∫ l in (0 : ℝ)..1, ig5 ω tbar M lam mm q h l) +
        0.141 * exp (ALG1.rOf ω) * ∫ l in (0 : ℝ)..1, ig6 ω M lam mm q h l := by
  have i1 := ii1 (ω := ω) hlam hlam0 hanti mm q h
  have i2 := ii2 (ω := ω) hlam hlam0 hanti mm q h tbar
  have i3 := ii3 (ω := ω) hlam hlam0 hanti mm q h
  have i4 := ii4 (ω := ω) hlam hlam0 hanti mm q h
  have i5 := ii5 (ω := ω) hlam hlam0 hanti mm q h tbar
  have i6 := (ii6 (ω := ω) hlam hlam0 hanti mm q h).const_mul (0.141 * exp (ALG1.rOf ω))
  have i34 : IntervalIntegrable (fun l ↦ ig3 ω M lam mm q h l + ig4 ω M lam mm q h l)
      volume 0 1 := i3.add i4
  have i345 : IntervalIntegrable (fun l ↦ ig3 ω M lam mm q h l + ig4 ω M lam mm q h l +
      ig5 ω tbar M lam mm q h l) volume 0 1 := i34.add i5
  have a1 : (∫ l in (0 : ℝ)..1, ig3 ω M lam mm q h l + ig4 ω M lam mm q h l) =
      (∫ l in (0 : ℝ)..1, ig3 ω M lam mm q h l) + ∫ l in (0 : ℝ)..1, ig4 ω M lam mm q h l :=
    intervalIntegral.integral_add i3 i4
  have a2 : (∫ l in (0 : ℝ)..1, ig3 ω M lam mm q h l + ig4 ω M lam mm q h l +
      ig5 ω tbar M lam mm q h l) =
      (∫ l in (0 : ℝ)..1, ig3 ω M lam mm q h l + ig4 ω M lam mm q h l) +
        ∫ l in (0 : ℝ)..1, ig5 ω tbar M lam mm q h l :=
    intervalIntegral.integral_add i34 i5
  have a3 : (∫ l in (0 : ℝ)..1, ig3 ω M lam mm q h l + ig4 ω M lam mm q h l +
      ig5 ω tbar M lam mm q h l + 0.141 * exp (ALG1.rOf ω) * ig6 ω M lam mm q h l) =
      (∫ l in (0 : ℝ)..1, ig3 ω M lam mm q h l + ig4 ω M lam mm q h l +
        ig5 ω tbar M lam mm q h l) +
        ∫ l in (0 : ℝ)..1, 0.141 * exp (ALG1.rOf ω) * ig6 ω M lam mm q h l :=
    intervalIntegral.integral_add i345 i6
  rw [← intervalIntegral.integral_add i1 i2, ← intervalIntegral.integral_const_mul, ← a1,
    ← a2, ← a3]
  exact intervalIntegral.integral_congr fun l _ ↦ ig_pointwise hω1 tbar M lam mm q h l

end Integrability

/-- **The pointwise composition inequality** (joint paper (3.3.1), with the density reserve
`η = 0.141`): for `0 ≤ ω ≤ 0.56`, rates `1 = λ_0 > λ_1 > ⋯ > λ_M > 0`, positive masses `m*` and
vectors `q_i`, `h` (`W_i = q_i - h`), with the coefficients of joint §3.1,
`10⁻⁴ P|h|² + ηθ|W°|² ≤ Q + h·L` (`η = 0.141`, `t̄ = ∑ γ_i x_{iN} + t_N`,
`W° = t̄⁻¹(∑ γ_i x_{iN} W_i + t_N W_N)`), given the scalar inequality at `η = 0.141` (input P9). -/
theorem pointwise_bound (hP9 : Dockery.InputP9) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    {ω : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω ≤ 14 / 25) {M : ℕ} {lam mm : ℕ → ℝ}
    (hlam : ∀ k ≤ M, 0 < lam k) (hlam0 : lam 0 = 1)
    (hanti : ∀ k, k + 1 ≤ M → lam (k + 1) < lam k)
    (hm : ∀ k ≤ M, 0 < mm k) (q : ℕ → E) (h : E) :
    let θ := ALG1.thetaOf ω
    let F : ℕ → ℝ := fun k ↦ if k = 0 then θ else if k ≤ M then ALG1.bigF ω (lam k) else 0
    let Fd : ℕ → ℝ := fun k ↦ if k = 0 then θ else
      if k ≤ M then deriv (fun ω' ↦ ALG1.bigF ω' (lam k)) ω else 0
    let t : ℕ → ℝ := fun k ↦ ALG1.tOf ω (lam k)
    let W : ℕ → E := fun i ↦ q i - h
    let tbar : ℝ := ∑ i ∈ Finset.range M, (t i - t (i + 1)) * massRatio mm i M + t M
    let Wo : E := tbar⁻¹ • (∑ i ∈ Finset.range M, ((t i - t (i + 1)) * massRatio mm i M) • W i +
      t M • W M)
    1 / 10000 * meanTau lam mm M * ‖h‖ ^ 2 + 0.141 * θ * ‖Wo‖ ^ 2 ≤
      ALG4.qForm M (fun i ↦ (1 + (lam i)⁻¹) * F i - (1 + (lam (i + 1))⁻¹) * F (i + 1))
          (fun i ↦ (lam (i + 1))⁻¹ - (lam i)⁻¹) (fun j ↦ F j - F (j + 1)) (massRatio mm) q W +
        inner ℝ h (ALG4.vecL M θ (ALG1.pOf ω) (t M) tbar (fun i ↦ t i - t (i + 1))
          (fun i ↦ (1 + (lam i)⁻¹) * F i - (1 + (lam (i + 1))⁻¹) * F (i + 1))
          (fun j ↦ F j - F (j + 1)) (fun j ↦ Fd j - Fd (j + 1))
          (fun i ↦ (lam (i + 1))⁻¹ - (lam i)⁻¹) (meanTau lam mm) (massRatio mm) q W) := by
  intro θ F Fd t W tbar Wo
  have hω : ω ∈ Icc (0 : ℝ) 0.56 := ⟨hω0, by linarith⟩
  have h41 : ALG5.lemma41 := Glue.lemma41_iff_inputP9.2 hP9
  have hlam1 : ∀ k ≤ M, lam k ≤ 1 := fun k hk =>
    hlam0 ▸ lam_le_of_le hanti (Nat.zero_le k) hk
  have hL'0 : lamExt M lam 0 = 1 := by rw [lamExt_of_le (Nat.zero_le _), hlam0]
  have hL'N := lamExt_succ M lam
  have hL'anti := lamExt_anti hlam hanti
  -- the weighted means `P_k`
  have hP0 : meanTau lam mm 0 = 0 := meanTau_zero hlam0
  have hmono : ∀ k < M, meanTau lam mm k ≤ meanTau lam mm (k + 1) := fun k hk =>
    sub_nonneg.1 (meanTau_succ_sub_nonneg (fun j hj => hm j (by omega))
      (fun j hj => hlam1 j (by omega)) (fun j hj => lam_le_of_le hanti hj hk))
  have hmid : ∀ k < M, 0 ≤ (meanTau lam mm k + meanTau lam mm (k + 1)) / 2 ∧
      (meanTau lam mm k + meanTau lam mm (k + 1)) / 2 ≤ 1 - lam (k + 1) := fun k hk =>
    meanTau_mid_mem (fun j hj => hm j (by omega)) (fun j hj => hlam1 j (by omega))
      (fun j hj => lam_le_of_le hanti hj hk)
  have hle : ∀ k < M, meanTau lam mm (k + 1) ≤ 1 - lamExt M lam (k + 1) := fun k hk => by
    rw [lamExt_of_le hk]
    exact (meanTau_mem (i := k + 1) (c := 1 - lam (k + 1)) (fun j hj => hm j (by omega))
      (fun j hj => hlam1 j (by omega))
      (fun j hj => by linarith [lam_le_of_le hanti hj hk])).2
  have hPM := meanTau_mem (lam := lam) (m := mm) (i := M) (c := 1) hm hlam1
    fun j hj => by linarith [hlam j hj]
  -- `t̄` and `κ`
  obtain ⟨htpos, htinv, hκlow, hκup⟩ :=
    kappa_bounds_concrete hω0 hω1 hm hlam hlam1 (tbar := tbar) rfl
  have hr0 := ALG8.rOf_nonneg hω0 hω1
  have hκ0 : 0 ≤ 1 / tbar - 1 := by
    have : 0 ≤ 1 - exp (-ALG1.rOf ω) := by
      have := exp_le_one_iff.2 (neg_nonpos.2 hr0)
      linarith
    exact le_trans (mul_nonneg this hPM.1) hκlow
  have hX0 : ∀ i ≤ M, 0 ≤ massRatio mm i M := fun i hi => (ALG8.massRatio_mem hm hi).1
  have hX1 : ∀ i ≤ M, massRatio mm i M ≤ 1 := fun i hi => (ALG8.massRatio_mem hm hi).2
  have htw := tbar_wo_eq_integral (ω := ω) hm hlam hlam0 hanti (fun i ↦ q i - h)
  have htbarI : tbar = ALG1.tOf ω 0 + ∫ l in (0 : ℝ)..1, ALG1.rOf ω * ALG1.tOf ω l *
      ALG8.stepFn M (lamExt M lam) (fun i ↦ massRatio mm i M) l := htw.1
  have hWo : Wo = tbar⁻¹ • (ALG1.tOf ω 0 • (q M - h) + ∫ l in (0 : ℝ)..1,
      (ALG1.rOf ω * ALG1.tOf ω l * ALG8.stepFn M (lamExt M lam) (fun i ↦ massRatio mm i M) l) •
        ALG8.stepFn M (lamExt M lam) (fun i ↦ q i - h) l) :=
    congrArg (tbar⁻¹ • ·) htw.2
  -- the integral lower bound
  have k1 := qForm_add_inner_vecL_ge_integral_concrete hω0 hω1 (tbar := tbar) (F := F)
    (Fd := Fd) hlam hlam0 hanti hm q h (by simp [F, θ])
    (fun k h1 hk => by simp [F, show k ≠ 0 by omega, hk]) (by simp [F])
    (fun k h1 hk => by simp [Fd, show k ≠ 0 by omega, hk]) (by simp [Fd])
  refine le_trans ?_ k1
  change _ ≤ _ + (∫ l in (0 : ℝ)..1, ig1 ω M lam mm q h l) +
    (∫ l in (0 : ℝ)..1, ig2 ω tbar M lam mm q h l)
  -- the gain `Î_2`
  have k2 := ALG8.gradientSplit_ge_concrete hω (meanTau lam mm) q (fun i ↦ q i - h) h hL'0
    hL'N hL'anti (fun _ _ => rfl) hP0 hmono hle
  change _ ≤ ∫ l in (0 : ℝ)..1, ig3 ω M lam mm q h l at k2
  have hG : ∑ k ∈ Finset.range M, (meanTau lam mm (k + 1) - meanTau lam mm k) *
      ALG5.Gf ω (lamExt M lam (k + 1)) = ∑ k ∈ Finset.range M,
        (meanTau lam mm (k + 1) - meanTau lam mm k) * ALG5.Gf ω (lam (k + 1)) :=
    Finset.sum_congr rfl fun k hk => by rw [lamExt_of_le (Finset.mem_range.1 hk)]
  rw [hG] at k2
  -- the omitted-mass cost `Î_3`
  have k3 := ALG8.omittedMass_ge_concrete hω (m := mm) (fun i ↦ q i - h) h hL'0 hL'N hL'anti hm
  change -(‖h‖ ^ 2 * ∑ k ∈ Finset.range M,
      (meanTau (lamExt M lam) mm (k + 1) - meanTau (lamExt M lam) mm k) *
        ALG8.kSup (fun l => ω * ALG5.Cbarf ω l ^ 2 / (2 * ALG5.Af ω l))
          (lamExt M lam (k + 1))) ≤ ∫ l in (0 : ℝ)..1, ig4 ω M lam mm q h l at k3
  have hK : ∑ k ∈ Finset.range M,
      (meanTau (lamExt M lam) mm (k + 1) - meanTau (lamExt M lam) mm k) *
        ALG8.kSup (fun l => ω * ALG5.Cbarf ω l ^ 2 / (2 * ALG5.Af ω l))
          (lamExt M lam (k + 1)) = ∑ k ∈ Finset.range M,
      (meanTau lam mm (k + 1) - meanTau lam mm k) *
        ALG8.kSup (fun l => ω * ALG5.Cbarf ω l ^ 2 / (2 * ALG5.Af ω l)) (lam (k + 1)) :=
    Finset.sum_congr rfl fun k hk => by
      have hk' := Finset.mem_range.1 hk
      rw [meanTau_lamExt mm hk', meanTau_lamExt mm hk'.le, lamExt_of_le hk']
  rw [hK] at k3
  -- the cost `B_*`
  have k4 := ALG8.densityRemainder_ge_concrete h41 (κ := 1 / tbar - 1)
    (P := meanTau lam mm M) hω (fun i ↦ massRatio mm i M) (fun i ↦ q i - h) h hL'0 hL'N
    hL'anti hX0 hX1 hκ0 (by rw [Glue.rω_eq]; exact hκup)
  change _ ≤ ∫ l in (0 : ℝ)..1, ig5 ω tbar M lam mm q h l at k4
  -- the density reserve
  have k5 := ALG8.reserve_density_integral (tl := fun y ↦ ALG1.rOf ω * ALG1.tOf ω y)
    (t0 := ALG1.tOf ω 0) (tbar := tbar) (η := 0.141) (θ := ALG1.thetaOf ω)
    (r := ALG1.rOf ω) (fun i ↦ massRatio mm i M) (fun i ↦ q i - h) hL'0 hL'N hL'anti
    ((ALG8.continuous_tDeriv ω).intervalIntegrable _ _)
    (fun l _ => ALG8.tDeriv_nonneg hω0 hω1 l) hX0 (exp_pos _).le htbarI htpos (by norm_num)
    (div_pos (exp_pos _) (by unfold ALG1.tConst; norm_num)).le htinv
  change 0.141 * ALG1.thetaOf ω * ‖tbar⁻¹ • (ALG1.tOf ω 0 • (q M - h) +
      ∫ l in (0 : ℝ)..1, (ALG1.rOf ω * ALG1.tOf ω l *
        ALG8.stepFn M (lamExt M lam) (fun i ↦ massRatio mm i M) l) •
        ALG8.stepFn M (lamExt M lam) (fun i ↦ q i - h) l)‖ ^ 2 ≤
      0.141 * ALG1.thetaOf ω * ‖q M - h‖ ^ 2 +
        0.141 * exp (ALG1.rOf ω) * ∫ l in (0 : ℝ)..1, ig6 ω M lam mm q h l at k5
  -- the square at `W_N`
  have hB0 : 0 < 1 - 2 * 0.141 * ALG1.thetaOf ω := by
    have := Glue.B₀f_pos hω
    rwa [ALG5.B₀f, ALG5.cη, Glue.θω_eq] at this
  have k6 := ALG5.cost_WN (η := 0.141) (θ := ALG1.thetaOf ω) hB0
    (abs_beta_le_mu hω1 hPM.1 hκlow hκup) h (q M - h)
  -- the scalar inequality and the telescoping identities
  have hred : ∀ k < M, 1 / 10000 ≤ ALG1.pOf ω + ALG5.Gf ω (lam (k + 1)) -
      ALG8.kSup (fun l => ω * ALG5.Cbarf ω l ^ 2 / (2 * ALG5.Af ω l)) (lam (k + 1)) -
      ALG4.ellCost (ALG1.bigH ω (lam (k + 1))) (ALG1.smallD ω (lam (k + 1))) (ALG1.pOf ω)
        (lam (k + 1)) ((meanTau lam mm k + meanTau lam mm (k + 1)) / 2) -
      2 * ((meanTau lam mm k + meanTau lam mm (k + 1)) / 2) * ALG5.Bstf ω := by
    intro k hk
    have r := ALG8.reduction_kSup h41 hω ⟨(hlam _ hk).le, hlam1 _ hk⟩ (hmid k hk)
    rw [Glue.Hf_eq, Glue.dRate_eq_smallD, Glue.pω_eq, ← Glue.ellCost_eq_ell] at r
    exact r
  have h1 : ∑ k ∈ Finset.range M, (meanTau lam mm (k + 1) - meanTau lam mm k) =
      meanTau lam mm M := by
    rw [Finset.sum_range_sub, hP0, sub_zero]
  have h2 : ∑ k ∈ Finset.range M, 2 * ((meanTau lam mm k + meanTau lam mm (k + 1)) / 2) *
      (meanTau lam mm (k + 1) - meanTau lam mm k) = meanTau lam mm M ^ 2 := by
    rw [Finset.sum_congr rfl fun k _ => (show 2 * ((meanTau lam mm k +
      meanTau lam mm (k + 1)) / 2) * (meanTau lam mm (k + 1) - meanTau lam mm k) =
      meanTau lam mm (k + 1) ^ 2 - meanTau lam mm k ^ 2 by ring),
      Finset.sum_range_sub (fun k ↦ meanTau lam mm k ^ 2), hP0]
    ring
  have k8 := sum_reduction (n := M) (fun k ↦ meanTau lam mm (k + 1) - meanTau lam mm k)
    (fun k ↦ ALG5.Gf ω (lam (k + 1)))
    (fun k ↦ ALG8.kSup (fun l => ω * ALG5.Cbarf ω l ^ 2 / (2 * ALG5.Af ω l)) (lam (k + 1)))
    (fun k ↦ ALG4.ellCost (ALG1.bigH ω (lam (k + 1))) (ALG1.smallD ω (lam (k + 1)))
      (ALG1.pOf ω) (lam (k + 1)) ((meanTau lam mm k + meanTau lam mm (k + 1)) / 2))
    (fun k ↦ (meanTau lam mm k + meanTau lam mm (k + 1)) / 2) (a := ‖h‖ ^ 2)
    (fun k hk => sub_nonneg.2 (hmono k hk)) hred h1 h2 (sq_nonneg _)
  beta_reduce at k8
  have hBst : ALG5.Bstf ω = ALG5.mu (ALG1.pOf ω) (ALG1.rOf ω) (ALG1.sOf ω) ^ 2 /
      (2 * (1 - 2 * 0.141 * ALG1.thetaOf ω)) + (exp (ALG5.rω ω) - 1) ^ 2 *
        ∫ l in (0 : ℝ)..1, ω * ALG5.Cbarf ω l ^ 2 / (2 * ALG5.A₁f ω l) := by
    rw [ALG5.Bstf, ALG5.μf, ALG5.B₀f, ALG5.cη, Glue.θω_eq, ALG5.mu]
    simp only [Glue.pω_eq, Glue.sω_eq, Glue.rω_eq]
  rw [hBst] at k8
  have hI := integral_ig_eq (ω := ω) hlam hlam0 hanti mm q h hω1 tbar
  change 1 / 10000 * meanTau lam mm M * ‖h‖ ^ 2 + 0.141 * ALG1.thetaOf ω * ‖Wo‖ ^ 2 ≤ _
  rw [hWo]
  linear_combination k8 + k5 + k2 + k3 + k4 + k6 - hI

end Dockery.Internal.KEY
