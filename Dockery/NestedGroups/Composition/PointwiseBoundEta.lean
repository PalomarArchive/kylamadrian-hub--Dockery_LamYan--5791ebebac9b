/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.NestedGroups.Composition.ConcreteEta
public import Dockery.NestedGroups.Composition.PointwiseBound
public import Dockery.NestedGroups.Dissipation.IdentityConcrete
public import Dockery.NestedGroups.Weights.Spatial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# The pointwise composition inequality with the reserve `η` as a parameter

The composition inequality (joint paper (3.3.1)), with the reserve replaced by any `η ≥ 0` for
which the computer step holds (`lemma41p η`; the joint paper uses `η = 0.282`, Lemma 3.3.3):
`Q + h·L ≥ 10⁻⁴ P|h|² + ηθ|W°|²`. The proof is that of
`Dockery.Internal.KEY.pointwise_bound`; `η` enters only through the integrand of `B_*` and the
density reserve, and the only properties of `η` used are `η ≥ 0`, `A₁ > 0` and `B₀ > 0` (the
latter two from the computer step). The `η`-free integrands `ig1p`–`ig4p`, `ig6p` are verbatim
copies of `Dockery.Internal.KEY.ig1`–`ig4`, `ig6` (whose bodies are not exposed to other modules).

## Main statements

* `Dockery.Internal.Port3.pointwise_boundp`.
* `Dockery.Internal.Port3.pointwise_dissipationp`: the integrand of `−ℰ'` dominates the
  integrand of `B_η` plus `10⁻⁴ d P|h|²` at every interior point.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §3.3,
  Lemma 3.3.3 and Proposition 3.4.1.
-/

public section

namespace Dockery.Internal.Port3

open Set MeasureTheory Dockery.Internal.ALG2 Dockery.Internal.KEY Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The integrand of the first integral of the integral lower bound. -/
noncomputable def ig1p (ω : ℝ) (M : ℕ) (lam mm : ℕ → ℝ) (q : ℕ → E) (h : E) (l : ℝ) : ℝ :=
  ω * ALG1.dBar ω l / 2 * ‖ALG8.stepFn M (lamExt M lam) (fun i ↦ q i - h) l‖ ^ 2 +
    ALG1.smallF ω l / 2 * ALG8.stepFn M (lamExt M lam) (meanTau lam mm) l *
      ‖ALG8.stepFn M (lamExt M lam) q l‖ ^ 2 +
    ALG1.pOf ω * (ω * ALG1.dBar ω l - ALG1.smallF ω l) *
      ALG8.stepFn M (lamExt M lam) (meanTau lam mm) l *
      inner ℝ h (ALG8.stepFn M (lamExt M lam) q l)

/-- The integrand of the second integral of the integral lower bound. -/
noncomputable def ig2p (ω tbar : ℝ) (M : ℕ) (lam mm : ℕ → ℝ) (q : ℕ → E) (h : E) (l : ℝ) : ℝ :=
  ALG1.thetaOf ω * (ALG1.rOf ω * ALG1.tOf ω l) *
    (1 - ALG8.stepFn M (lamExt M lam) (fun i ↦ massRatio mm i M) l -
      ALG8.stepFn M (lamExt M lam) (fun i ↦ massRatio mm i M) l * (1 / tbar - 1)) *
    inner ℝ h (ALG8.stepFn M (lamExt M lam) (fun i ↦ q i - h) l)

/-- The integrand of the gain `Î_2` (joint paper (3.3.9)). -/
noncomputable def ig3p (ω : ℝ) (M : ℕ) (lam mm : ℕ → ℝ) (q : ℕ → E) (h : E) (l : ℝ) : ℝ :=
  ALG5.zf ω l * ALG5.Df ω l / 2 * ‖ALG8.stepFn M (lamExt M lam) (fun i ↦ q i - h) l‖ ^ 2 +
    ALG5.ff ω l / 2 * ALG8.stepFn M (lamExt M lam) (meanTau lam mm) l *
      ‖ALG8.stepFn M (lamExt M lam) q l‖ ^ 2 +
    ALG5.pω ω * (ALG5.Df ω l - ALG5.ff ω l) * ALG8.stepFn M (lamExt M lam) (meanTau lam mm) l *
      inner ℝ h (ALG8.stepFn M (lamExt M lam) q l)

/-- The integrand of the omitted-mass cost `−Î_3` (joint paper (3.3.10)). -/
noncomputable def ig4p (ω : ℝ) (M : ℕ) (lam mm : ℕ → ℝ) (q : ℕ → E) (h : E) (l : ℝ) : ℝ :=
  ω * ALG5.Af ω l * (1 - ALG8.stepFn M (lamExt M lam) (fun i ↦ massRatio mm i M) l) *
      ‖ALG8.stepFn M (lamExt M lam) (fun i ↦ q i - h) l‖ ^ 2 / 2 +
    ω * ALG5.Cbarf ω l * (1 - ALG8.stepFn M (lamExt M lam) (fun i ↦ massRatio mm i M) l) *
      inner ℝ h (ALG8.stepFn M (lamExt M lam) (fun i ↦ q i - h) l)

/-- The integrand of the density reserve. -/
noncomputable def ig6p (ω : ℝ) (M : ℕ) (lam mm : ℕ → ℝ) (q : ℕ → E) (h : E) (l : ℝ) : ℝ :=
  ALG1.thetaOf ω * (ALG1.rOf ω * ALG1.tOf ω l) *
    ALG8.stepFn M (lamExt M lam) (fun i ↦ massRatio mm i M) l *
    ‖ALG8.stepFn M (lamExt M lam) (fun i ↦ q i - h) l‖ ^ 2

/-- The integrand of the integral in `B_*` (joint paper (3.3.10)) with reserve `η`. -/
noncomputable def ig5p (η ω tbar : ℝ) (M : ℕ) (lam mm : ℕ → ℝ) (q : ℕ → E) (h : E) (l : ℝ) :
    ℝ :=
  (ω * ALG5.Af ω l * ALG8.stepFn M (lamExt M lam) (fun i ↦ massRatio mm i M) l / 2 -
      η * exp (ALG5.rω ω) * (ω * ALG5.Cbarf ω l) *
        ALG8.stepFn M (lamExt M lam) (fun i ↦ massRatio mm i M) l) *
      ‖ALG8.stepFn M (lamExt M lam) (fun i ↦ q i - h) l‖ ^ 2 -
    ω * ALG5.Cbarf ω l * ALG8.stepFn M (lamExt M lam) (fun i ↦ massRatio mm i M) l *
      (1 / tbar - 1) * inner ℝ h (ALG8.stepFn M (lamExt M lam) (fun i ↦ q i - h) l)

/-- The pointwise identity behind the bookkeeping of the composition estimates (joint Lemma 3.3.2),
reserve `η`. -/
theorem ig_pointwisep (η : ℝ) {ω : ℝ} (hω1 : ω ≤ 14 / 25) (tbar : ℝ) (M : ℕ)
    (lam mm : ℕ → ℝ) (q : ℕ → E) (h : E) (l : ℝ) :
    ig1p ω M lam mm q h l + ig2p ω tbar M lam mm q h l =
      ig3p ω M lam mm q h l + ig4p ω M lam mm q h l + ig5p η ω tbar M lam mm q h l +
        η * exp (ALG1.rOf ω) * ig6p ω M lam mm q h l := by
  have e1 := ALG8.theta_mul_tDeriv (Glue.lt_one_add_tConst hω1) l
  have e2 := ALG8.oneSub_zf_mul_Df ω l
  rw [Glue.Df_eq] at e2
  simp only [ig1p, ig2p, ig3p, ig4p, ig5p, ig6p, Glue.Df_eq, Glue.ff_eq, Glue.pω_eq, Glue.rω_eq]
  set a := ‖ALG8.stepFn M (lamExt M lam) (fun i ↦ q i - h) l‖ ^ 2
  set b := inner ℝ h (ALG8.stepFn M (lamExt M lam) (fun i ↦ q i - h) l)
  set X := ALG8.stepFn M (lamExt M lam) (fun i ↦ massRatio mm i M) l
  linear_combination (a / 2) * e2 + ((1 - X - X * (1 / tbar - 1)) * b - η *
    exp (ALG1.rOf ω) * X * a) * e1

section Integrability

variable {ω : ℝ} {M : ℕ} {lam : ℕ → ℝ}
variable (hlam : ∀ k ≤ M, 0 < lam k) (hlam0 : lam 0 = 1)
  (hanti : ∀ k, k + 1 ≤ M → lam (k + 1) < lam k) (mm : ℕ → ℝ) (q : ℕ → E) (h : E)
include hlam hlam0 hanti

theorem ii1p : IntervalIntegrable (ig1p ω M lam mm q h) volume 0 1 := by
  have hD : Continuous fun l ↦ ω * ALG1.dBar ω l := continuous_const.mul (Glue.continuous_dBar ω)
  have := ((ii_step hlam hlam0 hanti (g := fun l ↦ ω * ALG1.dBar ω l / 2)
    (hD.div_const _).continuousOn (fun i ↦ ‖q i - h‖ ^ 2)).add
    (ii_step hlam hlam0 hanti (g := fun l ↦ ALG1.smallF ω l / 2)
      ((continuousOn_smallF_Icc ω).div_const _) (fun i ↦ meanTau lam mm i * ‖q i‖ ^ 2))).add
    (ii_step hlam hlam0 hanti (g := fun l ↦ ALG1.pOf ω * (ω * ALG1.dBar ω l - ALG1.smallF ω l))
      (continuousOn_const.mul (hD.continuousOn.sub (continuousOn_smallF_Icc ω)))
      (fun i ↦ meanTau lam mm i * inner ℝ h (q i)))
  convert this using 1
  funext l; simp only [ig1p, ALG8.stepFn]; ring

theorem ii2p (tbar : ℝ) : IntervalIntegrable (ig2p ω tbar M lam mm q h) volume 0 1 := by
  have := ii_step hlam hlam0 hanti
    (g := fun l ↦ ALG1.thetaOf ω * (ALG1.rOf ω * ALG1.tOf ω l))
    (continuous_const.mul (ALG8.continuous_tDeriv ω)).continuousOn
    (fun i ↦ (1 - massRatio mm i M - massRatio mm i M * (1 / tbar - 1)) * inner ℝ h (q i - h))
  convert this using 1
  funext l; simp only [ig2p, ALG8.stepFn]; ring

theorem ii3p : IntervalIntegrable (ig3p ω M lam mm q h) volume 0 1 := by
  have hD := ALG8.continuous_Df ω
  have := ((ii_step hlam hlam0 hanti (g := fun l ↦ ALG5.zf ω l * ALG5.Df ω l / 2)
    (((ALG8.continuous_zf ω).mul hD).div_const _).continuousOn (fun i ↦ ‖q i - h‖ ^ 2)).add
    (ii_step hlam hlam0 hanti (g := fun l ↦ ALG5.ff ω l / 2)
      ((continuousOn_ff_Icc ω).div_const _) (fun i ↦ meanTau lam mm i * ‖q i‖ ^ 2))).add
    (ii_step hlam hlam0 hanti (g := fun l ↦ ALG5.pω ω * (ALG5.Df ω l - ALG5.ff ω l))
      (continuousOn_const.mul (hD.continuousOn.sub (continuousOn_ff_Icc ω)))
      (fun i ↦ meanTau lam mm i * inner ℝ h (q i)))
  convert this using 1
  funext l; simp only [ig3p, ALG8.stepFn]; ring

theorem ii4p : IntervalIntegrable (ig4p ω M lam mm q h) volume 0 1 := by
  have hA := ALG8.continuous_Af ω
  have hC := ALG8.continuous_Cbarf ω
  have := (ii_step hlam hlam0 hanti (g := fun l ↦ ω * ALG5.Af ω l / 2)
    ((continuous_const.mul hA).div_const _).continuousOn
    (fun i ↦ (1 - massRatio mm i M) * ‖q i - h‖ ^ 2)).add
    (ii_step hlam hlam0 hanti (g := fun l ↦ ω * ALG5.Cbarf ω l)
      (continuous_const.mul hC).continuousOn
      (fun i ↦ (1 - massRatio mm i M) * inner ℝ h (q i - h)))
  convert this using 1
  funext l; simp only [ig4p, ALG8.stepFn]; ring

theorem ii5p (η tbar : ℝ) : IntervalIntegrable (ig5p η ω tbar M lam mm q h) volume 0 1 := by
  have hA := ALG8.continuous_Af ω
  have hC := ALG8.continuous_Cbarf ω
  have := ((ii_step hlam hlam0 hanti (g := fun l ↦ ω * ALG5.Af ω l / 2)
    ((continuous_const.mul hA).div_const _).continuousOn
    (fun i ↦ massRatio mm i M * ‖q i - h‖ ^ 2)).sub
    (ii_step hlam hlam0 hanti
      (g := fun l ↦ η * exp (ALG5.rω ω) * (ω * ALG5.Cbarf ω l))
      (continuous_const.mul (continuous_const.mul hC)).continuousOn
      (fun i ↦ massRatio mm i M * ‖q i - h‖ ^ 2))).sub
    (ii_step hlam hlam0 hanti (g := fun l ↦ ω * ALG5.Cbarf ω l)
      (continuous_const.mul hC).continuousOn
      (fun i ↦ massRatio mm i M * (1 / tbar - 1) * inner ℝ h (q i - h)))
  convert this using 1
  funext l; simp only [ig5p, ALG8.stepFn]; ring

omit [InnerProductSpace ℝ E] in
theorem ii6p : IntervalIntegrable (ig6p ω M lam mm q h) volume 0 1 := by
  have := ii_step hlam hlam0 hanti
    (g := fun l ↦ ALG1.thetaOf ω * (ALG1.rOf ω * ALG1.tOf ω l))
    (continuous_const.mul (ALG8.continuous_tDeriv ω)).continuousOn
    (fun i ↦ massRatio mm i M * ‖q i - h‖ ^ 2)
  convert this using 1
  funext l; simp only [ig6p, ALG8.stepFn]; ring

/-- The integrals of the lower bound split into those of `Î_2`, `Î_3`, `B_*` and the density
reserve (reserve `η`). -/
theorem integral_ig_eqp (η : ℝ) (hω1 : ω ≤ 14 / 25) (tbar : ℝ) :
    (∫ l in (0 : ℝ)..1, ig1p ω M lam mm q h l) + (∫ l in (0 : ℝ)..1, ig2p ω tbar M lam mm q h l) =
      (∫ l in (0 : ℝ)..1, ig3p ω M lam mm q h l) + (∫ l in (0 : ℝ)..1, ig4p ω M lam mm q h l) +
        (∫ l in (0 : ℝ)..1, ig5p η ω tbar M lam mm q h l) +
        η * exp (ALG1.rOf ω) * ∫ l in (0 : ℝ)..1, ig6p ω M lam mm q h l := by
  have i1 := ii1p (ω := ω) hlam hlam0 hanti mm q h
  have i2 := ii2p (ω := ω) hlam hlam0 hanti mm q h tbar
  have i3 := ii3p (ω := ω) hlam hlam0 hanti mm q h
  have i4 := ii4p (ω := ω) hlam hlam0 hanti mm q h
  have i5 := ii5p (ω := ω) hlam hlam0 hanti mm q h η tbar
  have i6 := (ii6p (ω := ω) hlam hlam0 hanti mm q h).const_mul (η * exp (ALG1.rOf ω))
  have i34 : IntervalIntegrable (fun l ↦ ig3p ω M lam mm q h l + ig4p ω M lam mm q h l)
      volume 0 1 := i3.add i4
  have i345 : IntervalIntegrable (fun l ↦ ig3p ω M lam mm q h l + ig4p ω M lam mm q h l +
      ig5p η ω tbar M lam mm q h l) volume 0 1 := i34.add i5
  have a1 : (∫ l in (0 : ℝ)..1, ig3p ω M lam mm q h l + ig4p ω M lam mm q h l) =
      (∫ l in (0 : ℝ)..1, ig3p ω M lam mm q h l) + ∫ l in (0 : ℝ)..1, ig4p ω M lam mm q h l :=
    intervalIntegral.integral_add i3 i4
  have a2 : (∫ l in (0 : ℝ)..1, ig3p ω M lam mm q h l + ig4p ω M lam mm q h l +
      ig5p η ω tbar M lam mm q h l) =
      (∫ l in (0 : ℝ)..1, ig3p ω M lam mm q h l + ig4p ω M lam mm q h l) +
        ∫ l in (0 : ℝ)..1, ig5p η ω tbar M lam mm q h l :=
    intervalIntegral.integral_add i34 i5
  have a3 : (∫ l in (0 : ℝ)..1, ig3p ω M lam mm q h l + ig4p ω M lam mm q h l +
      ig5p η ω tbar M lam mm q h l + η * exp (ALG1.rOf ω) * ig6p ω M lam mm q h l) =
      (∫ l in (0 : ℝ)..1, ig3p ω M lam mm q h l + ig4p ω M lam mm q h l +
        ig5p η ω tbar M lam mm q h l) +
        ∫ l in (0 : ℝ)..1, η * exp (ALG1.rOf ω) * ig6p ω M lam mm q h l :=
    intervalIntegral.integral_add i345 i6
  rw [← intervalIntegral.integral_add i1 i2, ← intervalIntegral.integral_const_mul, ← a1,
    ← a2, ← a3]
  exact intervalIntegral.integral_congr fun l _ ↦ ig_pointwisep η hω1 tbar M lam mm q h l

end Integrability

/-- **The pointwise composition inequality, reserve `η`** (joint paper (3.3.1), with the
density reserve): for `0 ≤ ω ≤ 0.56`, rates `1 = λ_0 > λ_1 > ⋯ > λ_M > 0`, positive masses
`m*` and vectors `q_i`, `h` (`W_i = q_i - h`), `10⁻⁴ P|h|² + ηθ|W°|² ≤ Q + h·L`, given `η ≥ 0`
and the computer step with reserve `η`. -/
theorem pointwise_boundp {η : ℝ} (hη : 0 ≤ η) (h41 : lemma41p η) {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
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
    1 / 10000 * meanTau lam mm M * ‖h‖ ^ 2 + η * θ * ‖Wo‖ ^ 2 ≤
      ALG4.qForm M (fun i ↦ (1 + (lam i)⁻¹) * F i - (1 + (lam (i + 1))⁻¹) * F (i + 1))
          (fun i ↦ (lam (i + 1))⁻¹ - (lam i)⁻¹) (fun j ↦ F j - F (j + 1)) (massRatio mm) q W +
        inner ℝ h (ALG4.vecL M θ (ALG1.pOf ω) (t M) tbar (fun i ↦ t i - t (i + 1))
          (fun i ↦ (1 + (lam i)⁻¹) * F i - (1 + (lam (i + 1))⁻¹) * F (i + 1))
          (fun j ↦ F j - F (j + 1)) (fun j ↦ Fd j - Fd (j + 1))
          (fun i ↦ (lam (i + 1))⁻¹ - (lam i)⁻¹) (meanTau lam mm) (massRatio mm) q W) := by
  intro θ F Fd t W tbar Wo
  have hω : ω ∈ Icc (0 : ℝ) 0.56 := ⟨hω0, by linarith⟩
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
  change _ ≤ _ + (∫ l in (0 : ℝ)..1, ig1p ω M lam mm q h l) +
    (∫ l in (0 : ℝ)..1, ig2p ω tbar M lam mm q h l)
  -- the gain `Î_2`
  have k2 := ALG8.gradientSplit_ge_concrete hω (meanTau lam mm) q (fun i ↦ q i - h) h hL'0
    hL'N hL'anti (fun _ _ => rfl) hP0 hmono hle
  change _ ≤ ∫ l in (0 : ℝ)..1, ig3p ω M lam mm q h l at k2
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
          (lamExt M lam (k + 1))) ≤ ∫ l in (0 : ℝ)..1, ig4p ω M lam mm q h l at k3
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
  have k4 := densityRemainder_ge_concretep h41 (κ := 1 / tbar - 1)
    (P := meanTau lam mm M) hω (fun i ↦ massRatio mm i M) (fun i ↦ q i - h) h hL'0 hL'N
    hL'anti hX0 hX1 hκ0 (by rw [Glue.rω_eq]; exact hκup)
  change _ ≤ ∫ l in (0 : ℝ)..1, ig5p η ω tbar M lam mm q h l at k4
  -- the density reserve
  have k5 := ALG8.reserve_density_integral (tl := fun y ↦ ALG1.rOf ω * ALG1.tOf ω y)
    (t0 := ALG1.tOf ω 0) (tbar := tbar) (η := η) (θ := ALG1.thetaOf ω)
    (r := ALG1.rOf ω) (fun i ↦ massRatio mm i M) (fun i ↦ q i - h) hL'0 hL'N hL'anti
    ((ALG8.continuous_tDeriv ω).intervalIntegrable _ _)
    (fun l _ => ALG8.tDeriv_nonneg hω0 hω1 l) hX0 (exp_pos _).le htbarI htpos hη
    (div_pos (exp_pos _) (by unfold ALG1.tConst; norm_num)).le htinv
  change η * ALG1.thetaOf ω * ‖tbar⁻¹ • (ALG1.tOf ω 0 • (q M - h) +
      ∫ l in (0 : ℝ)..1, (ALG1.rOf ω * ALG1.tOf ω l *
        ALG8.stepFn M (lamExt M lam) (fun i ↦ massRatio mm i M) l) •
        ALG8.stepFn M (lamExt M lam) (fun i ↦ q i - h) l)‖ ^ 2 ≤
      η * ALG1.thetaOf ω * ‖q M - h‖ ^ 2 +
        η * exp (ALG1.rOf ω) * ∫ l in (0 : ℝ)..1, ig6p ω M lam mm q h l at k5
  -- the square at `W_N` (`B₀ > 0` from the computer step)
  have hB0 : 0 < 1 - 2 * η * ALG1.thetaOf ω := by
    have := (h41.1 ω hω 0 ⟨le_rfl, zero_le_one⟩).2
    rwa [B₀p, Glue.θω_eq] at this
  have k6 := ALG5.cost_WN (η := η) (θ := ALG1.thetaOf ω) hB0
    (abs_beta_le_mu hω1 hPM.1 hκlow hκup) h (q M - h)
  -- the scalar inequality and the telescoping identities
  have hred : ∀ k < M, 1 / 10000 ≤ ALG1.pOf ω + ALG5.Gf ω (lam (k + 1)) -
      ALG8.kSup (fun l => ω * ALG5.Cbarf ω l ^ 2 / (2 * ALG5.Af ω l)) (lam (k + 1)) -
      ALG4.ellCost (ALG1.bigH ω (lam (k + 1))) (ALG1.smallD ω (lam (k + 1))) (ALG1.pOf ω)
        (lam (k + 1)) ((meanTau lam mm k + meanTau lam mm (k + 1)) / 2) -
      2 * ((meanTau lam mm k + meanTau lam mm (k + 1)) / 2) * Bstp η ω := by
    intro k hk
    have r := reduction_kSupp h41 hω ⟨(hlam _ hk).le, hlam1 _ hk⟩ (hmid k hk)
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
  have hBst : Bstp η ω = ALG5.mu (ALG1.pOf ω) (ALG1.rOf ω) (ALG1.sOf ω) ^ 2 /
      (2 * (1 - 2 * η * ALG1.thetaOf ω)) + (exp (ALG5.rω ω) - 1) ^ 2 *
        ∫ l in (0 : ℝ)..1, ω * ALG5.Cbarf ω l ^ 2 / (2 * A₁p η ω l) := by
    rw [Bstp, ALG5.μf, B₀p, Glue.θω_eq, ALG5.mu]
    simp only [Glue.pω_eq, Glue.sω_eq, Glue.rω_eq]
  rw [hBst] at k8
  have hI := integral_ig_eqp (ω := ω) hlam hlam0 hanti mm q h η hω1 tbar
  change 1 / 10000 * meanTau lam mm M * ‖h‖ ^ 2 + η * ALG1.thetaOf ω * ‖Wo‖ ^ 2 ≤ _
  rw [hWo]
  linear_combination k8 + k5 + k2 + k3 + k4 + k6 - hI

section Dissipation

open TauCeti.PDE InnerProductSpace Dockery.Internal.ALG1 Dockery.Proof
open scoped NNReal RealInnerProductSpace Laplacian Gradient

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **The pointwise dissipation inequality, reserve `η`**. At an interior point with
`0 ≤ ω ≤ 0.56`, the integrand of `−ℰ'` (after the integrations by parts of (3.2.1)) is at least
the integrand of `B_η` plus `10⁻⁴ d P|h|²`, given `η ≥ 0` and the computer step with reserve `η`. -/
theorem pointwise_dissipationp {η : ℝ} (hη : 0 ≤ η) (h41 : lemma41p η) {M : ℕ}
    {d : Fin (M + 1) → ℝ}
    (hd_pos : ∀ i, 0 < d i) (hd_mono : StrictMono d) {θ : E → ℝ} {v : Fin (M + 1) → E → ℝ}
    {x : E} (hθd : HasFDerivAt θ (fderiv ℝ θ x) x) (hθx : 0 < θ x)
    (hω : 0 ≤ omegaOf θ x ∧ omegaOf θ x ≤ 14 / 25)
    (hvd : ∀ k, HasFDerivAt (v k) (fderiv ℝ (v k) x) x) (hvpos : ∀ k, 0 < v k x) :
    ((∑ k, v k x) - θ x) ^ 2 + d ⟨0, M.succ_pos⟩ * (η * θ x *
        ‖(∑ k, v k x)⁻¹ • ∇ (fun y ↦ ∑ k, v k y) x - (θ x)⁻¹ • ∇ θ x‖ ^ 2 -
        ((∑ k, v k x) - θ x) * ⟪(θ x)⁻¹ • ∇ θ x,
          (∑ k, v k x)⁻¹ • ∇ (fun y ↦ ∑ k, v k y) x - (θ x)⁻¹ • ∇ θ x⟫) +
      1 / 10000 * d ⟨0, M.succ_pos⟩ * meanTau (lamSeq (d ⟨0, M.succ_pos⟩) d)
          (mmSeq (weightW (d ⟨0, M.succ_pos⟩) d θ) v x) M * ‖(θ x)⁻¹ • ∇ θ x‖ ^ 2 ≤
      (∑ k, v k x - θ x) ^ 2 -
        d ⟨0, M.succ_pos⟩ * fderiv ℝ (fun y ↦ (∑ k, v k y) / θ y - 1) x (∇ θ x) -
        ∑ i, ∑ j ∈ Finset.Iic i, d j * fderiv ℝ (fun y ↦ coefF (d ⟨0, M.succ_pos⟩) d θ i y *
          weightW (d ⟨0, M.succ_pos⟩) d θ j y /
            cumMassFn (weightW (d ⟨0, M.succ_pos⟩) d θ) v i y) x (∇ (v j) x) := by
  set d₀ := d ⟨0, M.succ_pos⟩ with hd₀def
  have hd₀ : 0 < d₀ := hd_pos _
  rw [integrand_eq_concrete hd_pos hθd hθx hω hvd hvpos]
  have hlam_lt : ∀ k (hk : k < M + 1), lamSeq d₀ d k = d₀ / d ⟨k, hk⟩ := fun k hk ↦
    extN_of_lt _ hk
  have hwpos : ∀ k, 0 < weightW d₀ d θ k x := fun k ↦ weightW_pos _ _ _ _ _
  have hpb : 1 / 10000 * meanTau (lamSeq d₀ d) (mmSeq (weightW d₀ d θ) v x) M *
        ‖(θ x)⁻¹ • ∇ θ x‖ ^ 2 + η * thetaOf (omegaOf θ x) *
        ‖woPB M (omegaOf θ x) (lamSeq d₀ d) (mmSeq (weightW d₀ d θ) v x)
          (qSeq (weightW d₀ d θ) v x) ((θ x)⁻¹ • ∇ θ x)‖ ^ 2 ≤
      qlPB M (omegaOf θ x) (lamSeq d₀ d) (mmSeq (weightW d₀ d θ) v x)
        (qSeq (weightW d₀ d θ) v x) ((θ x)⁻¹ • ∇ θ x) :=
    pointwise_boundp hη h41 hω.1 hω.2
      (fun k hk ↦ by rw [hlam_lt k (by omega)]; exact div_pos hd₀ (hd_pos _))
      (by rw [hlam_lt 0 M.succ_pos]; exact div_self hd₀.ne')
      (fun k hk ↦ by
        rw [hlam_lt k (by omega), hlam_lt (k + 1) (by omega)]
        exact div_lt_div_of_pos_left hd₀ (hd_pos _) (hd_mono (Fin.mk_lt_mk.2 (by omega))))
      (mmSeq_pos hwpos hvpos) _ _
  rw [wo_concrete hvd hvpos, thetaOf_omegaOf hθx] at hpb
  have := mul_le_mul_of_nonneg_left hpb hd₀.le
  linarith

end Dissipation

end Dockery.Internal.Port3
