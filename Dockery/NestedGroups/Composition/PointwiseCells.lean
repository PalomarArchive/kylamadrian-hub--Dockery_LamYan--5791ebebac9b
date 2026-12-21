/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.NestedGroups.Composition.IncrementFacts
public import Dockery.NestedGroups.Composition.IntegralForms
public import Dockery.NestedGroups.Composition.WeightContinuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The lower bound in integral form for the nested-group data

The cell form of the pointwise lower bound (`Dockery.Internal.Glue`; compare joint Lemma 3.3.1)
with the cell increments of `D`, `f` and `γ` (joint paper (3.3.4)) discharged, rewritten as the two
integrals over the reciprocal rate `λ ∈ [0, 1]` (step functions on the cells
`(λ_{i+1}, λ_i]`, `λ_{M+1} = 0`, as in joint paper (3.3.3)).

Species are `0, …, M` (`M` = the paper's `N`), `λ_0 = 1 > λ_1 > ⋯ > λ_M > 0`; the cells use the
rates extended by `λ_{M+1} = 0` (`lamExt`).

## Main statements

* `Dockery.Internal.KEY.lamExt`: the rates with `λ_{M+1} = 0`.
* `Dockery.Internal.KEY.qForm_add_inner_vecL_ge_integral_concrete`: the integral lower bound.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §3.3.2,
  (3.3.3)–(3.3.7).
-/

public section

namespace Dockery.Internal.KEY

open Set MeasureTheory Dockery.Internal.ALG2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The rates `λ_0, …, λ_M` extended by `λ_{M+1} = 0` (and `0` beyond). -/
@[expose] noncomputable def lamExt (M : ℕ) (lam : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k ≤ M then lam k else 0

theorem lamExt_of_le {M : ℕ} {lam : ℕ → ℝ} {k : ℕ} (hk : k ≤ M) : lamExt M lam k = lam k := by
  simp [lamExt, hk]

theorem lamExt_succ (M : ℕ) (lam : ℕ → ℝ) : lamExt M lam (M + 1) = 0 := by
  simp [lamExt]

/-- A strictly decreasing chain is antitone. -/
theorem lam_le_of_le {M : ℕ} {lam : ℕ → ℝ} (hanti : ∀ k, k + 1 ≤ M → lam (k + 1) < lam k)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ M) : lam j ≤ lam i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact ((hanti j hj).le).trans (ih (by omega))

theorem lamExt_anti {M : ℕ} {lam : ℕ → ℝ} (hlam : ∀ k ≤ M, 0 < lam k)
    (hanti : ∀ k, k + 1 ≤ M → lam (k + 1) < lam k) :
    ∀ i ≤ M, lamExt M lam (i + 1) ≤ lamExt M lam i := by
  intro i hi
  rw [lamExt_of_le hi]
  by_cases h : i + 1 ≤ M
  · rw [lamExt_of_le h]; exact (hanti i h).le
  · have : i = M := by omega
    subst this; rw [lamExt_succ]; exact (hlam _ le_rfl).le

theorem lamExt_mem {M : ℕ} {lam : ℕ → ℝ} (hlam : ∀ k ≤ M, 0 < lam k) (hlam0 : lam 0 = 1)
    (hanti : ∀ k, k + 1 ≤ M → lam (k + 1) < lam k) :
    ∀ i ≤ M + 1, 0 ≤ lamExt M lam i ∧ lamExt M lam i ≤ 1 := by
  intro i hi
  by_cases h : i ≤ M
  · rw [lamExt_of_le h]
    exact ⟨(hlam i h).le, hlam0 ▸ lam_le_of_le hanti (Nat.zero_le i) h⟩
  · simp [lamExt, h]

/-- `∫_{λ_{i+1}}^{λ_i} t' = t(λ_i) - t(λ_{i+1})`. -/
theorem integral_tDeriv (ω a b : ℝ) :
    ∫ y in a..b, ALG1.rOf ω * ALG1.tOf ω y = ALG1.tOf ω b - ALG1.tOf ω a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => ALG8.hasDerivAt_tOf ω y)
    ((ALG8.continuous_tDeriv ω).intervalIntegrable _ _)

/-- **The integral lower bound**, for the nested-group data (`F_1 = θ`, `F_k = F(λ_k)`,
`Ḟ_k = ∂_ω F(λ_k)`, `t_k = t(λ_k)`, `x = U_i/U_j`, `P = meanTau`, `κ = 1/t̄ - 1`):
`Q + h·L ≥ -|h|² ∑_{k>1} δ_k ℓ(λ_k, M_k) + |W_N|²/2 + pP|h|² + (pP - θt(0)κ) h·W_N
  + ∫₀¹ [D/2 |W_λ|² + f/2 P_λ|q_λ|² + p(D - f)P_λ h·q_λ] + ∫₀¹ θt'(1 - X - Xκ) h·W_λ`. -/
theorem qForm_add_inner_vecL_ge_integral_concrete {ω : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω ≤ 14 / 25)
    {M : ℕ} {lam mm F Fd : ℕ → ℝ} {tbar : ℝ}
    (hlam : ∀ k ≤ M, 0 < lam k) (hlam0 : lam 0 = 1)
    (hanti : ∀ k, k + 1 ≤ M → lam (k + 1) < lam k)
    (hm : ∀ k ≤ M, 0 < mm k) (q : ℕ → E) (h : E)
    (hF0 : F 0 = ALG1.thetaOf ω) (hF : ∀ k, 1 ≤ k → k ≤ M → F k = ALG1.bigF ω (lam k))
    (hFM : F (M + 1) = 0)
    (hFd : ∀ k, 1 ≤ k → k ≤ M → Fd k = deriv (fun ω' ↦ ALG1.bigF ω' (lam k)) ω)
    (hFdM : Fd (M + 1) = 0) :
    -(‖h‖ ^ 2 * ∑ k ∈ Finset.range M, (meanTau lam mm (k + 1) - meanTau lam mm k) *
        ALG4.ellCost (ALG1.bigH ω (lam (k + 1))) (ALG1.smallD ω (lam (k + 1))) (ALG1.pOf ω)
          (lam (k + 1)) ((meanTau lam mm k + meanTau lam mm (k + 1)) / 2)) +
      ‖q M - h‖ ^ 2 / 2 + ALG1.pOf ω * meanTau lam mm M * ‖h‖ ^ 2 +
      (ALG1.pOf ω * meanTau lam mm M - ALG1.thetaOf ω * ALG1.tOf ω 0 * (1 / tbar - 1)) *
        inner ℝ h (q M - h) +
      (∫ l in (0 : ℝ)..1, (ω * ALG1.dBar ω l / 2 *
          ‖ALG8.stepFn M (lamExt M lam) (fun i ↦ q i - h) l‖ ^ 2 +
        ALG1.smallF ω l / 2 * ALG8.stepFn M (lamExt M lam) (meanTau lam mm) l *
          ‖ALG8.stepFn M (lamExt M lam) q l‖ ^ 2 +
        ALG1.pOf ω * (ω * ALG1.dBar ω l - ALG1.smallF ω l) *
          ALG8.stepFn M (lamExt M lam) (meanTau lam mm) l *
          inner ℝ h (ALG8.stepFn M (lamExt M lam) q l))) +
      (∫ l in (0 : ℝ)..1, ALG1.thetaOf ω * (ALG1.rOf ω * ALG1.tOf ω l) *
        (1 - ALG8.stepFn M (lamExt M lam) (fun i ↦ massRatio mm i M) l -
          ALG8.stepFn M (lamExt M lam) (fun i ↦ massRatio mm i M) l * (1 / tbar - 1)) *
        inner ℝ h (ALG8.stepFn M (lamExt M lam) (fun i ↦ q i - h) l)) ≤
    ALG4.qForm M (fun i ↦ (1 + (lam i)⁻¹) * F i - (1 + (lam (i + 1))⁻¹) * F (i + 1))
        (fun i ↦ (lam (i + 1))⁻¹ - (lam i)⁻¹) (fun j ↦ F j - F (j + 1)) (massRatio mm) q
        (fun i ↦ q i - h) +
      inner ℝ h (ALG4.vecL M (ALG1.thetaOf ω) (ALG1.pOf ω) (ALG1.tOf ω (lam M)) tbar
        (fun i ↦ ALG1.tOf ω (lam i) - ALG1.tOf ω (lam (i + 1)))
        (fun i ↦ (1 + (lam i)⁻¹) * F i - (1 + (lam (i + 1))⁻¹) * F (i + 1))
        (fun j ↦ F j - F (j + 1)) (fun j ↦ Fd j - Fd (j + 1))
        (fun i ↦ (lam (i + 1))⁻¹ - (lam i)⁻¹) (meanTau lam mm) (massRatio mm) q
        (fun i ↦ q i - h)) := by
  set L' := lamExt M lam with hL'
  have hL'0 : L' 0 = 1 := by rw [hL', lamExt_of_le (Nat.zero_le _), hlam0]
  have hL'N : L' (M + 1) = 0 := lamExt_succ M lam
  have hL'anti := lamExt_anti hlam hanti
  have hL'mem := lamExt_mem hlam hlam0 hanti
  have hlam1 : ∀ j ≤ M, lam j ≤ 1 := fun j hj => hlam0 ▸ lam_le_of_le hanti (Nat.zero_le j) hj
  -- the cell increments (3.3.4) for `D` and `f`
  have hD := Glue.hD_of hω1 (lam := L') (a := fun k ↦ (lam k)⁻¹)
    (D := fun i ↦ (1 + (lam i)⁻¹) * F i - (1 + (lam (i + 1))⁻¹) * F (i + 1)) hL'0 hL'N
    hL'anti hL'mem (fun i hi => by rw [hL', lamExt_of_le hi]; exact hlam i hi)
    (by simp [hlam0]) (fun i _ hi => by rw [hL', lamExt_of_le hi]) hF0
    (fun i h1 hi => by rw [hL', lamExt_of_le hi]; exact hF i h1 hi) hFM (fun _ _ => rfl)
  have hf44 := Glue.hf44_of (lam := L') (f := fun j ↦ F j - F (j + 1)) hL'0 hL'N hL'anti
    hL'mem hF0 (fun i h1 hi => by rw [hL', lamExt_of_le hi]; exact hF i h1 hi) hFM
    (fun _ _ => rfl)
  have hfpos := Glue.hfpos_of hω0 hω1 (f := fun j ↦ F j - F (j + 1)) hlam hlam1
    (fun i hi => hanti i hi) hF0 hF hFM (fun _ _ => rfl)
  have key := Glue.qForm_add_inner_vecL_ge_of_masses hω0 hω1 (N := M)
    (θ := ALG1.thetaOf ω) (tN := ALG1.tOf ω (lam M)) (tbar := tbar) (κ := 1 / tbar - 1)
    (t0 := ALG1.tOf ω 0) (H1 := ALG1.bigH ω 1) (F1 := ALG1.bigF ω 1)
    (γ := fun i ↦ ALG1.tOf ω (lam i) - ALG1.tOf ω (lam (i + 1)))
    (D := fun i ↦ (1 + (lam i)⁻¹) * F i - (1 + (lam (i + 1))⁻¹) * F (i + 1))
    (f := fun j ↦ F j - F (j + 1)) (fd := fun j ↦ Fd j - Fd (j + 1)) (F := F) (Fd := Fd)
    (lam := lam) (a := fun k ↦ (lam k)⁻¹) (m := mm) (dk := fun k ↦ ALG1.smallD ω (lam k))
    (H := fun k ↦ ALG1.bigH ω (lam k))
    (Dc := fun i ↦ ∫ y in L' (i + 1)..L' i, ω * ALG1.dBar ω y)
    (fc := fun i ↦ ∫ y in L' (i + 1)..L' i, ALG1.smallF ω y)
    (tc := fun i ↦ ∫ y in L' (i + 1)..L' i, ALG1.rOf ω * ALG1.tOf ω y)
    q (fun i ↦ q i - h) h (fun _ _ => rfl) hm hlam hlam1
    (fun i j hij hj => lam_le_of_le hanti hij hj) hlam0 (fun _ _ => rfl) (fun _ _ => rfl)
    (fun k hk => hF (k + 1) (by omega) hk) (fun k hk => hFd (k + 1) (by omega) hk)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hFM hFdM hfpos hD
    (Glue.bigH_one_lt hω1).le hf44
    (fun i hi => by
      rw [integral_tDeriv, hL', lamExt_of_le hi.le, lamExt_of_le (show i + 1 ≤ M by omega)])
    (by simp only [integral_tDeriv, hL', lamExt_of_le le_rfl, lamExt_succ]; ring)
    (by ring)
  have e1 := ALG8.integral_firstLine_eq (Dl := fun y ↦ ω * ALG1.dBar ω y)
    (fl := fun y ↦ ALG1.smallF ω y) (p := ALG1.pOf ω) (meanTau lam mm) q (fun i ↦ q i - h) h
    hL'0 hL'N hL'anti ((continuous_const.mul (Glue.continuous_dBar ω)).intervalIntegrable _ _)
    (((Glue.continuousOn_smallF ω).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc
      zero_le_one)
  have e2 := ALG8.integral_secondLine_eq (tl := fun y ↦ ALG1.rOf ω * ALG1.tOf ω y)
    (θ := ALG1.thetaOf ω) (κ := 1 / tbar - 1) (massRatio mm) (fun i ↦ q i - h) h hL'0 hL'N
    hL'anti ((ALG8.continuous_tDeriv ω).intervalIntegrable _ _)
  simp only [ALG8.cellInt] at e1 e2
  rw [e1, e2]
  exact key

end Dockery.Internal.KEY
