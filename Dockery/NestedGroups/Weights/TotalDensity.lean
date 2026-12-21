/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.NestedGroups.Composition.PointwiseCells
public import Dockery.NestedGroups.Dissipation.IdentityAlgebra
public import Dockery.NestedGroups.Composition.DensityRecovery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The total density `t̄` and `κ = 1/t̄ - 1` for the nested-group data

Compare joint Lemma 3.3.2, Claim 4 (`κ = U_N/S − 1`): `t̄ = ∑ γ_i x_{iN} + t_N` is the average of
`e^{-rτ_i}` with masses `m*_i/U_N`, so `e^{-rP} ≤ t̄ ≤ 1 - (1 - e^{-r})P`, hence
`(1 - e^{-r})P ≤ κ ≤ (e^r - 1)P` and `|pP - θt(0)κ| ≤ μP`; and `t̄`, `W°` in integral form over
the reciprocal rate.

## Main statements

* `Dockery.Internal.KEY.tbar_bounds_concrete`, `kappa_bounds_concrete`, `abs_beta_le_mu`.
* `Dockery.Internal.KEY.tbar_eq_integral`, `wo_eq_integral`: the integral forms.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, Lemma 3.3.2,
  Claim 4.
-/

public section

namespace Dockery.Internal.KEY

open Set MeasureTheory Dockery.Internal.ALG2 Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `P_k` only sees the rates `λ_j`, `j ≤ k`. -/
theorem meanTau_lamExt {M : ℕ} {lam : ℕ → ℝ} (mm : ℕ → ℝ) {k : ℕ} (hk : k ≤ M) :
    meanTau (lamExt M lam) mm k = meanTau lam mm k := by
  unfold meanTau
  congr 1
  exact Finset.sum_congr rfl fun j hj => by
    rw [lamExt_of_le (by simp at hj; omega)]

/-- `t̄ = ∑_k (m*_k/U_N) e^{-r τ_k}` (`τ_k = 1 - λ_k`). -/
theorem tbar_eq_wmean {ω : ℝ} {M : ℕ} {lam mm : ℕ → ℝ} (hm : ∀ k ≤ M, 0 < mm k) :
    ∑ i ∈ Finset.range M, (ALG1.tOf ω (lam i) - ALG1.tOf ω (lam (i + 1))) * massRatio mm i M +
        ALG1.tOf ω (lam M) =
      ∑ k ∈ Finset.range (M + 1), mm k / cumMass mm M * exp (-ALG1.rOf ω * (1 - lam k)) := by
  rw [← tbar_eq (t := fun k ↦ ALG1.tOf ω (lam k)) hm, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [ALG1.tOf, neg_mul]
  ring

/-- `meanTau` as the mean of `τ` with masses `m*_k/U_N`. -/
theorem meanTau_eq_wmean {M : ℕ} (lam mm : ℕ → ℝ) :
    meanTau lam mm M = ∑ k ∈ Finset.range (M + 1), mm k / cumMass mm M * (1 - lam k) := by
  rw [meanTau, Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- The Jensen and chord bounds `e^{-rP} ≤ t̄ ≤ 1 - (1 - e^{-r})P`. -/
theorem tbar_bounds_concrete {ω : ℝ} {M : ℕ} {lam mm : ℕ → ℝ} (hm : ∀ k ≤ M, 0 < mm k)
    (hlam : ∀ k ≤ M, 0 < lam k) (hlam1 : ∀ k ≤ M, lam k ≤ 1) :
    exp (-ALG1.rOf ω * meanTau lam mm M) ≤
        ∑ i ∈ Finset.range M, (ALG1.tOf ω (lam i) - ALG1.tOf ω (lam (i + 1))) *
          massRatio mm i M + ALG1.tOf ω (lam M) ∧
      ∑ i ∈ Finset.range M, (ALG1.tOf ω (lam i) - ALG1.tOf ω (lam (i + 1))) *
          massRatio mm i M + ALG1.tOf ω (lam M) ≤
        1 - (1 - exp (-ALG1.rOf ω)) * meanTau lam mm M := by
  have hU := cumMass_pos hm
  have hmem : ∀ k ∈ Finset.range (M + 1), k ≤ M := fun k hk => by simp at hk; omega
  have h := ALG5.tbar_bounds (Finset.range (M + 1)) (fun k ↦ mm k / cumMass mm M)
    (fun k ↦ 1 - lam k) (ALG1.rOf ω) (fun k hk => (div_pos (hm k (hmem k hk)) hU).le)
    (by rw [← Finset.sum_div]; exact div_self hU.ne')
    (fun k hk => ⟨by linarith [hlam1 k (hmem k hk)], by linarith [hlam k (hmem k hk)]⟩)
  rw [tbar_eq_wmean hm, meanTau_eq_wmean]
  exact h

/-- `(1 - e^{-r})P ≤ κ ≤ (e^r - 1)P`, `t̄ > 0` and `1/t̄ ≤ e^r`. -/
theorem kappa_bounds_concrete {ω : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω ≤ 14 / 25) {M : ℕ}
    {lam mm : ℕ → ℝ} (hm : ∀ k ≤ M, 0 < mm k) (hlam : ∀ k ≤ M, 0 < lam k)
    (hlam1 : ∀ k ≤ M, lam k ≤ 1) {tbar : ℝ}
    (htbar : tbar = ∑ i ∈ Finset.range M, (ALG1.tOf ω (lam i) - ALG1.tOf ω (lam (i + 1))) *
      massRatio mm i M + ALG1.tOf ω (lam M)) :
    0 < tbar ∧ tbar⁻¹ ≤ exp (ALG1.rOf ω) ∧
      (1 - exp (-ALG1.rOf ω)) * meanTau lam mm M ≤ 1 / tbar - 1 ∧
      1 / tbar - 1 ≤ (exp (ALG1.rOf ω) - 1) * meanTau lam mm M := by
  have hr := ALG8.rOf_nonneg hω0 hω1
  have hP := meanTau_mem (lam := lam) (m := mm) (i := M) (c := 1) hm hlam1
    fun j hj => by linarith [hlam j hj]
  obtain ⟨hlow, hup⟩ := tbar_bounds_concrete (ω := ω) hm hlam hlam1
  rw [← htbar] at hlow hup
  have hk := ALG5.kappa_bounds hr hP.1 hP.2 hlow hup
  have hpos : 0 < tbar := (exp_pos _).trans_le hlow
  refine ⟨hpos, ?_, hk.1, hk.2.2.trans' hk.2.1⟩
  have h1 : exp (-ALG1.rOf ω) ≤ tbar := by
    refine le_trans (exp_le_exp.2 ?_) hlow
    nlinarith [hP.2]
  rw [inv_le_comm₀ hpos (exp_pos _), ← exp_neg]
  exact h1

/-- `|pP - θ t(0) κ| ≤ μP` (`μ` is `μ₀` of joint paper (3.3.10)). -/
theorem abs_beta_le_mu {ω : ℝ} (hω1 : ω ≤ 14 / 25) {P κ : ℝ} (hP : 0 ≤ P)
    (hlow : (1 - exp (-ALG1.rOf ω)) * P ≤ κ) (hup : κ ≤ (exp (ALG1.rOf ω) - 1) * P) :
    |ALG1.pOf ω * P - ALG1.thetaOf ω * ALG1.tOf ω 0 * κ| ≤
      ALG5.mu (ALG1.pOf ω) (ALG1.rOf ω) (ALG1.sOf ω) * P := by
  have hT := Glue.lt_one_add_tConst hω1
  have h := ALG5.abs_sub_le_mu (p := ALG1.pOf ω) (ALG1.one_add_sOf_pos hT) hP hlow hup
  rw [ALG1.thetaOf_eq hT, ALG1.tOf]
  simpa only [neg_mul] using h

/-- The cell integral of `t'` over the cell `i` of the extended rates. -/
theorem cellInt_tDeriv {ω : ℝ} {M : ℕ} {lam : ℕ → ℝ} {i : ℕ} (hi : i < M) :
    ALG8.cellInt (lamExt M lam) (fun y ↦ ALG1.rOf ω * ALG1.tOf ω y) i =
      ALG1.tOf ω (lam i) - ALG1.tOf ω (lam (i + 1)) := by
  rw [ALG8.cellInt, integral_tDeriv, lamExt_of_le hi.le, lamExt_of_le (show i + 1 ≤ M by omega)]

theorem cellInt_tDeriv_last {ω : ℝ} {M : ℕ} {lam : ℕ → ℝ} :
    ALG8.cellInt (lamExt M lam) (fun y ↦ ALG1.rOf ω * ALG1.tOf ω y) M =
      ALG1.tOf ω (lam M) - ALG1.tOf ω 0 := by
  rw [ALG8.cellInt, integral_tDeriv, lamExt_of_le le_rfl, lamExt_succ]

variable [CompleteSpace E]

/-- **Integral forms** for the nested-group data: `t̄ = t(0) + ∫₀¹ t'X` and
`W° = t̄⁻¹(t(0)W_N + ∫₀¹ t'X W_λ)`, `X = U_i/U_N` on the cell `i`. -/
theorem tbar_wo_eq_integral {ω : ℝ} {M : ℕ} {lam mm : ℕ → ℝ} (hm : ∀ k ≤ M, 0 < mm k)
    (hlam : ∀ k ≤ M, 0 < lam k) (hlam0 : lam 0 = 1)
    (hanti : ∀ k, k + 1 ≤ M → lam (k + 1) < lam k) (W : ℕ → E) :
    ∑ i ∈ Finset.range M, (ALG1.tOf ω (lam i) - ALG1.tOf ω (lam (i + 1))) * massRatio mm i M +
        ALG1.tOf ω (lam M) =
      ALG1.tOf ω 0 + ∫ l in (0 : ℝ)..1, ALG1.rOf ω * ALG1.tOf ω l *
        ALG8.stepFn M (lamExt M lam) (fun i ↦ massRatio mm i M) l ∧
    ∑ i ∈ Finset.range M, ((ALG1.tOf ω (lam i) - ALG1.tOf ω (lam (i + 1))) *
        massRatio mm i M) • W i + ALG1.tOf ω (lam M) • W M =
      ALG1.tOf ω 0 • W M + ∫ l in (0 : ℝ)..1, (ALG1.rOf ω * ALG1.tOf ω l *
        ALG8.stepFn M (lamExt M lam) (fun i ↦ massRatio mm i M) l) •
          ALG8.stepFn M (lamExt M lam) W l := by
  have hL'0 : lamExt M lam 0 = 1 := by rw [lamExt_of_le (Nat.zero_le _), hlam0]
  obtain ⟨e1, e2, -⟩ := ALG8.integral_totalDensity_eq (tl := fun y ↦ ALG1.rOf ω * ALG1.tOf ω y)
    (fun i ↦ massRatio mm i M) W hL'0 (lamExt_succ M lam) (lamExt_anti hlam hanti)
    ((ALG8.continuous_tDeriv ω).intervalIntegrable _ _)
  have hxM : massRatio mm M M = 1 := massRatio_self (cumMass_pos hm)
  have hc : ∀ i ∈ Finset.range M,
      ALG8.cellInt (lamExt M lam) (fun y ↦ ALG1.rOf ω * ALG1.tOf ω y) i =
        ALG1.tOf ω (lam i) - ALG1.tOf ω (lam (i + 1)) := fun i hi =>
    cellInt_tDeriv (Finset.mem_range.1 hi)
  have s1 : ∑ i ∈ Finset.range M,
      ALG8.cellInt (lamExt M lam) (fun y ↦ ALG1.rOf ω * ALG1.tOf ω y) i * massRatio mm i M =
        ∑ i ∈ Finset.range M, (ALG1.tOf ω (lam i) - ALG1.tOf ω (lam (i + 1))) *
          massRatio mm i M := Finset.sum_congr rfl fun i hi => by rw [hc i hi]
  have s2 : ∑ i ∈ Finset.range M,
      (ALG8.cellInt (lamExt M lam) (fun y ↦ ALG1.rOf ω * ALG1.tOf ω y) i *
        massRatio mm i M) • W i =
        ∑ i ∈ Finset.range M, ((ALG1.tOf ω (lam i) - ALG1.tOf ω (lam (i + 1))) *
          massRatio mm i M) • W i := Finset.sum_congr rfl fun i hi => by rw [hc i hi]
  constructor
  · rw [e1, Finset.sum_range_succ, cellInt_tDeriv_last, hxM, s1]
    ring
  · rw [e2, Finset.sum_range_succ, cellInt_tDeriv_last, hxM, s2, mul_one, sub_smul]
    abel

end Dockery.Internal.KEY
