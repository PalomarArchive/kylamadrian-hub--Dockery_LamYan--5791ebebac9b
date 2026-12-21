/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.NestedGroups.Composition.CoefficientPositivity
public import Dockery.NestedGroups.Weights.Increments
public import Dockery.NestedGroups.Composition.Terms
public import Dockery.NestedGroups.Composition.CellIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Glue: the increment facts and the coefficient identity from the construction

The pointwise lower bound of `Dockery.Internal.ALG4.qForm_add_inner_vecL_ge` (compare joint
Lemma 3.3.1) takes the facts on the increments of the fast fraction (joint §3.3.1, Lemma 3.3.2;
proved in `Dockery.Internal.ALG2`) and the identity `Ḟ = λ(p + V)F`, i.e. `Ḟ/F = d(λ) − p(1 − λ)`
with `d = p + λV` (joint Lemma 3.3.2, Claim 1; proved in `Dockery.Internal.ALG1`) as hypotheses
`htel1`, `htel2`, `hslow`, `hfast`, `h31`, together with the sign facts `hΔ`, `hV`, `hx`, `hxN`,
`hP0`. Here each is derived, for the data of the paper: `x = massRatio m` (`x_{ij} = U_i/U_j`),
`V i k = x_{ik} α_{k+1}`, `P = meanTau λ m`, `Δ_i = a_{i+1} − a_i` with `a = 1/λ`,
`F_k = λ_k H_k/(1 + λ_k)`, and for the identity `F_k = F(λ_k)`, `Ḟ_k = ∂_ω F(λ_k)`, `d_k = d(λ_k)`,
`p = p(ω)` of joint §3.1.

Indexing is ALG4's: species `0, …, N` (`N` is the last index, so ALG2's species count is
`N + 1`); the Lean index `i` is the paper's species `i + 1`.

* `massRatio_nonneg`, `newShare_nonneg`, `rateGap_nonneg`;
* `htel1_of`, `htel2_of`, `hslow_of`, `hfast_of`, `h31_of`, `hfpos_of`;
* `hf44_of`, `hD_of`: the cell increments (joint paper (3.3.4)) for `f` and `D` from
  `Dockery.Internal.ALG4.cell_increment`;
* `qForm_add_inner_vecL_ge_of_masses`: the lower bound in cell form with all increment inputs and
  the coefficient identity discharged.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §3.1, §3.2,
  §3.3.1–§3.3.2, (3.3.4), Lemmas 3.3.1–3.3.2.
-/

public section

namespace Dockery.Internal.Glue

open Finset Dockery.Internal.ALG2

/-! ### Sign facts -/

theorem massRatio_nonneg {m : ℕ → ℝ} {n i j : ℕ} (hm : ∀ l ≤ n, 0 < m l) (hi : i ≤ n)
    (hj : j ≤ n) : 0 ≤ massRatio m i j :=
  div_nonneg (cumMass_pos fun l hl => hm l (hl.trans hi)).le
    (cumMass_pos fun l hl => hm l (hl.trans hj)).le

theorem newShare_nonneg {m : ℕ → ℝ} {k : ℕ} (hm : ∀ l ≤ k, 0 < m l) : 0 ≤ newShare m k :=
  div_nonneg (hm k le_rfl).le (cumMass_pos hm).le

/-- `Δ_i = 1/λ_{i+1} − 1/λ_i ≥ 0` for decreasing positive rates. -/
theorem rateGap_nonneg {N : ℕ} {lam a : ℕ → ℝ} (hlam : ∀ j ≤ N, 0 < lam j)
    (hanti : ∀ i < N, lam (i + 1) ≤ lam i) (ha : ∀ j ≤ N, a j = (lam j)⁻¹) :
    ∀ i < N, 0 ≤ a (i + 1) - a i := by
  intro i hi
  rw [ha i hi.le, ha (i + 1) hi, sub_nonneg]
  exact inv_anti₀ (hlam (i + 1) hi) (hanti i hi)

/-! ### The increments of the fast fraction -/

/-- `htel1` of ALG4 from `ALG2.one_sub_massRatio_eq_sum`. -/
theorem htel1_of {N : ℕ} {m : ℕ → ℝ} (hm : ∀ l ≤ N, 0 < m l) :
    ∀ i j, i < j → j ≤ N →
      1 - massRatio m i j = ∑ k ∈ Ico i j, massRatio m i k * newShare m (k + 1) :=
  fun _ _ hij hj => one_sub_massRatio_eq_sum hij.le fun l hl => hm l (hl.trans hj)

/-- `htel2` of ALG4 from `ALG2.R_sub_massRatio_mul_R_eq_sum`. -/
theorem htel2_of {N : ℕ} {lam m : ℕ → ℝ} (hm : ∀ l ≤ N, 0 < m l) :
    ∀ i j, i < j → j ≤ N →
      (1 - meanTau lam m i) - massRatio m i j * (1 - meanTau lam m j) =
        ∑ k ∈ Ico i j, massRatio m i k * newShare m (k + 1) *
          ((1 - meanTau lam m k) + (1 - meanTau lam m (k + 1)) - lam (k + 1)) :=
  fun _ _ hij hj => R_sub_massRatio_mul_R_eq_sum hij.le fun l hl => hm l (hl.trans hj)

/-- `hslow` of ALG4 from both conjuncts of `ALG2.sum_rateGap_coeff_le`. -/
theorem hslow_of {N : ℕ} {lam a m F H : ℕ → ℝ} (hm : ∀ l ≤ N, 0 < m l)
    (hlam : ∀ j ≤ N, 0 < lam j) (hlam1 : ∀ j ≤ N, lam j ≤ 1)
    (hanti : ∀ i j, i ≤ j → j ≤ N → lam j ≤ lam i) (ha : ∀ j ≤ N, a j = (lam j)⁻¹)
    (hH : ∀ k < N, 0 ≤ H (k + 1))
    (hF : ∀ k < N, F (k + 1) = lam (k + 1) * H (k + 1) / (1 + lam (k + 1))) :
    ∀ k < N, ∑ i ∈ range (k + 1), (a (i + 1) - a i) * F (k + 1) *
        (massRatio m i k * newShare m (k + 1)) ≤
      (meanTau lam m (k + 1) - meanTau lam m k) * H (k + 1) /
        ((1 + lam (k + 1)) * (1 - (meanTau lam m k + meanTau lam m (k + 1)) / 2)) := by
  intro k hk
  have h := sum_rateGap_coeff_le (lam := lam) (a := a) (m := m) (k := k) (hH k hk)
    (fun j hj => hm j (by omega)) (fun j hj => hlam j (by omega))
    (fun j hj => hlam1 j (by omega)) (fun j hj => hanti j (k + 1) hj (by omega))
    (fun j hj => ha j (by omega))
  rw [hF k hk]
  exact h.1.trans h.2

/-- `hfast` of ALG4 from `ALG2.meanTau_le_sum_rateGap_one_sub_massRatio` (`λ_1 = 1`). -/
theorem hfast_of {N : ℕ} {lam a m : ℕ → ℝ} (hm : ∀ l ≤ N, 0 < m l)
    (hlam : ∀ j ≤ N, 0 < lam j) (ha : ∀ j ≤ N, a j = (lam j)⁻¹) (hlam0 : lam 0 = 1) :
    ∀ j ≤ N, meanTau lam m j ≤ ∑ i ∈ range j, (a (i + 1) - a i) * (1 - massRatio m i j) := by
  intro j hj
  exact meanTau_le_sum_rateGap_one_sub_massRatio (fun l hl => hm l (hl.trans hj))
    (fun l hl => hlam l (hl.trans hj)) (fun l hl => ha l (hl.trans hj))
    (by rw [ha 0 (Nat.zero_le _), hlam0, inv_one])

/-- `h31` of ALG4: the coefficient identity at the rates `λ_{k+1} > 0`, from
`ALG1.hasDerivAt_bigF_omega`, with `Ḟ_k` the derivative in `ω` (equivalently `log θ`) at fixed
`λ_k`. -/
theorem h31_of {ω : ℝ} (h0 : 0 ≤ ω) (h1 : ω ≤ 14 / 25) {N : ℕ} {lam F Fd dk : ℕ → ℝ}
    (hlam : ∀ k < N, 0 < lam (k + 1))
    (hF : ∀ k < N, F (k + 1) = ALG1.bigF ω (lam (k + 1)))
    (hFd : ∀ k < N, Fd (k + 1) = deriv (fun ω' => ALG1.bigF ω' (lam (k + 1))) ω)
    (hdk : ∀ k < N, dk (k + 1) = ALG1.smallD ω (lam (k + 1))) :
    ∀ k < N, Fd (k + 1) = F (k + 1) * (dk (k + 1) - ALG1.pOf ω * (1 - lam (k + 1))) := by
  intro k hk
  have hB := (ALG1.bigB_pos h0 h1 (hlam k hk).le).ne'
  rw [hFd k hk, hF k hk, hdk k hk,
    (ALG1.hasDerivAt_bigF_omega (hlam k hk) (lt_one_add_tConst h1) hB).deriv]

/-- `hfpos` of ALG4 (`f_j ≥ 0`, `j ≤ N`) from `coeff_f_pos_weights` at `N + 1` species. -/
theorem hfpos_of {ω : ℝ} (h0 : 0 ≤ ω) (h1 : ω ≤ 14 / 25) {N : ℕ} {lam F f : ℕ → ℝ}
    (hlam_pos : ∀ i ≤ N, 0 < lam i) (hlam_le : ∀ i ≤ N, lam i ≤ 1)
    (hlam_anti : ∀ i < N, lam (i + 1) < lam i) (hF0 : F 0 = ALG1.thetaOf ω)
    (hF : ∀ i, 1 ≤ i → i ≤ N → F i = ALG1.bigF ω (lam i)) (hFN : F (N + 1) = 0)
    (hf : ∀ j ≤ N, f j = F j - F (j + 1)) : ∀ j ≤ N, 0 ≤ f j := by
  intro j hj
  rw [hf j hj]
  exact (coeff_f_pos_weights h0 h1 (N := N + 1) (fun i hi => hlam_pos i (by omega))
    (fun i hi => hlam_le i (by omega)) (fun i hi => hlam_anti i (by omega)) hF0
    (fun i hi1 hi => hF i hi1 (by omega)) hFN j (by omega)).le

/-! ### The cell increments (joint paper (3.3.4)) -/

/-- The cell increment for `f`: `f_i = ∫_{cell i} f + 1_{i=1}(θ − F(1))` (`F(0) = 0`). -/
theorem hf44_of {ω : ℝ} {N : ℕ} {lam F f : ℕ → ℝ}
    (hlam0 : lam 0 = 1) (hlamN : lam (N + 1) = 0) (hanti : ∀ i ≤ N, lam (i + 1) ≤ lam i)
    (hmem : ∀ i ≤ N + 1, 0 ≤ lam i ∧ lam i ≤ 1) (hF0 : F 0 = ALG1.thetaOf ω)
    (hF : ∀ i, 1 ≤ i → i ≤ N → F i = ALG1.bigF ω (lam i)) (hFN : F (N + 1) = 0)
    (hf : ∀ j ≤ N, f j = F j - F (j + 1)) :
    ∀ i ≤ N, f i = (∫ y in lam (i + 1)..lam i, ALG1.smallF ω y) +
      (if i = 0 then ALG1.thetaOf ω - ALG1.bigF ω 1 else 0) := by
  intro i hi
  have hcont : ContinuousOn (fun l => ALG1.smallF ω l) (Set.Icc 0 1) :=
    (continuousOn_smallF ω).mono fun l hl => hl.1
  rw [hf i hi, ALG4.cell_increment (Φ := fun l => ALG1.bigF ω l) hlam0 hlamN hanti hmem hF0 hF
    hFN (fun l hl => (ALG1.hasDerivAt_bigF ω (by linarith [hl.1])).continuousAt.continuousWithinAt)
    (fun y hy => ALG1.hasDerivAt_bigF ω (by linarith [hy.1]))
    (hcont.intervalIntegrable_of_Icc zero_le_one) hi]
  simp [ALG1.bigF_zero]

/-- The cell increment for `D`: `D_i = ∫_{cell i} ωD̄ + 1_{i=1}(2θ − H(1)) + 1_{i=N}` (`H(0) = 1`),
where `D_i = (1 + a_i)F_i − (1 + a_{i+1})F_{i+1}`, `a = 1/λ`, `a_1 = 1`, `F_1 = θ`. -/
theorem hD_of {ω : ℝ} (h1 : ω ≤ 14 / 25) {N : ℕ} {lam a F D : ℕ → ℝ}
    (hlam0 : lam 0 = 1) (hlamN : lam (N + 1) = 0) (hanti : ∀ i ≤ N, lam (i + 1) ≤ lam i)
    (hmem : ∀ i ≤ N + 1, 0 ≤ lam i ∧ lam i ≤ 1) (hlam_pos : ∀ i ≤ N, 0 < lam i)
    (ha0 : a 0 = 1) (ha : ∀ i, 1 ≤ i → i ≤ N → a i = (lam i)⁻¹) (hF0 : F 0 = ALG1.thetaOf ω)
    (hF : ∀ i, 1 ≤ i → i ≤ N → F i = ALG1.bigF ω (lam i)) (hFN : F (N + 1) = 0)
    (hD : ∀ i ≤ N, D i = (1 + a i) * F i - (1 + a (i + 1)) * F (i + 1)) :
    ∀ i ≤ N, D i = (∫ y in lam (i + 1)..lam i, ω * ALG1.dBar ω y) +
      (if i = 0 then 2 * ALG1.thetaOf ω - ALG1.bigH ω 1 else 0) + (if i = N then 1 else 0) := by
  intro i hi
  have hcont : Continuous (fun l => ALG1.bigH ω l) :=
    continuous_iff_continuousAt.2 fun l => (ALG1.hasDerivAt_bigH ω l).continuousAt
  have hint : IntervalIntegrable (fun y => ω * ALG1.dBar ω y) MeasureTheory.volume 0 1 :=
    (continuous_const.mul (continuous_dBar ω)).intervalIntegrable _ _
  rw [hD i hi, ALG4.cell_increment (G := fun i => (1 + a i) * F i)
    (Φ := fun l => ALG1.bigH ω l) (c₀ := 2 * ALG1.thetaOf ω) hlam0 hlamN hanti hmem
    (by simp only [ha0, hF0]; ring)
    (fun j hj1 hj => by
      rw [ha j hj1 hj, hF j hj1 hj]
      exact ALG2.one_add_inv_mul_coeffF (hlam_pos j hj))
    (by simp only [hFN, mul_zero]) hcont.continuousOn
    (fun y _ => ALG1.hasDerivAt_bigH ω y) hint hi]
  rw [ALG1.bigH_zero (lt_one_add_tConst h1)]

/-! ### The lower bound with the increment inputs discharged -/

/-- The lower bound in cell form (`ALG4.qForm_add_inner_vecL_ge`) for the data of the paper:
positive masses `m`, rates `1 = λ_0 ≥ λ_1 ≥ ⋯ ≥ λ_N > 0`, `a = 1/λ`, `x = U_i/U_j`, `P = meanTau`,
`F_k = F(λ_k)`, `Ḟ_k = ∂_ω F(λ_k)`, `d_k = d(λ_k)`, `p = p(ω)`, `H_k = H(λ_k)`. The hypotheses
`htel1, htel2, hslow, hfast, h31, hΔ, hV, hx, hxN, hP0` of ALG4 are discharged; (3.3.4) (`hD`,
`hf44`, `hγ`, `htN`), `f ≥ 0` and `κ` remain as in ALG4 (see `hD_of`, `hf44_of`, `hfpos_of`). -/
theorem qForm_add_inner_vecL_ge_of_masses {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ω : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω ≤ 14 / 25) {N : ℕ}
    {θ tN tbar κ t0 H1 F1 : ℝ} {γ D f fd F Fd lam a m dk H Dc fc tc : ℕ → ℝ}
    (q W : ℕ → E) (h : E) (hW : ∀ i ≤ N, W i = q i - h)
    (hm : ∀ l ≤ N, 0 < m l) (hlam : ∀ j ≤ N, 0 < lam j) (hlam1 : ∀ j ≤ N, lam j ≤ 1)
    (hanti : ∀ i j, i ≤ j → j ≤ N → lam j ≤ lam i) (hlam0 : lam 0 = 1)
    (ha : ∀ j ≤ N, a j = (lam j)⁻¹)
    (hHk : ∀ k < N, H (k + 1) = ALG1.bigH ω (lam (k + 1)))
    (hF : ∀ k < N, F (k + 1) = ALG1.bigF ω (lam (k + 1)))
    (hFd : ∀ k < N, Fd (k + 1) = deriv (fun ω' => ALG1.bigF ω' (lam (k + 1))) ω)
    (hdk : ∀ k < N, dk (k + 1) = ALG1.smallD ω (lam (k + 1)))
    (hf : ∀ j ≤ N, f j = F j - F (j + 1)) (hfd : ∀ j ≤ N, fd j = Fd j - Fd (j + 1))
    (hFN : F (N + 1) = 0) (hFdN : Fd (N + 1) = 0) (hfpos : ∀ j ≤ N, 0 ≤ f j)
    (hD : ∀ i ≤ N, D i = Dc i + (if i = 0 then 2 * θ - H1 else 0) + (if i = N then 1 else 0))
    (hH1 : H1 ≤ 2 * θ) (hf44 : ∀ i ≤ N, f i = fc i + (if i = 0 then θ - F1 else 0))
    (hγ : ∀ i < N, γ i = tc i) (htN : tN = tc N + t0) (hκ : 1 / tbar = 1 + κ) :
    -(‖h‖ ^ 2 * ∑ k ∈ range N, (meanTau lam m (k + 1) - meanTau lam m k) *
        ALG4.ellCost (H (k + 1)) (dk (k + 1)) (ALG1.pOf ω) (lam (k + 1))
          ((meanTau lam m k + meanTau lam m (k + 1)) / 2)) +
      ‖W N‖ ^ 2 / 2 + ALG1.pOf ω * meanTau lam m N * ‖h‖ ^ 2 +
      (ALG1.pOf ω * meanTau lam m N - θ * t0 * κ) * inner ℝ h (W N) +
      ∑ i ∈ range (N + 1), (Dc i / 2 * ‖W i‖ ^ 2 + fc i / 2 * meanTau lam m i * ‖q i‖ ^ 2 +
        ALG1.pOf ω * (Dc i - fc i) * meanTau lam m i * inner ℝ h (q i)) +
      ∑ i ∈ range (N + 1), θ * tc i * (1 - massRatio m i N - massRatio m i N * κ) *
        inner ℝ h (W i) ≤
    ALG4.qForm N D (fun i => a (i + 1) - a i) f (massRatio m) q W +
      inner ℝ h (ALG4.vecL N θ (ALG1.pOf ω) tN tbar γ D f fd (fun i => a (i + 1) - a i)
        (meanTau lam m) (massRatio m) q W) := by
  have hlamk : ∀ k < N, 0 < lam (k + 1) := fun k hk => hlam (k + 1) hk
  refine ALG4.qForm_add_inner_vecL_ge (V := fun i k => massRatio m i k * newShare m (k + 1))
    (H := H) (lam := lam) (Fd := Fd) (dk := dk) (F := F) q W h hW hf hfd hFN hFdN
    (h31_of hω0 hω1 hlamk hF hFd hdk) (htel1_of hm) (htel2_of hm)
    (rateGap_nonneg hlam (fun i hi => hanti i (i + 1) (by omega) hi) ha) hfpos
    (fun k hk i hi => mul_nonneg (massRatio_nonneg hm (by omega) hk.le)
      (newShare_nonneg fun l hl => hm l (by omega)))
    (fun i j _ hj => massRatio_nonneg hm (by omega) hj)
    (hslow_of hm hlam hlam1 hanti ha
      (fun k hk => by rw [hHk k hk]; exact (ALG1.bigH_pos hω0 hω1 (hlam _ hk).le).le)
      (fun k hk => by rw [hF k hk, hHk k hk]; rfl))
    (hfast_of hm hlam ha hlam0) (meanTau_zero hlam0) hD hH1 hf44 hγ htN
    (massRatio_self (cumMass_pos hm)) hκ

end Dockery.Internal.Glue
