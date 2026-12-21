/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integrals over reciprocal rates

The reciprocal rates `1 = λ_1 ≥ λ_2 ≥ ⋯ ≥ λ_N > 0` and `λ_{N+1} = 0` cut `[0, 1]` into the
cells `[λ_{i+1}, λ_i]`. Species are indexed `0, …, N` here (the index `i` is the species
`i + 1`), so the cells are `[lam (i + 1), lam i]`, `i ≤ N`, with `lam 0 = 1`, `lam (N + 1) = 0`.

* `cell_increment`: the representation (3.3.4) of the joint paper. If `G_i = Φ(λ_i)` for the
  interior indices,
  `G_0 = c₀` and `G_{N+1} = 0`, then
  `G_i - G_{i+1} = ∫_{λ_{i+1}}^{λ_i} Φ' + 1_{i=0}(c₀ - Φ(1)) + 1_{i=N} Φ(0)`.
  With `G = F` (`c₀ = θ`, `F(0) = 0`) this is the formula for `f_i`; with `G_i = (1 + a_i)F_i`
  (`c₀ = 2θ`, `G_i = H(λ_i)`, `H(0) = 1`) the formula for `D_i`; with `G_i = t_i` for `i ≤ N`
  and `G_{N+1} = 0` (`c₀ = t(1)`) the formula for `γ_i` (`γ_N = t_N`).
* `integral_step_eq_sum`: for a step function `s` equal to `v_i` on `(λ_{i+1}, λ_i]`,
  `∫_0^1 g(λ) s(λ) dλ = ∑_i (∫_{λ_{i+1}}^{λ_i} g) v_i`; this converts the cell sums of
  `Dockery.Internal.ALG4.qForm_add_inner_vecL_ge` and `totalDensity_cells` into the integrals
  over `λ ∈ [0, 1]` (joint paper, (3.3.7) and Lemma 3.3.2, Claim 4).

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §3.3.2, (3.3.3), (3.3.4).
-/

public section

namespace Dockery.Internal.ALG4

open Set MeasureTheory

/-- The representation (3.3.4) of the joint paper: increments of a sequence sampled from `Φ` at the
reciprocal rates, as integrals of
`φ = Φ'` over the cells, with the endpoint corrections at `λ = 1` and `λ = 0`. -/
theorem cell_increment {N : ℕ} {lam G : ℕ → ℝ} {Φ φ : ℝ → ℝ} {c₀ : ℝ}
    (hlam0 : lam 0 = 1) (hlamN : lam (N + 1) = 0) (hanti : ∀ i ≤ N, lam (i + 1) ≤ lam i)
    (hmem : ∀ i ≤ N + 1, 0 ≤ lam i ∧ lam i ≤ 1)
    (hG0 : G 0 = c₀) (hG : ∀ i, 1 ≤ i → i ≤ N → G i = Φ (lam i)) (hGN : G (N + 1) = 0)
    (hcont : ContinuousOn Φ (Icc 0 1)) (hderiv : ∀ y ∈ Ioo 0 1, HasDerivAt Φ (φ y) y)
    (hint : IntervalIntegrable φ volume 0 1) {i : ℕ} (hi : i ≤ N) :
    G i - G (i + 1) = (∫ y in lam (i + 1)..lam i, φ y) + (if i = 0 then c₀ - Φ 1 else 0) +
      (if i = N then Φ 0 else 0) := by
  have hab := hanti i hi
  have ha := hmem (i + 1) (by omega)
  have hb := hmem i (by omega)
  have hsub : Icc (lam (i + 1)) (lam i) ⊆ Icc 0 1 := Icc_subset_Icc ha.1 hb.2
  have hftc : ∫ y in lam (i + 1)..lam i, φ y = Φ (lam i) - Φ (lam (i + 1)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (hcont.mono hsub)
      (fun y hy => hderiv y ⟨ha.1.trans_lt hy.1, hy.2.trans_le hb.2⟩) ?_
    refine hint.mono_set ?_
    rw [uIcc_of_le hab, uIcc_of_le zero_le_one]
    exact hsub
  have hGi : G i = Φ (lam i) + (if i = 0 then c₀ - Φ 1 else 0) := by
    split_ifs with h0
    · subst h0; rw [hG0, hlam0]; ring
    · rw [hG i (by omega) hi]; ring
  have hGi1 : G (i + 1) = Φ (lam (i + 1)) - (if i = N then Φ 0 else 0) := by
    split_ifs with hN
    · subst hN; rw [hGN, hlamN]; ring
    · rw [hG (i + 1) (by omega) (by omega)]; ring
  rw [hGi, hGi1, hftc]
  ring

/-- Integral over `[0, 1]` of `g` times a step function equal to `v_i` on the cell
`(λ_{i+1}, λ_i]`, as a finite sum over the cells. -/
theorem integral_step_eq_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {N : ℕ} {lam : ℕ → ℝ} (g : ℝ → ℝ) (s : ℝ → E) (v : ℕ → E)
    (hlam0 : lam 0 = 1) (hlamN : lam (N + 1) = 0) (hanti : ∀ i ≤ N, lam (i + 1) ≤ lam i)
    (hs : ∀ i ≤ N, ∀ y ∈ Ioc (lam (i + 1)) (lam i), s y = v i)
    (hg : ∀ i ≤ N, IntervalIntegrable g volume (lam (i + 1)) (lam i)) :
    ∫ y in (0 : ℝ)..1, g y • s y =
      ∑ i ∈ Finset.range (N + 1), (∫ y in lam (i + 1)..lam i, g y) • v i := by
  have hcell : ∀ i ≤ N, ∫ y in lam (i + 1)..lam i, g y • s y =
      ∫ y in lam (i + 1)..lam i, g y • v i := by
    intro i hi
    rw [intervalIntegral.integral_of_le (hanti i hi),
      intervalIntegral.integral_of_le (hanti i hi)]
    exact setIntegral_congr_fun measurableSet_Ioc fun y hy => by rw [hs i hi y hy]
  have hintc : ∀ i ≤ N, IntervalIntegrable (fun y => g y • s y) volume (lam (i + 1)) (lam i) := by
    intro i hi
    have h0 := hg i hi
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (hanti i hi)] at h0 ⊢
    have h1 : IntegrableOn (fun y => g y • v i) (Ioc (lam (i + 1)) (lam i)) volume :=
      Integrable.smul_const h0 (v i)
    exact h1.congr_fun (fun y hy => by simp only [hs i hi y hy]) measurableSet_Ioc
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (f := fun y => g y • s y)
    (μ := volume) (a := lam) (n := N + 1) fun k hk => (hintc k (by omega)).symm
  rw [hlam0, hlamN] at hsum
  rw [intervalIntegral.integral_symm, ← hsum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ N := by simp at hi; omega
  rw [← intervalIntegral.integral_symm, hcell i hi', intervalIntegral.integral_smul_const]

end Dockery.Internal.ALG4
