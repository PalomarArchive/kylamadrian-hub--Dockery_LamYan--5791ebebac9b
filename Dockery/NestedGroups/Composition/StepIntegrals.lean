/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.NestedGroups.Composition.CellIntegrals
public import Mathlib.Data.Nat.Find

/-!
# Step functions over the reciprocal rates

The reciprocal rates `1 = λ_1 ≥ λ_2 ≥ ⋯ ≥ λ_N ≥ λ_{N+1} = 0` cut `[0, 1]` into the cells
`(λ_{i+1}, λ_i]`. Species are indexed `0, …, N` here (the index `i` is the joint paper's `i + 1`),
so the cells are `(lam (i + 1), lam i]`, `i ≤ N`, with `lam 0 = 1` and `lam (N + 1) = 0`. The
joint paper assumes the rates strictly decreasing; only `lam (i + 1) ≤ lam i` is used here.

* `cellIndex N lam λ = max {j ≤ N : λ_j ≥ λ}` (on `λ ∈ (λ_{i+1}, λ_i]` it is `i`), and
  `stepFn N lam v λ = v (cellIndex N lam λ)`: the step functions `q_λ, W_λ, P_λ, U(λ), X(λ)` of
  the joint paper's (3.3.3) are `stepFn N lam q`, …, `stepFn N lam (fun i => U_i / U_N)`. Pointwise
  operations commute with `stepFn` by definition (`stepFn N lam (fun i => φ (v i)) λ =
  φ (stepFn N lam v λ)` is `rfl`).
* `cellIndex_eq_of_mem`, `stepFn_eq_of_mem`: on the cell `(λ_{i+1}, λ_i]` the index is `i`;
  `le_lam_succ_iff_lt_cellIndex`, `exists_stepFn_eq`: the description of the cell of `λ` used in
  `Dockery.Internal.ALG5.sum_delta_gIntegral_le` (an increment `δ_k` enters `P_λ` exactly for
  `0 < λ ≤ λ_k`).
* `intervalIntegrable_of_cells`, `integral_eq_sum_cells`: a function that agrees on every cell
  with an interval integrable function is interval integrable on `[0, 1]`, and its integral is
  the sum of the cell integrals.
* `intervalIntegrable_smul_stepFn`, `integral_smul_stepFn`, `integral_mul_stepFn`:
  `∫₀¹ g(λ) v_λ dλ = ∑_i (∫_{λ_{i+1}}^{λ_i} g) v_i` for interval integrable `g` (vector and scalar
  valued), from `Dockery.Internal.ALG4.integral_step_eq_sum`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §3.3.2 (the step functions (3.3.3) and the cell
  integrals (3.3.4)).
-/

public section

namespace Dockery.Internal.ALG8

open Set MeasureTheory

/-! ### The cell index and step functions -/

open scoped Classical in
/-- The cell index `i = max{j : λ_j ≥ λ}` (species `0, …, N`): the largest `j ≤ N` with
`λ ≤ λ_j`, and `0` if there is none. -/
@[expose] noncomputable def cellIndex (N : ℕ) (lam : ℕ → ℝ) (l : ℝ) : ℕ :=
  Nat.findGreatest (fun j => l ≤ lam j) N

/-- The step function equal to `v_i` on the cell `(λ_{i+1}, λ_i]` (joint paper, (3.3.3)). -/
@[expose] noncomputable def stepFn {α : Type*} (N : ℕ) (lam : ℕ → ℝ) (v : ℕ → α) (l : ℝ) : α :=
  v (cellIndex N lam l)

variable {N : ℕ} {lam : ℕ → ℝ}

theorem cellIndex_le (l : ℝ) : cellIndex N lam l ≤ N := Nat.findGreatest_le N

/-- The rates are antitone along the whole chain `0, …, N + 1`. -/
theorem lam_le_of_le (hanti : ∀ i ≤ N, lam (i + 1) ≤ lam i) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ N + 1) : lam j ≤ lam i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact (hanti j (by omega)).trans (ih (by omega))

theorem lam_mem_Icc (hlam0 : lam 0 = 1) (hlamN : lam (N + 1) = 0)
    (hanti : ∀ i ≤ N, lam (i + 1) ≤ lam i) {i : ℕ} (hi : i ≤ N + 1) : lam i ∈ Icc (0 : ℝ) 1 :=
  ⟨hlamN ▸ lam_le_of_le hanti hi le_rfl, hlam0 ▸ lam_le_of_le hanti (Nat.zero_le i) hi⟩

theorem le_lam_cellIndex (hlam0 : lam 0 = 1) {l : ℝ} (hl : l ≤ 1) :
    l ≤ lam (cellIndex N lam l) := by
  classical
  by_cases h0 : cellIndex N lam l = 0
  · rw [h0, hlam0]; exact hl
  · have := (Nat.findGreatest_eq_iff.1 (rfl : cellIndex N lam l = _)).2.1 h0
    exact this

theorem not_le_lam_of_lt {l : ℝ} {k : ℕ} (hk : cellIndex N lam l < k) (hkN : k ≤ N) :
    ¬ l ≤ lam k := by
  classical
  exact (Nat.findGreatest_eq_iff.1 (rfl : cellIndex N lam l = _)).2.2 hk hkN

theorem lam_cellIndex_succ_lt (hlamN : lam (N + 1) = 0) {l : ℝ} (hl : 0 < l) :
    lam (cellIndex N lam l + 1) < l := by
  rcases Nat.lt_or_ge (cellIndex N lam l) N with h | h
  · exact lt_of_not_ge (not_le_lam_of_lt (Nat.lt_succ_self _) h)
  · rw [le_antisymm (cellIndex_le l) h, hlamN]; exact hl

/-- Every `λ ∈ (0, 1]` lies in the cell of its index. -/
theorem mem_cell_cellIndex (hlam0 : lam 0 = 1) (hlamN : lam (N + 1) = 0) {l : ℝ}
    (hl : l ∈ Ioc (0 : ℝ) 1) :
    l ∈ Ioc (lam (cellIndex N lam l + 1)) (lam (cellIndex N lam l)) :=
  ⟨lam_cellIndex_succ_lt hlamN hl.1, le_lam_cellIndex hlam0 hl.2⟩

/-- On the cell `(λ_{i+1}, λ_i]` the index is `i`. -/
theorem cellIndex_eq_of_mem (hanti : ∀ i ≤ N, lam (i + 1) ≤ lam i) {i : ℕ} (hi : i ≤ N)
    {l : ℝ} (hl : l ∈ Ioc (lam (i + 1)) (lam i)) : cellIndex N lam l = i := by
  classical
  refine Nat.findGreatest_eq_iff.2 ⟨hi, fun _ => hl.2, fun k hik hkN hk => ?_⟩
  have := lam_le_of_le hanti (show i + 1 ≤ k by omega) (by omega)
  linarith [hl.1]

theorem stepFn_eq_of_mem {α : Type*} (v : ℕ → α) (hanti : ∀ i ≤ N, lam (i + 1) ≤ lam i)
    {i : ℕ} (hi : i ≤ N) {l : ℝ} (hl : l ∈ Ioc (lam (i + 1)) (lam i)) :
    stepFn N lam v l = v i := by
  rw [stepFn, cellIndex_eq_of_mem hanti hi hl]

/-- An increment `δ_k` enters `P_λ` exactly for `0 < λ ≤ λ_k`: for `λ ≤ 1`, `λ ≤ λ_{k+1}` iff
`k < i` with `i` the index of `λ`. -/
theorem le_lam_succ_iff_lt_cellIndex (hlam0 : lam 0 = 1)
    (hanti : ∀ i ≤ N, lam (i + 1) ≤ lam i) {l : ℝ} (hl : l ≤ 1) {k : ℕ} (hk : k < N) :
    l ≤ lam (k + 1) ↔ k < cellIndex N lam l := by
  constructor
  · intro h
    by_contra hc
    exact not_le_lam_of_lt (N := N) (by omega) (by omega) h
  · intro h
    exact (le_lam_cellIndex hlam0 hl).trans
      (lam_le_of_le hanti (show k + 1 ≤ cellIndex N lam l by omega)
        (by have := cellIndex_le (N := N) (lam := lam) l; omega))

/-- The step-function hypothesis `hstep` of `Dockery.Internal.ALG5.sum_delta_gIntegral_le`. -/
theorem exists_stepFn_eq {α : Type*} (v : ℕ → α) (hlam0 : lam 0 = 1)
    (hanti : ∀ i ≤ N, lam (i + 1) ≤ lam i) :
    ∀ l ∈ Ioc (0 : ℝ) 1, ∃ i ≤ N, stepFn N lam v l = v i ∧
      ∀ k < N, (l ≤ lam (k + 1) ↔ k < i) :=
  fun l hl => ⟨cellIndex N lam l, cellIndex_le l, rfl,
    fun _ hk => le_lam_succ_iff_lt_cellIndex hlam0 hanti hl.2 hk⟩

/-! ### Integrals over the cells -/

/-- An interval integrable function on `[0, 1]` is interval integrable on every cell. -/
theorem intervalIntegrable_cell {E : Type*} [NormedAddCommGroup E] {g : ℝ → E}
    (hlam0 : lam 0 = 1) (hlamN : lam (N + 1) = 0) (hanti : ∀ i ≤ N, lam (i + 1) ≤ lam i)
    (hg : IntervalIntegrable g volume 0 1) {i : ℕ} (hi : i ≤ N) :
    IntervalIntegrable g volume (lam (i + 1)) (lam i) := by
  refine hg.mono_set ?_
  rw [uIcc_of_le (hanti i hi), uIcc_of_le zero_le_one]
  exact Icc_subset_Icc (lam_mem_Icc hlam0 hlamN hanti (by omega)).1
    (lam_mem_Icc hlam0 hlamN hanti (by omega)).2

/-- A function that agrees on each cell `(λ_{i+1}, λ_i]` with a function interval integrable
on that cell is interval integrable on the cell. -/
theorem intervalIntegrable_cell_of_eq {E : Type*} [NormedAddCommGroup E] {F φ : ℝ → E}
    {a b : ℝ} (hab : a ≤ b) (hφ : IntervalIntegrable φ volume a b)
    (heq : ∀ y ∈ Ioc a b, F y = φ y) : IntervalIntegrable F volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hφ ⊢
  exact hφ.congr_fun (fun y hy => (heq y hy).symm) measurableSet_Ioc

/-- A function that agrees on every cell with a function interval integrable on that cell is
interval integrable on `[0, 1]`. -/
theorem intervalIntegrable_of_cells {E : Type*} [NormedAddCommGroup E] {F : ℝ → E}
    (φ : ℕ → ℝ → E) (hlam0 : lam 0 = 1) (hlamN : lam (N + 1) = 0)
    (hanti : ∀ i ≤ N, lam (i + 1) ≤ lam i)
    (hφ : ∀ i ≤ N, IntervalIntegrable (φ i) volume (lam (i + 1)) (lam i))
    (heq : ∀ i ≤ N, ∀ y ∈ Ioc (lam (i + 1)) (lam i), F y = φ i y) :
    IntervalIntegrable F volume 0 1 := by
  have h := IntervalIntegrable.trans_iterate (f := F) (μ := volume) (a := lam) (n := N + 1)
    fun k hk => (intervalIntegrable_cell_of_eq (hanti k (by omega)) (hφ k (by omega))
      (heq k (by omega))).symm
  rw [hlam0, hlamN] at h
  exact h.symm

/-- The integral over `[0, 1]` is the sum of the integrals over the cells. -/
theorem integral_eq_sum_cells {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E} (hlam0 : lam 0 = 1) (hlamN : lam (N + 1) = 0)
    (hF : ∀ i ≤ N, IntervalIntegrable F volume (lam (i + 1)) (lam i)) :
    ∫ y in (0 : ℝ)..1, F y = ∑ i ∈ Finset.range (N + 1), ∫ y in lam (i + 1)..lam i, F y := by
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (f := F) (μ := volume)
    (a := lam) (n := N + 1) fun k hk => (hF k (by omega)).symm
  rw [hlam0, hlamN] at hsum
  rw [intervalIntegral.integral_symm, ← hsum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [← intervalIntegral.integral_symm]

/-- The integral over a cell only sees the values on `(λ_{i+1}, λ_i]`. -/
theorem integral_cell_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F φ : ℝ → E} {a b : ℝ} (hab : a ≤ b) (heq : ∀ y ∈ Ioc a b, F y = φ y) :
    ∫ y in a..b, F y = ∫ y in a..b, φ y := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  exact setIntegral_congr_fun measurableSet_Ioc heq

/-- `g · v_λ` is interval integrable on `[0, 1]` when `g` is. -/
theorem intervalIntegrable_smul_stepFn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → ℝ} (v : ℕ → E) (hlam0 : lam 0 = 1) (hlamN : lam (N + 1) = 0)
    (hanti : ∀ i ≤ N, lam (i + 1) ≤ lam i) (hg : IntervalIntegrable g volume 0 1) :
    IntervalIntegrable (fun l => g l • stepFn N lam v l) volume 0 1 :=
  intervalIntegrable_of_cells (fun i l => g l • v i) hlam0 hlamN hanti
    (fun i hi => by
      have h := intervalIntegrable_cell hlam0 hlamN hanti hg hi
      exact ⟨Integrable.smul_const h.1 (v i), Integrable.smul_const h.2 (v i)⟩)
    (fun i hi y hy => by rw [stepFn_eq_of_mem v hanti hi hy])

/-- `g · v_λ` is interval integrable on `[0, 1]` when `g` is (scalar step function). -/
theorem intervalIntegrable_mul_stepFn {g : ℝ → ℝ} (v : ℕ → ℝ) (hlam0 : lam 0 = 1)
    (hlamN : lam (N + 1) = 0) (hanti : ∀ i ≤ N, lam (i + 1) ≤ lam i)
    (hg : IntervalIntegrable g volume 0 1) :
    IntervalIntegrable (fun l => g l * stepFn N lam v l) volume 0 1 :=
  intervalIntegrable_smul_stepFn v hlam0 hlamN hanti hg

/-- **Cell sums.** `∫₀¹ g(λ) v_λ dλ = ∑_i (∫_{λ_{i+1}}^{λ_i} g) v_i` for a vector-valued step
function `v_λ` and an interval integrable coefficient `g`. -/
theorem integral_smul_stepFn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {g : ℝ → ℝ} (v : ℕ → E) (hlam0 : lam 0 = 1) (hlamN : lam (N + 1) = 0)
    (hanti : ∀ i ≤ N, lam (i + 1) ≤ lam i) (hg : IntervalIntegrable g volume 0 1) :
    ∫ l in (0 : ℝ)..1, g l • stepFn N lam v l =
      ∑ i ∈ Finset.range (N + 1), (∫ l in lam (i + 1)..lam i, g l) • v i :=
  ALG4.integral_step_eq_sum g (stepFn N lam v) v hlam0 hlamN hanti
    (fun _ hi _ hy => stepFn_eq_of_mem v hanti hi hy)
    (fun _ hi => intervalIntegrable_cell hlam0 hlamN hanti hg hi)

/-- **Cell sums**, scalar form: `∫₀¹ g(λ) v_λ dλ = ∑_i (∫_{λ_{i+1}}^{λ_i} g) v_i`. -/
theorem integral_mul_stepFn {g : ℝ → ℝ} (v : ℕ → ℝ) (hlam0 : lam 0 = 1)
    (hlamN : lam (N + 1) = 0) (hanti : ∀ i ≤ N, lam (i + 1) ≤ lam i)
    (hg : IntervalIntegrable g volume 0 1) :
    ∫ l in (0 : ℝ)..1, g l * stepFn N lam v l =
      ∑ i ∈ Finset.range (N + 1), (∫ l in lam (i + 1)..lam i, g l) * v i :=
  integral_smul_stepFn v hlam0 hlamN hanti hg

/-- A coefficient continuous on `[0, 1]` is interval integrable there. -/
theorem intervalIntegrable_of_continuousOn {E : Type*} [NormedAddCommGroup E] {g : ℝ → E}
    (hg : ContinuousOn g (Icc 0 1)) : IntervalIntegrable g volume 0 1 :=
  hg.intervalIntegrable_of_Icc zero_le_one

end Dockery.Internal.ALG8
