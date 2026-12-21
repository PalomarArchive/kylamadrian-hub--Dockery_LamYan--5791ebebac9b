/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# Composition terms of the nested-group functional

Pointwise (PDE-free) part of the composition inequality (joint paper, §3.3.1–§3.3.4), for
vectors in a real inner product space `E`. Species are indexed `0, …, N`: the index `i` is the
species `i + 1` of the mathematical text, `k > 1` there is `k + 1` here, the omitted next terms
are `F (N + 1) = Ḟ (N + 1) = 0`, and `V i k` is `v_{i,k+1} = x_{ik} α_{k+1}` (`π_{i,k+1}` in
the joint paper). The finite-sum facts on increments (telescoping identities, slower and
faster member bounds) enter as hypotheses, in exactly the form of their conclusions there.

* `sum_triple_swap`, `sum_Ico_telescope`: summing first in `j ≥ k`.
* `lastLine_eq`: the last line of `L` equals `-∑_{i<k} Δ_i F_k v_{ik}[d(λ_k) +
  p(1 - 2M_k)] q_i`.
* `slowSq_eq`, `ellCost` (the function `ℓ = -Î₁` of (3.3.8) of the joint paper),
  `sum_complete_squares`, `slowerMember_bound`: the completed squares of the slower member cost at
  most
  `|h|² ∑_{k>1} δ_k ℓ(λ_k, M_k)`.
* `qForm`, `vecL`: `Q` and `L` of (A.1) of the joint paper; `qForm_ge` (edge squares dropped),
  `fasterMember_ge`.
* `qForm_add_inner_vecL_ge`: a pointwise lower bound for `Q + h·L` (the terms of (3.3.6)–(3.3.7)
  of the joint paper, with the slower-member cost already estimated), integrals over `λ`
  written as sums over the cells `[λ_{i+1}, λ_i]` (see `cell_increment` for (3.3.4) and for the
  passage between cell sums and integrals of step functions).
* `totalDensity_cells`: `W` as an average of `W_N` and the `W_λ` (joint paper, Lemma 3.3.2,
  Claim 4), in cell form.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §3.3 ((3.3.2)–(3.3.8), Lemmas 3.3.1 and 3.3.2) and
  Appendix A, (A.1).
-/

public section

namespace Dockery.Internal.ALG4

open Finset

/-- Exchange of the triple sum over `i ≤ k < j ≤ N`. -/
theorem sum_triple_swap {M : Type*} [AddCommMonoid M] (G : ℕ → ℕ → ℕ → M) (N : ℕ) :
    ∑ j ∈ range (N + 1), ∑ i ∈ range j, ∑ k ∈ Ico i j, G i k j =
      ∑ k ∈ range N, ∑ i ∈ range (k + 1), ∑ j ∈ Ico (k + 1) (N + 1), G i k j := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih]
    have hsplit : ∀ k ∈ range (N + 1), ∑ i ∈ range (k + 1), ∑ j ∈ Ico (k + 1) (N + 1 + 1),
        G i k j = ∑ i ∈ range (k + 1), ∑ j ∈ Ico (k + 1) (N + 1), G i k j +
          ∑ i ∈ range (k + 1), G i k (N + 1) := by
      intro k hk
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      have hk' : k + 1 ≤ N + 1 := by simp at hk; omega
      rw [sum_Ico_succ_top hk']
    rw [sum_congr rfl hsplit, sum_add_distrib,
      sum_range_succ (fun k => ∑ i ∈ range (k + 1), ∑ j ∈ Ico (k + 1) (N + 1), G i k j) N]
    simp only [Ico_self, sum_empty, sum_const_zero, add_zero]
    congr 1
    refine sum_comm' fun i k => ?_
    simp only [mem_range, mem_Ico]
    omega

/-- Telescoping over `Ico a b`. -/
theorem sum_Ico_telescope {F f : ℕ → ℝ} {a b : ℕ} (hab : a ≤ b)
    (hf : ∀ j, a ≤ j → j < b → f j = F j - F (j + 1)) :
    ∑ j ∈ Ico a b, f j = F a - F b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [sum_Ico_succ_top hab, ih fun j hj hjb => hf j hj (by omega), hf b hab (by omega)]
    ring

/-- Summing first in `j ≥ k` in the last line of `L` and using `Ḟ/F = d - p(1 - λ)` (joint
paper, Lemma 3.3.2, Claim 1). Species are indexed `0, …, N` (the index `i` is the species
`i + 1`); `k > 1` is `k + 1` here, `V i k` is `v_{i,k+1} = x_{ik} α_{k+1}`, `P k` is `P_{k+1}`,
`R = 1 - P`, `M_{k+1} = (P_k + P_{k+1})/2`, `dk (k+1) = d(λ_{k+1})`, and the omitted next terms
are `F (N + 1) = Ḟ (N + 1) = 0`. Both sides are the vectors without the leading minus sign. -/
theorem lastLine_eq {E : Type*} [AddCommGroup E] [Module ℝ E] {N : ℕ} {p : ℝ}
    {Δ F Fd f fd P lam dk : ℕ → ℝ} {x V : ℕ → ℕ → ℝ} (q : ℕ → E)
    (hf : ∀ j ≤ N, f j = F j - F (j + 1)) (hfd : ∀ j ≤ N, fd j = Fd j - Fd (j + 1))
    (hFN : F (N + 1) = 0) (hFdN : Fd (N + 1) = 0)
    (h31 : ∀ k < N, Fd (k + 1) = F (k + 1) * (dk (k + 1) - p * (1 - lam (k + 1))))
    (htel1 : ∀ i j, i < j → j ≤ N → 1 - x i j = ∑ k ∈ Ico i j, V i k)
    (htel2 : ∀ i j, i < j → j ≤ N → (1 - P i) - x i j * (1 - P j) =
      ∑ k ∈ Ico i j, V i k * ((1 - P k) + (1 - P (k + 1)) - lam (k + 1))) :
    ∑ j ∈ range (N + 1), ∑ i ∈ range j,
        (Δ i * (fd j * (1 - x i j) + p * f j * ((1 - P i) - x i j * (1 - P j)))) • q i =
      ∑ k ∈ range N, ∑ i ∈ range (k + 1),
        (Δ i * F (k + 1) * V i k * (dk (k + 1) + p * (1 - 2 * ((P k + P (k + 1)) / 2)))) •
          q i := by
  set ρ : ℕ → ℝ := fun k => (1 - P k) + (1 - P (k + 1)) - lam (k + 1) with hρ
  have step1 : ∀ j ∈ range (N + 1), ∑ i ∈ range j,
      (Δ i * (fd j * (1 - x i j) + p * f j * ((1 - P i) - x i j * (1 - P j)))) • q i =
      ∑ i ∈ range j, ∑ k ∈ Ico i j, (Δ i * V i k * (fd j + p * f j * ρ k)) • q i := by
    intro j hj
    refine sum_congr rfl fun i hi => ?_
    have hj' : j ≤ N := by simp at hj; omega
    have hi' : i < j := by simpa using hi
    rw [← sum_smul, htel1 i j hi' hj', htel2 i j hi' hj', mul_sum, mul_sum, ← sum_add_distrib,
      mul_sum]
    congr 1
    exact sum_congr rfl fun k _ => by simp only [hρ]; ring
  rw [sum_congr rfl step1, sum_triple_swap]
  refine sum_congr rfl fun k hk => sum_congr rfl fun i _ => ?_
  have hk' : k < N := by simpa using hk
  rw [← sum_smul]
  congr 1
  have e1 : ∑ j ∈ Ico (k + 1) (N + 1), fd j = Fd (k + 1) := by
    rw [sum_Ico_telescope (by omega) fun j _ hj => hfd j (by omega), hFdN, sub_zero]
  have e2 : ∑ j ∈ Ico (k + 1) (N + 1), f j = F (k + 1) := by
    rw [sum_Ico_telescope (by omega) fun j _ hj => hf j (by omega), hFN, sub_zero]
  have e3 : ∑ j ∈ Ico (k + 1) (N + 1), Δ i * V i k * (fd j + p * f j * ρ k) =
      Δ i * V i k * ((∑ j ∈ Ico (k + 1) (N + 1), fd j) +
        p * ρ k * ∑ j ∈ Ico (k + 1) (N + 1), f j) := by
    rw [mul_sum, ← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [e3, e1, e2, h31 k hk']
  simp only [hρ]
  ring

/-- The `|q_i|²` part with `1 - x_{ij}` in `Q` has the weights `Δ_i F_k v_{ik}` (the slower
member), in the indexing of `lastLine_eq`. -/
theorem slowSq_eq {N : ℕ} {Δ F f : ℕ → ℝ} {x V : ℕ → ℕ → ℝ} (a : ℕ → ℝ)
    (hf : ∀ j ≤ N, f j = F j - F (j + 1)) (hFN : F (N + 1) = 0)
    (htel1 : ∀ i j, i < j → j ≤ N → 1 - x i j = ∑ k ∈ Ico i j, V i k) :
    ∑ j ∈ range (N + 1), ∑ i ∈ range j, Δ i * f j * (1 - x i j) * a i =
      ∑ k ∈ range N, ∑ i ∈ range (k + 1), Δ i * F (k + 1) * V i k * a i := by
  have step1 : ∀ j ∈ range (N + 1), ∑ i ∈ range j, Δ i * f j * (1 - x i j) * a i =
      ∑ i ∈ range j, ∑ k ∈ Ico i j, f j * (Δ i * V i k * a i) := by
    intro j hj
    refine sum_congr rfl fun i hi => ?_
    have hj' : j ≤ N := by simp at hj; omega
    rw [htel1 i j (by simpa using hi) hj', mul_sum, sum_mul]
    exact sum_congr rfl fun k _ => by ring
  rw [sum_congr rfl step1, sum_triple_swap]
  refine sum_congr rfl fun k hk => sum_congr rfl fun i _ => ?_
  have hk' : k < N := by simpa using hk
  rw [← sum_mul, sum_Ico_telescope (by omega) fun j _ hj => hf j (by omega), hFN, sub_zero]
  ring

/-- The cost function `ℓ(L, M) = H(L)/(2(1 + L)) · [d(L) + p(1 - 2M)]²/(1 - M)` (`-Î₁` of (3.3.8) of
the joint paper), as a
function of the values `H = H(L)`, `d = d(L)`. -/
@[expose] noncomputable def ellCost (H d p L M : ℝ) : ℝ :=
  H / (2 * (1 + L)) * (d + p * (1 - 2 * M)) ^ 2 / (1 - M)

/-- Completing a square: `|q|²/2 - c h·q ≥ -c²|h|²/2`. -/
theorem half_sq_sub_inner_ge {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : ℝ) (h q : E) : -(c ^ 2 * ‖h‖ ^ 2 / 2) ≤ ‖q‖ ^ 2 / 2 - c * inner ℝ h q := by
  have h0 := sq_nonneg ‖q - c • h‖
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    real_inner_comm] at h0
  linarith

/-- Completed squares with nonnegative weights `w_{ik}` whose partial sums are at most `B_k`. -/
theorem sum_complete_squares {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : ℕ} (w : ℕ → ℕ → ℝ) (c B : ℕ → ℝ) (q : ℕ → E) (h : E)
    (hw : ∀ k < N, ∀ i ≤ k, 0 ≤ w i k) (hB : ∀ k < N, ∑ i ∈ range (k + 1), w i k ≤ B k) :
    -(‖h‖ ^ 2 * ∑ k ∈ range N, c k ^ 2 / 2 * B k) ≤
      ∑ k ∈ range N, ∑ i ∈ range (k + 1), w i k * (‖q i‖ ^ 2 / 2 - c k * inner ℝ h (q i)) := by
  rw [mul_sum, ← sum_neg_distrib]
  refine sum_le_sum fun k hk => ?_
  have hk' : k < N := by simpa using hk
  have hc : 0 ≤ c k ^ 2 * ‖h‖ ^ 2 / 2 := by positivity
  calc -(‖h‖ ^ 2 * (c k ^ 2 / 2 * B k)) ≤ -(c k ^ 2 * ‖h‖ ^ 2 / 2 *
        ∑ i ∈ range (k + 1), w i k) := by
          have := mul_le_mul_of_nonneg_left (hB k hk') hc
          linarith
    _ = ∑ i ∈ range (k + 1), w i k * -(c k ^ 2 * ‖h‖ ^ 2 / 2) := by
          rw [mul_sum, ← sum_neg_distrib]
          exact sum_congr rfl fun i _ => by ring
    _ ≤ _ := sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_left (half_sq_sub_inner_ge _ _ _)
            (hw k hk' i (by simp at hi; omega))

/-- The slower member (joint paper, Lemma 3.3.2, Claim 1): the `|q_i|²` part with `1 - x_{ij}`
of `Q` plus `h ·` (the last line of `L`) costs at most `∑_{k>1} δ_k ℓ(λ_k, M_k)` in units of `|h|²`.
The bound
`∑_{i<k} Δ_i F_k v_{ik} ≤ δ_k H(λ_k)/((1 + λ_k)(1 - M_k))` (`hslow`) is
`Dockery.Internal.ALG2.sum_rateGap_coeff_le`; indexing as in `lastLine_eq`. -/
theorem slowerMember_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : ℕ} {p : ℝ} {Δ F Fd f fd P lam dk H : ℕ → ℝ} {x V : ℕ → ℕ → ℝ} (q : ℕ → E) (h : E)
    (hf : ∀ j ≤ N, f j = F j - F (j + 1)) (hfd : ∀ j ≤ N, fd j = Fd j - Fd (j + 1))
    (hFN : F (N + 1) = 0) (hFdN : Fd (N + 1) = 0)
    (h31 : ∀ k < N, Fd (k + 1) = F (k + 1) * (dk (k + 1) - p * (1 - lam (k + 1))))
    (htel1 : ∀ i j, i < j → j ≤ N → 1 - x i j = ∑ k ∈ Ico i j, V i k)
    (htel2 : ∀ i j, i < j → j ≤ N → (1 - P i) - x i j * (1 - P j) =
      ∑ k ∈ Ico i j, V i k * ((1 - P k) + (1 - P (k + 1)) - lam (k + 1)))
    (hΔ : ∀ i < N, 0 ≤ Δ i) (hfpos : ∀ j ≤ N, 0 ≤ f j)
    (hV : ∀ k < N, ∀ i ≤ k, 0 ≤ V i k)
    (hslow : ∀ k < N, ∑ i ∈ range (k + 1), Δ i * F (k + 1) * V i k ≤
      (P (k + 1) - P k) * H (k + 1) /
        ((1 + lam (k + 1)) * (1 - (P k + P (k + 1)) / 2))) :
    -(‖h‖ ^ 2 * ∑ k ∈ range N, (P (k + 1) - P k) *
        ellCost (H (k + 1)) (dk (k + 1)) p (lam (k + 1)) ((P k + P (k + 1)) / 2)) ≤
      (∑ j ∈ range (N + 1), ∑ i ∈ range j, Δ i * f j * (1 - x i j) * ‖q i‖ ^ 2) / 2 -
        inner ℝ h (∑ j ∈ range (N + 1), ∑ i ∈ range j,
          (Δ i * (fd j * (1 - x i j) + p * f j * ((1 - P i) - x i j * (1 - P j)))) • q i) := by
  set c : ℕ → ℝ := fun k => dk (k + 1) + p * (1 - 2 * ((P k + P (k + 1)) / 2)) with hc
  have hF : ∀ k < N, 0 ≤ F (k + 1) := by
    intro k hk
    have ht := sum_Ico_telescope (F := F) (f := f) (a := k + 1) (b := N + 1) (by omega)
      fun j _ hj => hf j (by omega)
    rw [hFN, sub_zero] at ht
    rw [← ht]
    exact sum_nonneg fun j hj => hfpos j (by rw [mem_Ico] at hj; omega)
  have key := sum_complete_squares (fun i k => Δ i * F (k + 1) * V i k) c
    (fun k => (P (k + 1) - P k) * H (k + 1) /
      ((1 + lam (k + 1)) * (1 - (P k + P (k + 1)) / 2))) q h
    (fun k hk i hi => mul_nonneg (mul_nonneg (hΔ i (by omega)) (hF k hk)) (hV k hk i hi))
    hslow
  rw [lastLine_eq q hf hfd hFN hFdN h31 htel1 htel2, slowSq_eq _ hf hFN htel1, inner_sum]
  simp_rw [inner_sum, real_inner_smul_right]
  have hcost : ∀ k, (P (k + 1) - P k) *
      ellCost (H (k + 1)) (dk (k + 1)) p (lam (k + 1)) ((P k + P (k + 1)) / 2) =
      c k ^ 2 / 2 * ((P (k + 1) - P k) * H (k + 1) /
        ((1 + lam (k + 1)) * (1 - (P k + P (k + 1)) / 2))) := by
    intro k; simp only [ellCost, hc, div_eq_mul_inv, mul_inv]; ring
  simp_rw [hcost]
  refine key.trans (le_of_eq ?_)
  rw [sum_div, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_div, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by simp only [hc]; ring

/-- The quadratic form `Q` of (A.1) of the joint paper (species `0, …, N`; `Δ i = a_{i+1} - a_i`):
`2Q = ∑_i D_i |W_i|² + ∑_{i<j} Δ_i f_j [x_{ij}|q_i - q_j|² + (1 - x_{ij})(|q_i|² + |q_j|²)]`. -/
@[expose] noncomputable def qForm {E : Type*} [NormedAddCommGroup E] (N : ℕ)
    (D Δ f : ℕ → ℝ) (x : ℕ → ℕ → ℝ) (q W : ℕ → E) : ℝ :=
  (∑ i ∈ range (N + 1), D i * ‖W i‖ ^ 2 +
    ∑ j ∈ range (N + 1), ∑ i ∈ range j, Δ i * f j *
      (x i j * ‖q i - q j‖ ^ 2 + (1 - x i j) * (‖q i‖ ^ 2 + ‖q j‖ ^ 2))) / 2

/-- The vector `L` of (A.1) of the joint paper (species `0, …, N`, with `N` as the last
index; `γ i = t_i - t_{i+1}` for `i < N`, `tN = t_N`, `tbar = t̄`, `fd j = ḟ_j`, `R = 1 - P`). -/
@[expose] noncomputable def vecL {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (N : ℕ) (θ p tN tbar : ℝ) (γ D f fd Δ P : ℕ → ℝ) (x : ℕ → ℕ → ℝ) (q W : ℕ → E) : E :=
  (θ * tN * (1 - 1 / tbar)) • W N + ∑ i ∈ range N, (θ * γ i * (1 - x i N / tbar)) • W i +
    ∑ i ∈ range (N + 1), (p * (D i - f i) * P i) • q i -
    ∑ j ∈ range (N + 1), ∑ i ∈ range j,
      (Δ i * (fd j * (1 - x i j) + p * f j * ((1 - P i) - x i j * (1 - P j)))) • q i

/-- Dropping the edge squares in `Q`. -/
theorem qForm_ge {E : Type*} [NormedAddCommGroup E] {N : ℕ} {D Δ f : ℕ → ℝ}
    {x : ℕ → ℕ → ℝ} (q W : ℕ → E) (hΔ : ∀ i < N, 0 ≤ Δ i) (hfpos : ∀ j ≤ N, 0 ≤ f j)
    (hx : ∀ i j, i < j → j ≤ N → 0 ≤ x i j) :
    (∑ i ∈ range (N + 1), D i * ‖W i‖ ^ 2) / 2 +
        (∑ j ∈ range (N + 1), ∑ i ∈ range j, Δ i * f j * (1 - x i j) * ‖q i‖ ^ 2) / 2 +
        (∑ j ∈ range (N + 1), ∑ i ∈ range j, Δ i * f j * (1 - x i j) * ‖q j‖ ^ 2) / 2 ≤
      qForm N D Δ f x q W := by
  have hedge : 0 ≤ ∑ j ∈ range (N + 1), ∑ i ∈ range j, Δ i * f j * (x i j * ‖q i - q j‖ ^ 2) :=
    sum_nonneg fun j hj => sum_nonneg fun i hi => by
      have hj' : j ≤ N := by simp at hj; omega
      have hi' : i < j := by simpa using hi
      exact mul_nonneg (mul_nonneg (hΔ i (by omega)) (hfpos j hj'))
        (mul_nonneg (hx i j hi' hj') (sq_nonneg _))
  have hsplit : ∑ j ∈ range (N + 1), ∑ i ∈ range j, Δ i * f j *
      (x i j * ‖q i - q j‖ ^ 2 + (1 - x i j) * (‖q i‖ ^ 2 + ‖q j‖ ^ 2)) =
      ∑ j ∈ range (N + 1), ∑ i ∈ range j, Δ i * f j * (x i j * ‖q i - q j‖ ^ 2) +
        ∑ j ∈ range (N + 1), ∑ i ∈ range j, Δ i * f j * (1 - x i j) * ‖q i‖ ^ 2 +
        ∑ j ∈ range (N + 1), ∑ i ∈ range j, Δ i * f j * (1 - x i j) * ‖q j‖ ^ 2 := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [qForm, hsplit]
  linarith

/-- The faster member (joint paper, proof of Lemma 3.3.1):
`∑_{i<j} Δ_i f_j (1 - x_{ij})|q_j|² ≥ ∑_j f_j P_j |q_j|²`
from `∑_{i<j} Δ_i (1 - x_{ij}) ≥ P_j`
(`Dockery.Internal.ALG2.meanTau_le_sum_rateGap_one_sub_massRatio`). -/
theorem fasterMember_ge {E : Type*} [NormedAddCommGroup E] {N : ℕ} {Δ f P : ℕ → ℝ}
    {x : ℕ → ℕ → ℝ} (q : ℕ → E) (hfpos : ∀ j ≤ N, 0 ≤ f j)
    (hfast : ∀ j ≤ N, P j ≤ ∑ i ∈ range j, Δ i * (1 - x i j)) :
    ∑ j ∈ range (N + 1), f j * P j * ‖q j‖ ^ 2 ≤
      ∑ j ∈ range (N + 1), ∑ i ∈ range j, Δ i * f j * (1 - x i j) * ‖q j‖ ^ 2 := by
  refine sum_le_sum fun j hj => ?_
  have hj' : j ≤ N := by simp at hj; omega
  have e : ∑ i ∈ range j, Δ i * f j * (1 - x i j) * ‖q j‖ ^ 2 =
      f j * (∑ i ∈ range j, Δ i * (1 - x i j)) * ‖q j‖ ^ 2 := by
    rw [mul_sum, sum_mul]; exact sum_congr rfl fun i _ => by ring
  rw [e]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hfast j hj') (hfpos j hj'))
    (sq_nonneg _)

/-- Sums against the indicators of the endpoint cells. -/
theorem sum_ite_endpoints {N : ℕ} (c₀ c₁ : ℝ) (a b : ℕ → ℝ) :
    ∑ i ∈ range (N + 1), (b i + (if i = 0 then c₀ else 0) + (if i = N then c₁ else 0)) * a i =
      ∑ i ∈ range (N + 1), b i * a i + c₀ * a 0 + c₁ * a N := by
  simp only [add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq', mem_range]
  simp

/-- A pointwise lower bound for `Q + h·L` (cf. (3.3.6)–(3.3.7) of the joint paper), with the
integrals over `λ ∈ [0, 1]` written as finite sums over the cells `[λ_{i+1}, λ_i]`
(`λ_{N+1} = 0`): `Dc i`, `fc i`, `tc i` are the cell integrals of `D`, `f`, `t'`, related to the
discrete coefficients by (3.3.4) of the joint paper (`hD`, `hf44`, `hγ`, `htN`; see
`Dockery.Internal.ALG4.cell_increment` for (3.3.4) itself), and the step functions
`W_λ, q_λ, P_λ, X(λ)` take the values `W i, q i, P i, x i N` on the `i`-th cell. Species are
`0, …, N` (the index `i` is the species `i + 1`; `k > 1` there is `k + 1` here).
Inputs on the increments: the telescoping identities `htel1`, `htel2`
(`ALG2.one_sub_massRatio_eq_sum`, `ALG2.R_sub_massRatio_mul_R_eq_sum`, with
`V i k = x_{ik} α_{k+1}`), the slower-member bound `hslow` (`ALG2.sum_rateGap_coeff_le`), the
faster-member bound `hfast` (`ALG2.meanTau_le_sum_rateGap_one_sub_massRatio`), the identity
`Ḟ/F = d - p(1 - λ)` as `h31`, and `P_1 = 0`. Here `κ = 1/t̄ - 1` (`hκ`) and `θ t'(λ) = C`. -/
theorem qForm_add_inner_vecL_ge {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : ℕ} {θ p tN tbar κ t0 H1 F1 : ℝ} {γ D f fd Δ P F Fd lam dk H Dc fc tc : ℕ → ℝ}
    {x V : ℕ → ℕ → ℝ} (q W : ℕ → E) (h : E) (hW : ∀ i ≤ N, W i = q i - h)
    (hf : ∀ j ≤ N, f j = F j - F (j + 1)) (hfd : ∀ j ≤ N, fd j = Fd j - Fd (j + 1))
    (hFN : F (N + 1) = 0) (hFdN : Fd (N + 1) = 0)
    (h31 : ∀ k < N, Fd (k + 1) = F (k + 1) * (dk (k + 1) - p * (1 - lam (k + 1))))
    (htel1 : ∀ i j, i < j → j ≤ N → 1 - x i j = ∑ k ∈ Ico i j, V i k)
    (htel2 : ∀ i j, i < j → j ≤ N → (1 - P i) - x i j * (1 - P j) =
      ∑ k ∈ Ico i j, V i k * ((1 - P k) + (1 - P (k + 1)) - lam (k + 1)))
    (hΔ : ∀ i < N, 0 ≤ Δ i) (hfpos : ∀ j ≤ N, 0 ≤ f j)
    (hV : ∀ k < N, ∀ i ≤ k, 0 ≤ V i k) (hx : ∀ i j, i < j → j ≤ N → 0 ≤ x i j)
    (hslow : ∀ k < N, ∑ i ∈ range (k + 1), Δ i * F (k + 1) * V i k ≤
      (P (k + 1) - P k) * H (k + 1) /
        ((1 + lam (k + 1)) * (1 - (P k + P (k + 1)) / 2)))
    (hfast : ∀ j ≤ N, P j ≤ ∑ i ∈ range j, Δ i * (1 - x i j)) (hP0 : P 0 = 0)
    (hD : ∀ i ≤ N, D i = Dc i + (if i = 0 then 2 * θ - H1 else 0) + (if i = N then 1 else 0))
    (hH1 : H1 ≤ 2 * θ) (hf44 : ∀ i ≤ N, f i = fc i + (if i = 0 then θ - F1 else 0))
    (hγ : ∀ i < N, γ i = tc i) (htN : tN = tc N + t0) (hxN : x N N = 1)
    (hκ : 1 / tbar = 1 + κ) :
    -(‖h‖ ^ 2 * ∑ k ∈ range N, (P (k + 1) - P k) *
        ellCost (H (k + 1)) (dk (k + 1)) p (lam (k + 1)) ((P k + P (k + 1)) / 2)) +
      ‖W N‖ ^ 2 / 2 + p * P N * ‖h‖ ^ 2 + (p * P N - θ * t0 * κ) * inner ℝ h (W N) +
      ∑ i ∈ range (N + 1), (Dc i / 2 * ‖W i‖ ^ 2 + fc i / 2 * P i * ‖q i‖ ^ 2 +
        p * (Dc i - fc i) * P i * inner ℝ h (q i)) +
      ∑ i ∈ range (N + 1), θ * tc i * (1 - x i N - x i N * κ) * inner ℝ h (W i) ≤
    qForm N D Δ f x q W + inner ℝ h (vecL N θ p tN tbar γ D f fd Δ P x q W) := by
  have hA := qForm_ge (D := D) q W hΔ hfpos hx
  have hB := fasterMember_ge q hfpos hfast
  have hC := slowerMember_bound (fd := fd) (Fd := Fd) (dk := dk) (H := H) q h hf hfd hFN hFdN
    h31 htel1 htel2 hΔ hfpos hV hslow
  -- the `D` cells
  have hDsum : ∑ i ∈ range (N + 1), D i * ‖W i‖ ^ 2 =
      ∑ i ∈ range (N + 1), Dc i * ‖W i‖ ^ 2 + (2 * θ - H1) * ‖W 0‖ ^ 2 + 1 * ‖W N‖ ^ 2 := by
    rw [← sum_ite_endpoints]
    exact sum_congr rfl fun i hi => by rw [hD i (by simp at hi; omega)]
  -- the `f` cells
  have hfsum : ∑ j ∈ range (N + 1), f j * P j * ‖q j‖ ^ 2 =
      ∑ j ∈ range (N + 1), fc j * P j * ‖q j‖ ^ 2 := by
    refine sum_congr rfl fun i hi => ?_
    rw [hf44 i (by simp at hi; omega)]
    split_ifs with h0
    · subst h0; rw [hP0]; ring
    · ring
  -- the inner product with `L`
  have hL : inner ℝ h (vecL N θ p tN tbar γ D f fd Δ P x q W) =
      θ * tN * (1 - 1 / tbar) * inner ℝ h (W N) +
        ∑ i ∈ range N, θ * γ i * (1 - x i N / tbar) * inner ℝ h (W i) +
        ∑ i ∈ range (N + 1), p * (D i - f i) * P i * inner ℝ h (q i) -
        inner ℝ h (∑ j ∈ range (N + 1), ∑ i ∈ range j,
          (Δ i * (fd j * (1 - x i j) + p * f j * ((1 - P i) - x i j * (1 - P j)))) • q i) := by
    rw [vecL, inner_sub_right, inner_add_right, inner_add_right, real_inner_smul_right,
      inner_sum, inner_sum]
    simp_rw [real_inner_smul_right]
  -- the `t'` cells
  have ht : θ * tN * (1 - 1 / tbar) * inner ℝ h (W N) +
      ∑ i ∈ range N, θ * γ i * (1 - x i N / tbar) * inner ℝ h (W i) =
      ∑ i ∈ range (N + 1), θ * tc i * (1 - x i N - x i N * κ) * inner ℝ h (W i) -
        θ * t0 * κ * inner ℝ h (W N) := by
    rw [sum_range_succ, hxN, htN, hκ]
    have e : ∑ i ∈ range N, θ * γ i * (1 - x i N / tbar) * inner ℝ h (W i) =
        ∑ i ∈ range N, θ * tc i * (1 - x i N - x i N * κ) * inner ℝ h (W i) := by
      refine sum_congr rfl fun i hi => ?_
      rw [hγ i (by simpa using hi), div_eq_mul_one_div, hκ]
      ring
    rw [e]
    ring
  -- the `p (D - f) P` cells
  have hp : ∑ i ∈ range (N + 1), p * (D i - f i) * P i * inner ℝ h (q i) =
      ∑ i ∈ range (N + 1), p * (Dc i - fc i) * P i * inner ℝ h (q i) +
        p * P N * ‖h‖ ^ 2 + p * P N * inner ℝ h (W N) := by
    have e : ∑ i ∈ range (N + 1), p * (D i - f i) * P i * inner ℝ h (q i) =
        ∑ i ∈ range (N + 1), ((Dc i - fc i) + (if i = 0 then θ - H1 + F1 else 0) +
          (if i = N then 1 else 0)) * (p * P i * inner ℝ h (q i)) := by
      refine sum_congr rfl fun i hi => ?_
      have hi' : i ≤ N := by simp at hi; omega
      rw [hD i hi', hf44 i hi']
      split_ifs <;> ring
    rw [e, sum_ite_endpoints, hP0]
    have hqN : inner ℝ h (q N) = inner ℝ h (W N) + ‖h‖ ^ 2 := by
      rw [hW N le_rfl, inner_sub_right, real_inner_self_eq_norm_sq]; ring
    have e2 : ∑ i ∈ range (N + 1), (Dc i - fc i) * (p * P i * inner ℝ h (q i)) =
        ∑ i ∈ range (N + 1), p * (Dc i - fc i) * P i * inner ℝ h (q i) :=
      sum_congr rfl fun i _ => by ring
    rw [hqN, e2]
    ring
  -- the right-hand side, split
  have hsplit : ∑ i ∈ range (N + 1), (Dc i / 2 * ‖W i‖ ^ 2 + fc i / 2 * P i * ‖q i‖ ^ 2 +
      p * (Dc i - fc i) * P i * inner ℝ h (q i)) =
      (∑ i ∈ range (N + 1), Dc i * ‖W i‖ ^ 2) / 2 +
        (∑ j ∈ range (N + 1), fc j * P j * ‖q j‖ ^ 2) / 2 +
        ∑ i ∈ range (N + 1), p * (Dc i - fc i) * P i * inner ℝ h (q i) := by
    rw [sum_div, sum_div, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have hW0 : 0 ≤ (2 * θ - H1) * ‖W 0‖ ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  rw [hsplit, hL]
  rw [hDsum] at hA
  rw [hfsum] at hB
  linarith

/-- `W` as an average of `W_N` and the `W_λ` (joint paper, Lemma 3.3.2, Claim 4), in cell form: with
`t̄ = ∑_i γ_i x_{iN}` and
`W° = t̄⁻¹ ∑_i γ_i x_{iN} W_i` (`γ_N = t_N`, `x_{NN} = 1`), and (3.3.4) of the joint paper for `γ`,
`t̄ = t(0) + ∑_i tc_i X_i` and `W° = t̄⁻¹ (t(0) W_N + ∑_i tc_i X_i W_i)`, `X_i = x_{iN}`. -/
theorem totalDensity_cells {E : Type*} [AddCommGroup E] [Module ℝ E] {N : ℕ}
    {tN t0 tbar : ℝ} {γ tc : ℕ → ℝ} {x : ℕ → ℕ → ℝ} (W : ℕ → E) (Wo : E)
    (hγ : ∀ i < N, γ i = tc i) (htN : tN = tc N + t0) (hxN : x N N = 1)
    (htbar : tbar = ∑ i ∈ range N, γ i * x i N + tN * x N N)
    (hWo : Wo = tbar⁻¹ • (∑ i ∈ range N, (γ i * x i N) • W i + (tN * x N N) • W N)) :
    tbar = t0 + ∑ i ∈ range (N + 1), tc i * x i N ∧
      Wo = tbar⁻¹ • (t0 • W N + ∑ i ∈ range (N + 1), (tc i * x i N) • W i) := by
  have e : ∀ i ∈ range N, γ i * x i N = tc i * x i N := fun i hi => by
    rw [hγ i (by simpa using hi)]
  refine ⟨?_, ?_⟩
  · rw [htbar, sum_congr rfl e, sum_range_succ, hxN, htN]; ring
  · rw [hWo, sum_congr rfl fun i hi => by rw [e i hi], sum_range_succ, hxN, htN]
    congr 1
    rw [mul_one, mul_one, add_smul]
    abel

end Dockery.Internal.ALG4
