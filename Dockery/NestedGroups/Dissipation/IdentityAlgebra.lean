/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.NestedGroups.Dissipation.IdentitySums
public import Dockery.NestedGroups.Composition.Terms
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

/-!
# The algebraic core of the dissipation identity

The dissipation identity (joint paper (3.2.1), (A.1)). After one integration by parts per
Laplacian, it is a pointwise identity in the vectors `Gⱼ = wⱼ ∇uⱼ`, `h = ∇ log θ` and the
coefficients, given the coefficient identity (3.1.4a)–(3.1.5). Species
are indexed `0, …, M` (Lean `i` = paper `i + 1`); `aᵢ = 1/λᵢ`, `Uᵢ = ∑_{j ≤ i} m*ⱼ`,
`qᵢ = Uᵢ⁻¹ ∑_{j ≤ i} Gⱼ`, `Wᵢ = qᵢ − h`, `S = ∑ tₖ m*ₖ`, `t̄ = S/U_M`, `∇S = ∑ tₖ Gₖ`.

## Main statements

* `Dockery.Internal.KEY.lin_part`: the linear terms of the identity (abstract `x`, `P`).
* `Dockery.Internal.KEY.tbar_eq`: `t̄ = ∑_{i<M} γᵢ x_{iM} + t_M`.
* `Dockery.Internal.KEY.wo_eq`: `∇S/S − h = t̄⁻¹ (∑_{i<M} γᵢ x_{iM} Wᵢ + t_M W_M)` (`= W°`).
* `Dockery.Internal.KEY.identity33_pointwise`: the diffusion integrand of `−ℰ'/d` minus
  `θ h · W°` equals `Q + h · L`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §3.2 and
  Appendix A.
-/

public section

namespace Dockery.Internal.KEY

open Finset Dockery.Internal.ALG2

/-- The linear terms of the dissipation identity, for arbitrary `x` and `P`: with
`Aⱼ = aⱼ qⱼ − ∑_{i<j} Δᵢ x_{ij} qᵢ`, `Bⱼ = Aⱼ − qⱼ` and (3.1.4a)–(3.1.5) in the form
`aᵢ(Ḟᵢ + pFᵢ) = (1 + aᵢ)Fᵢ + pFᵢ − θtᵢ`,
`∑ⱼ [(−ḟⱼ + pfⱼPⱼ) Aⱼ − pfⱼ Bⱼ] + ∑ Dⱼ qⱼ` is `θ ∑ γᵢ qᵢ` plus the last two lines of `L`. -/
theorem lin_part {E : Type*} [AddCommGroup E] [Module ℝ E] {M : ℕ} {θ p : ℝ}
    {a t F Fd P : ℕ → ℝ} (x : ℕ → ℕ → ℝ) (q A : ℕ → E)
    (hA : ∀ j, A j = a j • q j - ∑ i ∈ range j, ((a (i + 1) - a i) * x i j) • q i)
    (h32 : ∀ i ≤ M, a i * (Fd i + p * F i) = (1 + a i) * F i + p * F i - θ * t i)
    (hFM : F (M + 1) = 0) (hFdM : Fd (M + 1) = 0) :
    ∑ j ∈ range (M + 1), ((-(Fd j - Fd (j + 1)) + p * (F j - F (j + 1)) * P j) • A j -
        (p * (F j - F (j + 1))) • (A j - q j)) +
      ∑ j ∈ range (M + 1), ((1 + a j) * F j - (1 + a (j + 1)) * F (j + 1)) • q j =
    θ • (∑ i ∈ range M, (t i - t (i + 1)) • q i + t M • q M) +
      ∑ i ∈ range (M + 1),
        (p * (((1 + a i) * F i - (1 + a (i + 1)) * F (i + 1)) - (F i - F (i + 1))) * P i) • q i -
      ∑ j ∈ range (M + 1), ∑ i ∈ range j, ((a (i + 1) - a i) *
        ((Fd j - Fd (j + 1)) * (1 - x i j) +
          p * (F j - F (j + 1)) * ((1 - P i) - x i j * (1 - P j)))) • q i := by
  set K : ℕ → ℝ := fun j ↦ Fd j + p * F j with hKdef
  have hK : ∀ i ≤ M, a i * K i = (1 + a i) * F i + p * F i - θ * t i := h32
  have hKM : K (M + 1) = 0 := by simp [hKdef, hFM, hFdM]
  -- the pieces
  have e5 : ∑ j ∈ range (M + 1), ((-(Fd j - Fd (j + 1)) + p * (F j - F (j + 1)) * P j) • A j -
        (p * (F j - F (j + 1))) • (A j - q j)) =
      -(∑ j ∈ range (M + 1), (K j - K (j + 1)) • A j) +
        p • ∑ j ∈ range (M + 1), ((F j - F (j + 1)) * P j) • A j +
        ∑ j ∈ range (M + 1), (p * (F j - F (j + 1))) • q j := by
    rw [smul_sum, ← sum_neg_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    simp only [hKdef]
    module
  have e1 : ∑ j ∈ range (M + 1), (K j - K (j + 1)) • A j =
      ∑ j ∈ range (M + 1), ((K j - K (j + 1)) * a j) • q j -
        ∑ j ∈ range (M + 1), ∑ i ∈ range j,
          ((K j - K (j + 1)) * ((a (i + 1) - a i) * x i j)) • q i := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    simp only [hA, smul_sub, smul_sum, smul_smul]
  have e2 := sum_coeff_mul_A (N := M + 1) (a := a) (F := F) (P := P) x q hFM
  simp only [← hA] at e2
  have e3 : ∑ j ∈ range (M + 1), ∑ i ∈ range j, ((a (i + 1) - a i) *
        ((Fd j - Fd (j + 1)) * (1 - x i j) +
          p * (F j - F (j + 1)) * ((1 - P i) - x i j * (1 - P j)))) • q i =
      ∑ j ∈ range (M + 1), ∑ i ∈ range j,
          ((a (i + 1) - a i) * (K j - K (j + 1)) * (1 - x i j)) • q i -
        p • ∑ j ∈ range (M + 1), ∑ i ∈ range j,
          ((a (i + 1) - a i) * (F j - F (j + 1)) * (P i - x i j * P j)) • q i := by
    rw [smul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [smul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul, ← sub_smul]
    congr 1
    simp only [hKdef]
    ring
  have e4 : ∑ j ∈ range (M + 1), ∑ i ∈ range j,
        ((K j - K (j + 1)) * ((a (i + 1) - a i) * x i j)) • q i +
      ∑ j ∈ range (M + 1), ∑ i ∈ range j,
        ((a (i + 1) - a i) * (K j - K (j + 1)) * (1 - x i j)) • q i =
      ∑ j ∈ range (M + 1), ∑ i ∈ range j, ((a (i + 1) - a i) * (K j - K (j + 1))) • q i := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← add_smul]
    congr 1
    ring
  have hT3 : ∑ i ∈ range (M + 1),
        (p * (((1 + a i) * F i - (1 + a (i + 1)) * F (i + 1)) - (F i - F (i + 1))) * P i) • q i =
      p • ∑ i ∈ range (M + 1),
        ((((1 + a i) * F i - (1 + a (i + 1)) * F (i + 1)) - (F i - F (i + 1))) * P i) • q i := by
    rw [smul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul, mul_assoc]
  have hV : θ • (∑ i ∈ range M, (t i - t (i + 1)) • q i + t M • q M) =
      ∑ i ∈ range (M + 1), (θ * (t i - t (i + 1))) • q i + (θ * t (M + 1)) • q M := by
    rw [sum_range_succ, smul_add, smul_sum]
    simp only [smul_smul]
    module
  have lin := lin_coeff (θ := θ) (p := p) (t := t) q hK hKM hFM
  rw [e5, e1, e2, e3, hT3, hV]
  linear_combination (norm := module) lin + e4

/-- `S = ∑ tₖ m*ₖ` as `U_M t̄` with `t̄ = ∑_{i<M} γᵢ x_{iM} + t_M`. -/
theorem tbar_eq {M : ℕ} {t mm : ℕ → ℝ} (hm : ∀ k ≤ M, 0 < mm k) :
    (∑ k ∈ range (M + 1), t k * mm k) / cumMass mm M =
      ∑ i ∈ range M, (t i - t (i + 1)) * massRatio mm i M + t M := by
  have hab := abel_sum (E := ℝ) t mm M
  have hcm : ∀ k, ∑ l ∈ range (k + 1), mm l = cumMass mm k := fun _ ↦ rfl
  simp only [smul_eq_mul, hcm] at hab
  have hU : 0 < cumMass mm M := cumMass_pos hm
  rw [div_eq_iff hU.ne', add_mul, sum_mul, hab]
  have hterm : ∀ k ∈ range M, (t (k + 1) - t k) * cumMass mm k =
      -((t k - t (k + 1)) * massRatio mm k M * cumMass mm M) := fun k _ ↦ by
    unfold massRatio
    field_simp
    ring
  rw [sum_congr rfl hterm, sum_neg_distrib]
  ring

/-- `∇S/S = t̄⁻¹ (∑_{i<M} γᵢ x_{iM} qᵢ + t_M q_M)` with `∇S = ∑ tₖ Gₖ`, `Uᵢ qᵢ = ∑_{k ≤ i} Gₖ`
(summation by parts). -/
theorem grad_total_eq {E : Type*} [AddCommGroup E] [Module ℝ E] {M : ℕ} {t mm : ℕ → ℝ}
    (G q : ℕ → E) (hm : ∀ k ≤ M, 0 < mm k)
    (hq : ∀ i ≤ M, cumMass mm i • q i = ∑ k ∈ range (i + 1), G k) :
    (∑ k ∈ range (M + 1), t k * mm k)⁻¹ • ∑ k ∈ range (M + 1), t k • G k =
      (∑ i ∈ range M, (t i - t (i + 1)) * massRatio mm i M + t M)⁻¹ •
        (∑ i ∈ range M, ((t i - t (i + 1)) * massRatio mm i M) • q i + t M • q M) := by
  have hU : 0 < cumMass mm M := cumMass_pos hm
  have hS : ∑ k ∈ range (M + 1), t k * mm k =
      cumMass mm M * (∑ i ∈ range M, (t i - t (i + 1)) * massRatio mm i M + t M) := by
    rw [← tbar_eq hm]
    field_simp
  have key : (cumMass mm M)⁻¹ • ∑ k ∈ range (M + 1), t k • G k =
      ∑ i ∈ range M, ((t i - t (i + 1)) * massRatio mm i M) • q i + t M • q M := by
    rw [abel_sum, ← hq M le_rfl, smul_sub, smul_sum, sub_eq_add_neg, ← sum_neg_distrib, add_comm]
    congr 1
    · refine sum_congr rfl fun k hk ↦ ?_
      have hk' : k < M := mem_range.1 hk
      rw [← hq k hk'.le, smul_smul, smul_smul, ← neg_smul]
      congr 1
      unfold massRatio
      field_simp
      ring
    · rw [smul_comm (cumMass mm M)⁻¹ (t M), smul_smul (cumMass mm M)⁻¹,
        inv_mul_cancel₀ hU.ne', one_smul]
  rw [hS, mul_inv, mul_comm (cumMass mm M)⁻¹, ← smul_smul, key]

/-- `W° = ∇S/S − h = t̄⁻¹ (∑_{i<M} γᵢ x_{iM} Wᵢ + t_M W_M)`, `Wᵢ = qᵢ − h` (compare (A.9)). -/
theorem wo_eq {E : Type*} [AddCommGroup E] [Module ℝ E] {M : ℕ} {t mm : ℕ → ℝ}
    (G q : ℕ → E) (h : E) (hm : ∀ k ≤ M, 0 < mm k) (ht : ∀ k ≤ M, 0 < t k)
    (hq : ∀ i ≤ M, cumMass mm i • q i = ∑ k ∈ range (i + 1), G k) :
    (∑ k ∈ range (M + 1), t k * mm k)⁻¹ • ∑ k ∈ range (M + 1), t k • G k - h =
      (∑ i ∈ range M, (t i - t (i + 1)) * massRatio mm i M + t M)⁻¹ •
        (∑ i ∈ range M, ((t i - t (i + 1)) * massRatio mm i M) • (q i - h) +
          t M • (q M - h)) := by
  rw [grad_total_eq G q hm hq]
  set tb := ∑ i ∈ range M, (t i - t (i + 1)) * massRatio mm i M + t M with htb
  have hpos : 0 < tb := by
    rw [htb, ← tbar_eq hm]
    exact div_pos (sum_pos (fun k hk ↦ mul_pos (ht k (by simp at hk; omega))
      (hm k (by simp at hk; omega))) nonempty_range_add_one) (cumMass_pos hm)
  have hsplit : ∑ i ∈ range M, ((t i - t (i + 1)) * massRatio mm i M) • (q i - h) =
      ∑ i ∈ range M, ((t i - t (i + 1)) * massRatio mm i M) • q i -
        (∑ i ∈ range M, (t i - t (i + 1)) * massRatio mm i M) • h := by
    rw [sum_smul, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ ↦ smul_sub _ _ _
  rw [hsplit]
  have hinv : tb⁻¹ * (∑ i ∈ range M, (t i - t (i + 1)) * massRatio mm i M + t M) = 1 := by
    rw [← htb]; exact inv_mul_cancel₀ hpos.ne'
  linear_combination (norm := module) hinv • h

/-- The first two terms of `L`: with `t₀ = 1` and `t̄ = ∑_{i<M} γᵢ x_{iM} + t_M`,
`θt_M(1 − 1/t̄)W_M + θ ∑_{i<M} γᵢ(1 − x_{iM}/t̄)Wᵢ = θ ∑ γᵢ qᵢ − θ t̄⁻¹ ∑ γᵢ x_{iM} qᵢ`
(the `h`-terms cancel). -/
theorem first_terms_eq {E : Type*} [AddCommGroup E] [Module ℝ E] {M : ℕ} {θ : ℝ}
    {t : ℕ → ℝ} (x : ℕ → ℕ → ℝ) (q : ℕ → E) (h : E) (ht0 : t 0 = 1)
    (hpos : ∑ i ∈ range M, (t i - t (i + 1)) * x i M + t M ≠ 0) :
    (θ * t M * (1 - 1 / (∑ i ∈ range M, (t i - t (i + 1)) * x i M + t M))) • (q M - h) +
        ∑ i ∈ range M, (θ * (t i - t (i + 1)) *
          (1 - x i M / (∑ i ∈ range M, (t i - t (i + 1)) * x i M + t M))) • (q i - h) =
      θ • (∑ i ∈ range M, (t i - t (i + 1)) • q i + t M • q M) -
        θ • ((∑ i ∈ range M, (t i - t (i + 1)) * x i M + t M)⁻¹ •
          (∑ i ∈ range M, ((t i - t (i + 1)) * x i M) • q i + t M • q M)) := by
  set tb := ∑ i ∈ range M, (t i - t (i + 1)) * x i M + t M with htb
  have hγ : ∑ i ∈ range M, (t i - t (i + 1)) = 1 - t M := by
    rw [sum_range_sub', ht0]
  have hsum : ∑ i ∈ range M, (θ * (t i - t (i + 1)) * (1 - x i M / tb)) • (q i - h) =
      θ • ∑ i ∈ range M, (t i - t (i + 1)) • q i -
        (θ * tb⁻¹) • ∑ i ∈ range M, ((t i - t (i + 1)) * x i M) • q i -
        (θ * ∑ i ∈ range M, (t i - t (i + 1)) -
          θ * tb⁻¹ * ∑ i ∈ range M, (t i - t (i + 1)) * x i M) • h := by
    have hterm : ∀ i ∈ range M, (θ * (t i - t (i + 1)) * (1 - x i M / tb)) • (q i - h) =
        θ • ((t i - t (i + 1)) • q i) - (θ * tb⁻¹) • (((t i - t (i + 1)) * x i M) • q i) -
          (θ * (t i - t (i + 1)) - θ * tb⁻¹ * ((t i - t (i + 1)) * x i M)) • h :=
      fun i _ ↦ by rw [div_eq_mul_inv]; module
    rw [sum_congr rfl hterm, sum_sub_distrib, sum_sub_distrib, ← smul_sum, ← smul_sum,
      ← sum_smul, sum_sub_distrib, ← mul_sum, ← mul_sum]
  have hx : ∑ i ∈ range M, (t i - t (i + 1)) * x i M = tb - t M := by rw [htb]; ring
  rw [hsum, hγ, hx]
  have hinv : tb⁻¹ * tb = 1 := inv_mul_cancel₀ hpos
  rw [one_div]
  linear_combination (norm := module) hinv • (θ • h)

/-- Summation by parts of `∑_{j ≤ i} aⱼ Gⱼ` (joint paper (A.5)): it is `Uᵢ Aᵢ`,
`Aᵢ = aᵢ qᵢ − ∑_{k<i} Δₖ x_{ki} qₖ`, when `Uₖ qₖ = ∑_{l ≤ k} G_l`. -/
theorem sum_smul_eq_cumMass_smul {E : Type*} [AddCommGroup E] [Module ℝ E] {M : ℕ}
    {a mm : ℕ → ℝ} (G q : ℕ → E) (hm : ∀ k ≤ M, 0 < mm k)
    (hq : ∀ i ≤ M, cumMass mm i • q i = ∑ k ∈ range (i + 1), G k) {i : ℕ} (hi : i ≤ M) :
    ∑ j ∈ range (i + 1), a j • G j = cumMass mm i •
      (a i • q i - ∑ k ∈ range i, ((a (k + 1) - a k) * massRatio mm k i) • q k) := by
  have hU : 0 < cumMass mm i := cumMass_pos fun j hj ↦ hm j (by omega)
  rw [abel_sum, ← hq i hi, smul_sub, smul_comm (cumMass mm i) (a i), smul_sum]
  congr 1
  refine sum_congr rfl fun k hk ↦ ?_
  have hk' : k < i := mem_range.1 hk
  rw [← hq k (by omega), smul_smul, smul_smul]
  congr 1
  unfold massRatio
  field_simp

/-- **Algebraic core of the dissipation identity**, with `q` given through `Uᵢ qᵢ = ∑_{k ≤ i} Gₖ`.
-/
theorem identity33_q {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : ℕ} {θ p : ℝ} {lam t F Fd mm : ℕ → ℝ} (G q : ℕ → E) (h : E)
    (hm : ∀ k ≤ M, 0 < mm k) (hlam : ∀ k ≤ M, 0 < lam k) (hlam0 : lam 0 = 1)
    (ht : ∀ k ≤ M, 0 < t k) (ht0 : t 0 = 1)
    (hF0 : F 0 = θ) (hFM : F (M + 1) = 0) (hFdM : Fd (M + 1) = 0)
    (h32 : ∀ i ≤ M, (lam i)⁻¹ * (Fd i + p * (1 - lam i) * F i) =
      (1 + (lam i)⁻¹) * F i - θ * t i)
    (hq : ∀ i ≤ M, cumMass mm i • q i = ∑ k ∈ range (i + 1), G k) :
    ∑ i ∈ range (M + 1), ∑ j ∈ range (i + 1), (lam j)⁻¹ * inner ℝ (G j)
        ((cumMass mm i)⁻¹ • ((F i - F (i + 1)) • q i - (Fd i - Fd (i + 1)) • h
          - (p * (F i - F (i + 1)) * ((1 - lam j) - meanTau lam mm i)) • h)) -
      θ * inner ℝ h ((∑ k ∈ range (M + 1), t k * mm k)⁻¹ •
          ∑ k ∈ range (M + 1), t k • G k - h) =
    ALG4.qForm M (fun i ↦ (1 + (lam i)⁻¹) * F i - (1 + (lam (i + 1))⁻¹) * F (i + 1))
        (fun i ↦ (lam (i + 1))⁻¹ - (lam i)⁻¹) (fun j ↦ F j - F (j + 1)) (massRatio mm) q
        (fun i ↦ q i - h) +
      inner ℝ h (ALG4.vecL M θ p (t M)
        ((∑ k ∈ range (M + 1), t k * mm k) / cumMass mm M)
        (fun i ↦ t i - t (i + 1))
        (fun i ↦ (1 + (lam i)⁻¹) * F i - (1 + (lam (i + 1))⁻¹) * F (i + 1))
        (fun j ↦ F j - F (j + 1)) (fun j ↦ Fd j - Fd (j + 1))
        (fun i ↦ (lam (i + 1))⁻¹ - (lam i)⁻¹) (meanTau lam mm) (massRatio mm) q
        (fun i ↦ q i - h)) := by
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ, ∀ j, a j = (lam j)⁻¹ := ⟨_, fun _ ↦ rfl⟩
  simp only [← ha]
  have ha1 : ∀ j ≤ M, a j * lam j = 1 := fun j hj ↦ by
    rw [ha]; exact inv_mul_cancel₀ (hlam j hj).ne'
  have ha0 : a 0 = 1 := by rw [ha, hlam0, inv_one]
  have h32' : ∀ i ≤ M, a i * (Fd i + p * F i) = (1 + a i) * F i + p * F i - θ * t i :=
    fun i hi ↦ by
      have e := h32 i hi
      rw [← ha] at e
      linear_combination e + p * F i * ha1 i hi
  obtain ⟨A, hA⟩ : ∃ A : ℕ → E, ∀ j,
      A j = a j • q j - ∑ i ∈ range j, ((a (i + 1) - a i) * massRatio mm i j) • q i :=
    ⟨_, fun _ ↦ rfl⟩
  set P := meanTau lam mm with hP
  -- one term of the outer sum
  have hterm : ∀ i ∈ range (M + 1), ∑ j ∈ range (i + 1), a j * inner ℝ (G j)
        ((cumMass mm i)⁻¹ • ((F i - F (i + 1)) • q i - (Fd i - Fd (i + 1)) • h
          - (p * (F i - F (i + 1)) * ((1 - lam j) - P i)) • h)) =
      (F i - F (i + 1)) * inner ℝ (A i) (q i) +
        inner ℝ h ((-(Fd i - Fd (i + 1)) + p * (F i - F (i + 1)) * P i) • A i -
          (p * (F i - F (i + 1))) • (A i - q i)) := by
    intro i hi
    have hi' : i ≤ M := by simp at hi; omega
    have hU : 0 < cumMass mm i := cumMass_pos fun j hj ↦ hm j (by omega)
    set c := cumMass mm i with hc
    set X : E := (F i - F (i + 1)) • q i - (Fd i - Fd (i + 1)) • h +
      (p * (F i - F (i + 1)) * P i) • h with hX
    have hj : ∀ j ∈ range (i + 1), a j * inner ℝ (G j)
        (c⁻¹ • ((F i - F (i + 1)) • q i - (Fd i - Fd (i + 1)) • h
          - (p * (F i - F (i + 1)) * ((1 - lam j) - P i)) • h)) =
        inner ℝ (a j • G j) (c⁻¹ • X) -
          (c⁻¹ * (p * (F i - F (i + 1)))) * inner ℝ ((a j - 1) • G j) h := by
      intro j hj
      have e := ha1 j (by simp at hj; omega)
      simp only [hX, real_inner_smul_left, real_inner_smul_right, inner_sub_right,
        inner_add_right]
      linear_combination (c⁻¹ * (p * (F i - F (i + 1))) * inner ℝ (G j) h) * e
    have hsub : ∑ j ∈ range (i + 1), (a j - 1) • G j = c • A i - c • q i := by
      simp only [sub_smul, one_smul, sum_sub_distrib]
      rw [hA i, sum_smul_eq_cumMass_smul G q hm hq hi', hq i hi']
    rw [sum_congr rfl hj, sum_sub_distrib, ← sum_inner, ← mul_sum, ← sum_inner, hsub,
      sum_smul_eq_cumMass_smul G q hm hq hi', ← hA i]
    simp only [hX, real_inner_smul_left, real_inner_smul_right, inner_sub_right,
      inner_add_right, real_inner_comm h]
    field_simp
    ring
  -- `⟪Aⱼ, qⱼ⟫`
  have hAq : ∀ j, inner ℝ (A j) (q j) = a j * ‖q j‖ ^ 2 -
      ∑ i ∈ range j, ((a (i + 1) - a i) * massRatio mm i j) * inner ℝ (q i) (q j) := by
    intro j
    rw [hA, inner_sub_left, sum_inner, real_inner_smul_left, real_inner_self_eq_norm_sq]
    simp only [real_inner_smul_left]
  -- the quadratic part
  have quad : 2 * ∑ j ∈ range (M + 1), (F j - F (j + 1)) * inner ℝ (A j) (q j) =
      2 * ALG4.qForm M (fun i ↦ (1 + a i) * F i - (1 + a (i + 1)) * F (i + 1))
        (fun i ↦ a (i + 1) - a i) (fun j ↦ F j - F (j + 1)) (massRatio mm) q
        (fun i ↦ q i - h) -
      ∑ i ∈ range (M + 1), ((1 + a i) * F i - (1 + a (i + 1)) * F (i + 1)) * ‖q i - h‖ ^ 2 +
      ∑ i ∈ range (M + 1), ((1 + a i) * F i - (1 + a (i + 1)) * F (i + 1)) * ‖q i‖ ^ 2 := by
    have hs := quad_scalar (M := M) (a := a) (F := F) ha0 hFM (fun i ↦ ‖q i‖ ^ 2)
    have hpair : ∀ i j, massRatio mm i j * ‖q i - q j‖ ^ 2 +
        (1 - massRatio mm i j) * (‖q i‖ ^ 2 + ‖q j‖ ^ 2) =
        (‖q i‖ ^ 2 + ‖q j‖ ^ 2) - 2 * (massRatio mm i j * inner ℝ (q i) (q j)) := by
      intro i j; rw [norm_sub_sq_real]; ring
    have h1 : ∑ j ∈ range (M + 1), (F j - F (j + 1)) * inner ℝ (A j) (q j) =
        ∑ j ∈ range (M + 1), (F j - F (j + 1)) * a j * ‖q j‖ ^ 2 -
          ∑ j ∈ range (M + 1), ∑ i ∈ range j, (a (i + 1) - a i) * (F j - F (j + 1)) *
            (massRatio mm i j * inner ℝ (q i) (q j)) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [hAq, mul_sub, mul_sum]
      congr 1
      · ring
      · exact sum_congr rfl fun i _ ↦ by ring
    have h2 : ∑ j ∈ range (M + 1), ∑ i ∈ range j, (a (i + 1) - a i) * (F j - F (j + 1)) *
        ((‖q i‖ ^ 2 + ‖q j‖ ^ 2) - 2 * (massRatio mm i j * inner ℝ (q i) (q j))) =
        ∑ j ∈ range (M + 1), ∑ i ∈ range j, (a (i + 1) - a i) * (F j - F (j + 1)) *
            (‖q i‖ ^ 2 + ‖q j‖ ^ 2) -
          2 * ∑ j ∈ range (M + 1), ∑ i ∈ range j, (a (i + 1) - a i) * (F j - F (j + 1)) *
            (massRatio mm i j * inner ℝ (q i) (q j)) := by
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ ↦ by ring
    simp only [ALG4.qForm, hpair, h2]
    rw [h1]
    linarith
  -- `∑ Dᵢ = 2θ` and the `D`-terms
  have hD : ∑ i ∈ range (M + 1), ((1 + a i) * F i - (1 + a (i + 1)) * F (i + 1)) = 2 * θ :=
    sum_coeff_D ha0 hF0 hFM
  have hDlin : ∑ i ∈ range (M + 1), ((1 + a i) * F i - (1 + a (i + 1)) * F (i + 1)) *
        ‖q i‖ ^ 2 -
      ∑ i ∈ range (M + 1), ((1 + a i) * F i - (1 + a (i + 1)) * F (i + 1)) * ‖q i - h‖ ^ 2 =
      2 * inner ℝ h (∑ i ∈ range (M + 1),
        ((1 + a i) * F i - (1 + a (i + 1)) * F (i + 1)) • q i) - 2 * θ * ‖h‖ ^ 2 := by
    rw [← sum_sub_distrib, inner_sum, mul_sum, ← hD, sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm h]
    ring
  -- the linear part
  have htb : (∑ k ∈ range (M + 1), t k * mm k) / cumMass mm M =
      ∑ i ∈ range M, (t i - t (i + 1)) * massRatio mm i M + t M := tbar_eq hm
  have htbpos : ∑ i ∈ range M, (t i - t (i + 1)) * massRatio mm i M + t M ≠ 0 := by
    rw [← htb]
    exact (div_pos (sum_pos (fun k hk ↦ mul_pos (ht k (by simp at hk; omega))
      (hm k (by simp at hk; omega))) nonempty_range_add_one) (cumMass_pos hm)).ne'
  have lin := lin_part (θ := θ) (p := p) (t := t) (P := P) (massRatio mm) q A hA h32' hFM hFdM
  have hvec : ∑ j ∈ range (M + 1), ((-(Fd j - Fd (j + 1)) + p * (F j - F (j + 1)) * P j) • A j -
        (p * (F j - F (j + 1))) • (A j - q j)) +
      ∑ j ∈ range (M + 1), ((1 + a j) * F j - (1 + a (j + 1)) * F (j + 1)) • q j -
      θ • ((∑ k ∈ range (M + 1), t k * mm k)⁻¹ • ∑ k ∈ range (M + 1), t k • G k) =
      ALG4.vecL M θ p (t M) ((∑ k ∈ range (M + 1), t k * mm k) / cumMass mm M)
        (fun i ↦ t i - t (i + 1))
        (fun i ↦ (1 + a i) * F i - (1 + a (i + 1)) * F (i + 1))
        (fun j ↦ F j - F (j + 1)) (fun j ↦ Fd j - Fd (j + 1))
        (fun i ↦ a (i + 1) - a i) P (massRatio mm) q (fun i ↦ q i - h) := by
    simp only [ALG4.vecL]
    rw [htb, first_terms_eq (massRatio mm) q h ht0 htbpos, lin, grad_total_eq G q hm hq]
    abel
  rw [sum_congr rfl hterm, sum_add_distrib, ← inner_sum, ← hvec]
  simp only [inner_sub_right, inner_add_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  linear_combination (quad + hDlin) / 2

/-- **Algebraic core of the dissipation identity** (joint paper (3.2.1)), in the vectors
`Gⱼ = wⱼ ∇uⱼ` and `h = ∇ log θ`: the diffusion integrand of `−ℰ'/d` after one integration by
parts, `−∑_{i}∑_{j ≤ i} aⱼ ∇(fᵢwⱼ/Uᵢ) · ∇uⱼ` with `∇(fᵢwⱼ/Uᵢ) = (wⱼ/Uᵢ)[ḟᵢh − fᵢqᵢ +
pfᵢ(τⱼ − Pᵢ)h]`, minus `θ h · W°`, equals `Q + h · L`. Here `aⱼ = 1/λⱼ`, `τⱼ = 1 − λⱼ`,
`Fd = Ḟ`, `t̄ = S/U_M`, and (3.1.4a)–(3.1.5) is the hypothesis `h32`. -/
theorem identity33_pointwise {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : ℕ} {θ p : ℝ} {lam t F Fd mm : ℕ → ℝ} (G : ℕ → E) (h : E)
    (hm : ∀ k ≤ M, 0 < mm k) (hlam : ∀ k ≤ M, 0 < lam k) (hlam0 : lam 0 = 1)
    (ht : ∀ k ≤ M, 0 < t k) (ht0 : t 0 = 1)
    (hF0 : F 0 = θ) (_hFd0 : Fd 0 = θ) (hFM : F (M + 1) = 0) (hFdM : Fd (M + 1) = 0)
    (h32 : ∀ i ≤ M, (lam i)⁻¹ * (Fd i + p * (1 - lam i) * F i) =
      (1 + (lam i)⁻¹) * F i - θ * t i) :
    ∑ i ∈ range (M + 1), ∑ j ∈ range (i + 1), (lam j)⁻¹ * inner ℝ (G j)
        ((cumMass mm i)⁻¹ • ((F i - F (i + 1)) • ((cumMass mm i)⁻¹ • ∑ k ∈ range (i + 1), G k)
          - (Fd i - Fd (i + 1)) • h
          - (p * (F i - F (i + 1)) * ((1 - lam j) - meanTau lam mm i)) • h)) -
      θ * inner ℝ h ((∑ k ∈ range (M + 1), t k * mm k)⁻¹ •
          ∑ k ∈ range (M + 1), t k • G k - h) =
    ALG4.qForm M (fun i ↦ (1 + (lam i)⁻¹) * F i - (1 + (lam (i + 1))⁻¹) * F (i + 1))
        (fun i ↦ (lam (i + 1))⁻¹ - (lam i)⁻¹) (fun j ↦ F j - F (j + 1)) (massRatio mm)
        (fun i ↦ (cumMass mm i)⁻¹ • ∑ k ∈ range (i + 1), G k)
        (fun i ↦ (cumMass mm i)⁻¹ • ∑ k ∈ range (i + 1), G k - h) +
      inner ℝ h (ALG4.vecL M θ p (t M)
        ((∑ k ∈ range (M + 1), t k * mm k) / cumMass mm M)
        (fun i ↦ t i - t (i + 1))
        (fun i ↦ (1 + (lam i)⁻¹) * F i - (1 + (lam (i + 1))⁻¹) * F (i + 1))
        (fun j ↦ F j - F (j + 1)) (fun j ↦ Fd j - Fd (j + 1))
        (fun i ↦ (lam (i + 1))⁻¹ - (lam i)⁻¹) (meanTau lam mm) (massRatio mm)
        (fun i ↦ (cumMass mm i)⁻¹ • ∑ k ∈ range (i + 1), G k)
        (fun i ↦ (cumMass mm i)⁻¹ • ∑ k ∈ range (i + 1), G k - h)) :=
  identity33_q G (fun i ↦ (cumMass mm i)⁻¹ • ∑ k ∈ range (i + 1), G k) h hm hlam hlam0 ht ht0
    hF0 hFM hFdM h32 fun i hi ↦ by
      rw [smul_smul, mul_inv_cancel₀ (cumMass_pos fun j hj ↦ hm j (by omega)).ne', one_smul]

end Dockery.Internal.KEY
