/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Parabolic Hölder bounds on sets of space-time points

For `p = (t, x)`, `q = (s, y)` let `ω_α(p, q) = ‖x − y‖^α + |t − s|^{α/2}`.
`IsOmegaHolder α S g`: `g` is bounded on `S` and `|g p − g q| ≤ K ω_α(p, q)` on `S`. The class
is closed under sums, products, finite sums (`IsOmegaHolder.add`, `.mul`, `.sum`, ...), contains
spatially `α`-Hölder functions (`of_space`) and functions that are Lipschitz in `x` and
`1/2`-Hölder in `t` on bounded sets (`of_lip_sqrt`). It is the bookkeeping for the source term
`(m − S) uᵢ` of (1.1) in the regularity argument.

## References

* O. A. Ladyženskaja, V. A. Solonnikov and N. N. Ural'ceva, *Linear and Quasi-linear Equations of
  Parabolic Type*, AMS, 1968, Ch. I, §1 (the spaces `H^{α, α/2}`).
* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §1, system (1.1).
-/

public section

namespace Dockery.Internal.A2

open Set

variable {n : ℕ}

/-- `𝔼` is `EuclideanSpace ℝ (Fin n)` for the ambient `n`. -/
local macro "𝔼" : term => `(EuclideanSpace ℝ (Fin $(Lean.mkIdent `n)))

/-- The parabolic Hölder modulus `‖x − y‖^α + |t − s|^{α/2}`. -/
@[expose] noncomputable def omega (α : ℝ) (p q : ℝ × 𝔼) : ℝ :=
  ‖p.2 - q.2‖ ^ α + |p.1 - q.1| ^ (α / 2)

theorem omega_nonneg (α : ℝ) (p q : ℝ × 𝔼) : 0 ≤ omega α p q := by
  unfold omega; positivity

/-- Bounded and `ω_α`-Hölder on `S`. -/
@[expose] def IsOmegaHolder (α : ℝ) (S : Set (ℝ × 𝔼)) (g : ℝ × 𝔼 → ℝ) : Prop :=
  (∃ B, ∀ p ∈ S, |g p| ≤ B) ∧ ∃ K, 0 ≤ K ∧ ∀ p ∈ S, ∀ q ∈ S, |g p - g q| ≤ K * omega α p q

namespace IsOmegaHolder

variable {α : ℝ} {S : Set (ℝ × 𝔼)} {g h : ℝ × 𝔼 → ℝ}

theorem const (α : ℝ) (S : Set (ℝ × 𝔼)) (c : ℝ) : IsOmegaHolder α S (fun _ ↦ c) :=
  ⟨⟨|c|, fun _ _ ↦ le_rfl⟩, 0, le_rfl, fun p _ q _ ↦ by
    simp only [sub_self, abs_zero, zero_mul, le_refl]⟩

theorem add (hg : IsOmegaHolder α S g) (hh : IsOmegaHolder α S h) :
    IsOmegaHolder α S (fun p ↦ g p + h p) := by
  obtain ⟨⟨B₁, hB₁⟩, K₁, hK₁, h₁⟩ := hg
  obtain ⟨⟨B₂, hB₂⟩, K₂, hK₂, h₂⟩ := hh
  refine ⟨⟨B₁ + B₂, fun p hp ↦ (abs_add_le _ _).trans (add_le_add (hB₁ p hp) (hB₂ p hp))⟩,
    K₁ + K₂, by positivity, fun p hp q hq ↦ ?_⟩
  have e : g p + h p - (g q + h q) = (g p - g q) + (h p - h q) := by ring
  rw [e, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h₁ p hp q hq) (h₂ p hp q hq))

theorem neg (hg : IsOmegaHolder α S g) : IsOmegaHolder α S (fun p ↦ -g p) := by
  obtain ⟨⟨B, hB⟩, K, hK, h₁⟩ := hg
  refine ⟨⟨B, fun p hp ↦ by rw [abs_neg]; exact hB p hp⟩, K, hK, fun p hp q hq ↦ ?_⟩
  rw [show -g p - -g q = -(g p - g q) by ring, abs_neg]
  exact h₁ p hp q hq

theorem sub (hg : IsOmegaHolder α S g) (hh : IsOmegaHolder α S h) :
    IsOmegaHolder α S (fun p ↦ g p - h p) := by
  simpa [sub_eq_add_neg] using hg.add hh.neg

theorem mul (hg : IsOmegaHolder α S g) (hh : IsOmegaHolder α S h) :
    IsOmegaHolder α S (fun p ↦ g p * h p) := by
  obtain ⟨⟨B₁, hB₁⟩, K₁, hK₁, h₁⟩ := hg
  obtain ⟨⟨B₂, hB₂⟩, K₂, hK₂, h₂⟩ := hh
  set B₁' := max B₁ 0
  set B₂' := max B₂ 0
  refine ⟨⟨B₁' * B₂', fun p hp ↦ ?_⟩, B₁' * K₂ + B₂' * K₁, by positivity, fun p hp q hq ↦ ?_⟩
  · rw [abs_mul]
    exact mul_le_mul ((hB₁ p hp).trans (le_max_left _ _)) ((hB₂ p hp).trans (le_max_left _ _))
      (abs_nonneg _) (le_max_right _ _)
  · have e : g p * h p - g q * h q = g p * (h p - h q) + h q * (g p - g q) := by ring
    rw [e]
    have hω := omega_nonneg α p q
    have k1 : |g p * (h p - h q)| ≤ B₁' * (K₂ * omega α p q) := by
      rw [abs_mul]
      exact mul_le_mul ((hB₁ p hp).trans (le_max_left _ _)) (h₂ p hp q hq) (abs_nonneg _)
        (le_max_right _ _)
    have k2 : |h q * (g p - g q)| ≤ B₂' * (K₁ * omega α p q) := by
      rw [abs_mul]
      exact mul_le_mul ((hB₂ q hq).trans (le_max_left _ _)) (h₁ p hp q hq) (abs_nonneg _)
        (le_max_right _ _)
    calc _ ≤ |g p * (h p - h q)| + |h q * (g p - g q)| := abs_add_le _ _
      _ ≤ _ := by nlinarith

theorem sum {ι : Type*} (s : Finset ι) {g : ι → ℝ × 𝔼 → ℝ}
    (hg : ∀ i ∈ s, IsOmegaHolder α S (g i)) : IsOmegaHolder α S (fun p ↦ ∑ i ∈ s, g i p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const α S 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

theorem mono {T : Set (ℝ × 𝔼)} (hg : IsOmegaHolder α S g) (hT : T ⊆ S) : IsOmegaHolder α T g :=
  ⟨⟨hg.1.choose, fun p hp ↦ hg.1.choose_spec p (hT hp)⟩, hg.2.choose, hg.2.choose_spec.1,
    fun p hp q hq ↦ hg.2.choose_spec.2 p (hT hp) q (hT hq)⟩

end IsOmegaHolder

/-- `r^γ ≤ D^{γ − β} r^β` for `0 ≤ r ≤ D`, `0 ≤ β ≤ γ`. -/
theorem rpow_le_rpow_mul {r D β γ : ℝ} (hr : 0 ≤ r) (hrD : r ≤ D) (hβ : 0 ≤ β) (hβγ : β ≤ γ) :
    r ^ γ ≤ D ^ (γ - β) * r ^ β := by
  rcases eq_or_lt_of_le hr with h0 | hpos
  · subst h0
    rcases eq_or_lt_of_le hβ with hb | hb
    · subst hb
      rw [Real.rpow_zero, mul_one]
      rcases eq_or_lt_of_le hβγ with hg | hg
      · subst hg; rw [Real.rpow_zero, sub_zero, Real.rpow_zero]
      · rw [Real.zero_rpow hg.ne']; positivity
    · rw [Real.zero_rpow (hb.trans_le hβγ).ne', Real.zero_rpow hb.ne', mul_zero]
  · have e : r ^ γ = r ^ (γ - β) * r ^ β := by
      rw [← Real.rpow_add hpos]; ring_nf
    rw [e]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hr hrD (by linarith)) (by positivity)

/-- A spatially `α`-Hölder bounded function is `ω_α`-Hölder. -/
theorem IsOmegaHolder.of_space {α : ℝ} {S : Set (ℝ × 𝔼)} {m : 𝔼 → ℝ} {B K : ℝ} (hK : 0 ≤ K)
    (hB : ∀ p ∈ S, |m p.2| ≤ B)
    (hm : ∀ p ∈ S, ∀ q ∈ S, |m p.2 - m q.2| ≤ K * ‖p.2 - q.2‖ ^ α) :
    IsOmegaHolder α S (fun p ↦ m p.2) := by
  refine ⟨⟨B, hB⟩, K, hK, fun p hp q hq ↦ (hm p hp q hq).trans ?_⟩
  unfold omega
  have : 0 ≤ |p.1 - q.1| ^ (α / 2) := by positivity
  nlinarith

/-- Lipschitz in `x` and `1/2`-Hölder in `t` on a bounded set gives `ω_α`-Hölder, `0 < α ≤ 1`. -/
theorem IsOmegaHolder.of_lip_sqrt {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {S : Set (ℝ × 𝔼)}
    {g : ℝ × 𝔼 → ℝ} {B L K D T : ℝ} (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hB : ∀ p ∈ S, |g p| ≤ B)
    (hD : ∀ p ∈ S, ∀ q ∈ S, ‖p.2 - q.2‖ ≤ D) (hT : ∀ p ∈ S, ∀ q ∈ S, |p.1 - q.1| ≤ T)
    (hg : ∀ p ∈ S, ∀ q ∈ S, |g p - g q| ≤ L * ‖p.2 - q.2‖ + K * √|p.1 - q.1|) :
    IsOmegaHolder α S g := by
  refine ⟨⟨B, hB⟩, L * max D 0 ^ (1 - α) + K * max T 0 ^ ((1 - α) / 2), by positivity,
    fun p hp q hq ↦ (hg p hp q hq).trans ?_⟩
  have h1 : ‖p.2 - q.2‖ ≤ max D 0 ^ (1 - α) * ‖p.2 - q.2‖ ^ α := by
    have := rpow_le_rpow_mul (norm_nonneg (p.2 - q.2)) ((hD p hp q hq).trans (le_max_left D 0))
      hα0.le hα1
    simpa using this
  have h2 : √|p.1 - q.1| ≤ max T 0 ^ ((1 - α) / 2) * |p.1 - q.1| ^ (α / 2) := by
    have := rpow_le_rpow_mul (abs_nonneg (p.1 - q.1)) ((hT p hp q hq).trans (le_max_left T 0))
      (β := α / 2) (γ := 1 / 2) (by positivity) (by linarith)
    rw [Real.sqrt_eq_rpow]
    convert this using 3; ring
  unfold omega
  have e1 := mul_le_mul_of_nonneg_left h1 hL
  have e2 := mul_le_mul_of_nonneg_left h2 hK
  have : 0 ≤ ‖p.2 - q.2‖ ^ α := by positivity
  have : 0 ≤ |p.1 - q.1| ^ (α / 2) := by positivity
  have : 0 ≤ L * max D 0 ^ (1 - α) := by positivity
  have : 0 ≤ K * max T 0 ^ ((1 - α) / 2) := by positivity
  nlinarith

end Dockery.Internal.A2
