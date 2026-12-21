/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.WellPosedness.Compactness.Rep
import PaperLib.Analysis.ParabolicEllipticSchauder.HolderHierarchy

/-!
# Calculus of window Hölder constants

Elementary facts on `IsWinHolder δ Ω g a b H` (physical parabolic `δ`-Hölder bound with constant
`H` on `[a, b] × Ω̄`), used in the absorption argument for uniform window bounds:

* `IsWinHolder.mono`, `IsWinHolder.of_forall_add` (the set of admissible constants is closed);
* `IsWinHolder.glue`: two overlapping unit windows give the window of length `3/2`;
* `isWinHolder_source`: the source `(m − S) uᵢ` has an explicit constant, linear in the
  constants of the `uⱼ`;
* `isWinHolder_of_rep`: from PaperLib's parabolic Hölder norm of a time-rescaled representative.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §1, system (1.1).
-/

public section

namespace Dockery.Internal.A3

open Set Filter Topology TauCeti TauCeti.PDE TauCeti.ParabolicSpaceTime
open scoped NNReal

variable {n : ℕ}

/-- `𝔼` is `EuclideanSpace ℝ (Fin n)` for the ambient `n`. -/
local macro "𝔼" : term => `(EuclideanSpace ℝ (Fin $(Lean.mkIdent `n)))

variable {δ : ℝ} {Ω : Set 𝔼} {g : ℝ → 𝔼 → ℝ} {a b H : ℝ}

theorem IsWinHolder.mono {H' : ℝ} (h : IsWinHolder δ Ω g a b H) (hH : H ≤ H') {a' b' : ℝ}
    (ha : a ≤ a') (hb : b' ≤ b) : IsWinHolder δ Ω g a' b' H' := by
  intro s hs s' hs' x hx y hy
  refine (h s ⟨ha.trans hs.1, hs.2.trans hb⟩ s' ⟨ha.trans hs'.1, hs'.2.trans hb⟩ x hx y hy).trans
    (mul_le_mul_of_nonneg_right hH (by positivity))

/-- Admissible constants form a closed set. -/
theorem IsWinHolder.of_forall_add (h : ∀ η > 0, IsWinHolder δ Ω g a b (H + η)) :
    IsWinHolder δ Ω g a b H := by
  intro s hs s' hs' x hx y hy
  set D := |g s x - g s' y|
  set w := ‖x - y‖ ^ δ + |s - s'| ^ (δ / 2)
  have hw : 0 ≤ w := by positivity
  by_contra hc
  push Not at hc
  have hη : 0 < (D - H * w) / (w + 1) := div_pos (by linarith) (by linarith)
  have h1 := h _ hη s hs s' hs' x hx y hy
  have key : (D - H * w) / (w + 1) * w < D - H * w := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
    nlinarith
  have : (H + (D - H * w) / (w + 1)) * w = H * w + (D - H * w) / (w + 1) * w := by ring
  linarith

/-- **Gluing** `[a, a + 1]` and `[a + 1/2, a + 3/2]`. -/
theorem IsWinHolder.glue (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {M H₁ H₂ : ℝ} (hM0 : 0 ≤ M)
    (hH₁ : 0 ≤ H₁) (hH₂ : 0 ≤ H₂)
    (hM : ∀ s ∈ Icc a (a + 3 / 2), ∀ x ∈ closure Ω, |g s x| ≤ M)
    (h1 : IsWinHolder δ Ω g a (a + 1) H₁) (h2 : IsWinHolder δ Ω g (a + 1 / 2) (a + 3 / 2) H₂) :
    IsWinHolder δ Ω g a (a + 3 / 2) (H₁ + H₂ + 4 * M) := by
  intro s hs s' hs' x hx y hy
  have hw1 : 0 ≤ ‖x - y‖ ^ δ := by positivity
  have hw2 : 0 ≤ |s - s'| ^ (δ / 2) := by positivity
  by_cases hc1 : s ≤ a + 1 ∧ s' ≤ a + 1
  · refine (h1 s ⟨hs.1, hc1.1⟩ s' ⟨hs'.1, hc1.2⟩ x hx y hy).trans ?_
    nlinarith
  by_cases hc2 : a + 1 / 2 ≤ s ∧ a + 1 / 2 ≤ s'
  · refine (h2 s ⟨hc2.1, hs.2⟩ s' ⟨hc2.2, hs'.2⟩ x hx y hy).trans ?_
    nlinarith
  have hfar : 1 / 2 < |s - s'| := by
    by_contra hc
    push Not at hc
    rw [abs_le] at hc
    rcases not_and_or.1 hc1 with h | h <;> push Not at h <;>
      exact hc2 ⟨by linarith, by linarith⟩
  have hpow : 1 / 2 ≤ |s - s'| ^ (δ / 2) := by
    have h1 : (1 / 2 : ℝ) ^ (1 : ℝ) ≤ (1 / 2 : ℝ) ^ (δ / 2) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
    have h2 : (1 / 2 : ℝ) ^ (δ / 2) ≤ |s - s'| ^ (δ / 2) :=
      Real.rpow_le_rpow (by norm_num) hfar.le (by positivity)
    rw [Real.rpow_one] at h1
    linarith
  calc |g s x - g s' y| ≤ |g s x| + |g s' y| := abs_sub _ _
    _ ≤ 2 * M := by linarith [hM s hs x hx, hM s' hs' y hy]
    _ ≤ 4 * M * |s - s'| ^ (δ / 2) := by nlinarith
    _ ≤ (H₁ + H₂ + 4 * M) * (‖x - y‖ ^ δ + |s - s'| ^ (δ / 2)) := by nlinarith

/-- **The source** `(m − S) uᵢ` on a window, with an explicit constant. -/
theorem isWinHolder_source {N : ℕ} {m : 𝔼 → ℝ} {u : Fin N → ℝ → 𝔼 → ℝ} (i : Fin N)
    {Km Mm M : ℝ} (hKm : 0 ≤ Km) (hM : 0 ≤ M) (hH : 0 ≤ H)
    (hmK : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |m x - m y| ≤ Km * ‖x - y‖ ^ δ)
    (hmM : ∀ x ∈ closure Ω, |m x| ≤ Mm)
    (huM : ∀ j, ∀ s ∈ Icc a b, ∀ x ∈ closure Ω, |u j s x| ≤ M)
    (huH : ∀ j, IsWinHolder δ Ω (u j) a b H) :
    IsWinHolder δ Ω (fun s x ↦ (m x - ∑ j, u j s x) * u i s x) a b
      (Km * M + N * H * M + (Mm + N * M) * H) := by
  intro s hs s' hs' x hx y hy
  set w := ‖x - y‖ ^ δ + |s - s'| ^ (δ / 2)
  have hw1 : 0 ≤ ‖x - y‖ ^ δ := by positivity
  have hw2 : 0 ≤ |s - s'| ^ (δ / 2) := by positivity
  have hw : 0 ≤ w := by positivity
  have hMm : 0 ≤ Mm := (abs_nonneg _).trans (hmM x hx)
  have e : (m x - ∑ j, u j s x) * u i s x - (m y - ∑ j, u j s' y) * u i s' y =
      (m x - m y) * u i s x + (∑ j, (u j s' y - u j s x)) * u i s x +
        (m y - ∑ j, u j s' y) * (u i s x - u i s' y) := by
    rw [Finset.sum_sub_distrib]; ring
  have hS : |∑ j, (u j s' y - u j s x)| ≤ N * H * w := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j, |u j s' y - u j s x| ≤ ∑ _j : Fin N, H * w := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have := huH j s' hs' s hs y hy x hx
          rwa [norm_sub_rev, abs_sub_comm s' s] at this
      _ = N * H * w := by simp; ring
  have hS2 : |m y - ∑ j, u j s' y| ≤ Mm + N * M := by
    refine (abs_sub _ _).trans (add_le_add (hmM y hy) ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j, |u j s' y| ≤ ∑ _j : Fin N, M := Finset.sum_le_sum fun j _ ↦ huM j s' hs' y hy
      _ = N * M := by simp
  have hmw : |m x - m y| ≤ Km * w := (hmK x hx y hy).trans (by nlinarith)
  have hui := huM i s hs x hx
  have huH' := huH i s hs s' hs' x hx y hy
  rw [e]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
  rw [abs_mul, abs_mul, abs_mul]
  have t1 : |m x - m y| * |u i s x| ≤ Km * w * M :=
    mul_le_mul hmw hui (abs_nonneg _) (by positivity)
  have t2 : |∑ j, (u j s' y - u j s x)| * |u i s x| ≤ N * H * w * M :=
    mul_le_mul hS hui (abs_nonneg _) (by positivity)
  have t3 : |m y - ∑ j, u j s' y| * |u i s x - u i s' y| ≤ (Mm + N * M) * (H * w) :=
    mul_le_mul hS2 huH' (abs_nonneg _) (by positivity)
  nlinarith

/-- **From a time-rescaled representative.** If `u(s, y) = V(y, d (s − c))` on `[c, c + 1] × Ω̄`
and `V` is parabolic `δ`-Hölder with norm `P`, then `u` has window constant
`P · max 1 (d^{δ/2})` on `[c, c + 1]`. -/
theorem isWinHolder_of_rep (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {d c P : ℝ} (hd : 0 < d) (hP : 0 ≤ P)
    {V : ParabolicSpaceTime 𝔼 → ℝ}
    (hV : ∀ p ∈ closure (parabolicCylinder Ω d), ∀ q ∈ closure (parabolicCylinder Ω d),
      |V p - V q| ≤ P * dist p q ^ δ)
    (hrep : ∀ s ∈ Icc c (c + 1), ∀ y ∈ closure Ω, g s y = V (ofCoords y (d * (s - c)))) :
    IsWinHolder δ Ω g c (c + 1) (P * max 1 (d ^ (δ / 2))) := by
  intro s hs s' hs' x hx y hy
  have hmem : ∀ s ∈ Icc c (c + 1), ∀ y ∈ closure Ω,
      ofCoords y (d * (s - c)) ∈ closure (parabolicCylinder Ω d) := by
    intro s hs y hy
    rw [mem_closure_parabolicCylinder_iff hd, space_ofCoords, time_ofCoords]
    exact ⟨hy, mul_nonneg hd.le (by linarith [hs.1]),
      by nlinarith [hs.2]⟩
  rw [hrep s hs x hx, hrep s' hs' y hy]
  refine (hV _ (hmem s hs x hx) _ (hmem s' hs' y hy)).trans ?_
  rw [dist_ofCoords, dist_eq_norm]
  have e : |d * (s - c) - d * (s' - c)| = d * |s - s'| := by
    rw [show d * (s - c) - d * (s' - c) = d * (s - s') by ring, abs_mul, abs_of_pos hd]
  rw [e]
  have h1 : (‖x - y‖ + √(d * |s - s'|)) ^ δ ≤ ‖x - y‖ ^ δ + √(d * |s - s'|) ^ δ :=
    Real.rpow_add_le_add_rpow (norm_nonneg _) (Real.sqrt_nonneg _) hδ0.le hδ1
  have h2 : √(d * |s - s'|) ^ δ = d ^ (δ / 2) * |s - s'| ^ (δ / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
      Real.mul_rpow hd.le (abs_nonneg _)]
    ring_nf
  rw [h2] at h1
  have hw1 : 0 ≤ ‖x - y‖ ^ δ := by positivity
  have hw2 : 0 ≤ |s - s'| ^ (δ / 2) := by positivity
  have hm1 : 1 ≤ max 1 (d ^ (δ / 2)) := le_max_left _ _
  have hm2 : d ^ (δ / 2) ≤ max 1 (d ^ (δ / 2)) := le_max_right _ _
  calc P * (‖x - y‖ + √(d * |s - s'|)) ^ δ
      ≤ P * (‖x - y‖ ^ δ + d ^ (δ / 2) * |s - s'| ^ (δ / 2)) :=
        mul_le_mul_of_nonneg_left h1 hP
    _ ≤ P * (max 1 (d ^ (δ / 2)) * (‖x - y‖ ^ δ + |s - s'| ^ (δ / 2))) := by
        refine mul_le_mul_of_nonneg_left ?_ hP
        nlinarith
    _ = P * max 1 (d ^ (δ / 2)) * (‖x - y‖ ^ δ + |s - s'| ^ (δ / 2)) := by ring

end Dockery.Internal.A3
