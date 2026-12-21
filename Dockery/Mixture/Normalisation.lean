/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Normalisation of Proof II

The scalar normalisations of the exponential-mixture argument (cf. joint paper, §4.1): with
`m₊ = max m` and `C_m ≤ 2`, the weight `β = θ/m₊` satisfies `1/2 ≤ β ≤ 1` and
`1/2 ≤ m/θ ≤ 1/β`; the rate excesses `kᵢ = dᵢ/d₁ − 1` satisfy `k₁ = 0 < kᵢ ≤ 18` (`i ≠ 1`)
when `d` is strictly increasing and `d_N ≤ 19 d₁`.

## Main statements

* `Dockery.Proof.exists_resourceMax`: `m₊ = sup_{Ω̄} m` with `m ≤ m₊`, `θ ≤ m₊ ≤ 2θ` and
  `m₊ ≤ 2m` on `Ω̄` (from `min m ≤ θ ≤ max m` of input A1 and `C_m ≤ 2`).
* `Dockery.Proof.betaW_mem`, `Dockery.Proof.half_le_div_theta`,
  `Dockery.Proof.div_theta_le_inv_betaW`: `β ∈ [1/2, 1]`, `1/2 ≤ m/θ ≤ 1/β`.
* `Dockery.Proof.rateK` and its properties `rateK_zero`, `rateK_pos`, `rateK_le`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §4.1,
  Definition 4.1.1, (4.1.1)–(4.1.2) (there with `d_N/d₁ ≤ 209/10`; here `d_N ≤ 19 d₁`).
-/

public section

namespace Dockery.Proof

open Set

variable {X : Type*}

/-- **The maximum `m₊` of the resource**. If `C_m ≤ 2` on a nonempty set `s`
(`m x ≤ 2 m y`) and every value `θ x` (`x ∈ s`) lies between two values of `m` on `s`
(input A1: `min m ≤ θ ≤ max m`), then `m₊ = sup_s m` satisfies `0 < m₊`, `m ≤ m₊`,
`m₊ ≤ 2m` and `θ ≤ m₊ ≤ 2θ` on `s`. -/
theorem exists_resourceMax {s : Set X} {m θ : X → ℝ} (hs : s.Nonempty)
    (hm_pos : ∀ x ∈ s, 0 < m x) (hCm : ∀ x ∈ s, ∀ y ∈ s, m x ≤ 2 * m y)
    (hθ : ∀ x ∈ s, (∃ y ∈ s, m y ≤ θ x) ∧ ∃ y ∈ s, θ x ≤ m y) :
    ∃ mp : ℝ, 0 < mp ∧ (∀ x ∈ s, m x ≤ mp) ∧ (∀ x ∈ s, mp ≤ 2 * m x) ∧
      ∀ x ∈ s, θ x ≤ mp ∧ mp ≤ 2 * θ x := by
  obtain ⟨x₀, hx₀⟩ := hs
  have hne : (m '' s).Nonempty := ⟨m x₀, x₀, hx₀, rfl⟩
  have hbdd : BddAbove (m '' s) := ⟨2 * m x₀, by
    rintro _ ⟨z, hz, rfl⟩; exact hCm z hz x₀ hx₀⟩
  have hle : ∀ x ∈ s, m x ≤ sSup (m '' s) := fun x hx => le_csSup hbdd ⟨x, hx, rfl⟩
  have hge : ∀ x ∈ s, sSup (m '' s) ≤ 2 * m x := fun x hx =>
    csSup_le hne (by rintro _ ⟨z, hz, rfl⟩; exact hCm z hz x hx)
  refine ⟨sSup (m '' s), lt_of_lt_of_le (hm_pos x₀ hx₀) (hle x₀ hx₀), hle, hge,
    fun x hx => ⟨?_, ?_⟩⟩
  · obtain ⟨-, y, hy, h⟩ := hθ x hx
    exact h.trans (hle y hy)
  · obtain ⟨⟨y, hy, h⟩, -⟩ := hθ x hx
    linarith [hge y hy]

/-- `β = θ/m₊ ∈ [1/2, 1]` (joint paper, (4.1.1)). -/
theorem betaW_mem {θx mp : ℝ} (hmp : 0 < mp) (h1 : θx ≤ mp) (h2 : mp ≤ 2 * θx) :
    1 / 2 ≤ θx / mp ∧ θx / mp ≤ 1 := by
  constructor
  · rw [le_div_iff₀ hmp]; linarith
  · rw [div_le_one hmp]; exact h1

/-- `1/2 ≤ m/θ`, from `m₊ ≤ 2m` and `θ ≤ m₊`. -/
theorem half_le_div_theta {mx θx mp : ℝ} (hθ : 0 < θx) (h1 : θx ≤ mp) (h2 : mp ≤ 2 * mx) :
    1 / 2 ≤ mx / θx := by
  rw [le_div_iff₀ hθ]; linarith

/-- `m/θ ≤ 1/β` with `β = θ/m₊` (joint paper, (4.1.1)), from `m ≤ m₊`. -/
theorem div_theta_le_inv_betaW {mx θx mp : ℝ} (hθ : 0 < θx) (h : mx ≤ mp) :
    mx / θx ≤ 1 / (θx / mp) := by
  rw [one_div_div]; exact div_le_div_of_nonneg_right h hθ.le

/-- The rate excesses `kᵢ = dᵢ/d₁ − 1` (joint paper, (4.1.2); species `1` is index `0`). -/
@[expose] noncomputable def rateK {N : ℕ} (hN : 0 < N) (d : Fin N → ℝ) (i : Fin N) : ℝ :=
  d i / d ⟨0, hN⟩ - 1

theorem rateK_zero {N : ℕ} (hN : 0 < N) {d : Fin N → ℝ} (hd : 0 < d ⟨0, hN⟩) :
    rateK hN d ⟨0, hN⟩ = 0 := by
  simp [rateK, div_self hd.ne']

/-- `kᵢ > 0` for `i ≠ 1` (strictly increasing rates). -/
theorem rateK_pos {N : ℕ} (hN : 0 < N) {d : Fin N → ℝ} (hd : 0 < d ⟨0, hN⟩)
    (hmono : StrictMono d) {i : Fin N} (hi : i ≠ ⟨0, hN⟩) : 0 < rateK hN d i := by
  have h0 : (⟨0, hN⟩ : Fin N) < i := by
    rw [Fin.lt_def]; exact Nat.pos_of_ne_zero fun h => hi (Fin.ext h)
  have := hmono h0
  rw [rateK, sub_pos, one_lt_div hd]; exact this

theorem rateK_nonneg {N : ℕ} (hN : 0 < N) {d : Fin N → ℝ} (hd : 0 < d ⟨0, hN⟩)
    (hmono : StrictMono d) (i : Fin N) : 0 ≤ rateK hN d i := by
  by_cases hi : i = ⟨0, hN⟩
  · rw [hi, rateK_zero hN hd]
  · exact (rateK_pos hN hd hmono hi).le

/-- `kᵢ ≤ 18` from `d_N ≤ 19 d₁` (so `q = k_N ≤ 18`, as the variance correction requires). -/
theorem rateK_le {N : ℕ} (hN : 0 < N) {d : Fin N → ℝ} (hd : 0 < d ⟨0, hN⟩)
    (hmono : StrictMono d) (h19 : d ⟨N - 1, by omega⟩ ≤ 19 * d ⟨0, hN⟩) (i : Fin N) :
    rateK hN d i ≤ 18 := by
  have hi : d i ≤ d ⟨N - 1, by omega⟩ :=
    hmono.monotone (by rw [Fin.le_def]; have := i.isLt; simp only; omega)
  rw [rateK, sub_le_iff_le_add, div_le_iff₀ hd]; linarith

end Dockery.Proof
