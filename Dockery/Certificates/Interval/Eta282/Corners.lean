/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Certificates.Interval.Eta282.Checker
public import Dockery.Certificates.Interval.Eta282.Elementary
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Soundness of the integer corner checks

`cornerOK_sound`: if `cornerOK n j cj sbeta gain gq ks t0 bl P = true`, then the real lower
bounds `R0`, `R1` of `Dockery.Certificates.Interval.Eta282.Elementary`, with the data of the check
read as reals (`x ↦ x/2³⁰`, `L₀ = j/n`, `w = 1/n`), are `≥ 10⁻⁴` (rounded up) at `P/2³⁰` and both
ends `θ = 0, 1` of the cell. Every rounding in `cornerOK` goes in the safe direction (ceilings for
subtracted quantities, floors for added ones; the slope is split into positive and negative parts).

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, Lemma 3.3.3 and
  Appendix B.
-/

public section

namespace Dockery.Internal.P9K2

open Dockery.Internal.P9K

theorem S_pos' : 0 < S := by norm_num [S]

/-- `c·X/m ≤ ⌈c·k/m⌉` when `X ≤ k`. -/
theorem mul_le_cdiv {X : ℝ} {k : ℕ} (hX : X ≤ k) (c : ℕ) {m : ℕ} (hm : 0 < m) :
    (c : ℝ) * X / m ≤ (cdiv (c * k) m : ℝ) := by
  have h := le_natCast_cdiv (c * k) m hm
  push_cast at h
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  calc (c : ℝ) * X / m ≤ (c : ℝ) * k / m := by gcongr
    _ ≤ _ := h

theorem cdiv_ge (a : ℕ) {b : ℕ} (hb : 0 < b) : (a : ℝ) / b ≤ (cdiv a b : ℝ) :=
  le_natCast_cdiv a b hb

/-- `P'² S ≤ ⌈P²/S⌉` (`P' = P/S`). -/
theorem b_pp (P : ℕ) : ((P : ℝ) / S) ^ 2 * S ≤ (cdiv (P * P) S : ℝ) := by
  have h := cdiv_ge (P * P) S_pos'
  have hS := S_pos
  push_cast at h
  calc ((P : ℝ) / S) ^ 2 * S = (P : ℝ) * P / S := by field_simp
    _ ≤ _ := h

theorem b_gneg (P sbeta : ℕ) {n : ℕ} (hn : 0 < n) :
    ((P : ℝ) / S) ^ 2 * ((sbeta : ℝ) / S / n) ≤
      (cdiv (cdiv (P * P) S * sbeta) (S * n) : ℝ) / S := by
  have hS := S_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := mul_le_cdiv (b_pp P) sbeta (Nat.mul_pos S_pos' hn)
  rw [Nat.mul_comm sbeta] at h1
  push_cast at h1
  calc ((P : ℝ) / S) ^ 2 * ((sbeta : ℝ) / S / n) =
      (sbeta : ℝ) * (((P : ℝ) / S) ^ 2 * S) / (S * n) / S := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right h1 hS.le

theorem b_bj (P beta : ℕ) :
    ((P : ℝ) / S) ^ 2 * ((beta : ℝ) / S) * S ≤ (cdiv (cdiv (P * P) S * beta) S : ℝ) := by
  have hS := S_pos
  have h1 := mul_le_cdiv (b_pp P) beta S_pos'
  rw [mul_comm beta] at h1
  calc ((P : ℝ) / S) ^ 2 * ((beta : ℝ) / S) * S =
      (beta : ℝ) * (((P : ℝ) / S) ^ 2 * S) / S := by field_simp
    _ ≤ _ := h1

theorem b_cbj (P beta : ℕ) {n : ℕ} (hn : 0 < n) :
    ((P : ℝ) / S) ^ 2 * (1 / n * ((beta : ℝ) / S)) ≤
      (cdiv (cdiv (cdiv (P * P) S * beta) S) n : ℝ) / S := by
  have hS := S_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := b_bj P beta
  have h2 := cdiv_ge (cdiv (cdiv (P * P) S * beta) S) hn
  calc ((P : ℝ) / S) ^ 2 * (1 / n * ((beta : ℝ) / S)) =
      ((P : ℝ) / S) ^ 2 * ((beta : ℝ) / S) * S / n / S := by field_simp
    _ ≤ (cdiv (cdiv (P * P) S * beta) S : ℝ) / n / S := by gcongr
    _ ≤ _ := by gcongr

/-- The identity behind `la`, `lb`: `h(j/n) = y²/(S²n(n+j))` with `y = (2n+j)P + jv`. -/
theorem hq_eq (P v : ℕ) {n : ℕ} (hn : 0 < n) (j : ℕ) :
    hq ((v : ℝ) / S) ((j : ℝ) / n) ((P : ℝ) / S) =
      (((2 * n + j) * P + j * v : ℕ) : ℝ) * (((2 * n + j) * P + j * v : ℕ) : ℝ) /
        ((S * n * (n + j) : ℕ) : ℝ) / S := by
  have hS := S_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold hq
  push_cast
  field_simp

theorem b_la (P v hh : ℕ) {n : ℕ} (hn : 0 < n) (j : ℕ) :
    (hh : ℝ) / S * hq ((v : ℝ) / S) ((j : ℝ) / n) ((P : ℝ) / S) ≤
      (cdiv (hh * cdiv (((2 * n + j) * P + j * v) * ((2 * n + j) * P + j * v))
        (S * n * (n + j))) S : ℝ) / S := by
  have hS := S_pos
  rw [hq_eq P v hn j]
  have hpos : 0 < S * n * (n + j) := by have := S_pos'; positivity
  have h1 := cdiv_ge (((2 * n + j) * P + j * v) * ((2 * n + j) * P + j * v)) hpos
  push_cast at h1
  have h2 := mul_le_cdiv h1 hh S_pos'
  have e : ((((2 * n + j) * P + j * v : ℕ) : ℝ) * (((2 * n + j) * P + j * v : ℕ) : ℝ) /
      ((S * n * (n + j) : ℕ) : ℝ)) = (((2 * n + j) * P + j * v) *
        ((2 * n + j) * P + j * v) : ℝ) / (S * n * (n + j)) := by push_cast; ring
  calc (hh : ℝ) / S * ((((2 * n + j) * P + j * v : ℕ) : ℝ) *
        (((2 * n + j) * P + j * v : ℕ) : ℝ) / ((S * n * (n + j) : ℕ) : ℝ) / S) =
      (hh : ℝ) * ((((2 * n + j) * P + j * v) * ((2 * n + j) * P + j * v) : ℝ) /
        (S * n * (n + j))) / S / S := by rw [e]; ring
    _ ≤ _ := by gcongr

theorem b_lb (P v hh : ℕ) {n : ℕ} (hn : 0 < n) (j : ℕ) :
    (hh : ℝ) / S * hq ((v : ℝ) / S) ((j : ℝ) / n + 1 / n) ((P : ℝ) / S) ≤
      (cdiv (hh * cdiv (((2 * n + j + 1) * P + (j + 1) * v) * ((2 * n + j + 1) * P + (j + 1) * v))
        (S * n * (n + j + 1))) S : ℝ) / S := by
  have e : (j : ℝ) / n + 1 / n = ((j + 1 : ℕ) : ℝ) / n := by push_cast; ring
  rw [e]
  have := b_la P v hh hn (j + 1)
  simpa only [add_assoc] using this

theorem b_psi (P v hh : ℕ) :
    (hh : ℝ) / S * (3 * ((P : ℝ) / S) + (v : ℝ) / S) ^ 2 * S ≤
      (cdiv (hh * cdiv ((3 * P + v) * (3 * P + v)) S) S : ℝ) := by
  have hS := S_pos
  have h1 := cdiv_ge ((3 * P + v) * (3 * P + v)) S_pos'
  push_cast at h1
  have h2 := mul_le_cdiv h1 hh S_pos'
  calc (hh : ℝ) / S * (3 * ((P : ℝ) / S) + (v : ℝ) / S) ^ 2 * S =
      (hh : ℝ) * ((3 * P + v) * (3 * P + v) / S) / S := by field_simp
    _ ≤ _ := h2

theorem b_l1 {X : ℝ} {psi : ℕ} (hX : X * S ≤ psi) {n : ℕ} (hn : 0 < n) (j : ℕ) :
    X * ((j : ℝ) / n / (1 + (j : ℝ) / n)) ≤ (cdiv (psi * j) (n + j) : ℝ) / S := by
  have hS := S_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hnj : 0 < n + j := by omega
  have h1 := cdiv_ge (psi * j) hnj
  push_cast at h1
  have e : (j : ℝ) / n / (1 + (j : ℝ) / n) = j / (n + j) := by field_simp
  rw [e]
  rw [le_div_iff₀ hS]
  calc X * ((j : ℝ) / (n + j)) * S = X * S * j / (n + j) := by ring
    _ ≤ (psi : ℝ) * j / (n + j) := by gcongr
    _ ≤ _ := h1

theorem b_sx2 {X : ℝ} {psi : ℕ} (hX : X * S ≤ psi) {n : ℕ} (hn : 0 < n) (j : ℕ) :
    X / (1 + (j : ℝ) / n) ^ 2 * S ≤ (cdiv (psi * n * n) ((n + j) * (n + j)) : ℝ) := by
  have hS := S_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hnj : 0 < (n + j) * (n + j) := by positivity
  have h1 := cdiv_ge (psi * n * n) hnj
  push_cast at h1
  have e : X / (1 + (j : ℝ) / n) ^ 2 * S = X * S * n * n / ((n + j) * (n + j)) := by
    field_simp
  rw [e]
  calc X * S * n * n / ((n + j) * (n + j)) ≤ (psi : ℝ) * n * n / ((n + j) * (n + j)) := by
        gcongr
    _ ≤ _ := h1

/-- The positive and negative parts of a slope: `(Y - Z)/n ≤ ⌈(Y ∸ Z)/n⌉ - ⌊(Z ∸ Y)/n⌋`. -/
theorem slope_split (Y Z : ℕ) {n : ℕ} (hn : 0 < n) :
    ((Y : ℝ) - Z) / n ≤ (cdiv (Y - Z) n : ℝ) - ((Z - Y) / n : ℕ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rcases le_total Z Y with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.zero_div, Nat.cast_zero, sub_zero]
    have := cdiv_ge (Y - Z) hn
    rw [Nat.cast_sub h] at this
    exact this
  · have h0 : Y - Z = 0 := Nat.sub_eq_zero_of_le h
    have hc : cdiv 0 n = 0 := by unfold cdiv; rw [Nat.zero_add, Nat.div_eq_of_lt (by omega)]
    rw [h0, hc, Nat.cast_zero, zero_sub]
    have := natCast_div_le (Z - Y) n
    rw [Nat.cast_sub h] at this
    have e : ((Y : ℝ) - Z) / n = -(((Z : ℝ) - Y) / n) := by ring
    linarith

/-- **Soundness of `cornerOK`.** -/
theorem cornerOK_sound {n j : ℕ} {cj : CD2} {sbeta gain gq ks t0 bl P : ℕ} (hn : 0 < n)
    (h : cornerOK n j cj sbeta gain gq ks t0 bl P = true) :
    let α := (sbeta : ℝ) / S / n
    let βj := (cj.beta : ℝ) / S
    let γ := (gain : ℝ) / S
    let Hh := (cj.hh : ℝ) / S
    let vj := (cj.v : ℝ) / S
    let L0 := (j : ℝ) / n
    let w := 1 / (n : ℝ)
    let g0 := (gq : ℝ) / S
    let ksR := (ks : ℝ) / S
    let τ0 := (t0 : ℝ) / S
    let Bl := (bl : ℝ) / S
    let P' := (P : ℝ) / S
    let T := (tgt : ℝ) / S
    T ≤ R0 α βj γ Hh vj L0 w g0 ksR P' 0 ∧ T ≤ R0 α βj γ Hh vj L0 w g0 ksR P' 1 ∧
      T ≤ R1 α βj γ Hh vj L0 w g0 ksR τ0 Bl P' 0 ∧ T ≤ R1 α βj γ Hh vj L0 w g0 ksR τ0 Bl P' 1 := by
  intro α βj γ Hh vj L0 w g0 ksR τ0 Bl P' T
  have hS := S_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [cornerOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := h
  have r1 := (Nat.cast_le (α := ℝ)).2 c1
  have r2 := (Nat.cast_le (α := ℝ)).2 c2
  have r3 := (Nat.cast_le (α := ℝ)).2 c3
  have r4 := (Nat.cast_le (α := ℝ)).2 c4
  push_cast at r1 r2 r3 r4
  have Bg := b_gneg P sbeta hn
  have Bla := b_la P cj.v cj.hh hn j
  have Blb := b_lb P cj.v cj.hh hn j
  have Bcbj := b_cbj P cj.beta hn
  have Bbj := b_bj P cj.beta
  have Bpsi := b_psi P cj.v cj.hh
  have Bl1 := b_l1 Bpsi hn j
  have Bsx2 := b_sx2 Bpsi hn j
  have Bsl := slope_split (cdiv (cdiv (P * P) S * cj.beta) S +
    cdiv (cdiv (cj.hh * cdiv ((3 * P + cj.v) * (3 * P + cj.v)) S) S * n * n) ((n + j) * (n + j)))
    (2 * bl) hn
  have hj1 : 0 < 1 + (j : ℝ) / n := by positivity
  have hsl : ((P : ℝ) / S) ^ 2 * (1 / n * ((cj.beta : ℝ) / S)) +
      (cj.hh : ℝ) / S * (3 * ((P : ℝ) / S) + (cj.v : ℝ) / S) ^ 2 *
        (1 / n / (1 + (j : ℝ) / n) ^ 2) - 2 * (1 / n) * ((bl : ℝ) / S) ≤
      ((cdiv (cdiv (cdiv (P * P) S * cj.beta) S +
        cdiv (cdiv (cj.hh * cdiv ((3 * P + cj.v) * (3 * P + cj.v)) S) S * n * n)
          ((n + j) * (n + j)) - 2 * bl) n : ℝ) -
        (((2 * bl - (cdiv (cdiv (P * P) S * cj.beta) S +
          cdiv (cdiv (cj.hh * cdiv ((3 * P + cj.v) * (3 * P + cj.v)) S) S * n * n)
            ((n + j) * (n + j)))) / n : ℕ) : ℝ)) / S := by
    rw [le_div_iff₀ hS]
    calc (((P : ℝ) / S) ^ 2 * (1 / n * ((cj.beta : ℝ) / S)) +
        (cj.hh : ℝ) / S * (3 * ((P : ℝ) / S) + (cj.v : ℝ) / S) ^ 2 *
          (1 / n / (1 + (j : ℝ) / n) ^ 2) - 2 * (1 / n) * ((bl : ℝ) / S)) * S =
        ((((P : ℝ) / S) ^ 2 * ((cj.beta : ℝ) / S) * S +
          (cj.hh : ℝ) / S * (3 * ((P : ℝ) / S) + (cj.v : ℝ) / S) ^ 2 /
            (1 + (j : ℝ) / n) ^ 2 * S) - 2 * bl) / n := by
          field_simp
      _ ≤ (((cdiv (cdiv (P * P) S * cj.beta) S : ℕ) : ℝ) +
          ((cdiv (cdiv (cj.hh * cdiv ((3 * P + cj.v) * (3 * P + cj.v)) S) S * n * n)
            ((n + j) * (n + j)) : ℕ) : ℝ) - 2 * bl) / n := by
          gcongr
      _ ≤ _ := by push_cast at Bsl ⊢; exact Bsl
  have d1 := div_le_div_of_nonneg_right r1 hS.le
  have d2 := div_le_div_of_nonneg_right r2 hS.le
  have d3 := div_le_div_of_nonneg_right r3 hS.le
  have d4 := div_le_div_of_nonneg_right r4 hS.le
  simp only [add_div, sub_div] at d1 d2 d3 d4 hsl
  simp only [R0, R1, α, βj, γ, Hh, vj, L0, w, g0, ksR, τ0, Bl, P', T]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · linarith

end Dockery.Internal.P9K2
