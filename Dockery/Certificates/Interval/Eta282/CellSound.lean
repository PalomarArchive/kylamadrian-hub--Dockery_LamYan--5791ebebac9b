/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Certificates.Interval.Eta282.Checker
public import Dockery.Certificates.Interval.Eta282.Defs
public import Dockery.Certificates.Interval.EnclosureSoundness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Soundness of the cell computation of the tightened checker

* `B0of_sound`: on an `ω`-cell, `B₀ = 1 - 2ηθ` (`η = .282`) lies in `B0of w0 w1`;
* `lamCell2_sound`: if `lamCell2` succeeds on an `(ω, λ)`-cell, its output bounds
  `f(1-c)²/2` and `d₀` from below, and `d₀`, `ωC̄²/(2A)`, `ωC̄²/(2A₁)`, `f(1-σ)²/2`, `H/2` and
  `v = (1+λ)ωJ₀/((1+s)B)` from above, `v ≥ 0` and `A₁ > 0` (`η = .282`).

The `ω`-data (`s, 1+s, p, b, r, e^r, μ`) are those of `Dockery.P9K` (`P9S.omegaData_sound`),
which do not depend on `η`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §3.1,
  (3.3.5)–(3.3.10), Lemma 3.3.3 and Appendix B.
-/

public section

namespace Dockery.Internal.P9K2

open Set
open Dockery.Internal.P9K Dockery.Internal.P9K.IvO

theorem mem_eta2 : Mem (2 * cη2) cEta2' :=
  P9S.mem_frac' 141 250 (by norm_num) (by norm_num [cη2])

/-- `B₀` (with `η = .282`) lies in `B0of w0 w1` on the `ω`-cell. -/
theorem B0of_sound {w0 w1 : ℕ} {ω : ℝ} (h0 : (w0 : ℝ) / S ≤ ω) (h1 : ω ≤ (w1 : ℝ) / S) :
    Mem (B₀e ω) (B0of w0 w1) := by
  have hom : Mem ω (some ⟨w0, w1⟩) := ⟨h0, h1⟩
  have hT1 : Mem (33 / 20 : ℝ) cT1 := P9S.mem_frac' 33 20 (by norm_num) (by norm_num)
  have hθ : Mem (ALG5.θω ω) (div (IvO.exp (some ⟨w0, w1⟩)) cT1) :=
    (mem_div (P9S.mem_exp hom) hT1).congr (by rw [ALG5.θω, P9S.one_add_cT])
  exact (mem_sub P9K.mem_one (mem_mul mem_eta2 hθ)).congr (by rw [B₀e])

/-- The function `v = (1+λ)ωJ₀/((1+s)B)` (so that `V = p + v`). -/
@[expose] noncomputable def vf (ω l : ℝ) : ℝ :=
  (1 + l) * ω * ALG5.Jj 0 ω (l * ω) / ((1 + ALG5.sω ω) * ALG5.Bf ω l)

theorem Vf_eq (ω l : ℝ) : ALG5.Vf ω l = ALG5.pω ω + vf ω l := rfl

/-- The output bounds of one cell. -/
@[expose] def CellBounds (ω l : ℝ) (c : CD2) : Prop :=
  (c.a : ℝ) / S ≤ ALG5.ff ω l * (1 - ALG5.cf ω l) ^ 2 / 2 ∧
    (c.d : ℝ) / S ≤ ALG5.d₀f ω l ∧ ALG5.d₀f ω l ≤ (c.dh : ℝ) / S ∧
    ω * ALG5.Cbarf ω l ^ 2 / (2 * ALG5.Af ω l) ≤ (c.kk : ℝ) / S ∧
    0 < A₁e ω l ∧
    ω * ALG5.Cbarf ω l ^ 2 / (2 * A₁e ω l) ≤ (c.qq : ℝ) / S ∧
    ALG5.ff ω l * |1 - ALG5.σf ω l| ^ 2 / 2 ≤ (c.beta : ℝ) / S ∧
    ALG5.Hf ω l / 2 ≤ (c.hh : ℝ) / S ∧
    0 ≤ vf ω l ∧ vf ω l ≤ (c.v : ℝ) / S

theorem lamCell2_sound {d : OD} {lam : IvO} {c : CD2} (h : lamCell2 d lam = some c) {ω l : ℝ}
    (hω : ω ∈ Icc (0 : ℝ) 0.56) (hd : P9S.ODSound ω d) (hl : Mem l lam) :
    CellBounds ω l c := by
  obtain ⟨hom, hs, hs1, hp, hb, hr, her, -, -⟩ := hd
  have hs13 : 0 ≤ 13 / 20 - ω := by norm_num at hω ⊢; linarith [hω.2]
  have two : Mem (2 : ℝ) (nat 2) := (mem_nat 2).congr (by norm_num)
  have mlam1 := mem_add P9K.mem_one hl
  have mx := mem_mul hl hom
  have mJ0 := (P9S.mem_jInt 0 mx hom hω.1 hs13).congr (P9S.Jj_eq' 0 ω (l * ω)).symm
  have mJ1 := (P9S.mem_jInt 1 mx hom hω.1 hs13).congr (P9S.Jj_eq' 1 ω (l * ω)).symm
  have mB : Mem (ALG5.Bf ω l) _ := (mem_add hs1 (mem_mul mx mJ0)).congr (by rw [ALG5.Bf])
  have me := P9S.mem_exp (mem_mul hr hl)
  have mes := mem_div me hs1
  have mH : Mem (ALG5.Hf ω l) _ := (mem_mul mes mB).congr (by rw [ALG5.Hf]; ring)
  have mDbar : Mem (ALG5.Dbarf ω l) _ :=
    (mem_mul mes (mem_add (mem_add (mem_mul hb mB) mJ0) (mem_mul mx mJ1))).congr
      (by rw [ALG5.Dbarf])
  have mD : Mem (ALG5.Df ω l) _ := (mem_mul hom mDbar).congr (by rw [ALG5.Df])
  have mf : Mem (ALG5.ff ω l) _ :=
    (mem_add (mem_div mH (mem_sq mlam1)) (mem_div (mem_mul hl mD) mlam1)).congr
      (by rw [ALG5.ff])
  have msig : Mem (ALG5.σf ω l) _ := (mem_div mD mf).congr (by rw [ALG5.σf])
  have mz : Mem (ALG5.zf ω l) _ :=
    (mem_add (mem_sub (P9S.mem_frac' 109 200 (by norm_num) rfl)
      (mem_mul (P9S.mem_frac' 2 5 (by norm_num) rfl) hl))
      (mem_mul (P9S.mem_frac' 7 20 (by norm_num) rfl) hs)).congr (by rw [ALG5.zf]; norm_num)
  have mosig := mem_adiff P9K.mem_one msig
  have mc : Mem (ALG5.cf ω l) _ := (mem_mul hp mosig).congr (by rw [ALG5.cf])
  have mCbar : Mem (ALG5.Cbarf ω l) _ :=
    (mem_div (mem_mul hb me) hs1).congr (by rw [ALG5.Cbarf])
  have mA : Mem (ALG5.Af ω l) _ :=
    (mem_mul (mem_sub P9K.mem_one mz) mDbar).congr (by rw [ALG5.Af])
  have mwC2 := mem_mul hom (mem_sq mCbar)
  have ma := mem_divNat (mem_mul mf (mem_sq (mem_sub P9K.mem_one mc))) 2
  have md0 : Mem (ALG5.d₀f ω l) _ := (mem_mul mz msig).congr (by rw [ALG5.d₀f])
  have mkk := mem_div mwC2 (mem_mul two mA)
  have mA1 : Mem (A₁e ω l) _ :=
    (mem_sub mA (mem_mul (mem_mul mem_eta2 her) mCbar)).congr (by rw [A₁e])
  have mbe := mem_divNat (mem_mul mf (mem_sq mosig)) 2
  have mhh := mem_divNat mH 2
  have mv : Mem (vf ω l) _ :=
    (mem_div (mem_mul (mem_mul mlam1 hom) mJ0) (mem_mul hs1 mB)).congr (by rw [vf])
  simp only [lamCell2] at h
  split at h
  · rename_i a d0 kk A1 be hh v ha hd0 hkk hA1 hbe hhh hv
    split at h
    · rename_i qq hqq
      split_ifs at h with hpos
      cases h
      have hS := S_pos
      have mA1' : Mem (A₁e ω l) (some A1) := P9S.Mem.of_eq mA1 hA1
      have mqq := mem_div mwC2 (mem_mul two mA1')
      have hA1pos : 0 < A₁e ω l :=
        lt_of_lt_of_le (by have : (0 : ℝ) < A1.lo := by exact_mod_cast hpos
                           positivity) (P9S.Mem.of_eq mA1 hA1).1
      have hv' := P9S.Mem.of_eq mv hv
      refine ⟨(P9S.Mem.of_eq ma ha).1.trans (le_of_eq (by push_cast; ring)),
        (P9S.Mem.of_eq md0 hd0).1, (P9S.Mem.of_eq md0 hd0).2, (P9S.Mem.of_eq mkk hkk).2, hA1pos,
        (P9S.Mem.of_eq mqq hqq).2,
        (le_of_eq (by push_cast; ring)).trans (P9S.Mem.of_eq mbe hbe).2,
        (le_of_eq (by push_cast; ring)).trans (P9S.Mem.of_eq mhh hhh).2,
        le_trans (by positivity) hv'.1, hv'.2⟩
    · simp at h
  · simp at h

end Dockery.Internal.P9K2
