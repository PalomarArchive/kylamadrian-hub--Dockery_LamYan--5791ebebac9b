/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Certificates.Interval.Eta141.Checker
public import Dockery.NestedGroups.Composition.EndpointReduction
public import Dockery.Certificates.Interval.Enclosures
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Soundness of the interval enclosures of the checker for the computer step

For the kernel checker `Dockery.Internal.P9K` (fixed-point intervals `IvO`, membership `Mem`):

* `mem_expSeries`, `mem_exp`: `IvO.exp` encloses `exp` on `[0, 1]`;
* `mem_logSeries`, `mem_gLog`: `IvO.gLog` encloses `g(u) = -log(1 - u)/u` on `[0, 1/2]`;
* `mem_jSeries`, `mem_jInt`: `IvO.jInt j` encloses `J_j(ω, x) = ∫₀¹ v^j (s + ωv) e^{xv} dv`
  (`s = 13/20 - ω ≥ 0`, `ω ≥ 0`, `x ∈ [0, 1]`);
* `omegaData_sound`: on an `ω`-cell, every `ω`-quantity of joint §3.1 and (3.3.10)
  (`s, 1 + s, p, b, r, e^r, B₀, μ`, written as the concrete functions of `Dockery.Internal.ALG5`)
  lies in the interval computed by `omegaData`;
* `lamCell_sound`: if `lamCell` succeeds on an `(ω, λ)`-cell, its output bounds `f(1 - c)²/2`,
  `d₀`, `fc²/2`, `ωC̄²/(2A)`, `ωC̄²/(2A₁)`, `ℓ₀`, `ℓ₁` in the right direction and `A₁ > 0`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §3.1,
  (3.3.5)–(3.3.10), Lemma 3.3.3 and Appendix B.
-/

public section

namespace Dockery.Internal.P9S

open Finset Nat Set
open Dockery.Internal.P9K Dockery.Internal.P9K.IvO

theorem mem_zero : Mem 0 (some ⟨0, 0⟩) := by simp [Mem]

theorem Mem.of_eq {x : ℝ} {I : IvO} {a : Iv} (h : Mem x I) (e : I = some a) :
    (a.lo : ℝ) / S ≤ x ∧ x ≤ (a.hi : ℝ) / S := by
  subst e; exact h

theorem mem_frac' (a b : ℕ) (hb : 0 < b) {x : ℝ} (hx : (a : ℝ) / b = x) : Mem x (frac a b) :=
  (mem_frac a b hb).congr hx

/-! ### Series enclosures -/

theorem mem_expSeries {x : ℝ} {X : IvO} (hx : Mem x X) (n : ℕ) :
    Mem (∑ k ∈ range n, x ^ k / (k ! : ℝ)) (expSeries X n).1 ∧
      Mem (x ^ n / (n ! : ℝ)) (expSeries X n).2 := by
  induction n with
  | zero => exact ⟨mem_zero.congr (by simp), P9K.mem_one.congr (by simp)⟩
  | succ n ih =>
    refine ⟨(mem_add ih.1 ih.2).congr (by rw [sum_range_succ]),
      (mem_divNat (mem_mul ih.2 hx) (n + 1)).congr ?_⟩
    rw [factorial_succ]; push_cast; field_simp; ring

theorem mem_exp {x : ℝ} {X : IvO} (hx : Mem x X) : Mem (Real.exp x) (IvO.exp X) := by
  rcases X with _ | X
  · trivial
  simp only [IvO.exp]
  split_ifs with h
  · have hS := S_pos
    have h0 : 0 ≤ (X.lo : ℝ) / S := by positivity
    have h1 : (X.hi : ℝ) / S ≤ 1 := by
      rw [div_le_one hS]; exact_mod_cast h
    have hL := (mem_expSeries (mem_pt X.lo) nExp).1
    have hU := mem_expSeries (mem_pt X.hi) nExp
    refine mem_hull hL (mem_add hU.1 (mem_divNat (mem_mul hU.2 (mem_nat _)) _)) ?_ ?_
    · exact (expSum_le_exp h0 _).trans (Real.exp_le_exp.2 hx.1)
    · exact (Real.exp_le_exp.2 hx.2).trans
        (exp_le_expSum_add (h0.trans (hx.1.trans hx.2)) h1 (by norm_num [nExp]))
  · trivial

theorem mem_logSeries {x : ℝ} {X : IvO} (hx : Mem x X) (n : ℕ) :
    Mem (∑ k ∈ range n, x ^ k / ((k + 1 : ℕ) : ℝ)) (logSeries X n).1 ∧
      Mem (x ^ n) (logSeries X n).2 := by
  induction n with
  | zero => exact ⟨mem_zero.congr (by simp), P9K.mem_one.congr (by simp)⟩
  | succ n ih =>
    exact ⟨(mem_add ih.1 (mem_divNat ih.2 (n + 1))).congr (by rw [sum_range_succ]),
      (mem_mul ih.2 hx).congr (by ring)⟩

theorem mem_gLog {u : ℝ} {U : IvO} (hu : Mem u U) : Mem (gLogFun u) (gLog U) := by
  rcases U with _ | U
  · trivial
  simp only [gLog]
  split_ifs with h
  · have hS := S_pos
    have h0 : 0 ≤ (U.lo : ℝ) / S := by positivity
    have h1 : (U.hi : ℝ) / S ≤ 1 / 2 := by
      rw [div_le_iff₀ hS]
      have : (2 * U.hi : ℝ) ≤ S := by exact_mod_cast h
      linarith
    have hu0 : 0 ≤ u := h0.trans hu.1
    have hN : 0 < nLog := by norm_num [nLog]
    have hL := (mem_logSeries (mem_pt U.lo) nLog).1
    have hU := mem_logSeries (mem_pt U.hi) nLog
    refine mem_hull hL (mem_add hU.1 (mem_div hU.2 (mem_sub P9K.mem_one (mem_pt U.hi)))) ?_ ?_
    · exact (logSum_mono h0 hu.1 _).trans (logSum_le_gLogFun hu0 (by linarith [hu.2]) hN)
    · refine (gLogFun_le_logSum_add hu0 (by linarith [hu.2]) hN).trans ?_
      gcongr ?_ + ?_
      · exact logSum_mono hu0 hu.2 _
      · exact logRem_mono hu0 hu.2 (by linarith) _
  · trivial

/-- The coefficient `T/a - ω/(a(a+1))` of the series of `J_j` (`a = k + j + 1`) equals
`s/(k+j+1) + ω/(k+j+2)` with `s = 13/20 - ω`. -/
theorem mem_jCoef {ω : ℝ} {Om : IvO} (hω : Mem ω Om) (j k : ℕ) :
    Mem ((13 / 20 - ω) / ((k : ℝ) + j + 1) + ω / ((k : ℝ) + j + 2))
      (sub (divNat cT (k + j + 1)) (divNat Om ((k + j + 1) * (k + j + 2)))) := by
  refine (mem_sub (mem_divNat (mem_frac 13 20 (by norm_num)) _) (mem_divNat hω _)).congr ?_
  push_cast
  field_simp
  ring

theorem mem_jSeries (j : ℕ) {x ω : ℝ} {X Om : IvO} (hx : Mem x X) (hω : Mem ω Om) (n : ℕ) :
    Mem (∑ k ∈ range n, x ^ k / (k ! : ℝ) *
        ((13 / 20 - ω) / ((k : ℝ) + j + 1) + ω / ((k : ℝ) + j + 2))) (jSeries j X Om n).1 ∧
      Mem (x ^ n / (n ! : ℝ)) (jSeries j X Om n).2 := by
  induction n with
  | zero => exact ⟨mem_zero.congr (by simp), P9K.mem_one.congr (by simp)⟩
  | succ n ih =>
    refine ⟨(mem_add ih.1 (mem_mul ih.2 (mem_jCoef hω j n))).congr (by rw [sum_range_succ]),
      (mem_divNat (mem_mul ih.2 hx) (n + 1)).congr ?_⟩
    rw [factorial_succ]; push_cast; field_simp; ring

theorem mem_jInt (j : ℕ) {x ω : ℝ} {X Om : IvO} (hx : Mem x X) (hω : Mem ω Om) (hω0 : 0 ≤ ω)
    (hs : 0 ≤ 13 / 20 - ω) :
    Mem (∫ v in (0 : ℝ)..1, v ^ j * ((13 / 20 - ω) + ω * v) * Real.exp (x * v))
      (jInt j X Om) := by
  rcases X with _ | X
  · trivial
  simp only [jInt]
  split_ifs with h
  · have hS := S_pos
    have hx0 : 0 ≤ x := hx.nonneg
    have hx1 : x ≤ 1 := by
      refine hx.2.trans ?_
      rw [div_le_one hS]; exact_mod_cast h
    have hst := mem_jSeries j hx hω nExp
    set Sum0 := ∑ k ∈ range nExp, x ^ k / (k ! : ℝ) *
        ((13 / 20 - ω) / ((k : ℝ) + j + 1) + ω / ((k : ℝ) + j + 2))
    set J := ∫ v in (0 : ℝ)..1, v ^ j * ((13 / 20 - ω) + ω * v) * Real.exp (x * v)
    have hlo : Sum0 ≤ J := jSum_le_integral hs hω0 hx0
    have hhi := integral_le_jSum_add (j := j) (by norm_num [nExp] : 0 < nExp) hs hω0 hx0 hx1
    have hc : (13 / 20 - ω) / ((nExp : ℝ) + j + 1) + ω / ((nExp : ℝ) + j + 2) ≤ 13 / 20 := by
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      have : (0 : ℝ) ≤ (nExp : ℝ) := Nat.cast_nonneg _
      have h1 : (13 / 20 - ω) / ((nExp : ℝ) + j + 1) ≤ 13 / 20 - ω :=
        div_le_self hs (by linarith)
      have h2 : ω / ((nExp : ℝ) + j + 2) ≤ ω :=
        div_le_self hω0 (by linarith)
      linarith
    have hR := mem_divNat (mem_mul (mem_mul hst.2 (mem_nat (nExp + 1)))
      (mem_frac 13 20 (by norm_num))) nExp
    have hz : 0 ≤ x ^ nExp / (nExp ! : ℝ) * ((nExp + 1 : ℕ) : ℝ) / nExp := by positivity
    refine (mem_add hst.1 (mem_zeroTo hR (sub_nonneg.2 hlo) ?_)).congr (by ring)
    calc J - Sum0 ≤ x ^ nExp / (nExp ! : ℝ) * ((nExp + 1 : ℕ) : ℝ) / nExp *
          ((13 / 20 - ω) / ((nExp : ℝ) + j + 1) + ω / ((nExp : ℝ) + j + 2)) := by linarith
      _ ≤ x ^ nExp / (nExp ! : ℝ) * ((nExp + 1 : ℕ) : ℝ) / nExp * (13 / 20) := by gcongr
      _ = x ^ nExp / (nExp ! : ℝ) * ((nExp + 1 : ℕ) : ℝ) * (((13 : ℕ) : ℝ) / ((20 : ℕ) : ℝ)) /
          (nExp : ℕ) := by push_cast; ring
  · trivial

/-! ### The concrete functions -/

theorem sω_eq' (ω : ℝ) : ALG5.sω ω = 13 / 20 - ω := by
  norm_num [ALG5.sω, ALG5.cT]

theorem one_add_cT : 1 + ALG5.cT = 33 / 20 := by norm_num [ALG5.cT]

theorem Jj_eq' (j : ℕ) (ω x : ℝ) :
    ALG5.Jj j ω x = ∫ v in (0 : ℝ)..1, v ^ j * ((13 / 20 - ω) + ω * v) * Real.exp (x * v) := by
  simp only [ALG5.Jj, sω_eq']

theorem bω_eq' {ω : ℝ} (h0 : 0 ≤ ω) (h1 : ω ≤ 0.56) :
    ALG5.bω ω = 1 - gLogFun (ω / (33 / 20)) / (33 / 20) := by
  have hT : (0 : ℝ) < 1 + ALG5.cT := by rw [one_add_cT]; norm_num
  have hω : ω < 1 + ALG5.cT := by rw [one_add_cT]; norm_num at h1 ⊢; linarith
  have := b_eq_gLogFun hT h0 hω
  rw [one_add_cT] at this
  simpa only [ALG5.bω, ALG5.rω, ALG5.sω, one_add_cT] using this

theorem rω_eq_mul (ω : ℝ) : ALG5.rω ω = ω * ALG5.bω ω := by
  rcases eq_or_ne ω 0 with h | h
  · subst h; simp [ALG5.rω, ALG5.sω]
  · simp only [ALG5.bω, h, ↓reduceIte]; field_simp

theorem one_add_sω_pos {ω : ℝ} (h1 : ω ≤ 0.56) : 0 < 1 + ALG5.sω ω := by
  rw [sω_eq']; norm_num at h1 ⊢; linarith

theorem exp_rω_div {ω : ℝ} (h1 : ω ≤ 0.56) :
    Real.exp (ALG5.rω ω) / (1 + ALG5.sω ω) = ALG5.θω ω := by
  have hs := one_add_sω_pos h1
  have hT : (0 : ℝ) < 1 + ALG5.cT := by rw [one_add_cT]; norm_num
  rw [ALG5.rω, Real.exp_sub, Real.exp_log (by positivity), ALG5.θω]
  field_simp

/-! ### The `ω`-data -/

/-- The `ω`-quantities lie in the intervals of `d`. -/
@[expose] def ODSound (ω : ℝ) (d : OD) : Prop :=
  Mem ω d.om ∧ Mem (ALG5.sω ω) d.s ∧ Mem (1 + ALG5.sω ω) d.s1 ∧ Mem (ALG5.pω ω) d.p ∧
    Mem (ALG5.bω ω) d.b ∧ Mem (ALG5.rω ω) d.r ∧ Mem (Real.exp (ALG5.rω ω)) d.er ∧
    Mem (ALG5.B₀f ω) d.B0 ∧ Mem (ALG5.μf ω) d.mu

theorem omegaData_sound {w0 w1 : ℕ} {ω : ℝ} (hω : ω ∈ Icc (0 : ℝ) 0.56)
    (h0 : (w0 : ℝ) / S ≤ ω) (h1 : ω ≤ (w1 : ℝ) / S) : ODSound ω (omegaData w0 w1) := by
  have hom : Mem ω (some ⟨w0, w1⟩) := ⟨h0, h1⟩
  have hT : Mem (13 / 20 : ℝ) cT := mem_frac' 13 20 (by norm_num) (by norm_num)
  have hT1 : Mem (33 / 20 : ℝ) cT1 := mem_frac' 33 20 (by norm_num) (by norm_num)
  have hs1pos := one_add_sω_pos hω.2
  have hs : Mem (ALG5.sω ω) (sub cT (some ⟨w0, w1⟩)) := (mem_sub hT hom).congr (sω_eq' ω).symm
  have hs1 : Mem (1 + ALG5.sω ω) (add one (sub cT (some ⟨w0, w1⟩))) := mem_add P9K.mem_one hs
  have hp : Mem (ALG5.pω ω) (sub one (div one (add one (sub cT (some ⟨w0, w1⟩))))) :=
    (mem_sub P9K.mem_one (mem_div P9K.mem_one hs1)).congr (by rw [ALG5.pω]; field_simp; ring)
  have hb : Mem (ALG5.bω ω) (sub one (div (gLog (div (some ⟨w0, w1⟩) cT1)) cT1)) :=
    (mem_sub P9K.mem_one (mem_div (mem_gLog (mem_div hom hT1)) hT1)).congr
      (bω_eq' hω.1 hω.2).symm
  have hr := (mem_mul hom hb).congr (rω_eq_mul ω).symm
  have her := mem_exp hr
  have hθ : Mem (ALG5.θω ω) (div (IvO.exp (some ⟨w0, w1⟩)) cT1) :=
    (mem_div (mem_exp hom) hT1).congr (by rw [ALG5.θω, one_add_cT])
  have hη : Mem (2 * ALG5.cη) cEta2 := mem_frac' 141 500 (by norm_num) (by norm_num [ALG5.cη])
  refine ⟨hom, hs, hs1, hp, hb, hr, her, (mem_sub P9K.mem_one (mem_mul hη hθ)).congr ?_, ?_⟩
  · rw [ALG5.B₀f]
  · refine (mem_imax (mem_adiff P9K.mem_one (mem_div (mem_sub (mem_nat 2) (mem_div P9K.mem_one her))
      hs1)) (mem_adiff P9K.mem_one hθ)).congr ?_
    rw [ALG5.μf, ← exp_rω_div hω.2, Real.exp_neg, ALG5.pω]
    set e := Real.exp (ALG5.rω ω)
    set s := ALG5.sω ω
    have he : 0 < e := Real.exp_pos _
    have e1 : (1 : ℝ) - (((2 : ℕ) : ℝ) - 1 / e) / (1 + s) = s / (1 + s) - (1 - e⁻¹) / (1 + s) := by
      push_cast; field_simp; ring
    have e2 : (1 : ℝ) - e / (1 + s) = s / (1 + s) - (e - 1) / (1 + s) := by
      field_simp; ring
    rw [e1, e2]

/-! ### One `(ω, λ)`-cell -/

theorem lamCell_sound {d : OD} {lam : IvO} {c : CD} (h : lamCell d lam = some c) {ω l : ℝ}
    (hω : ω ∈ Icc (0 : ℝ) 0.56) (hd : ODSound ω d) (hl : Mem l lam) :
    (c.a : ℝ) / S ≤ ALG5.ff ω l * (1 - ALG5.cf ω l) ^ 2 / 2 ∧
      (c.d : ℝ) / S ≤ ALG5.d₀f ω l ∧
      ALG5.ff ω l * ALG5.cf ω l ^ 2 / 2 ≤ (c.b : ℝ) / S ∧
      ω * ALG5.Cbarf ω l ^ 2 / (2 * ALG5.Af ω l) ≤ (c.kk : ℝ) / S ∧
      0 < ALG5.A₁f ω l ∧
      ω * ALG5.Cbarf ω l ^ 2 / (2 * ALG5.A₁f ω l) ≤ (c.qq : ℝ) / S ∧
      ALG5.ℓ₀f ω l ≤ (c.l0 : ℝ) / S ∧ ALG5.ℓ₁f ω l ≤ (c.l1 : ℝ) / S := by
  obtain ⟨hom, hs, hs1, hp, hb, hr, her, -, -⟩ := hd
  have hs13 : 0 ≤ 13 / 20 - ω := by norm_num at hω ⊢; linarith [hω.2]
  have two : Mem (2 : ℝ) (nat 2) := (mem_nat 2).congr (by norm_num)
  have mlam1 := mem_add P9K.mem_one hl
  have mx := mem_mul hl hom
  have mJ0 := (mem_jInt 0 mx hom hω.1 hs13).congr (Jj_eq' 0 ω (l * ω)).symm
  have mJ1 := (mem_jInt 1 mx hom hω.1 hs13).congr (Jj_eq' 1 ω (l * ω)).symm
  have mB : Mem (ALG5.Bf ω l) _ := (mem_add hs1 (mem_mul mx mJ0)).congr (by rw [ALG5.Bf])
  have me := mem_exp (mem_mul hr hl)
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
    (mem_add (mem_sub (mem_frac' 109 200 (by norm_num) rfl)
      (mem_mul (mem_frac' 2 5 (by norm_num) rfl) hl))
      (mem_mul (mem_frac' 7 20 (by norm_num) rfl) hs)).congr (by rw [ALG5.zf]; norm_num)
  have mc : Mem (ALG5.cf ω l) _ :=
    (mem_mul hp (mem_adiff P9K.mem_one msig)).congr (by rw [ALG5.cf])
  have mCbar : Mem (ALG5.Cbarf ω l) _ := (mem_div (mem_mul hb me) hs1).congr (by rw [ALG5.Cbarf])
  have mA : Mem (ALG5.Af ω l) _ := (mem_mul (mem_sub P9K.mem_one mz) mDbar).congr (by rw [ALG5.Af])
  have mwC2 := mem_mul hom (mem_sq mCbar)
  have mV : Mem (ALG5.Vf ω l) _ :=
    (mem_add hp (mem_div (mem_mul (mem_mul mlam1 hom) mJ0) (mem_mul hs1 mB))).congr
      (by rw [ALG5.Vf])
  have mp2 := mem_mul two hp
  have mHh := mem_div mH (mem_mul two mlam1)
  have hη : Mem (2 * ALG5.cη) cEta2 := mem_frac' 141 500 (by norm_num) (by norm_num [ALG5.cη])
  have ma := mem_divNat (mem_mul mf (mem_sq (mem_sub P9K.mem_one mc))) 2
  have md0 : Mem (ALG5.d₀f ω l) _ := (mem_mul mz msig).congr (by rw [ALG5.d₀f])
  have mbb := mem_divNat (mem_mul mf (mem_sq mc)) 2
  have mkk := mem_div mwC2 (mem_mul two mA)
  have mA1 : Mem (ALG5.A₁f ω l) _ :=
    (mem_sub mA (mem_mul (mem_mul hη her) mCbar)).congr (by rw [ALG5.A₁f])
  have ml0 : Mem (ALG5.ℓ₀f ω l) _ :=
    (mem_mul mHh (mem_sq (mem_add mp2 (mem_mul hl mV)))).congr (by rw [ALG5.ℓ₀f]; ring)
  have ml1 : Mem (ALG5.ℓ₁f ω l) _ :=
    (mem_mul (mem_mul mHh hl) (mem_sq (mem_add mp2 mV))).congr (by rw [ALG5.ℓ₁f]; ring)
  simp only [lamCell] at h
  split at h
  · rename_i a d0 bb kk A1 ell0 ell1 ha hd0 hbb hkk hA1 hell0 hell1
    split at h
    · rename_i qq hqq
      split_ifs at h with hpos
      cases h
      have hS := S_pos
      have mA1' : Mem (ALG5.A₁f ω l) (some A1) := Mem.of_eq mA1 hA1
      have mqq := mem_div mwC2 (mem_mul two mA1')
      have hA1pos : 0 < ALG5.A₁f ω l :=
        lt_of_lt_of_le (by have : (0 : ℝ) < A1.lo := by exact_mod_cast hpos
                           positivity) (Mem.of_eq mA1 hA1).1
      refine ⟨(Mem.of_eq ma ha).1.trans (le_of_eq (by push_cast; ring)), (Mem.of_eq md0 hd0).1,
        (le_of_eq (by push_cast; ring)).trans (Mem.of_eq mbb hbb).2, (Mem.of_eq mkk hkk).2, hA1pos,
        (Mem.of_eq mqq hqq).2, (Mem.of_eq ml0 hell0).2, (Mem.of_eq ml1 hell1).2⟩
    · simp at h
  · simp at h

end Dockery.Internal.P9S
