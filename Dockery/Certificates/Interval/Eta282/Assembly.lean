/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Certificates.Interval.Eta282.CellSound
public import Dockery.Certificates.Interval.Eta282.Corners
public import Dockery.Certificates.Interval.Eta141.Assembly
public import Dockery.NestedGroups.Composition.WeightContinuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Soundness of the tightened checker: from passing strips to Lemma 3.3.3 (`η = 0.282`)

* `gIntegrand_ge_gain`: on a cell before `L₀`, the integrand of `G = Î_2` (3.3.9) at `L = L₀ + δ` is
  at least the cell bound at `δ = 0` times `1 + 2δ/(D̄ + t)` (lemma (c), with an upper bound `D̄` of
  `d₀`), minus the bound of `fc²`;
* `riemann_lower2`: the lower Riemann bound for `∫₀^L`, with a constant bound on `[j/n, L]`;
* `stripCore_sound`: if `stripCore d B0 n = true` on `ω`-data enclosing the true values at `ω`,
  then `A₁(ω, ·) > 0`, `B₀(ω) > 0` and (3.3.13) holds at `ω` for all `L` and `λ ∈ [L, 1]`
  (`η = .282`); the bound on each `L`-cell is `core_bound` with the corner checks
  `cornerOK_sound`;
* `grid_sound2`: a covering chain of passing strips proves `lemma41e`
  (= `Dockery.InputP9_eta282`).

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, Lemma 3.3.3 and
  Appendix B.
-/

public section

namespace Dockery.Internal.P9K2

open Set Finset
open Dockery.Internal.P9K Dockery.Internal.P9K.IvO Dockery.Internal.ALG5

/-! ### Lists of cells -/

theorem allSome2_eq : ∀ {L : List (Option CD2)} {cs : List CD2}, allSome2 L = some cs →
    cs.map some = L
  | [], cs, h => by simp only [allSome2, Option.some.injEq] at h; subst h; rfl
  | none :: _, _, h => by simp [allSome2] at h
  | some c :: l, cs, h => by
    simp only [allSome2, Option.map_eq_some_iff] at h
    obtain ⟨cs', h', rfl⟩ := h
    simp [allSome2_eq h']

/-- The default cell. -/
def cd20 : CD2 := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

theorem getD_eq2 {cs : List CD2} {i : ℕ} (h : i < cs.length) : cs.getD i cd20 = cs[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

theorem cells_spec2 {d : OD} {n : ℕ} {cs : List CD2}
    (h : allSome2 ((List.range n).map (fun i => lamCell2 d (lamIv n i))) = some cs) :
    cs.length = n ∧ ∀ i < n, lamCell2 d (lamIv n i) = some (cs.getD i cd20) := by
  have e := allSome2_eq h
  have hl : cs.length = n := by simpa using congrArg List.length e
  refine ⟨hl, fun i hi => ?_⟩
  have := congrArg (·[i]?) e
  simp only [List.getElem?_map, List.getElem?_range hi, Option.map_some] at this
  rw [List.getElem?_eq_getElem (hl ▸ hi)] at this
  simp only [Option.map_some, Option.some.injEq] at this
  rw [← this, getD_eq2 (hl ▸ hi)]

theorem sum_map_take2 (g : CD2 → ℕ) (cs : List CD2) :
    ∀ j ≤ cs.length, ((cs.take j).map g).sum = ∑ i ∈ range j, g (cs.getD i cd20)
  | 0, _ => by simp
  | j + 1, hj => by
    rw [List.take_add_one, List.map_append, List.sum_append, sum_map_take2 g cs j (by omega),
      sum_range_succ, List.getElem?_eq_getElem (show j < cs.length by omega)]
    rw [getD_eq2 (show j < cs.length by omega)]
    simp

theorem gPos2_eq (t : ℕ) : ∀ l : List CD2, gPos2 t l = (l.map (gTerm2 t)).sum
  | [] => rfl
  | c :: l => by simp [gPos2, gPos2_eq t l]

theorem betaSum_eq : ∀ l : List CD2, betaSum l = (l.map CD2.beta).sum
  | [] => rfl
  | c :: l => by simp [betaSum, betaSum_eq l]

theorem qSum2_eq : ∀ l : List CD2, qSum2 l = (l.map CD2.qq).sum
  | [] => rfl
  | c :: l => by simp [qSum2, qSum2_eq l]

theorem le_kMax2 : ∀ {l : List CD2} {c : CD2}, c ∈ l → c.kk ≤ kMax2 l
  | [], _, h => by simp at h
  | c' :: l, c, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (le_kMax2 h).trans (le_max_right _ _)

theorem le_dMax : ∀ {l : List CD2} {c : CD2}, c ∈ l → c.dh ≤ dMax l
  | [], _, h => by simp at h
  | c' :: l, c, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (le_dMax h).trans (le_max_right _ _)

theorem getD_mem_take {cs : List CD2} {i j : ℕ} (hij : i < j) (hj : j ≤ cs.length) :
    cs.getD i cd20 ∈ cs.take j := by
  rw [getD_eq2 (by omega), List.mem_iff_getElem]
  exact ⟨i, by simp; omega, by simp⟩

theorem gTerm2_le {t : ℕ} {c : CD2} (hc : 0 < c.d) :
    (gTerm2 t c : ℝ) / S ≤ (c.a : ℝ) / S * (((c.d * S / (c.d + t) : ℕ) : ℝ) / S) ^ 2 := by
  have hS := S_pos
  simp only [gTerm2, hc, ↓reduceIte]
  set q := c.d * S / (c.d + t)
  have h1 : ((c.a * q / S * q / S : ℕ) : ℝ) ≤ ((c.a * q / S * q : ℕ) : ℝ) / S :=
    natCast_div_le _ _
  have h2 : ((c.a * q / S : ℕ) : ℝ) ≤ ((c.a * q : ℕ) : ℝ) / S := natCast_div_le _ _
  have h3 : ((c.a * q / S * q : ℕ) : ℝ) ≤ ((c.a * q : ℕ) : ℝ) / S * q := by
    push_cast; gcongr; exact_mod_cast h2
  calc ((c.a * q / S * q / S : ℕ) : ℝ) / S ≤ ((c.a * q : ℕ) : ℝ) / S * q / S / S := by
        gcongr; exact h1.trans (by gcongr)
    _ = (c.a : ℝ) / S * ((q : ℝ) / S) ^ 2 := by push_cast; field_simp

theorem q_le {c : CD2} {t : ℕ} (hc : 0 < c.d) :
    (((c.d * S / (c.d + t) : ℕ) : ℝ) / S) ≤ (c.d : ℝ) / S / ((c.d : ℝ) / S + (t : ℝ) / S) := by
  have hS := S_pos
  have hd0 : (0 : ℝ) < c.d := by exact_mod_cast hc
  have hdt : (0 : ℝ) < c.d + t := by positivity
  calc _ ≤ ((c.d : ℝ) * S / (c.d + t)) / S := by
        gcongr
        have := natCast_div_le (c.d * S) (c.d + t)
        push_cast at this; exact this
    _ = _ := by field_simp

/-! ### Continuity at `η = .282` -/

theorem continuousOn_costDensity₁e {ω : ℝ} (hA₁ : ∀ l ∈ Icc (0 : ℝ) 1, 0 < A₁e ω l) :
    ContinuousOn (fun l => ω * Cbarf ω l ^ 2 / (2 * A₁e ω l)) (Icc 0 1) := by
  have hC := ALG8.continuous_Cbarf ω
  have hA := ALG8.continuous_Af ω
  have hA₁c : Continuous fun l => A₁e ω l := by unfold A₁e; fun_prop
  exact (by fun_prop : Continuous fun l => ω * Cbarf ω l ^ 2).continuousOn.div
    (by fun_prop : Continuous fun l => 2 * A₁e ω l).continuousOn
    fun l hl => by have := hA₁ l hl; positivity

/-! ### The integrand of `G` -/

/-- Lemma (c) applied to the integrand of `G = Î_2` on a cell before `L₀`, at `L = L₀ + δ`. -/
theorem gIntegrand_ge_gain {f c d₀ L L0 a dl Dm bb t : ℝ} {q : ℝ} (hf : 0 ≤ f)
    (ha : a ≤ f * (1 - c) ^ 2 / 2) (hd : dl ≤ d₀) (hdl : 0 < dl) (hdm : d₀ ≤ Dm)
    (hL0L : L0 ≤ L) (hL : 0 ≤ 1 - L) (ht : 1 - L0 ≤ t) (hb : f * c ^ 2 / 2 ≤ bb)
    (hq : q ≤ dl / (dl + t)) (hq0 : 0 ≤ q) :
    2 * (a * q ^ 2 * (1 + 2 * (L - L0) / (Dm + t))) - 2 * bb ≤
      f * ((1 - c) ^ 2 * d₀ ^ 2 / (d₀ + 1 - L) ^ 2 - c ^ 2) := by
  have hd0 : 0 < d₀ := hdl.trans_le hd
  have hδ : 0 ≤ L - L0 := sub_nonneg.2 hL0L
  have ht0 : 0 ≤ t := by linarith
  have hu : 0 < d₀ + (1 - L0) := by linarith
  have huδ : 0 < d₀ + (1 - L0) - (L - L0) := by linarith
  have hg := sq_frac_gain (d := d₀) hδ huδ
  have e1 : d₀ + (1 - L0) - (L - L0) = d₀ + 1 - L := by ring
  rw [e1] at hg
  have hfrac1 : dl / (dl + t) ≤ d₀ / (d₀ + t) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hfrac2 : d₀ / (d₀ + t) ≤ d₀ / (d₀ + (1 - L0)) :=
    div_le_div_of_nonneg_left hd0.le hu (by linarith)
  have hq2 : q ^ 2 ≤ (d₀ / (d₀ + (1 - L0))) ^ 2 :=
    pow_le_pow_left₀ hq0 (hq.trans (hfrac1.trans hfrac2)) 2
  have hk : 2 * (L - L0) / (Dm + t) ≤ 2 * (L - L0) / (d₀ + (1 - L0)) :=
    div_le_div_of_nonneg_left (by linarith) hu (by linarith)
  have hk0 : 0 ≤ 1 + 2 * (L - L0) / (Dm + t) := by
    have : 0 < Dm + t := by linarith
    positivity
  have hmain : q ^ 2 * (1 + 2 * (L - L0) / (Dm + t)) ≤ d₀ ^ 2 / (d₀ + 1 - L) ^ 2 := by
    calc q ^ 2 * (1 + 2 * (L - L0) / (Dm + t)) ≤
        (d₀ / (d₀ + (1 - L0))) ^ 2 * (1 + 2 * (L - L0) / (d₀ + (1 - L0))) := by
          gcongr
      _ ≤ (d₀ / (d₀ + 1 - L)) ^ 2 := hg
      _ = d₀ ^ 2 / (d₀ + 1 - L) ^ 2 := div_pow _ _ _
  have h1 : 0 ≤ f * (1 - c) ^ 2 / 2 := by positivity
  have h2 : a * q ^ 2 * (1 + 2 * (L - L0) / (Dm + t)) ≤
      f * (1 - c) ^ 2 / 2 * (d₀ ^ 2 / (d₀ + 1 - L) ^ 2) := by
    rw [mul_assoc]
    exact mul_le_mul ha hmain (by positivity) h1
  have e : f * ((1 - c) ^ 2 * d₀ ^ 2 / (d₀ + 1 - L) ^ 2 - c ^ 2) =
      2 * (f * (1 - c) ^ 2 / 2 * (d₀ ^ 2 / (d₀ + 1 - L) ^ 2)) - 2 * (f * c ^ 2 / 2) := by ring
  rw [e]; linarith

/-- Lower Riemann bound on `[0, L]`, `L ≥ j/n`, with a constant bound on `[j/n, L]`. -/
theorem riemann_lower2 {F : ℝ → ℝ} {n j : ℕ} (hn : 0 < n) {L wv : ℝ} (u : ℕ → ℝ)
    (hjL : (j : ℝ) / n ≤ L) (hF : IntervalIntegrable F MeasureTheory.volume 0 L)
    (hu : ∀ i < j, ∀ x ∈ Icc ((i : ℝ) / n) (((i : ℝ) + 1) / n), u i ≤ F x)
    (hw : ∀ x ∈ Icc ((j : ℝ) / n) L, wv ≤ F x) :
    (∑ i ∈ range j, u i) / n + (L - (j : ℝ) / n) * wv ≤ ∫ x in (0 : ℝ)..L, F x := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h0j : (0 : ℝ) ≤ (j : ℝ) / n := by positivity
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := (j : ℝ) / n)
    (integrable_sub hF le_rfl h0j hjL) (integrable_sub hF h0j hjL le_rfl),
    ← cells_sum_eq hn hjL hF]
  have h1 : (∑ i ∈ range j, u i) / n ≤
      ∑ i ∈ range j, ∫ x in ((i : ℝ) / n)..(((i + 1 : ℕ) : ℝ) / n), F x := by
    rw [sum_div]
    refine sum_le_sum fun i hi => ?_
    have hi' := mem_range.1 hi
    have hcell : (((i + 1 : ℕ) : ℝ) / n) - (i : ℝ) / n = 1 / n := by push_cast; field_simp; ring
    have hc1 : (i : ℝ) / n ≤ ((i + 1 : ℕ) : ℝ) / n :=
      div_le_div_of_nonneg_right (by push_cast; linarith) hn'.le
    have hc0 : (0 : ℝ) ≤ (i : ℝ) / n := div_nonneg (Nat.cast_nonneg _) hn'.le
    have hc2 : ((i + 1 : ℕ) : ℝ) / n ≤ L :=
      le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hi') hn'.le) hjL
    have := integral_cell_lower (u := u i) hc1 (integrable_sub hF hc0 hc1 hc2)
      (fun x hx => hu i hi' x (by push_cast at hx; exact hx))
    rw [hcell] at this; linarith [show 1 / (n : ℝ) * u i = u i / n by ring]
  have h2 := integral_cell_lower hjL (integrable_sub hF h0j hjL le_rfl) hw
  linarith

/-! ### One strip -/

/-- The conclusion of Lemma 3.3.3 (`η = .282`) at one `ω`. -/
@[expose] def Concl (ω : ℝ) : Prop :=
  (∀ l ∈ Icc (0 : ℝ) 1, 0 < A₁e ω l ∧ 0 < B₀e ω) ∧
    ∀ L ∈ Icc (0 : ℝ) 1, ∀ l ∈ Icc L 1,
      1 / 10000 ≤ pω ω + Gf ω L - ω * Cbarf ω l ^ 2 / (2 * Af ω l) -
        max (ℓ₀f ω L) (ℓ₁f ω L + 2 * (1 - L) * Bste ω)

theorem t_pos {n j : ℕ} (hj : j < n) : 0 < cdiv ((n - j) * S) n := by
  unfold cdiv
  have h1 : 0 < (n - j) * S := Nat.mul_pos (by omega) S_pos'
  exact Nat.div_pos (by omega) (by omega)

/-- The gain is at most `(1/n)(a_j q_j² + 2 G⁺/(n(D̄ + t)))`. -/
theorem gain_le {n t gpos : ℕ} {cj : CD2} {pre : List CD2} (hn : 0 < n) (ht : 0 < t) :
    (gainOf n t gpos cj pre : ℝ) / S ≤
      1 / n * ((gTerm2 t cj : ℝ) / S +
        2 * ((gpos : ℝ) / S) / (n * ((dMax pre : ℝ) / S + (t : ℝ) / S))) := by
  have hS := S_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hdt : (0 : ℝ) < dMax pre + t := by positivity
  unfold gainOf
  push_cast
  have a1 : ((gTerm2 t cj / n : ℕ) : ℝ) ≤ (gTerm2 t cj : ℝ) / n := natCast_div_le _ _
  have a2 : ((2 * gpos * S / (n * (dMax pre + t)) / n : ℕ) : ℝ) ≤
      (2 * gpos * S : ℝ) / (n * (dMax pre + t)) / n := by
    have b1 := natCast_div_le (2 * gpos * S / (n * (dMax pre + t))) n
    have b2 := natCast_div_le (2 * gpos * S) (n * (dMax pre + t))
    push_cast at b1 b2
    calc _ ≤ _ := b1
      _ ≤ _ := by gcongr
  have e : 1 / (n : ℝ) * ((gTerm2 t cj : ℝ) / S +
      2 * ((gpos : ℝ) / S) / (n * ((dMax pre : ℝ) / S + (t : ℝ) / S))) =
      ((gTerm2 t cj : ℝ) / n + (2 * gpos * S : ℝ) / (n * (dMax pre + t)) / n) / S := by
    field_simp
  rw [e]
  exact div_le_div_of_nonneg_right (add_le_add a1 a2) hS.le

/-- The bound on `ℓ₀(L)` on the cell: `ℓ₀ ≤ H̄((1-θ)h(L₀) + θh(L₀+w))` (lemma (b)). -/
theorem ell0_le {ω L L0 θ w hh vv : ℝ} (hω' : ω ∈ Icc (0 : ℝ) 0.56) (hLθ : L = L0 + θ * w)
    (hL0 : 0 ≤ L0) (hw : 0 ≤ w) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hhL : Hf ω L / 2 ≤ hh)
    (hv0 : 0 ≤ vf ω L) (hvL : vf ω L ≤ vv) (hp0 : 0 ≤ pω ω) :
    ℓ₀f ω L ≤ hh * ((1 - θ) * hq vv L0 (pω ω) + θ * hq vv (L0 + w) (pω ω)) := by
  have hL : 0 ≤ L := by rw [hLθ]; positivity
  have h1L : 0 < 1 + L := by linarith
  have hH := Hf_nonneg hω' hL
  have hh0 : 0 ≤ hh := le_trans (by positivity) hhL
  have e : ℓ₀f ω L = Hf ω L / 2 * hq (vf ω L) L (pω ω) := by
    rw [ℓ₀f, Vf_eq]; unfold hq; field_simp; ring
  have hq0 : 0 ≤ hq (vf ω L) L (pω ω) := by unfold hq; positivity
  rw [e]
  calc Hf ω L / 2 * hq (vf ω L) L (pω ω) ≤ hh * hq (vf ω L) L (pω ω) := by gcongr
    _ ≤ hh * hq vv L (pω ω) := by gcongr; exact hq_mono hv0 hvL hL hp0
    _ ≤ _ := by
        gcongr
        rw [hLθ]
        exact hq_chord hL0 hw hθ0 hθ1

/-- The bound on `ℓ₁(L)` on the cell (lemma (a)). -/
theorem ell1_le {ω L L0 θ w hh vv : ℝ} (hω' : ω ∈ Icc (0 : ℝ) 0.56) (hθw : θ * w = L - L0)
    (hL : 0 ≤ L) (hL0 : 0 ≤ L0) (hhL : Hf ω L / 2 ≤ hh) (hv0 : 0 ≤ vf ω L)
    (hvL : vf ω L ≤ vv) (hp0 : 0 ≤ pω ω) :
    ℓ₁f ω L ≤ hh * (3 * pω ω + vv) ^ 2 * (L0 / (1 + L0) + θ * (w / (1 + L0) ^ 2)) := by
  have h1L : 0 < 1 + L := by linarith
  have hH := Hf_nonneg hω' hL
  have e : ℓ₁f ω L = Hf ω L / 2 * (3 * pω ω + vf ω L) ^ 2 * (L / (1 + L)) := by
    rw [ℓ₁f, Vf_eq]; field_simp; ring
  have hLL := frac_tangent hL hL0
  have e2 : (L - L0) / (1 + L0) ^ 2 = θ * (w / (1 + L0) ^ 2) := by rw [← hθw]; ring
  rw [e2] at hLL
  have hfr : 0 ≤ L / (1 + L) := by positivity
  have hh0 : 0 ≤ hh := le_trans (by positivity) hhL
  rw [e]
  calc Hf ω L / 2 * (3 * pω ω + vf ω L) ^ 2 * (L / (1 + L)) ≤
      hh * (3 * pω ω + vv) ^ 2 * (L / (1 + L)) := by gcongr
    _ ≤ _ := by gcongr

/-- The bound on `2(1 - L)B_*` on the cell (lemma (f) gives the lower bound `Bl`). -/
theorem bst_le {n j : ℕ} (hn : 0 < n) (hj : j < n) {L θ B Bl : ℝ} {bh : ℕ}
    (hLθ : L = (j : ℝ) / n + θ * (1 / n)) (hθ0 : 0 ≤ θ) (hBl : Bl ≤ B)
    (hBh : B ≤ (bh : ℝ) / S) :
    2 * (1 - L) * B ≤ (cdiv (2 * (n - j) * bh) n : ℝ) / S - 2 * θ * (1 / n) * Bl := by
  have hS := S_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := le_natCast_cdiv (2 * (n - j) * bh) n hn
  push_cast [Nat.cast_sub hj.le] at h1
  have hj1 : 0 ≤ 1 - (j : ℝ) / n := by
    rw [sub_nonneg, div_le_one hn']; exact_mod_cast hj.le
  have h2 : 2 * (1 - (j : ℝ) / n) * B ≤ 2 * (1 - (j : ℝ) / n) * ((bh : ℝ) / S) := by gcongr
  have e : 2 * (1 - (j : ℝ) / n) * ((bh : ℝ) / S) = 2 * ((n : ℝ) - j) * bh / n / S := by
    field_simp
  have h3 : 2 * ((n : ℝ) - j) * bh / n / S ≤ (cdiv (2 * (n - j) * bh) n : ℝ) / S := by gcongr
  have h4 : 2 * θ * (1 / n) * Bl ≤ 2 * θ * (1 / n) * B := by gcongr
  have e2 : 2 * (1 - L) * B = 2 * (1 - (j : ℝ) / n) * B - 2 * θ * (1 / n) * B := by
    rw [hLθ]; ring
  linarith

/-- The lower bound on `G(L)` for `L = j/n + θ/n` in the `j`-th cell: lower Riemann sums on the
cells before `j/n` with the first-order gain (lemma (c)), and the partial cell. -/
theorem G_lower {ω : ℝ} (hω' : ω ∈ Icc (0 : ℝ) 0.56) {n j : ℕ} (hn : 0 < n) (hj : j < n)
    {cs : List CD2} (hlen : cs.length = n)
    (hcellAt : ∀ i < n, ∀ l : ℝ, (i : ℝ) / n ≤ l → l ≤ ((i : ℝ) + 1) / n →
      CellBounds ω l (cs.getD i cd20))
    {L θ : ℝ} (hL : L ∈ Icc (0 : ℝ) 1) (hjL : (j : ℝ) / n ≤ L) (hLj : L ≤ ((j : ℝ) + 1) / n)
    (hθ0 : 0 ≤ θ) (hθw : θ * (1 / n) = L - (j : ℝ) / n) :
    θ * ((gainOf n (cdiv ((n - j) * S) n) (gPos2 (cdiv ((n - j) * S) n) (cs.take j))
        (cs.getD j cd20) (cs.take j) : ℝ) / S) -
      pω ω ^ 2 * ((betaSum (cs.take j) : ℝ) / S / n +
        θ * (1 / n) * (((cs.getD j cd20).beta : ℝ) / S)) +
      ((gPos2 (cdiv ((n - j) * S) n) (cs.take j) / n : ℕ) : ℝ) / S ≤ Gf ω L := by
  have hS := S_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hjlen : j < cs.length := hlen ▸ hj
  set cj := cs.getD j cd20 with hcj
  set t := cdiv ((n - j) * S) n with htdef
  set pre := cs.take j with hpre
  set gpos := gPos2 t pre with hgpos
  have htpos : 0 < t := t_pos hj
  have hts : 1 - (j : ℝ) / n ≤ (t : ℝ) / S := one_sub_le_t hn hj le_rfl
  have hL1 : 0 ≤ 1 - L := by linarith [hL.2]
  set Dm := (dMax pre : ℝ) / S with hDm
  set tR := (t : ℝ) / S with htR
  have hDt : 0 < Dm + tR := by
    have : (0 : ℝ) < t := by exact_mod_cast htpos
    positivity
  set X := 2 * (θ * (1 / n)) / (Dm + tR) with hX
  have hX0 : 0 ≤ X := by positivity
  have hK0 : 0 ≤ 1 + X := by positivity
  have hcsq : ∀ x, ff ω x * cf ω x ^ 2 / 2 =
      pω ω ^ 2 * (ff ω x * |1 - σf ω x| ^ 2 / 2) := fun x => by rw [cf]; ring
  have hlow := riemann_lower2 hn (L := L)
    (wv := 2 * ((gTerm2 t cj : ℝ) / S) - 2 * (pω ω ^ 2 * ((cj.beta : ℝ) / S)))
    (fun i => 2 * ((gTerm2 t (cs.getD i cd20) : ℝ) / S * (1 + X)) -
      2 * (pω ω ^ 2 * (((cs.getD i cd20).beta : ℝ) / S)))
    hjL (ALG8.intervalIntegrable_gIntegrand hω' hL)
    (fun i hij x hx => by
      have hin : i < n := hij.trans hj
      obtain ⟨ha, hd, hdh, -, -, -, hbe, -⟩ := hcellAt i hin x hx.1 hx.2
      have hx0 : 0 ≤ x := le_trans (by positivity) hx.1
      have hf := (ALG8.ff_pos hω' hx0).le
      have hb : ff ω x * cf ω x ^ 2 / 2 ≤ pω ω ^ 2 * (((cs.getD i cd20).beta : ℝ) / S) := by
        rw [hcsq]; gcongr
      by_cases hc : 0 < (cs.getD i cd20).d
      · have hdm : d₀f ω x ≤ Dm := by
          refine hdh.trans (div_le_div_of_nonneg_right ?_ hS.le)
          exact_mod_cast le_dMax (getD_mem_take hij hjlen.le)
        have hg := gIntegrand_ge_gain hf ha hd
          (div_pos (by exact_mod_cast hc) hS) hdm hjL hL1 hts hb (q_le hc) (by positivity)
        rw [← hθw] at hg
        have hgt := gTerm2_le (t := t) hc
        have := mul_le_mul_of_nonneg_right hgt hK0
        linarith
      · simp only [gTerm2, hc, ↓reduceIte, Nat.cast_zero, zero_div, zero_mul, mul_zero,
          zero_sub]
        exact gIntegrand_ge_neg hf hb)
    (fun x hx => by
      have hx' : x ≤ ((j : ℝ) + 1) / n := hx.2.trans hLj
      obtain ⟨ha, hd, -, -, -, -, hbe, -⟩ := hcellAt j hj x hx.1 hx'
      have hx0 : 0 ≤ x := le_trans (by positivity) hx.1
      have hf := (ALG8.ff_pos hω' hx0).le
      have hb : ff ω x * cf ω x ^ 2 / 2 ≤ pω ω ^ 2 * ((cj.beta : ℝ) / S) := by
        rw [hcsq]; gcongr
      by_cases hc : 0 < cj.d
      · have hg := gIntegrand_ge hf ha hd (div_pos (by exact_mod_cast hc) hS) hL1
          ((by linarith : 1 - L ≤ 1 - (j : ℝ) / n).trans hts) hb (q_le (t := t) hc)
          (by positivity)
        have := gTerm2_le (t := t) hc
        linarith
      · simp only [gTerm2, hc, ↓reduceIte, Nat.cast_zero, zero_div, mul_zero, zero_sub]
        exact gIntegrand_ge_neg hf hb)
  have e1 : (gpos : ℝ) = ∑ i ∈ range j, (gTerm2 t (cs.getD i cd20) : ℝ) := by
    rw [hgpos, gPos2_eq, hpre, sum_map_take2 _ cs j hjlen.le]; push_cast; rfl
  have e2 : (betaSum pre : ℝ) = ∑ i ∈ range j, ((cs.getD i cd20).beta : ℝ) := by
    rw [betaSum_eq, hpre, sum_map_take2 _ cs j hjlen.le]; push_cast; rfl
  have e3 : (∑ i ∈ range j, (2 * ((gTerm2 t (cs.getD i cd20) : ℝ) / S * (1 + X)) -
      2 * (pω ω ^ 2 * (((cs.getD i cd20).beta : ℝ) / S)))) / n =
      2 * ((gpos : ℝ) / S / n) + 2 * ((gpos : ℝ) / S / n * X) -
        2 * (pω ω ^ 2 * ((betaSum pre : ℝ) / S / n)) := by
    have hi : ∀ i ∈ range j, (2 * ((gTerm2 t (cs.getD i cd20) : ℝ) / S * (1 + X)) -
        2 * (pω ω ^ 2 * (((cs.getD i cd20).beta : ℝ) / S))) =
        2 * (1 + X) / S * (gTerm2 t (cs.getD i cd20) : ℝ) -
          2 * pω ω ^ 2 / S * ((cs.getD i cd20).beta : ℝ) := fun i _ => by ring
    rw [e1, e2, Finset.sum_congr rfl hi, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum]
    ring
  rw [e3, ← hθw] at hlow
  have hgain := gain_le (gpos := gpos) (cj := cj) (pre := pre) hn htpos
  have hgθ := mul_le_mul_of_nonneg_left hgain hθ0
  have hg0 : ((gpos / n : ℕ) : ℝ) / S ≤ (gpos : ℝ) / S / n := by
    have := natCast_div_le gpos n
    calc ((gpos / n : ℕ) : ℝ) / S ≤ (gpos : ℝ) / n / S := by gcongr
      _ = _ := by ring
  have key : θ * (1 / n * ((gTerm2 t cj : ℝ) / S +
      2 * ((gpos : ℝ) / S) / (n * (Dm + tR)))) =
      θ * (1 / n) * ((gTerm2 t cj : ℝ) / S) + (gpos : ℝ) / S / n * X := by
    rw [hX]; field_simp
  rw [Gf]
  linarith

/-- The bound on `K`: `ωC̄(λ)²/(2A(λ)) ≤ max_{i ≥ j} kk_i` for `λ ≥ L` in cell `≥ j`. -/
theorem K_le {ω : ℝ} {n j : ℕ} (hn : 0 < n) (hj : j < n) {cs : List CD2}
    (hlen : cs.length = n)
    (hcellAt : ∀ i < n, ∀ l : ℝ, (i : ℝ) / n ≤ l → l ≤ ((i : ℝ) + 1) / n →
      CellBounds ω l (cs.getD i cd20))
    {L l : ℝ} (hL : L ∈ Icc (0 : ℝ) 1) (hl : l ∈ Icc L 1) (hjL : j = idx n L) :
    ω * Cbarf ω l ^ 2 / (2 * Af ω l) ≤
      ((max (cs.getD j cd20).kk (kMax2 (cs.drop (j + 1))) : ℕ) : ℝ) / S := by
  have hS := S_pos
  have hjlen : j < cs.length := hlen ▸ hj
  have hdrop : cs.drop j = cs.getD j cd20 :: cs.drop (j + 1) := by
    rw [getD_eq2 hjlen]; exact List.drop_eq_getElem_cons hjlen
  obtain ⟨hi, hi1, hi2⟩ := idx_spec hn ⟨hL.1.trans hl.1, hl.2⟩
  have hji : j ≤ idx n l := hjL ▸ idx_mono n hl.1
  refine (hcellAt _ hi l hi1 hi2).2.2.2.1.trans ?_
  refine div_le_div_of_nonneg_right ?_ hS.le
  have hmem : cs.getD (idx n l) cd20 ∈ cs.drop j := by
    rw [getD_eq2 (hlen ▸ hi), List.mem_iff_getElem]
    refine ⟨idx n l - j, by simp; omega, ?_⟩
    simp only [List.getElem_drop]; congr 1; omega
  have := le_kMax2 hmem
  rw [hdrop] at this
  exact_mod_cast this

/-- (3.3.13) at `ω` for `L` in the `j`-th cell, from the passing check `jCheck2` on that cell. -/
theorem jcell_sound {ω : ℝ} (hω' : ω ∈ Icc (0 : ℝ) 0.56) {n j : ℕ} (hn : 0 < n)
    {cs : List CD2} (hlen : cs.length = n)
    (hcellAt : ∀ i < n, ∀ l : ℝ, (i : ℝ) / n ≤ l → l ≤ ((i : ℝ) + 1) / n →
      CellBounds ω l (cs.getD i cd20))
    {p bst0 bst : Iv} (hpM : Mem (pω ω) (some p)) (hBlo : (bst0.lo : ℝ) / S ≤ Bste ω)
    (hBhi : Bste ω ≤ (bst.hi : ℝ) / S)
    {L l : ℝ} (hL : L ∈ Icc (0 : ℝ) 1) (hl : l ∈ Icc L 1) (hjL : j = idx n L)
    (hjc : jCheck2 p.lo p.hi bst0.lo bst.hi n cs j = true) :
    1 / 10000 ≤ pω ω + Gf ω L - ω * Cbarf ω l ^ 2 / (2 * Af ω l) -
      max (ℓ₀f ω L) (ℓ₁f ω L + 2 * (1 - L) * Bste ω) := by
  have hS := S_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨hj, hjL', hLj⟩ := idx_spec hn hL
  rw [← hjL] at hj hjL' hLj
  have hjlen : j < cs.length := hlen ▸ hj
  have hdrop : cs.drop j = cs.getD j cd20 :: cs.drop (j + 1) := by
    rw [getD_eq2 hjlen]; exact List.drop_eq_getElem_cons hjlen
  rw [jCheck2, hdrop] at hjc
  simp only [Bool.and_eq_true] at hjc
  have hc1 := cornerOK_sound hn hjc.1
  have hc2 := cornerOK_sound hn hjc.2
  obtain ⟨-, -, -, -, -, -, -, hhL, hv0, hvL⟩ := hcellAt j hj L hjL' hLj
  have hp0 : 0 ≤ pω ω := hpM.nonneg
  set θ := (n : ℝ) * (L - (j : ℝ) / n) with hθdef
  have hθw : θ * (1 / n) = L - (j : ℝ) / n := by rw [hθdef]; field_simp
  have hLθ : L = (j : ℝ) / n + θ * (1 / n) := by linarith
  have hθ0 : 0 ≤ θ := by rw [hθdef]; have := sub_nonneg.2 hjL'; positivity
  have hθ1 : θ ≤ 1 := by
    rw [hθdef]
    have : L - (j : ℝ) / n ≤ 1 / n := by rw [add_div] at hLj; linarith
    calc (n : ℝ) * (L - (j : ℝ) / n) ≤ n * (1 / n) := by gcongr
      _ = 1 := by field_simp
  have hL0 : (0 : ℝ) ≤ (j : ℝ) / n := by positivity
  have hHh : (0 : ℝ) ≤ ((cs.getD j cd20).hh : ℝ) / S := by positivity
  have hG := G_lower hω' hn hj hlen hcellAt hL hjL' hLj hθ0 hθw
  have hK := K_le hn hj hlen hcellAt hL hl hjL
  have h0 := ell0_le hω' hLθ hL0 (by positivity) hθ0 hθ1 hhL hv0 hvL hp0
  have h1 := ell1_le hω' hθw hL.1 hL0 hhL hv0 hvL hp0
  have hB := bst_le (bh := bst.hi) hn hj hLθ hθ0 hBlo hBhi
  have hT : (1 : ℝ) / 10000 ≤ (tgt : ℝ) / S := by
    have := le_natCast_cdiv S 10000 (by norm_num)
    rw [le_div_iff₀ hS]; unfold tgt; push_cast at this ⊢; linarith
  have hcore := core_bound hpM.1 hpM.2 hθ0 hθ1 (by positivity) hL0 (by positivity)
    (by positivity) hHh hG hK h0 h1 hB hc1 hc2
  linarith

/-- **Soundness of `stripCore`** on `ω`-data enclosing the true values at `ω`. -/
theorem stripCore_sound {d : OD} {B0 : IvO} {n : ℕ} (h : stripCore d B0 n = true) {ω : ℝ}
    (hOD : P9S.ODSound ω d) (hB0M : Mem (B₀e ω) B0) (hω' : ω ∈ Icc (0 : ℝ) 0.56) :
    Concl ω := by
  have hS := S_pos
  obtain ⟨-, -, -, hpM, -, -, herM, -, hμM⟩ := id hOD
  simp only [stripCore] at h
  split at h
  rotate_left
  · cases h
  rename_i cs p b0 hcs hp
  split at h
  rotate_left
  · cases h
  rename_i bst0 hbst0
  split at h
  rotate_left
  · cases h
  rename_i bst hbst
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hn, hb0pos⟩, hall⟩ := h
  obtain ⟨hlen, hcell⟩ := cells_spec2 hcs
  rw [hp] at hpM
  have hcellAt : ∀ i < n, ∀ l : ℝ, (i : ℝ) / n ≤ l → l ≤ ((i : ℝ) + 1) / n →
      CellBounds ω l (cs.getD i cd20) :=
    fun i hi l h1 h2 => lamCell2_sound (hcell i hi) hω' hOD (mem_lamIv hn h1 h2)
  have hA₁ : ∀ l ∈ Icc (0 : ℝ) 1, 0 < A₁e ω l := fun l hl => by
    obtain ⟨hi, h1, h2⟩ := idx_spec hn hl
    exact (hcellAt _ hi l h1 h2).2.2.2.2.1
  have hB₀ : 0 < B₀e ω := by
    have : (0 : ℝ) < (b0.lo : ℝ) / S := div_pos (by exact_mod_cast hb0pos) hS
    exact this.trans_le hB0M.1
  refine ⟨fun l hl => ⟨hA₁ l hl, hB₀⟩, fun L hL l hl => ?_⟩
  set I := ∫ l in (0 : ℝ)..1, ω * Cbarf ω l ^ 2 / (2 * A₁e ω l) with hIdef
  have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg zero_le_one fun l hl => by
    have := hA₁ l hl; have := hω'.1; positivity
  have hI1 : I ≤ (cdiv (qSum2 cs) n : ℝ) / S := by
    have hup := riemann_upper hn (fun i => ((cs.getD i cd20).qq : ℝ) / S)
      ((continuousOn_costDensity₁e hA₁).intervalIntegrable_of_Icc zero_le_one)
      fun i hi x hx => (hcellAt i hi x hx.1 hx.2).2.2.2.2.2.1
    have hqN : qSum2 cs = ∑ i ∈ range n, (cs.getD i cd20).qq := by
      rw [qSum2_eq, ← hlen, ← sum_map_take2 CD2.qq cs cs.length le_rfl, List.take_length]
    have hq : (qSum2 cs : ℝ) = ∑ i ∈ range n, ((cs.getD i cd20).qq : ℝ) := by
      rw [hqN]; push_cast; rfl
    calc I ≤ (∑ i ∈ range n, ((cs.getD i cd20).qq : ℝ) / S) / n := hup
      _ = (qSum2 cs : ℝ) / n / S := by rw [hq, ← sum_div]; ring
      _ ≤ _ := by gcongr; exact le_natCast_cdiv _ _ hn
  have hIM : Mem I (some ⟨0, cdiv (qSum2 cs) n⟩) := ⟨by simpa using hI0, hI1⟩
  have hB0st : Mem (μf ω ^ 2 / (2 * B₀e ω)) (some bst0) := by
    rw [← hbst0]
    exact (mem_div (mem_sq hμM) (mem_mul (mem_nat 2) hB0M)).congr (by norm_num)
  have hBst : Mem (Bste ω) (some bst) := by
    rw [← hbst]
    exact (mem_add hB0st (mem_mul (mem_sq (mem_sub herM mem_one)) hIM)).congr
      (show _ = Bste ω by rw [Bste, hIdef])
  have hBlo : (bst0.lo : ℝ) / S ≤ Bste ω := by
    refine hB0st.1.trans ?_
    rw [Bste]
    have : 0 ≤ (Real.exp (rω ω) - 1) ^ 2 * I := by positivity
    linarith
  obtain ⟨hj, -, -⟩ := idx_spec hn hL
  exact jcell_sound hω' hn hlen hcellAt hpM hBlo hBst.2 hL hl rfl (hall _ hj)

/-- Soundness of `strip`: Lemma 3.3.3 (`η = .282`) on the `ω`-cell. -/
theorem strip_sound {w0 w1 n : ℕ} (h : strip w0 w1 n = true) {ω : ℝ}
    (hω : Mem ω (some ⟨w0, w1⟩)) (hω' : ω ∈ Icc (0 : ℝ) 0.56) : Concl ω :=
  stripCore_sound h (P9S.omegaData_sound hω' hω.1 hω.2) (B0of_sound hω.1 hω.2) hω'

/-! ### The grid -/

/-- **Soundness of the tightened checker**: a covering chain of passing strips proves
Lemma 3.3.3 (`η = .282`). -/
theorem grid_sound2 {g : List (ℕ × ℕ × ℕ)} (hch : chain 0 g = true)
    (hall : ∀ c ∈ g, strip c.1 c.2.1 c.2.2 = true) : lemma41e := by
  have hne : g ≠ [] := by
    rintro rfl; simp [chain, S] at hch
  have cover : ∀ ω ∈ Icc (0 : ℝ) 0.56, ∃ c ∈ g, Mem ω (some ⟨c.1, c.2.1⟩) := fun ω hω => by
    obtain ⟨c, hc, h1, h2⟩ := chain_cover g 0 hch hne ω (by simpa using hω.1) hω.2
    exact ⟨c, hc, h1, h2⟩
  refine ⟨fun ω hω l hl => ?_, fun ω hω L hL l hl => ?_⟩
  · obtain ⟨c, hc, hm⟩ := cover ω hω
    exact (strip_sound (hall c hc) hm hω).1 l hl
  · obtain ⟨c, hc, hm⟩ := cover ω hω
    exact (strip_sound (hall c hc) hm hω).2 L hL l hl

end Dockery.Internal.P9K2
