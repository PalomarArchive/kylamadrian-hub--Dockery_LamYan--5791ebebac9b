/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Certificates.Interval.EnclosureSoundness
public import Dockery.NestedGroups.Composition.WeightContinuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Soundness of the checker: from passing cells to the computer step at `η = 0.141`

* `omegaCheck_sound`: if `omegaCheck w0 w1 n = true`, then for every `ω ∈ [w0, w1]/S ∩ [0, .56]`:
  `A₁(ω, λ) > 0` for `λ ∈ [0, 1]`, `B₀(ω) > 0`, and the endpoint inequality (3.3.13) at every
  `L ∈ [0, 1]` and every `λ ∈ [L, 1]` (lower Riemann sum for `G(L) = Î_2`, the cell maximum for `K`,
  the upper Riemann sum for the integral in `B_*`; joint paper, Appendix B.2);
* `gridCheck_sound`: `gridCheck g = true → ALG5.lemma41`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, Lemma 3.3.3 and
  Appendix B (B.2–B.4).
-/

public section

namespace Dockery.Internal.P9K

open IvO ALG5 Set Finset

/-! ### Lists of cells -/

theorem allSome_eq : ∀ {L : List (Option CD)} {cs : List CD}, allSome L = some cs →
    cs.map some = L
  | [], cs, h => by simp only [allSome, Option.some.injEq] at h; subst h; rfl
  | none :: _, _, h => by simp [allSome] at h
  | some c :: l, cs, h => by
    simp only [allSome, Option.map_eq_some_iff] at h
    obtain ⟨cs', h', rfl⟩ := h
    simp [allSome_eq h']

/-- The default cell. -/
def cd0 : CD := ⟨0, 0, 0, 0, 0, 0, 0⟩

theorem getD_eq {cs : List CD} {i : ℕ} (h : i < cs.length) : cs.getD i cd0 = cs[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

theorem cells_spec {d : OD} {n : ℕ} {cs : List CD}
    (h : allSome ((List.range n).map (fun i => lamCell d (lamIv n i))) = some cs) :
    cs.length = n ∧ ∀ i < n, lamCell d (lamIv n i) = some (cs.getD i cd0) := by
  have e := allSome_eq h
  have hl : cs.length = n := by simpa using congrArg List.length e
  refine ⟨hl, fun i hi => ?_⟩
  have := congrArg (·[i]?) e
  simp only [List.getElem?_map, List.getElem?_range hi, Option.map_some] at this
  rw [List.getElem?_eq_getElem (hl ▸ hi)] at this
  simp only [Option.map_some, Option.some.injEq] at this
  rw [← this, getD_eq (hl ▸ hi)]

theorem sum_map_take (g : CD → ℕ) (cs : List CD) :
    ∀ j ≤ cs.length, ((cs.take j).map g).sum = ∑ i ∈ range j, g (cs.getD i cd0)
  | 0, _ => by simp
  | j + 1, hj => by
    rw [List.take_add_one, List.map_append, List.sum_append, sum_map_take g cs j (by omega),
      sum_range_succ, List.getElem?_eq_getElem (show j < cs.length by omega)]
    rw [getD_eq (show j < cs.length by omega)]
    simp

theorem gPos_eq (t : ℕ) : ∀ l : List CD, gPos t l = (l.map (gTerm t)).sum
  | [] => rfl
  | c :: l => by simp [gPos, gPos_eq t l]

theorem bSum_eq : ∀ l : List CD, bSum l = (l.map CD.b).sum
  | [] => rfl
  | c :: l => by simp [bSum, bSum_eq l]

theorem qSum_eq : ∀ l : List CD, qSum l = (l.map CD.qq).sum
  | [] => rfl
  | c :: l => by simp [qSum, qSum_eq l]

theorem le_kMax : ∀ {l : List CD} {c : CD}, c ∈ l → c.kk ≤ kMax l
  | [], _, h => by simp at h
  | c' :: l, c, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (le_kMax h).trans (le_max_right _ _)

/-! ### Cell indices -/

/-- The cell of `x ∈ [0, 1]` among `n` cells. -/
noncomputable def idx (n : ℕ) (x : ℝ) : ℕ := min ⌊x * n⌋₊ (n - 1)

theorem idx_spec {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    idx n x < n ∧ (idx n x : ℝ) / n ≤ x ∧ x ≤ ((idx n x : ℝ) + 1) / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hf := Nat.floor_le (mul_nonneg hx.1 hn'.le)
  have hf' := Nat.lt_floor_add_one (x * n)
  refine ⟨by unfold idx; omega, ?_, ?_⟩
  · rw [div_le_iff₀ hn']
    exact le_trans (by exact_mod_cast min_le_left _ _) hf
  · rw [le_div_iff₀ hn']
    unfold idx
    rcases le_total ⌊x * n⌋₊ (n - 1) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]
      have : ((n - 1 : ℕ) : ℝ) + 1 = n := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [this]; nlinarith [hx.2]

theorem idx_mono (n : ℕ) {x y : ℝ} (h : x ≤ y) : idx n x ≤ idx n y :=
  min_le_min (Nat.floor_mono (by gcongr)) le_rfl

theorem mem_lamIv {n i : ℕ} (hn : 0 < n) {l : ℝ} (h1 : (i : ℝ) / n ≤ l)
    (h2 : l ≤ ((i : ℝ) + 1) / n) : Mem l (lamIv n i) := by
  have hS := S_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨?_, ?_⟩
  · calc ((i * S / n : ℕ) : ℝ) / S ≤ ((i : ℝ) * S / n) / S := by
          gcongr; have := natCast_div_le (i * S) n; push_cast at this; exact this
      _ = (i : ℝ) / n := by field_simp
      _ ≤ l := h1
  · calc l ≤ ((i : ℝ) + 1) / n := h2
      _ = (((i : ℝ) + 1) * S / n) / S := by field_simp
      _ ≤ (cdiv ((i + 1) * S) n : ℝ) / S := by
          gcongr; have := le_natCast_cdiv ((i + 1) * S) n hn; push_cast at this; exact this

/-! ### One `ω`-cell -/

/-- The pointwise lower bound of the integrand of `G = Î_2` (3.3.9) on a cell before `L`. -/
theorem gIntegrand_ge {f c d₀ L a dl bb t : ℝ} {q : ℕ} (hf : 0 ≤ f) (ha : a ≤ f * (1 - c) ^ 2 / 2)
    (hd : dl ≤ d₀) (hdl : 0 < dl) (hL : 0 ≤ 1 - L) (ht : 1 - L ≤ t) (hb : f * c ^ 2 / 2 ≤ bb)
    (hq : (q : ℝ) / S ≤ dl / (dl + t)) (hq0 : 0 ≤ (q : ℝ) / S) :
    2 * (a * ((q : ℝ) / S) ^ 2) - 2 * bb ≤
      f * ((1 - c) ^ 2 * d₀ ^ 2 / (d₀ + 1 - L) ^ 2 - c ^ 2) := by
  have hd0 : 0 < d₀ := hdl.trans_le hd
  have hfrac : dl / (dl + t) ≤ d₀ / (d₀ + 1 - L) := by
    have ht0 : 0 ≤ t := hL.trans ht
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hQ : ((q : ℝ) / S) ^ 2 ≤ d₀ ^ 2 / (d₀ + 1 - L) ^ 2 := by
    rw [← div_pow]; exact pow_le_pow_left₀ hq0 (hq.trans hfrac) 2
  have h1 : 0 ≤ f * (1 - c) ^ 2 := by positivity
  have : a * ((q : ℝ) / S) ^ 2 ≤ f * (1 - c) ^ 2 / 2 * (d₀ ^ 2 / (d₀ + 1 - L) ^ 2) := by
    rcases le_total 0 a with ha0 | ha0
    · exact mul_le_mul ha hQ (by positivity) (by positivity)
    · calc a * ((q : ℝ) / S) ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha0 (by positivity)
        _ ≤ _ := by positivity
  have e : f * ((1 - c) ^ 2 * d₀ ^ 2 / (d₀ + 1 - L) ^ 2 - c ^ 2) =
      2 * (f * (1 - c) ^ 2 / 2 * (d₀ ^ 2 / (d₀ + 1 - L) ^ 2)) - 2 * (f * c ^ 2 / 2) := by ring
  rw [e]; linarith

theorem gIntegrand_ge_neg {f c d₀ L bb : ℝ} (hf : 0 ≤ f) (hb : f * c ^ 2 / 2 ≤ bb) :
    -(2 * bb) ≤ f * ((1 - c) ^ 2 * d₀ ^ 2 / (d₀ + 1 - L) ^ 2 - c ^ 2) := by
  have : 0 ≤ f * ((1 - c) ^ 2 * d₀ ^ 2 / (d₀ + 1 - L) ^ 2) := by positivity
  nlinarith

theorem gTerm_le {t : ℕ} {c : CD} (hc : 0 < c.d) :
    (gTerm t c : ℝ) / S ≤ (c.a : ℝ) / S * (((c.d * S / (c.d + t) : ℕ) : ℝ) / S) ^ 2 := by
  have hS := S_pos
  simp only [gTerm, hc, ↓reduceIte]
  set q := c.d * S / (c.d + t)
  have h1 : ((c.a * q / S * q / S : ℕ) : ℝ) ≤ ((c.a * q / S * q : ℕ) : ℝ) / S :=
    natCast_div_le _ _
  have h2 : ((c.a * q / S : ℕ) : ℝ) ≤ ((c.a * q : ℕ) : ℝ) / S := natCast_div_le _ _
  have h3 : ((c.a * q / S * q : ℕ) : ℝ) ≤ ((c.a * q : ℕ) : ℝ) / S * q := by
    push_cast; gcongr; exact_mod_cast h2
  calc ((c.a * q / S * q / S : ℕ) : ℝ) / S ≤ ((c.a * q : ℕ) : ℝ) / S * q / S / S := by
        gcongr; exact h1.trans (by gcongr)
    _ = (c.a : ℝ) / S * ((q : ℝ) / S) ^ 2 := by push_cast; field_simp

/-! ### Riemann sums -/

theorem integral_cell_lower {F : ℝ → ℝ} {a b u : ℝ} (hab : a ≤ b)
    (hF : IntervalIntegrable F MeasureTheory.volume a b) (h : ∀ x ∈ Icc a b, u ≤ F x) :
    (b - a) * u ≤ ∫ x in a..b, F x := by
  have := intervalIntegral.integral_mono_on hab intervalIntegrable_const hF h
  simpa using this

theorem integral_cell_upper {F : ℝ → ℝ} {a b v : ℝ} (hab : a ≤ b)
    (hF : IntervalIntegrable F MeasureTheory.volume a b) (h : ∀ x ∈ Icc a b, F x ≤ v) :
    ∫ x in a..b, F x ≤ (b - a) * v := by
  have := intervalIntegral.integral_mono_on hab hF intervalIntegrable_const h
  simpa using this

theorem integrable_sub {F : ℝ → ℝ} {a b c d : ℝ}
    (hF : IntervalIntegrable F MeasureTheory.volume a b)
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) : IntervalIntegrable F MeasureTheory.volume c d :=
  hF.mono_set (by
    rw [uIcc_of_le (hac.trans (hcd.trans hdb)), uIcc_of_le hcd]
    exact Icc_subset_Icc hac hdb)

theorem cells_sum_eq {F : ℝ → ℝ} {n : ℕ} (hn : 0 < n) {j : ℕ} {L : ℝ} (hjL : (j : ℝ) / n ≤ L)
    (hF : IntervalIntegrable F MeasureTheory.volume 0 L) :
    ∑ i ∈ range j, ∫ x in ((i : ℝ) / n)..(((i + 1 : ℕ) : ℝ) / n), F x =
      ∫ x in (0 : ℝ)..((j : ℝ) / n), F x := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have := intervalIntegral.sum_integral_adjacent_intervals (μ := MeasureTheory.volume) (f := F)
    (a := fun k : ℕ => (k : ℝ) / n) (n := j) (fun k hk => by
      refine integrable_sub hF (by positivity) (by gcongr; linarith) ?_
      refine le_trans ?_ hjL
      gcongr; exact_mod_cast hk)
  simpa using this

/-- Lower Riemann bound on `[0, L]`, `L` in the `j`-th cell. -/
theorem riemann_lower {F : ℝ → ℝ} {n j : ℕ} (hn : 0 < n) {L β : ℝ} (u : ℕ → ℝ)
    (hjL : (j : ℝ) / n ≤ L) (hLj : L ≤ ((j : ℝ) + 1) / n)
    (hF : IntervalIntegrable F MeasureTheory.volume 0 L)
    (hu : ∀ i < j, ∀ x ∈ Icc ((i : ℝ) / n) (((i : ℝ) + 1) / n), u i ≤ F x)
    (hβ : ∀ x ∈ Icc ((j : ℝ) / n) L, -β ≤ F x) (hβ0 : 0 ≤ β) :
    (∑ i ∈ range j, u i) / n - β / n ≤ ∫ x in (0 : ℝ)..L, F x := by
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
  have h2 : -(β / n) ≤ ∫ x in ((j : ℝ) / n)..L, F x := by
    have := integral_cell_lower hjL (integrable_sub hF h0j hjL le_rfl) hβ
    have hw : L - (j : ℝ) / n ≤ 1 / n := by rw [add_div] at hLj; linarith
    have : (L - (j : ℝ) / n) * β ≤ 1 / n * β := by gcongr
    have e : 1 / (n : ℝ) * β = β / n := by ring
    nlinarith
  linarith

/-- Upper Riemann bound on `[0, 1]`. -/
theorem riemann_upper {F : ℝ → ℝ} {n : ℕ} (hn : 0 < n) (v : ℕ → ℝ)
    (hF : IntervalIntegrable F MeasureTheory.volume 0 1)
    (hv : ∀ i < n, ∀ x ∈ Icc ((i : ℝ) / n) (((i : ℝ) + 1) / n), F x ≤ v i) :
    ∫ x in (0 : ℝ)..1, F x ≤ (∑ i ∈ range n, v i) / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have e : ((n : ℝ) / n) = 1 := div_self hn'.ne'
  have := cells_sum_eq (F := F) hn (j := n) (L := 1) e.le hF
  rw [e] at this
  rw [← this, sum_div]
  refine sum_le_sum fun i hi => ?_
  have hi' := mem_range.1 hi
  have hcell : (((i + 1 : ℕ) : ℝ) / n) - (i : ℝ) / n = 1 / n := by push_cast; field_simp; ring
  have hc1 : (i : ℝ) / n ≤ ((i + 1 : ℕ) : ℝ) / n :=
    div_le_div_of_nonneg_right (by push_cast; linarith) hn'.le
  have hc0 : (0 : ℝ) ≤ (i : ℝ) / n := div_nonneg (Nat.cast_nonneg _) hn'.le
  have hc2 : ((i + 1 : ℕ) : ℝ) / n ≤ 1 := by
    rw [div_le_one hn']; exact_mod_cast hi'
  have := integral_cell_upper (v := v i) hc1 (integrable_sub hF hc0 hc1 hc2)
    (fun x hx => hv i hi' x (by push_cast at hx; exact hx))
  rw [hcell] at this; linarith [show 1 / (n : ℝ) * v i = v i / n by ring]

/-! ### One `ω`-cell -/

theorem one_sub_le_t {n j : ℕ} (hn : 0 < n) (hj : j < n) {L : ℝ} (hjL : (j : ℝ) / n ≤ L) :
    1 - L ≤ (cdiv ((n - j) * S) n : ℝ) / S := by
  have hS := S_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := le_natCast_cdiv ((n - j) * S) n hn
  push_cast [Nat.cast_sub hj.le] at h
  calc 1 - L ≤ 1 - (j : ℝ) / n := by linarith
    _ = ((n : ℝ) - j) * S / n / S := by field_simp
    _ ≤ _ := by gcongr

/-- Soundness of `omegaCheckCore` on `ω`-data enclosing the true values at `ω`. -/
theorem omegaCheckCore_sound {d : OD} {n : ℕ} (h : omegaCheckCore d n = true) {ω : ℝ}
    (hOD : P9S.ODSound ω d) (hω' : ω ∈ Icc (0 : ℝ) 0.56) :
    (∀ l ∈ Icc (0 : ℝ) 1, 0 < A₁f ω l ∧ 0 < B₀f ω) ∧
      ∀ L ∈ Icc (0 : ℝ) 1, ∀ l ∈ Icc L 1,
        1 / 10000 ≤ pω ω + Gf ω L - ω * Cbarf ω l ^ 2 / (2 * Af ω l) -
          max (ℓ₀f ω L) (ℓ₁f ω L + 2 * (1 - L) * Bstf ω) := by
  have hS := S_pos
  obtain ⟨-, -, -, hpM, -, -, herM, hB0M, hμM⟩ := id hOD
  simp only [omegaCheckCore] at h
  split at h
  rotate_left
  · cases h
  rename_i cs p B0 hcs hp hB0
  split at h
  rotate_left
  · cases h
  rename_i bst hbst
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hn, hB0pos⟩, hall⟩ := h
  obtain ⟨hlen, hcell⟩ := cells_spec hcs
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [hp] at hpM
  rw [hB0] at hB0M
  have hcellAt : ∀ i < n, ∀ l : ℝ, (i : ℝ) / n ≤ l → l ≤ ((i : ℝ) + 1) / n → _ :=
    fun i hi l h1 h2 => P9S.lamCell_sound (hcell i hi) hω' hOD (mem_lamIv hn h1 h2)
  have hA₁ : ∀ l ∈ Icc (0 : ℝ) 1, 0 < A₁f ω l := fun l hl => by
    obtain ⟨hi, h1, h2⟩ := idx_spec hn hl
    exact (hcellAt _ hi l h1 h2).2.2.2.2.1
  have hB₀ : 0 < B₀f ω := by
    have : (0 : ℝ) < (B0.lo : ℝ) / S := div_pos (by exact_mod_cast hB0pos) hS
    exact this.trans_le hB0M.1
  refine ⟨fun l hl => ⟨hA₁ l hl, hB₀⟩, fun L hL l hl => ?_⟩
  -- the integral in `B_*`
  set I := ∫ l in (0 : ℝ)..1, ω * Cbarf ω l ^ 2 / (2 * A₁f ω l) with hIdef
  have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg zero_le_one fun l hl => by
    have := hA₁ l hl; have := hω'.1; positivity
  have hI1 : I ≤ (cdiv (qSum cs) n : ℝ) / S := by
    have hup := riemann_upper hn (fun i => ((cs.getD i cd0).qq : ℝ) / S)
      (ALG8.intervalIntegrable_costDensity₁ hA₁) fun i hi x hx =>
        (hcellAt i hi x hx.1 hx.2).2.2.2.2.2.1
    have hqN : qSum cs = ∑ i ∈ range n, (cs.getD i cd0).qq := by
      rw [qSum_eq, ← hlen, ← sum_map_take CD.qq cs cs.length le_rfl, List.take_length]
    have hq : (qSum cs : ℝ) = ∑ i ∈ range n, ((cs.getD i cd0).qq : ℝ) := by
      rw [hqN]; push_cast; rfl
    calc I ≤ (∑ i ∈ range n, ((cs.getD i cd0).qq : ℝ) / S) / n := hup
      _ = (qSum cs : ℝ) / n / S := by rw [hq, ← sum_div]; ring
      _ ≤ _ := by gcongr; exact le_natCast_cdiv _ _ hn
  have hIM : Mem I (some ⟨0, cdiv (qSum cs) n⟩) := ⟨by simpa using hI0, hI1⟩
  have hBst : Mem (Bstf ω) (some bst) := by
    rw [← hbst, hB0]
    exact (mem_add (mem_div (mem_sq hμM) (mem_mul (mem_nat 2) hB0M))
      (mem_mul (mem_sq (mem_sub herM mem_one)) hIM)).congr
      (show _ = Bstf ω by rw [Bstf, hIdef]; norm_num)
  have hBst0 : 0 ≤ Bstf ω := hBst.nonneg
  -- the cell of `L`
  obtain ⟨hj, hjL, hLj⟩ := idx_spec hn hL
  set j := idx n L
  have hjc := hall j hj
  have hjlen : j < cs.length := hlen ▸ hj
  have hdrop : cs.drop j = cs.getD j cd0 :: cs.drop (j + 1) := by
    rw [getD_eq hjlen]; exact List.drop_eq_getElem_cons hjlen
  rw [jCheck, hdrop] at hjc
  simp only [decide_eq_true_eq] at hjc
  set cj := cs.getD j cd0
  set t := cdiv ((n - j) * S) n
  obtain ⟨-, -, hbj, -, -, -, hl0, hl1⟩ := hcellAt j hj L hjL hLj
  have ht := one_sub_le_t hn hj hjL
  have hL1 : 0 ≤ 1 - L := by linarith [hL.2]
  -- `K`
  obtain ⟨hi, hi1, hi2⟩ := idx_spec hn ⟨hL.1.trans hl.1, hl.2⟩
  have hji : j ≤ idx n l := idx_mono n hl.1
  have hK : ω * Cbarf ω l ^ 2 / (2 * Af ω l) ≤ (max cj.kk (kMax (cs.drop (j + 1))) : ℝ) / S := by
    refine (hcellAt _ hi l hi1 hi2).2.2.2.1.trans ?_
    gcongr
    have hmem : cs.getD (idx n l) cd0 ∈ cs.drop j := by
      rw [getD_eq (hlen ▸ hi), List.mem_iff_getElem]
      refine ⟨idx n l - j, by simp; omega, ?_⟩
      simp only [List.getElem_drop]; congr 1; omega
    have := le_kMax hmem
    rw [hdrop] at this
    exact_mod_cast this
  -- `G`
  have hG : ((gPos t (cs.take j) : ℝ) - bSum (cs.take j) - cj.b) / S / n ≤ Gf ω L := by
    have hlow := riemann_lower hn (β := 2 * ((cj.b : ℝ) / S))
      (fun i => 2 * ((gTerm t (cs.getD i cd0) : ℝ) / S) - 2 * (((cs.getD i cd0).b : ℝ) / S))
      hjL hLj (ALG8.intervalIntegrable_gIntegrand hω' hL)
      (fun i hij x hx => by
        have hin : i < n := hij.trans hj
        obtain ⟨ha, hd, hb, -⟩ := hcellAt i hin x hx.1 hx.2
        have hx0 : 0 ≤ x := le_trans (by positivity) hx.1
        have hf := (ALG8.ff_pos hω' hx0).le
        by_cases hc : 0 < (cs.getD i cd0).d
        · have hq : (((cs.getD i cd0).d * S / ((cs.getD i cd0).d + t) : ℕ) : ℝ) / S ≤
              ((cs.getD i cd0).d : ℝ) / S / (((cs.getD i cd0).d : ℝ) / S + (t : ℝ) / S) := by
            have hdt : (0 : ℝ) < (cs.getD i cd0).d + t := by positivity
            calc _ ≤ (((cs.getD i cd0).d : ℝ) * S / ((cs.getD i cd0).d + t)) / S := by
                  gcongr
                  have := natCast_div_le ((cs.getD i cd0).d * S) ((cs.getD i cd0).d + t)
                  push_cast at this; exact this
              _ = _ := by field_simp
          have hg := gIntegrand_ge hf ha hd (div_pos (by exact_mod_cast hc) hS) hL1
            (ht.trans le_rfl) hb hq (by positivity)
          have := gTerm_le (t := t) hc
          linarith
        · simp only [gTerm, hc, ↓reduceIte, Nat.cast_zero, zero_div, mul_zero, zero_sub]
          exact gIntegrand_ge_neg hf hb)
      (fun x hx => by
        have hx' : x ≤ ((j : ℝ) + 1) / n := hx.2.trans hLj
        obtain ⟨-, -, hb, -⟩ := hcellAt j hj x hx.1 hx'
        have hx0 : 0 ≤ x := le_trans (by positivity) hx.1
        exact gIntegrand_ge_neg (ALG8.ff_pos hω' hx0).le hb)
      (by positivity)
    have e1 : (gPos t (cs.take j) : ℝ) = ∑ i ∈ range j, (gTerm t (cs.getD i cd0) : ℝ) := by
      rw [gPos_eq, sum_map_take _ cs j hjlen.le]; push_cast; rfl
    have e2 : (bSum (cs.take j) : ℝ) = ∑ i ∈ range j, ((cs.getD i cd0).b : ℝ) := by
      rw [bSum_eq, sum_map_take _ cs j hjlen.le]; push_cast; rfl
    rw [Gf, e1, e2]
    have e3 : (∑ i ∈ range j, (2 * ((gTerm t (cs.getD i cd0) : ℝ) / S) -
        2 * (((cs.getD i cd0).b : ℝ) / S))) = 2 * ((∑ i ∈ range j,
          (gTerm t (cs.getD i cd0) : ℝ) - ∑ i ∈ range j, ((cs.getD i cd0).b : ℝ)) / S) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_div, Finset.mul_sum]
      refine sum_congr rfl fun i _ => by ring
    rw [e3] at hlow
    have e4 : ((∑ i ∈ range j, (gTerm t (cs.getD i cd0) : ℝ) -
        ∑ i ∈ range j, ((cs.getD i cd0).b : ℝ) - cj.b) / S / n) =
        1 / 2 * (2 * ((∑ i ∈ range j, (gTerm t (cs.getD i cd0) : ℝ) -
          ∑ i ∈ range j, ((cs.getD i cd0).b : ℝ)) / S) / n - 2 * ((cj.b : ℝ) / S) / n) := by
      ring
    rw [e4]
    gcongr
  -- the endpoint cost
  have hcost : max (ℓ₀f ω L) (ℓ₁f ω L + 2 * (1 - L) * Bstf ω) ≤
      (max cj.l0 (cj.l1 + cdiv (2 * t * bst.hi) S) : ℝ) / S := by
    have h2 : 2 * (1 - L) * Bstf ω ≤ (cdiv (2 * t * bst.hi) S : ℝ) / S := by
      calc 2 * (1 - L) * Bstf ω ≤ 2 * ((t : ℝ) / S) * ((bst.hi : ℝ) / S) := by
            gcongr; exact hBst.2
        _ = ((2 * t * bst.hi : ℕ) : ℝ) / S / S := by push_cast; ring
        _ ≤ _ := cdiv_S_bound _
    rw [← max_div_div_right hS.le]
    refine max_le_max hl0 ?_
    rw [add_div]; linarith
  -- the check, divided by `nS`
  have hR := (Nat.cast_le (α := ℝ)).2 hjc
  push_cast at hR
  have hkey : (cdiv S 10000 : ℝ) / S ≤ ((gPos t (cs.take j) : ℝ) - bSum (cs.take j) - cj.b) / S / n
      + (p.lo : ℝ) / S - (max cj.kk (kMax (cs.drop (j + 1))) : ℝ) / S -
        (max cj.l0 (cj.l1 + cdiv (2 * t * bst.hi) S) : ℝ) / S := by
    rw [div_le_iff₀ hS]
    have e : (((gPos t (cs.take j) : ℝ) - bSum (cs.take j) - cj.b) / S / n + (p.lo : ℝ) / S -
        (max cj.kk (kMax (cs.drop (j + 1))) : ℝ) / S -
        (max cj.l0 (cj.l1 + cdiv (2 * t * bst.hi) S) : ℝ) / S) * S =
        (((gPos t (cs.take j) : ℝ) - bSum (cs.take j) - cj.b) + n * p.lo -
          n * (max cj.kk (kMax (cs.drop (j + 1))) : ℝ) -
          n * (max cj.l0 (cj.l1 + cdiv (2 * t * bst.hi) S) : ℝ)) / n := by
      field_simp
    rw [e, le_div_iff₀ hn']
    linarith
  have h10 : (1 : ℝ) / 10000 ≤ (cdiv S 10000 : ℝ) / S := by
    have := le_natCast_cdiv S 10000 (by norm_num)
    rw [le_div_iff₀ hS]; push_cast at this ⊢; linarith
  have hpl := hpM.1
  linarith

/-- Soundness of `omegaCheck`: the computer step on the `ω`-cell. -/
theorem omegaCheck_sound {w0 w1 n : ℕ} (h : omegaCheck w0 w1 n = true) {ω : ℝ}
    (hω : Mem ω (some ⟨w0, w1⟩)) (hω' : ω ∈ Icc (0 : ℝ) 0.56) :
    (∀ l ∈ Icc (0 : ℝ) 1, 0 < A₁f ω l ∧ 0 < B₀f ω) ∧
      ∀ L ∈ Icc (0 : ℝ) 1, ∀ l ∈ Icc L 1,
        1 / 10000 ≤ pω ω + Gf ω L - ω * Cbarf ω l ^ 2 / (2 * Af ω l) -
          max (ℓ₀f ω L) (ℓ₁f ω L + 2 * (1 - L) * Bstf ω) :=
  omegaCheckCore_sound h (P9S.omegaData_sound hω' hω.1 hω.2) hω'

/-! ### The grid -/

theorem chain_cover : ∀ (cells : List (ℕ × ℕ × ℕ)) (a : ℕ), chain a cells = true →
    cells ≠ [] → ∀ ω : ℝ, (a : ℝ) / S ≤ ω → ω ≤ 0.56 →
      ∃ c ∈ cells, (c.1 : ℝ) / S ≤ ω ∧ ω ≤ (c.2.1 : ℝ) / S
  | [], _, _, hne, _, _, _ => absurd rfl hne
  | c :: l, a, h, _, ω, haω, hω => by
    simp only [chain, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hc : ω ≤ (c.2.1 : ℝ) / S
    · refine ⟨c, List.mem_cons_self, ?_, hc⟩
      refine le_trans ?_ haω
      gcongr; exact_mod_cast h.1
    · rw [not_le] at hc
      rcases l with _ | ⟨c', l'⟩
      · simp only [chain, decide_eq_true_eq] at h
        have : (56 : ℝ) * S ≤ 100 * c.2.1 := by exact_mod_cast h.2
        have hS := S_pos
        have : (0.56 : ℝ) ≤ (c.2.1 : ℝ) / S := by
          rw [le_div_iff₀ hS]; norm_num; linarith
        linarith
      · obtain ⟨c'', hm, h1, h2⟩ := chain_cover (c' :: l') c.2.1 h.2 (List.cons_ne_nil _ _) ω
          hc.le hω
        exact ⟨c'', List.mem_cons_of_mem _ hm, h1, h2⟩

/-- **Soundness of the checker**, in split form (one kernel check per `ω`-cell): a covering
chain of passing `ω`-cells proves the computer step (in the form `ALG5.lemma41`, which is
`Dockery.InputP9` by `Iff.rfl`). -/
theorem grid_sound {g : List (ℕ × ℕ × ℕ)} (hch : chain 0 g = true)
    (hall : ∀ c ∈ g, omegaCheck c.1 c.2.1 c.2.2 = true) : lemma41 := by
  have hne : g ≠ [] := by
    rintro rfl; simp [chain, S] at hch
  have cover : ∀ ω ∈ Icc (0 : ℝ) 0.56, ∃ c ∈ g, Mem ω (some ⟨c.1, c.2.1⟩) := fun ω hω => by
    obtain ⟨c, hc, h1, h2⟩ := chain_cover g 0 hch hne ω (by simpa using hω.1) hω.2
    exact ⟨c, hc, h1, h2⟩
  refine ⟨fun ω hω l hl => ?_, fun ω hω L hL l hl => ?_⟩
  · obtain ⟨c, hc, hm⟩ := cover ω hω
    exact (omegaCheck_sound (hall c hc) hm hω).1 l hl
  · obtain ⟨c, hc, hm⟩ := cover ω hω
    exact (omegaCheck_sound (hall c hc) hm hω).2 L hL l hl

/-- **Soundness of the checker**: a passing grid proves the computer step at `η = 0.141`. -/
theorem gridCheck_sound {g : List (ℕ × ℕ × ℕ)} (h : gridCheck g = true) : lemma41 := by
  simp only [gridCheck, Bool.and_eq_true, List.all_eq_true] at h
  exact grid_sound h.1 h.2

end Dockery.Internal.P9K
