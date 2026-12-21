/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Certificates.Bernstein.Casteljau
public import Dockery.Certificates.Bernstein.MonomialToBernstein
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Bernstein subdivision checker of Appendix D

`check P c n` decides (by kernel evaluation) a sufficient condition for `c < P(u, v)` on
`[0, 1]²`, following Appendix D: the tensor Bernstein coefficients (D.2) of `P` are computed
exactly; a rectangle is accepted if all its coefficients exceed `c`; otherwise it is halved by
de Casteljau subdivision at the midpoint, alternately in `u` and in `v` (starting with `u`), and
the check fails if a corner coefficient (a value of `P`) is at most `c` or if the depth `n` is
reached.

For speed in the kernel the coefficients on the rectangles are integers with a common positive
denominator `S`: the rational coefficients of (D.2) are multiplied by the least common multiple
of their denominators, and the subdivision uses sums instead of averages (`Casteljau.lean`),
which multiplies `S` by `2^m` (`2^n`) at a subdivision in `u` (in `v`).

Main statement: `check_sound`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, Lemma 4.6.1 and Appendix D, (D.2) and the subdivision
  check.
-/

@[expose] public section

namespace Dockery.Internal.CertA

/-! ### The checker -/

/-- `2^k a` on integers. -/
def scZ (k : ℕ) (a : ℤ) : ℤ := Int.ofNat (2 ^ k) * a

/-- `2^k r` on integer rows. -/
def scRowZ (k : ℕ) (r : List ℤ) : List ℤ := r.map (scZ k)

/-- Sum of two integer rows. -/
def addRowZ (r s : List ℤ) : List ℤ := List.zipWith (· + ·) r s

/-- Lower half in `u` (the rows are indexed by the `u`-degree). -/
def splitUL (B : List (List ℤ)) : List (List ℤ) := leftAux addRowZ scRowZ B.length B

/-- Upper half in `u`. -/
def splitUR (B : List (List ℤ)) : List (List ℤ) := rightAux addRowZ scRowZ B.length B

/-- Lower half in `v`. -/
def splitVL (B : List (List ℤ)) : List (List ℤ) :=
  B.map fun r => leftAux (· + ·) scZ r.length r

/-- Upper half in `v`. -/
def splitVR (B : List (List ℤ)) : List (List ℤ) :=
  B.map fun r => rightAux (· + ·) scZ r.length r

/-- `c < x / S`, decided in integers. -/
def gtT (c : ℚ) (S : ℕ) (x : ℤ) : Bool := decide (c.num * S < c.den * x)

/-- All coefficients exceed the threshold. -/
def allGt (c : ℚ) (B : List (List ℤ)) (S : ℕ) : Bool := B.all fun r => r.all (gtT c S)

/-- The four corner coefficients (values of the polynomial) exceed the threshold. -/
def cornerOK (c : ℚ) (B : List (List ℤ)) (S : ℕ) : Bool :=
  gtT c S ((B.headD []).headD 0) && gtT c S ((B.headD []).getLastD 0) &&
    gtT c S ((B.getLastD []).headD 0) && gtT c S ((B.getLastD []).getLastD 0)

/-- The recursive subdivision: at most `k` further halvings, the next one in `u` if `d`. -/
def go (c : ℚ) : ℕ → Bool → List (List ℤ) → ℕ → Bool
  | 0, _, B, S => allGt c B S
  | k + 1, d, B, S => allGt c B S || (cornerOK c B S &&
      if d then
        go c k false (splitUL B) (S * 2 ^ (B.length - 1)) &&
          go c k false (splitUR B) (S * 2 ^ (B.length - 1))
      else
        go c k true (splitVL B) (S * 2 ^ ((B.headD []).length - 1)) &&
          go c k true (splitVR B) (S * 2 ^ ((B.headD []).length - 1)))

/-- Least common multiple of the denominators of a rational array. -/
def lcmDen (B : List (List ℚ)) : ℕ :=
  B.foldr (fun r acc => r.foldr (fun q a => Nat.lcm q.den a) acc) 1

/-- The integer array `S B`. -/
def toInt (S : ℕ) (B : List (List ℚ)) : List (List ℤ) :=
  B.map (·.map fun q : ℚ => (q * (S : ℚ)).num)

/-- All entries of `S B` are integers. -/
def intOK (S : ℕ) (B : List (List ℚ)) : Bool :=
  B.all (·.all fun q : ℚ => (q * (S : ℚ)).den == 1)

/-- **The checker** of Appendix D: polynomial `P`, threshold `c`, maximal depth `n`. -/
def check (P : Poly2) (c : ℚ) (n : ℕ) : Bool :=
  decide (0 < lcmDen (toBern P)) && intOK (lcmDen (toBern P)) (toBern P) &&
    go c n true (toInt (lcmDen (toBern P)) (toBern P)) (lcmDen (toBern P))

/-! ### Soundness -/

/-- The value `(1/S) ∑ B_ij bern_i(u) bern_j(v)` of an integer array with denominator `S`. -/
noncomputable def valZ (B : List (List ℤ)) (S : ℕ) (u v : ℝ) : ℝ :=
  bev (B.map fun r => bev (r.map (fun z : ℤ => (z : ℝ))) v) u / S

/-- `B` has `m + 1` rows of length `n + 1`. -/
def Shape {α : Type*} (B : List (List α)) (m n : ℕ) : Prop :=
  B.length = m + 1 ∧ ∀ r ∈ B, r.length = n + 1

theorem cast_scZ (k : ℕ) (a : ℤ) : ((scZ k a : ℤ) : ℝ) = scR k (a : ℝ) := by
  simp [scZ, scR]

theorem map_cast_zipWithZ (r s : List ℤ) :
    (List.zipWith (· + ·) r s).map (fun z : ℤ => (z : ℝ)) =
      List.zipWith (· + ·) (r.map (fun z : ℤ => (z : ℝ))) (s.map (fun z : ℤ => (z : ℝ))) := by
  induction r generalizing s with
  | nil => simp
  | cons a r ih => cases s <;> simp [ih]

theorem rowZ_add {r s : List ℤ} (h : r.length = s.length) (v : ℝ) :
    bev ((addRowZ r s).map (fun z : ℤ => (z : ℝ))) v =
      bev (r.map (fun z : ℤ => (z : ℝ))) v + bev (s.map (fun z : ℤ => (z : ℝ))) v := by
  rw [addRowZ, map_cast_zipWithZ, bev_zipWith_add (by simp [h])]

theorem rowZ_sc (k : ℕ) (r : List ℤ) (v : ℝ) :
    bev ((scRowZ k r).map (fun z : ℤ => (z : ℝ))) v =
      scR k (bev (r.map (fun z : ℤ => (z : ℝ))) v) := by
  rw [scR, ← bev_map_mul, scRowZ, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun a _ => ?_
  simp [cast_scZ, scR]

/-- The one-variable integer halves, mapped to the reals. -/
theorem map_cast_leftAux (k : ℕ) (r : List ℤ) :
    (leftAux (· + ·) scZ k r).map (fun z : ℤ => (z : ℝ)) =
      leftR k (r.map (fun z : ℤ => (z : ℝ))) :=
  map_leftAux (P := fun _ => True) (fun _ _ _ _ => trivial) (fun a b _ _ => Int.cast_add a b)
    (fun k a _ => cast_scZ k a) k r (fun _ _ => trivial)

theorem map_cast_rightAux (k : ℕ) (r : List ℤ) :
    (rightAux (· + ·) scZ k r).map (fun z : ℤ => (z : ℝ)) =
      rightR k (r.map (fun z : ℤ => (z : ℝ))) :=
  map_rightAux (P := fun _ => True) (fun _ _ _ _ => trivial) (fun a b _ _ => Int.cast_add a b)
    (fun k a _ => cast_scZ k a) k r (fun _ _ => trivial)

section Split

variable {B : List (List ℤ)} {m n : ℕ}

theorem rowClosed_add (a b : List ℤ) (ha : a.length = n + 1) (hb : b.length = n + 1) :
    (addRowZ a b).length = n + 1 := by
  simp [addRowZ, ha, hb]

theorem rowClosed_sc (k : ℕ) (a : List ℤ) (ha : a.length = n + 1) :
    (scRowZ k a).length = n + 1 := by
  simp [scRowZ, ha]

theorem shape_splitUL (h : Shape B m n) : Shape (splitUL B) m n := by
  refine ⟨?_, ?_⟩
  · rw [splitUL, length_leftAux _ _ _ _ rfl, h.1]
  · exact forall_leftAux (P := fun r : List ℤ => r.length = n + 1) (rowClosed_add)
      (rowClosed_sc) _ B h.2

theorem shape_splitUR (h : Shape B m n) : Shape (splitUR B) m n := by
  refine ⟨?_, ?_⟩
  · rw [splitUR, length_rightAux _ _ _ _ rfl, h.1]
  · exact forall_rightAux (P := fun r : List ℤ => r.length = n + 1) (rowClosed_add)
      (rowClosed_sc) _ B h.2

theorem shape_splitVL (h : Shape B m n) : Shape (splitVL B) m n := by
  refine ⟨by rw [splitVL, List.length_map, h.1], fun r hr => ?_⟩
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
  rw [length_leftAux _ _ _ _ rfl, h.2 s hs]

theorem shape_splitVR (h : Shape B m n) : Shape (splitVR B) m n := by
  refine ⟨by rw [splitVR, List.length_map, h.1], fun r hr => ?_⟩
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
  rw [length_rightAux _ _ _ _ rfl, h.2 s hs]

theorem map_splitUL (h : Shape B m n) (v : ℝ) :
    (splitUL B).map (fun r => bev (r.map (fun z : ℤ => (z : ℝ))) v) =
      leftR (m + 1) (B.map fun r => bev (r.map (fun z : ℤ => (z : ℝ))) v) := by
  rw [splitUL, h.1]
  exact map_leftAux (P := fun r : List ℤ => r.length = n + 1) rowClosed_add
    (fun a b ha hb => rowZ_add (ha.trans hb.symm) v) (fun k a _ => rowZ_sc k a v) _ B h.2

theorem map_splitUR (h : Shape B m n) (v : ℝ) :
    (splitUR B).map (fun r => bev (r.map (fun z : ℤ => (z : ℝ))) v) =
      rightR (m + 1) (B.map fun r => bev (r.map (fun z : ℤ => (z : ℝ))) v) := by
  rw [splitUR, h.1]
  exact map_rightAux (P := fun r : List ℤ => r.length = n + 1) rowClosed_add
    (fun a b ha hb => rowZ_add (ha.trans hb.symm) v) (fun k a _ => rowZ_sc k a v) _ B h.2

theorem valZ_splitUL (h : Shape B m n) (S : ℕ) (u v : ℝ) :
    valZ (splitUL B) (S * 2 ^ m) u v = valZ B S (u / 2) v := by
  rw [valZ, valZ, map_splitUL h, bev_leftR m _ (by rw [List.length_map, h.1])]
  push_cast
  rcases eq_or_ne (S : ℝ) 0 with hS | hS
  · simp [hS]
  · field_simp

theorem valZ_splitUR (h : Shape B m n) (S : ℕ) (u v : ℝ) :
    valZ (splitUR B) (S * 2 ^ m) u v = valZ B S ((1 + u) / 2) v := by
  rw [valZ, valZ, map_splitUR h, bev_rightR m _ (by rw [List.length_map, h.1])]
  push_cast
  rcases eq_or_ne (S : ℝ) 0 with hS | hS
  · simp [hS]
  · field_simp

theorem valZ_splitVL (h : Shape B m n) (S : ℕ) (u v : ℝ) :
    valZ (splitVL B) (S * 2 ^ n) u v = valZ B S u (v / 2) := by
  have hmap : (splitVL B).map (fun r => bev (r.map (fun z : ℤ => (z : ℝ))) v) =
      (B.map fun r => bev (r.map (fun z : ℤ => (z : ℝ))) (v / 2)).map ((2 : ℝ) ^ n * ·) := by
    rw [splitVL, List.map_map, List.map_map]
    refine List.map_congr_left fun r hr => ?_
    rw [Function.comp_apply, Function.comp_apply, h.2 r hr, map_cast_leftAux,
      bev_leftR n _ (by rw [List.length_map, h.2 r hr])]
  rw [valZ, valZ, hmap, bev_map_mul]
  push_cast
  rcases eq_or_ne (S : ℝ) 0 with hS | hS
  · simp [hS]
  · field_simp

theorem valZ_splitVR (h : Shape B m n) (S : ℕ) (u v : ℝ) :
    valZ (splitVR B) (S * 2 ^ n) u v = valZ B S u ((1 + v) / 2) := by
  have hmap : (splitVR B).map (fun r => bev (r.map (fun z : ℤ => (z : ℝ))) v) =
      (B.map fun r => bev (r.map (fun z : ℤ => (z : ℝ))) ((1 + v) / 2)).map
        ((2 : ℝ) ^ n * ·) := by
    rw [splitVR, List.map_map, List.map_map]
    refine List.map_congr_left fun r hr => ?_
    rw [Function.comp_apply, Function.comp_apply, h.2 r hr, map_cast_rightAux,
      bev_rightR n _ (by rw [List.length_map, h.2 r hr])]
  rw [valZ, valZ, hmap, bev_map_mul]
  push_cast
  rcases eq_or_ne (S : ℝ) 0 with hS | hS
  · simp [hS]
  · field_simp

end Split

theorem gtT_sound {c : ℚ} {S : ℕ} {x : ℤ} (h : gtT c S x = true) :
    (c : ℝ) * S < x := by
  have h' : ((c.num * S : ℤ) : ℝ) < ((c.den * x : ℤ) : ℝ) := by
    exact_mod_cast of_decide_eq_true h
  push_cast at h'
  have hd : (0 : ℝ) < c.den := by exact_mod_cast c.den_pos
  rw [Rat.cast_def]
  rw [div_mul_eq_mul_div, div_lt_iff₀ hd]
  linarith

theorem allGt_sound {c : ℚ} {B : List (List ℤ)} {S m n : ℕ} (hB : Shape B m n) (hS : 0 < S)
    (h : allGt c B S = true) {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v)
    (hv1 : v ≤ 1) : (c : ℝ) < valZ B S u v := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  rw [valZ, lt_div_iff₀ hS']
  have hrow : ∀ r ∈ B, (c : ℝ) * S < bev (r.map (fun z : ℤ => (z : ℝ))) v := by
    intro r hr
    have hall : ∀ x ∈ r, gtT c S x = true := List.all_eq_true.mp
      (List.all_eq_true.mp h r hr)
    refine lt_bev (by rw [← List.length_pos_iff, List.length_map, hB.2 r hr]; omega)
      (fun y hy => ?_) hv0 hv1
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact gtT_sound (hall x hx)
  refine lt_bev (by rw [← List.length_pos_iff, List.length_map, hB.1]; omega)
    (fun y hy => ?_) hu0 hu1
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy
  exact hrow r hr

theorem headD_length {B : List (List ℤ)} {m n : ℕ} (hB : Shape B m n) :
    (B.headD []).length - 1 = n := by
  match B, hB with
  | r :: _, hB => rw [List.headD_cons, hB.2 r (by simp)]; rfl

/-- Soundness of the recursive subdivision. -/
theorem go_sound (c : ℚ) (k : ℕ) :
    ∀ (d : Bool) (B : List (List ℤ)) (S m n : ℕ), Shape B m n → 0 < S →
      go c k d B S = true → ∀ u v : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 →
        (c : ℝ) < valZ B S u v := by
  induction k with
  | zero => intro d B S m n hB hS h u v hu0 hu1 hv0 hv1
            exact allGt_sound hB hS h hu0 hu1 hv0 hv1
  | succ k ih =>
    intro d B S m n hB hS h u v hu0 hu1 hv0 hv1
    rw [go, Bool.or_eq_true] at h
    rcases h with h | h
    · exact allGt_sound hB hS h hu0 hu1 hv0 hv1
    rw [Bool.and_eq_true] at h
    have hS2 : ∀ j, 0 < S * 2 ^ j := fun j => Nat.mul_pos hS (by positivity)
    cases d with
    | true =>
      simp only [↓reduceIte, Bool.and_eq_true] at h
      rw [hB.1, Nat.add_sub_cancel] at h
      obtain ⟨-, hL, hR⟩ := h
      rcases le_or_gt u (1 / 2) with hu | hu
      · have := ih false _ _ m n (shape_splitUL hB) (hS2 m) hL (2 * u) v (by linarith)
          (by linarith) hv0 hv1
        rwa [valZ_splitUL hB, mul_div_cancel_left₀ u two_ne_zero] at this
      · have := ih false _ _ m n (shape_splitUR hB) (hS2 m) hR (2 * u - 1) v (by linarith)
          (by linarith) hv0 hv1
        rwa [valZ_splitUR hB, show (1 + (2 * u - 1)) / 2 = u by ring] at this
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
      rw [headD_length hB] at h
      obtain ⟨-, hL, hR⟩ := h
      rcases le_or_gt v (1 / 2) with hv | hv
      · have := ih true _ _ m n (shape_splitVL hB) (hS2 n) hL u (2 * v) hu0 hu1
          (by linarith) (by linarith)
        rwa [valZ_splitVL hB, mul_div_cancel_left₀ v two_ne_zero] at this
      · have := ih true _ _ m n (shape_splitVR hB) (hS2 n) hR u (2 * v - 1) hu0 hu1
          (by linarith) (by linarith)
        rwa [valZ_splitVR hB, show (1 + (2 * v - 1)) / 2 = v by ring] at this

theorem cast_num_mul {q : ℚ} {S : ℕ} (h : (q * (S : ℚ)).den = 1) :
    (((q * (S : ℚ)).num : ℤ) : ℝ) = (S : ℝ) * (q : ℝ) := by
  have h' := (Rat.den_eq_one_iff _).mp h
  have : (((q * (S : ℚ)).num : ℤ) : ℝ) = ((((q * (S : ℚ)).num : ℤ) : ℚ) : ℝ) := by
    push_cast; rfl
  rw [this, h']
  push_cast; ring

theorem valZ_toInt {S : ℕ} {B : List (List ℚ)} (hS : 0 < S) (h : intOK S B = true)
    (u v : ℝ) : valZ (toInt S B) S u v = val2Q B u v := by
  have hS' : (S : ℝ) ≠ 0 := by exact_mod_cast hS.ne'
  have hmap : (toInt S B).map (fun r => bev (r.map (fun z : ℤ => (z : ℝ))) v) =
      (B.map fun r => bev (r.map (fun q : ℚ => (q : ℝ))) v).map ((S : ℝ) * ·) := by
    rw [toInt, List.map_map, List.map_map]
    refine List.map_congr_left fun r hr => ?_
    have hall : ∀ q ∈ r, (q * (S : ℚ)).den = 1 := fun q hq => by
      have := List.all_eq_true.mp (List.all_eq_true.mp h r hr) q hq
      simpa using this
    rw [Function.comp_apply, Function.comp_apply, List.map_map, ← bev_map_mul, List.map_map]
    congr 1
    refine List.map_congr_left fun q hq => ?_
    exact cast_num_mul (hall q hq)
  rw [valZ, hmap, bev_map_mul, val2Q]
  field_simp

theorem shape_toInt {S : ℕ} {B : List (List ℚ)} {m n : ℕ} (h : Shape B m n) :
    Shape (toInt S B) m n := by
  refine ⟨by rw [toInt, List.length_map, h.1], fun r hr => ?_⟩
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
  rw [List.length_map, h.2 s hs]

theorem shape_toBern (P : Poly2) :
    Shape (toBern P) ((nonemptyRows P).length - 1) (width (nonemptyRows P) - 1) := by
  obtain ⟨h1, h2⟩ := toBern_shape P
  have := length_nonemptyRows_pos P
  have := one_le_width (nonemptyRows P)
  exact ⟨by omega, fun r hr => by rw [h2 r hr]; omega⟩

/-- **Soundness of the checker**: if `check P c n` succeeds, then `c < P(u, v)` on `[0, 1]²`. -/
theorem check_sound {P : Poly2} {c : ℚ} {n : ℕ} (h : check P c n = true) (u v : ℝ)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) : (c : ℝ) < P.evalR u v := by
  rw [check, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨hS, hint⟩, hgo⟩ := h
  have hS' := of_decide_eq_true hS
  have := go_sound c n true _ _ _ _ (shape_toInt (shape_toBern P)) hS' hgo u v hu0 hu1 hv0 hv1
  rwa [valZ_toInt hS' hint, val2Q_toBern] at this

end Dockery.Internal.CertA
