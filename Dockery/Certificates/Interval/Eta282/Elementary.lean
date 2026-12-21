/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elementary inequalities for the tightened check of Lemma 3.3.3

The real-variable facts behind the tightened checker
(`Dockery.Certificates.Interval.Eta282.Checker`), on the `j`-th `λ`-cell `L = L₀ + θw` (`w = 1/n`,
`0 ≤ θ ≤ 1`):

* `frac_tangent` (a): `L/(1+L) ≤ L₀/(1+L₀) + (L-L₀)/(1+L₀)²` for `L, L₀ ≥ 0`;
* `hq_chord` (b): `h(L) = ((2+L)P + Lv)²/(1+L)` lies below its chord on `[L₀, L₀ + W]`;
* `sq_frac_gain` (c): `(d/u)²(1 + 2δ/u) ≤ (d/(u-δ))²` for `0 ≤ δ < u`;
* (d), (e): the lower bounds `R0`, `R1` of the two branches of (3.3.13) are affine in `θ`
  (`R0_affine`, `R1_affine`) and concave in `P` (`R0_conc`, `R1_conc`); hence a bound at the
  four corners `θ ∈ {0, 1}`, `P ∈ {P₁, P₂}` gives the bound everywhere (`core_bound`).

Lemma (f) (`B_* ≥ μ²/(2B₀)`) is used in `Dockery.Certificates.Interval.Eta282.Assembly`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, Lemma 3.3.3 and
  Appendix B.
-/

@[expose] public section

namespace Dockery.Internal.P9K2

/-- (a) The tangent of `L ↦ L/(1+L)` at `L₀` lies above it. -/
theorem frac_tangent {L L0 : ℝ} (hL : 0 ≤ L) (hL0 : 0 ≤ L0) :
    L / (1 + L) ≤ L0 / (1 + L0) + (L - L0) / (1 + L0) ^ 2 := by
  have h1 : 0 < 1 + L := by linarith
  have h2 : 0 < 1 + L0 := by linarith
  have key : L0 / (1 + L0) + (L - L0) / (1 + L0) ^ 2 - L / (1 + L) =
      (L - L0) ^ 2 / ((1 + L0) ^ 2 * (1 + L)) := by
    field_simp
    ring
  have : 0 ≤ (L - L0) ^ 2 / ((1 + L0) ^ 2 * (1 + L)) := by positivity
  linarith

/-- Convexity of `u ↦ 1/u` on `(0, ∞)`. -/
theorem inv_chord {u0 u1 θ : ℝ} (h0 : 0 < u0) (h1 : 0 < u1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    1 / ((1 - θ) * u0 + θ * u1) ≤ (1 - θ) / u0 + θ / u1 := by
  have hu : 0 < (1 - θ) * u0 + θ * u1 := by
    rcases le_total u0 u1 with h | h
    · nlinarith [mul_nonneg hθ0 (sub_nonneg.2 h)]
    · nlinarith [mul_nonneg (sub_nonneg.2 hθ1) (sub_nonneg.2 h)]
  rw [div_add_div _ _ h0.ne' h1.ne', div_le_div_iff₀ hu (by positivity)]
  nlinarith [mul_nonneg (mul_nonneg hθ0 (sub_nonneg.2 hθ1)) (sq_nonneg (u1 - u0))]

/-- `h(L) = ((2+L)P + Lv)²/(1+L)`, the `L`-dependence of `2ℓ₀/H`. -/
noncomputable def hq (v L P : ℝ) : ℝ := ((2 + L) * P + L * v) ^ 2 / (1 + L)

theorem hq_split {v L P : ℝ} (h : 0 < 1 + L) :
    hq v L P = (P + v) ^ 2 * (1 + L) + 2 * (P + v) * (P - v) + (P - v) ^ 2 * (1 / (1 + L)) := by
  unfold hq
  field_simp
  ring

/-- (b) `h` lies below its chord on `[L₀, L₀ + W]` (`L₀, W ≥ 0`). -/
theorem hq_chord {v L0 W θ P : ℝ} (hL0 : 0 ≤ L0) (hW : 0 ≤ W) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    hq v (L0 + θ * W) P ≤ (1 - θ) * hq v L0 P + θ * hq v (L0 + W) P := by
  have h0 : 0 < 1 + L0 := by linarith
  have h1 : 0 < 1 + (L0 + W) := by linarith
  have hθW : 0 ≤ θ * W := mul_nonneg hθ0 hW
  have h2 : 0 < 1 + (L0 + θ * W) := by linarith
  rw [hq_split h0, hq_split h1, hq_split h2]
  have key := inv_chord h0 h1 hθ0 hθ1
  have e : (1 - θ) * (1 + L0) + θ * (1 + (L0 + W)) = 1 + (L0 + θ * W) := by ring
  rw [e] at key
  have := mul_le_mul_of_nonneg_left key (sq_nonneg (P - v))
  have e2 : (P - v) ^ 2 * ((1 - θ) / (1 + L0) + θ / (1 + (L0 + W))) =
      (1 - θ) * ((P - v) ^ 2 * (1 / (1 + L0))) + θ * ((P - v) ^ 2 * (1 / (1 + (L0 + W)))) := by
    ring
  rw [e2] at this
  nlinarith [this]

/-- `h` is nondecreasing in `v ≥ 0` when `P, L ≥ 0`. -/
theorem hq_mono {v v' L P : ℝ} (hv : 0 ≤ v) (hvv : v ≤ v') (hL : 0 ≤ L) (hP : 0 ≤ P) :
    hq v L P ≤ hq v' L P := by
  unfold hq
  have h1 : 0 < 1 + L := by linarith
  gcongr

/-- (c) `(d/u)²(1 + 2δ/u) ≤ (d/(u-δ))²` for `0 ≤ δ` and `0 < u - δ`. -/
theorem sq_frac_gain {d u δ : ℝ} (hδ : 0 ≤ δ) (hu : 0 < u - δ) :
    (d / u) ^ 2 * (1 + 2 * δ / u) ≤ (d / (u - δ)) ^ 2 := by
  have hu0 : 0 < u := by linarith
  rw [div_pow, div_pow]
  have e : d ^ 2 / u ^ 2 * (1 + 2 * δ / u) = d ^ 2 * (u + 2 * δ) / u ^ 3 := by
    field_simp
  rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
  have key : u ^ 3 - (u + 2 * δ) * (u - δ) ^ 2 = δ ^ 2 * (3 * u - 2 * δ) := by ring
  have : 0 ≤ δ ^ 2 * (3 * u - 2 * δ) := mul_nonneg (sq_nonneg δ) (by linarith)
  have h2 : (u + 2 * δ) * (u - δ) ^ 2 ≤ u ^ 3 := by linarith
  calc d ^ 2 * (u + 2 * δ) * (u - δ) ^ 2 = d ^ 2 * ((u + 2 * δ) * (u - δ) ^ 2) := by ring
    _ ≤ d ^ 2 * u ^ 3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg d)

/-! ### The corner bounds -/

/-- Lower bound of the branch `p + G - K - ℓ₀` on the cell (`θ = n(L - L₀)`). -/
noncomputable def R0 (α βj γ Hh vj L0 w g0 ks P θ : ℝ) : ℝ :=
  P - P ^ 2 * (α + θ * w * βj) + θ * γ -
    Hh * ((1 - θ) * hq vj L0 P + θ * hq vj (L0 + w) P) + g0 - ks

/-- Lower bound of the branch `p + G - K - ℓ₁ - 2(1-L)B_*` on the cell. -/
noncomputable def R1 (α βj γ Hh vj L0 w g0 ks τ0 Bl P θ : ℝ) : ℝ :=
  P - P ^ 2 * (α + θ * w * βj) + θ * γ -
    Hh * (3 * P + vj) ^ 2 * (L0 / (1 + L0) + θ * (w / (1 + L0) ^ 2)) - τ0 + 2 * θ * w * Bl +
      g0 - ks

/-- (d) `R0` is affine in `θ`. -/
theorem R0_affine (α βj γ Hh vj L0 w g0 ks P θ : ℝ) :
    R0 α βj γ Hh vj L0 w g0 ks P θ =
      (1 - θ) * R0 α βj γ Hh vj L0 w g0 ks P 0 + θ * R0 α βj γ Hh vj L0 w g0 ks P 1 := by
  simp only [R0]
  ring

/-- (d) `R1` is affine in `θ`. -/
theorem R1_affine (α βj γ Hh vj L0 w g0 ks τ0 Bl P θ : ℝ) :
    R1 α βj γ Hh vj L0 w g0 ks τ0 Bl P θ =
      (1 - θ) * R1 α βj γ Hh vj L0 w g0 ks τ0 Bl P 0 +
        θ * R1 α βj γ Hh vj L0 w g0 ks τ0 Bl P 1 := by
  simp only [R1]
  ring

/-- A convex combination of two numbers `≥ T` is `≥ T`. -/
theorem le_comb {T a b θ : ℝ} (ha : T ≤ a) (hb : T ≤ b) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    T ≤ (1 - θ) * a + θ * b := by
  have h1 := mul_le_mul_of_nonneg_left ha (sub_nonneg.2 hθ1)
  have h2 := mul_le_mul_of_nonneg_left hb hθ0
  linarith

/-- (e) A function with a nonnegative "concavity defect" on `[P₁, P₂]` is `≥ T` on the segment
if it is `≥ T` at the ends. -/
theorem conc_of_identity {Q : ℝ → ℝ} {P1 P P2 C T : ℝ} (h1 : P1 ≤ P) (h2 : P ≤ P2)
    (hC : 0 ≤ C)
    (hid : (P2 - P1) * Q P - (P2 - P) * Q P1 - (P - P1) * Q P2 =
      (P2 - P) * (P - P1) * (P2 - P1) * C)
    (hT1 : T ≤ Q P1) (hT2 : T ≤ Q P2) : T ≤ Q P := by
  rcases eq_or_lt_of_le (h1.trans h2) with he | hlt
  · have : P = P1 := le_antisymm (he ▸ h2) h1
    rw [this]; exact hT1
  · have hr : 0 ≤ P2 - P := sub_nonneg.2 h2
    have hs : 0 ≤ P - P1 := sub_nonneg.2 h1
    have hd : 0 < P2 - P1 := sub_pos.2 hlt
    have e1 := mul_le_mul_of_nonneg_left hT1 hr
    have e2 := mul_le_mul_of_nonneg_left hT2 hs
    have e3 : 0 ≤ (P2 - P) * (P - P1) * (P2 - P1) * C := by positivity
    have : (P2 - P1) * T ≤ (P2 - P1) * Q P := by nlinarith
    exact le_of_mul_le_mul_left this hd

/-- (e) `R0` is concave in `P`. -/
theorem R0_conc {α βj γ Hh vj L0 w g0 ks θ P1 P P2 T : ℝ} (hα : 0 ≤ α + θ * w * βj)
    (hHh : 0 ≤ Hh) (hL0 : 0 ≤ L0) (hw : 0 ≤ w) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (h1 : P1 ≤ P) (h2 : P ≤ P2) (hT1 : T ≤ R0 α βj γ Hh vj L0 w g0 ks P1 θ)
    (hT2 : T ≤ R0 α βj γ Hh vj L0 w g0 ks P2 θ) : T ≤ R0 α βj γ Hh vj L0 w g0 ks P θ := by
  have hu0 : 0 < 1 + L0 := by linarith
  have hu1 : 0 < 1 + (L0 + w) := by linarith
  refine conc_of_identity (Q := fun P => R0 α βj γ Hh vj L0 w g0 ks P θ)
    (C := (α + θ * w * βj) + Hh * ((1 - θ) * ((2 + L0) ^ 2 / (1 + L0)) +
      θ * ((2 + (L0 + w)) ^ 2 / (1 + (L0 + w))))) h1 h2 ?_ ?_ hT1 hT2
  · have : 0 ≤ 1 - θ := by linarith
    positivity
  · simp only [R0, hq]
    field_simp
    ring

/-- (e) `R1` is concave in `P`. -/
theorem R1_conc {α βj γ Hh vj L0 w g0 ks τ0 Bl θ P1 P P2 T : ℝ} (hα : 0 ≤ α + θ * w * βj)
    (hHh : 0 ≤ Hh) (hL0 : 0 ≤ L0) (hw : 0 ≤ w) (hθ0 : 0 ≤ θ)
    (h1 : P1 ≤ P) (h2 : P ≤ P2) (hT1 : T ≤ R1 α βj γ Hh vj L0 w g0 ks τ0 Bl P1 θ)
    (hT2 : T ≤ R1 α βj γ Hh vj L0 w g0 ks τ0 Bl P2 θ) :
    T ≤ R1 α βj γ Hh vj L0 w g0 ks τ0 Bl P θ := by
  have hu0 : 0 < 1 + L0 := by linarith
  refine conc_of_identity (Q := fun P => R1 α βj γ Hh vj L0 w g0 ks τ0 Bl P θ)
    (C := (α + θ * w * βj) + 9 * Hh * (L0 / (1 + L0) + θ * (w / (1 + L0) ^ 2))) h1 h2 ?_ ?_
    hT1 hT2
  · positivity
  · simp only [R1]
    ring

/-- **The corner argument.** If the lower bounds `R0`, `R1` are `≥ T` at the four corners
`θ ∈ {0, 1}`, `P ∈ {P₁, P₂}`, and the true quantities `G, K, ℓ₀, ℓ₁, B_*` at `L = L₀ + θw`
satisfy the per-cell bounds, then `T ≤ p + G - K - max(ℓ₀, ℓ₁ + 2(1-L)B_*)`. -/
theorem core_bound {p P1 P2 θ α βj γ Hh vj L0 w g0 ks τ0 Bl T G Kl ℓ0 ℓ1 Bst L : ℝ}
    (hp1 : P1 ≤ p) (hp2 : p ≤ P2) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hw : 0 ≤ w) (hL0 : 0 ≤ L0)
    (hα : 0 ≤ α) (hβ : 0 ≤ βj) (hHh : 0 ≤ Hh)
    (hG : θ * γ - p ^ 2 * (α + θ * w * βj) + g0 ≤ G) (hK : Kl ≤ ks)
    (hℓ0 : ℓ0 ≤ Hh * ((1 - θ) * hq vj L0 p + θ * hq vj (L0 + w) p))
    (hℓ1 : ℓ1 ≤ Hh * (3 * p + vj) ^ 2 * (L0 / (1 + L0) + θ * (w / (1 + L0) ^ 2)))
    (hB : 2 * (1 - L) * Bst ≤ τ0 - 2 * θ * w * Bl)
    (hc1 : T ≤ R0 α βj γ Hh vj L0 w g0 ks P1 0 ∧ T ≤ R0 α βj γ Hh vj L0 w g0 ks P1 1 ∧
      T ≤ R1 α βj γ Hh vj L0 w g0 ks τ0 Bl P1 0 ∧ T ≤ R1 α βj γ Hh vj L0 w g0 ks τ0 Bl P1 1)
    (hc2 : T ≤ R0 α βj γ Hh vj L0 w g0 ks P2 0 ∧ T ≤ R0 α βj γ Hh vj L0 w g0 ks P2 1 ∧
      T ≤ R1 α βj γ Hh vj L0 w g0 ks τ0 Bl P2 0 ∧ T ≤ R1 α βj γ Hh vj L0 w g0 ks τ0 Bl P2 1) :
    T ≤ p + G - Kl - max ℓ0 (ℓ1 + 2 * (1 - L) * Bst) := by
  have hα0 : 0 ≤ α + 0 * w * βj := by simpa using hα
  have hα1 : 0 ≤ α + 1 * w * βj := by have := mul_nonneg hw hβ; nlinarith
  have A0 : T ≤ R0 α βj γ Hh vj L0 w g0 ks p θ := by
    rw [R0_affine]
    exact le_comb
      (R0_conc hα0 hHh hL0 hw le_rfl zero_le_one hp1 hp2 hc1.1 hc2.1)
      (R0_conc hα1 hHh hL0 hw zero_le_one le_rfl hp1 hp2 hc1.2.1 hc2.2.1) hθ0 hθ1
  have A1 : T ≤ R1 α βj γ Hh vj L0 w g0 ks τ0 Bl p θ := by
    rw [R1_affine]
    exact le_comb
      (R1_conc hα0 hHh hL0 hw le_rfl hp1 hp2 hc1.2.2.1 hc2.2.2.1)
      (R1_conc hα1 hHh hL0 hw zero_le_one hp1 hp2 hc1.2.2.2 hc2.2.2.2) hθ0 hθ1
  simp only [R0] at A0
  simp only [R1] at A1
  have hm : max ℓ0 (ℓ1 + 2 * (1 - L) * Bst) ≤ p + G - Kl - T := by
    refine max_le ?_ ?_ <;> linarith
  linarith

end Dockery.Internal.P9K2
