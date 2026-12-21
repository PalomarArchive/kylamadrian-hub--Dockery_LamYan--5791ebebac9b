/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Pointwise core of a density estimate with a truncation weight `t∗`

PDE-free algebra behind a density estimate `B_c ≥ c₁ ∫ (θ²R² + dθ|W|²)` (the density inequality
(2.2) of the joint paper), proved here by truncations and a weight `t∗(y)`, `y = log(θ/θ∗)`,
under the two conditions `1 + t∗(1 - m/θ) ≥ ε₀` and
`4c dt∗/dy ≥ (1 + ε₀) max{1, (2t∗ - 1)²}`. With `R = S/θ - 1 > -1`,
`W = ∇ log (1 + R)` and `g = ∇θ`, the integrand of `B_c` (joint paper, (2.1)) is
`θ²R² + dθc|W|² - dR ∇θ·W` (`bcIntegrand`). Two integrations by parts, supplied by the PDE
layer, replace it by `ibpIntegrand` (see `ibpIntegrand_eq`: the difference is the sum of
`ibpTermPlus` and `ibpTermMinus`, whose integrals over `Ω` vanish), and
`ibpIntegrand_lower_bound` is the pointwise inequality `ibpIntegrand ≥ c₁ (θ²R² + dθ|W|²)`.

* `jPlus`: the truncation `J₊(R) = R - log (1 + R)` for `R ≥ 0`, `0` below; bounds
  `0 ≤ J₊ ≤ (max R 0)²/2` and the derivative `max R 0 / (1 + R)`, continuous on `R > -1`.
* `hasDerivAt_min_zero_sq`: the truncation `min R 0 ^ 2` is `C¹` with derivative `2 min R 0`.
* `quadForm_lower_bound`: the eigenvalue bound for `c|X|² + e|Y|² + μ X·Y`.
* `mixedCoeff_sq_le`: `μ² ≤ max 1 (2t∗ - 1)²` for `μ = 2(1 + R)t∗ - 1`, `-1 < R < 0`.

## References
* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §2.1, (2.1), (2.2).
-/

public section

namespace Dockery.Internal.ALG1

open Real

/-! ### The truncation `J₊` -/

/-- The truncation `J₊`: `J₊ = R - log(1 + R)` on `{R ≥ 0}`, extended by zero for `R < 0`. -/
@[expose] noncomputable def jPlus (R : ℝ) : ℝ := if 0 ≤ R then R - log (1 + R) else 0

lemma jPlus_nonneg (R : ℝ) : 0 ≤ jPlus R := by
  unfold jPlus
  split_ifs with h
  · have := log_le_sub_one_of_pos (show 0 < 1 + R by linarith)
    linarith
  · exact le_rfl

/-- `R - R²/2 ≤ log (1 + R)` for `R ≥ 0`. -/
lemma sub_sq_div_two_le_log_one_add {R : ℝ} (hR : 0 ≤ R) : R - R ^ 2 / 2 ≤ log (1 + R) := by
  let g : ℝ → ℝ := fun x => log (1 + x) - x + x ^ 2 / 2
  have hd : ∀ x : ℝ, 0 ≤ x → HasDerivAt g ((1 + x)⁻¹ - 1 + x) x := by
    intro x hx
    have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 x := (hasDerivAt_id x).const_add 1
    have h3 := ((h1.log (by linarith)).sub (hasDerivAt_id' x)).add
      ((hasDerivAt_pow 2 x).div_const 2)
    refine h3.congr_deriv ?_
    have : (1 + x) ≠ 0 := by linarith
    field_simp
    ring
  have hmono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact (hd x (le_of_lt hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx' : 0 < x := hx
      rw [(hd x hx'.le).deriv]
      have h1x : 0 < 1 + x := by linarith
      rw [show (1 + x)⁻¹ - 1 + x = x ^ 2 / (1 + x) by field_simp; ring]
      positivity
  have := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hR) hR
  simp only [g, add_zero, log_one, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div] at this
  linarith

/-- `0 ≤ J₊ ≤ (max{R, 0})²/2` (upper bound). -/
lemma jPlus_le (R : ℝ) : jPlus R ≤ (max R 0) ^ 2 / 2 := by
  unfold jPlus
  split_ifs with h
  · rw [max_eq_left h]
    linarith [sub_sq_div_two_le_log_one_add h]
  · positivity

lemma jPlus_of_nonpos {R : ℝ} (hR : R ≤ 0) : jPlus R = 0 := by
  unfold jPlus
  split_ifs with h
  · have : R = 0 := le_antisymm hR h
    simp [this]
  · rfl

/-- The truncation `J₊` is differentiable on `R > -1` with derivative `max R 0 / (1 + R)`
(so `R W = ∇(J₊ ∘ R)` on `{R ≥ 0}`, where `W = ∇R/(1 + R)`). -/
lemma hasDerivAt_jPlus {R : ℝ} (hR : -1 < R) :
    HasDerivAt jPlus (max R 0 / (1 + R)) R := by
  have hpos : ∀ x : ℝ, -1 < x → HasDerivAt (fun x : ℝ => x - log (1 + x)) (x / (1 + x)) x := by
    intro x hx
    have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 x := (hasDerivAt_id x).const_add 1
    refine ((hasDerivAt_id' x).sub (h1.log (by linarith))).congr_deriv ?_
    have : (1 + x) ≠ 0 := by linarith
    field_simp
    ring
  rcases lt_trichotomy R 0 with h | h | h
  · rw [max_eq_right h.le, zero_div]
    apply (hasDerivAt_const R (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds h] with x hx
    exact jPlus_of_nonpos (le_of_lt hx)
  · subst h
    simp only [max_self, zero_div]
    have hr : HasDerivWithinAt jPlus 0 (Set.Ici 0) 0 := by
      have := (hpos 0 (by norm_num)).hasDerivWithinAt (s := Set.Ici 0)
      simp only [zero_div] at this
      refine this.congr (fun x hx => ?_) ?_
      · simp [jPlus, Set.mem_Ici.1 hx]
      · simp [jPlus]
    have hl : HasDerivWithinAt jPlus 0 (Set.Iic 0) 0 := by
      refine (hasDerivWithinAt_const (0 : ℝ) (Set.Iic 0) (0 : ℝ)).congr (fun x hx => ?_) ?_
      · exact jPlus_of_nonpos hx
      · exact jPlus_of_nonpos le_rfl
    have := hl.union hr
    rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at this
  · rw [max_eq_left h.le]
    apply (hpos R hR).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds h] with x hx
    simp [jPlus, le_of_lt (Set.mem_Ioi.1 hx)]

/-- The truncation `J₊` is `C¹` across `R = 0`: the derivative of `J₊` is continuous on
`R > -1`. -/
lemma continuousOn_deriv_jPlus :
    ContinuousOn (fun R : ℝ => max R 0 / (1 + R)) (Set.Ioi (-1)) := by
  apply ContinuousOn.div (by fun_prop) (by fun_prop)
  intro x hx
  have : -1 < x := hx
  linarith

/-- The second truncation `min R 0 ^ 2` is differentiable with derivative `2 min R 0`. -/
lemma hasDerivAt_min_zero_sq (R : ℝ) :
    HasDerivAt (fun x : ℝ => (min x 0) ^ 2) (2 * min R 0) R := by
  rcases lt_trichotomy R 0 with h | h | h
  · rw [min_eq_left h.le]
    have : HasDerivAt (fun x : ℝ => x ^ 2) (2 * R) R :=
      (hasDerivAt_pow 2 R).congr_deriv (by norm_num)
    apply this.congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds h] with x hx
    rw [min_eq_left (le_of_lt (Set.mem_Iio.1 hx))]
  · subst h
    simp only [min_self, mul_zero]
    have hr : HasDerivWithinAt (fun x : ℝ => (min x 0) ^ 2) 0 (Set.Ici 0) 0 := by
      refine (hasDerivWithinAt_const (0 : ℝ) (Set.Ici 0) (0 : ℝ)).congr (fun x hx => ?_) ?_
      · simp [min_eq_right (Set.mem_Ici.1 hx)]
      · simp
    have hl : HasDerivWithinAt (fun x : ℝ => (min x 0) ^ 2) 0 (Set.Iic 0) 0 := by
      have : HasDerivWithinAt (fun x : ℝ => x ^ 2) 0 (Set.Iic 0) 0 :=
        ((hasDerivAt_pow 2 (0 : ℝ)).congr_deriv (by norm_num)).hasDerivWithinAt
      refine this.congr (fun x hx => ?_) ?_
      · simp [min_eq_left (Set.mem_Iic.1 hx)]
      · simp
    have := hl.union hr
    rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at this
  · rw [min_eq_right h.le, mul_zero]
    apply (hasDerivAt_const R (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds h] with x hx
    simp [min_eq_right (le_of_lt (Set.mem_Ioi.1 hx))]

lemma continuous_deriv_min_zero_sq : Continuous (fun R : ℝ => 2 * min R 0) := by fun_prop

/-! ### The quadratic form -/

/-- A nonnegative binary quadratic form: `P a² + Q b² - M a b ≥ 0` when `P, Q ≥ 0` and
`M² ≤ 4PQ`. -/
lemma quad_nonneg_of_disc {P Q M a b : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hM : M ^ 2 ≤ 4 * P * Q) : 0 ≤ P * a ^ 2 + Q * b ^ 2 - M * a * b := by
  rcases hP.lt_or_eq with hP | hP
  · have key : 0 ≤ 4 * P * (P * a ^ 2 + Q * b ^ 2 - M * a * b) := by
      nlinarith [sq_nonneg (2 * P * a - M * b), sq_nonneg b]
    by_contra hc
    push Not at hc
    nlinarith
  · subst hP
    have : M = 0 := by nlinarith [sq_nonneg M]
    subst this
    simp only [zero_mul, zero_add, sub_zero]
    positivity

/-- Determinant/trace bound for the smallest eigenvalue: if `κ (c + e) ≤ c e - μ²/4` with
`c, e > 0`, then `κ (|X|² + |Y|²) ≤ c|X|² + e|Y|² + μ X·Y`. -/
lemma quadForm_ge_of_det {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c e μ κ : ℝ} (hc : 0 < c) (he : 0 < e) (hκ : κ * (c + e) ≤ c * e - μ ^ 2 / 4) (X Y : E) :
    κ * (‖X‖ ^ 2 + ‖Y‖ ^ 2) ≤ c * ‖X‖ ^ 2 + e * ‖Y‖ ^ 2 + μ * inner ℝ X Y := by
  have hin : -(|μ| * (‖X‖ * ‖Y‖)) ≤ μ * inner ℝ X Y := by
    have h1 : |μ * inner ℝ X Y| ≤ |μ| * (‖X‖ * ‖Y‖) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm X Y) (abs_nonneg μ)
    linarith [neg_abs_le (μ * inner ℝ X Y)]
  have hμ2 : |μ| ^ 2 = μ ^ 2 := sq_abs μ
  have hκc : κ ≤ c := by
    by_contra h
    push Not at h
    nlinarith [sq_nonneg μ]
  have hκe : κ ≤ e := by
    by_contra h
    push Not at h
    nlinarith [sq_nonneg μ]
  have hdisc : |μ| ^ 2 ≤ 4 * (c - κ) * (e - κ) := by
    rw [hμ2]
    nlinarith [sq_nonneg κ]
  have := quad_nonneg_of_disc (a := ‖X‖) (b := ‖Y‖) (sub_nonneg.2 hκc) (sub_nonneg.2 hκe) hdisc
  nlinarith

/-- `c e/(c + e) ≥ min c♭ e♭ / 2` for `c ≥ c♭ > 0`, `e ≥ e♭ > 0`. -/
lemma min_div_two_le {c e cb eb : ℝ} (hcb : 0 < cb) (heb : 0 < eb) (hc : cb ≤ c)
    (he : eb ≤ e) : min cb eb / 2 * (c + e) ≤ c * e := by
  have hm : 0 < min cb eb := lt_min hcb heb
  rcases le_total c e with h | h
  · have : min cb eb ≤ c := (min_le_left _ _).trans hc
    nlinarith
  · have : min cb eb ≤ e := (min_le_right _ _).trans he
    nlinarith

/-- The eigenvalue bound of the density estimate: if `c ≥ c♭ > 0`, `e ≥ e♭ > 0`, `ε₀ > 0` and
`4ce ≥ (1 + ε₀)μ²`, then
`c|X|² + e|Y|² + μ X·Y ≥ (ε₀/(2(1 + ε₀))) min{c♭, e♭} (|X|² + |Y|²)`. -/
lemma quadForm_lower_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c e μ ε₀ cb eb : ℝ} (hcb : 0 < cb) (heb : 0 < eb) (hc : cb ≤ c) (he : eb ≤ e)
    (hε : 0 < ε₀) (hμ : (1 + ε₀) * μ ^ 2 ≤ 4 * c * e) (X Y : E) :
    ε₀ / (2 * (1 + ε₀)) * min cb eb * (‖X‖ ^ 2 + ‖Y‖ ^ 2) ≤
      c * ‖X‖ ^ 2 + e * ‖Y‖ ^ 2 + μ * inner ℝ X Y := by
  have hc0 : 0 < c := hcb.trans_le hc
  have he0 : 0 < e := heb.trans_le he
  apply quadForm_ge_of_det hc0 he0
  have h1 := min_div_two_le hcb heb hc he
  have h2 : μ ^ 2 / 4 ≤ c * e / (1 + ε₀) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have h3 : ε₀ / (2 * (1 + ε₀)) * min cb eb * (c + e) =
      ε₀ / (1 + ε₀) * (min cb eb / 2 * (c + e)) := by
    field_simp
  rw [h3]
  have h4 : ε₀ / (1 + ε₀) * (min cb eb / 2 * (c + e)) ≤ ε₀ / (1 + ε₀) * (c * e) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h5 : c * e - c * e / (1 + ε₀) = ε₀ / (1 + ε₀) * (c * e) := by
    field_simp
    ring
  linarith

/-- The condition `4c dt∗/dy ≥ (1 + ε₀) max{1, (2t∗ - 1)²}` with `c > 0` forces `dt∗/dy > 0`. -/
lemma pos_of_four_mul_ge {c e ε₀ t : ℝ} (hc : 0 < c) (hε : 0 < ε₀)
    (h : (1 + ε₀) * max 1 ((2 * t - 1) ^ 2) ≤ 4 * c * e) : 0 < e := by
  have : 1 ≤ max 1 ((2 * t - 1) ^ 2) := le_max_left _ _
  by_contra he
  push Not at he
  nlinarith

/-- The mixed coefficient: for `-1 ≤ R ≤ 0` (the estimate needs only `-1 < R < 0`),
`μ = 2(1 + R)t∗ - 1` satisfies `μ² ≤ max{1, (2t∗ - 1)²}`. -/
lemma mixedCoeff_sq_le {R t : ℝ} (h1 : -1 ≤ R) (h2 : R ≤ 0) :
    (2 * (1 + R) * t - 1) ^ 2 ≤ max 1 ((2 * t - 1) ^ 2) := by
  set σ := 1 + R with hσ
  have hs0 : 0 ≤ σ := by linarith
  have hs1 : σ ≤ 1 := by linarith
  have hconv : (2 * σ * t - 1) ^ 2 ≤ σ * (2 * t - 1) ^ 2 + (1 - σ) * 1 := by
    nlinarith [mul_nonneg hs0 (sub_nonneg.2 hs1), sq_nonneg (2 * t)]
  have ha : (2 * t - 1) ^ 2 ≤ max 1 ((2 * t - 1) ^ 2) := le_max_right _ _
  have hb : (1 : ℝ) ≤ max 1 ((2 * t - 1) ^ 2) := le_max_left _ _
  nlinarith

/-! ### The pointwise inequality -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The integrand of `B_c` (joint paper, (2.1), with `θR = S - θ`):
`θ²R² + dθc|W|² - dR∇θ·W`, with `g = ∇θ`. -/
@[expose] noncomputable def bcIntegrand (θ R d c : ℝ) (W g : E) : ℝ :=
  θ ^ 2 * R ^ 2 + d * θ * c * ‖W‖ ^ 2 - d * R * inner ℝ g W

/-- The integrand of the first integration by parts, whose integral over `Ω` vanishes:
`d R₊ ∇θ·W + θ(θ - m)J₊(R)` (PDE identity (I1)). -/
@[expose] noncomputable def ibpTermPlus (θ m R d : ℝ) (W g : E) : ℝ :=
  d * max R 0 * inner ℝ g W + θ * (θ - m) * jPlus R

/-- The expansion of `d div(t∗ min{R,0}² ∇θ)`, whose integral over `Ω` vanishes (PDE
identity (I2)); here `e = dt∗/dy`, `y = log(θ/θ∗)`, `dΔθ = θ(θ - m)`, `∇R = (1 + R)W`. -/
@[expose] noncomputable def ibpTermMinus (θ m R d t e : ℝ) (W g : E) : ℝ :=
  t * (min R 0) ^ 2 * θ * (θ - m) + d * e * (min R 0) ^ 2 * ‖g‖ ^ 2 / θ +
    2 * d * t * min R 0 * (1 + R) * inner ℝ W g

/-- The integrand after the two integrations by parts. -/
@[expose] noncomputable def ibpIntegrand (θ m R d c t e : ℝ) (W g : E) : ℝ :=
  θ ^ 2 * R ^ 2 + d * θ * c * ‖W‖ ^ 2 - d * min R 0 * inner ℝ g W + θ * (θ - m) * jPlus R +
    ibpTermMinus θ m R d t e W g

/-- The integrand after integration by parts is the `B_c` integrand plus the two terms of zero
integral. -/
lemma ibpIntegrand_eq (θ m R d c t e : ℝ) (W g : E) :
    ibpIntegrand θ m R d c t e W g =
      bcIntegrand θ R d c W g + ibpTermPlus θ m R d W g + ibpTermMinus θ m R d t e W g := by
  unfold ibpIntegrand bcIntegrand ibpTermPlus
  have h : min R 0 = R - max R 0 := by linarith [min_add_max R 0]
  rw [h]
  ring

/-- **The density estimate, pointwise core.** Under `m ≤ 2θ` (i.e. `m/θ ≤ 2`), `c ≥ c♭ > 0`,
`e = dt∗/dy ≥ e♭ > 0`, `1 + t∗(1 - m/θ) ≥ ε₀` and `4ce ≥ (1 + ε₀) max{1, (2t∗ - 1)²}` at the
point, the integrand after the two integrations by parts satisfies
`ibpIntegrand ≥ c₁ (θ²R² + dθ|W|²)` with
`c₁ = min{1/2, ε₀, (ε₀/(2(1 + ε₀))) min{c♭, e♭}}`. -/
theorem ibpIntegrand_lower_bound {θ m R d c t e cb eb ε₀ : ℝ} (W g : E)
    (hθ : 0 < θ) (hd : 0 < d) (hR : -1 < R) (hm : m ≤ 2 * θ)
    (hcb : 0 < cb) (heb : 0 < eb) (hc : cb ≤ c) (he : eb ≤ e) (hε : 0 < ε₀)
    (h1 : ε₀ ≤ 1 + t * (1 - m / θ))
    (h2 : (1 + ε₀) * max 1 ((2 * t - 1) ^ 2) ≤ 4 * c * e) :
    min (min (1 / 2) ε₀) (ε₀ / (2 * (1 + ε₀)) * min cb eb) *
        (θ ^ 2 * R ^ 2 + d * θ * ‖W‖ ^ 2) ≤ ibpIntegrand θ m R d c t e W g := by
  set κ := ε₀ / (2 * (1 + ε₀)) * min cb eb with hκ
  set c₁ := min (min (1 / 2) ε₀) κ with hc₁
  have hmpos : 0 < min cb eb := lt_min hcb heb
  have hκpos : 0 ≤ κ := by positivity
  have hκcb : κ ≤ cb := by
    have : ε₀ / (2 * (1 + ε₀)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    calc κ ≤ 1 * min cb eb := mul_le_mul_of_nonneg_right this hmpos.le
      _ ≤ cb := by rw [one_mul]; exact min_le_left _ _
  have hc1half : c₁ ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hc1ε : c₁ ≤ ε₀ := (min_le_left _ _).trans (min_le_right _ _)
  have hc1κ : c₁ ≤ κ := min_le_right _ _
  have hA : 0 ≤ θ ^ 2 * R ^ 2 := by positivity
  have hB : 0 ≤ d * θ * ‖W‖ ^ 2 := by positivity
  rcases le_or_gt 0 R with hR0 | hR0
  · -- the region `{R ≥ 0}`
    have hmin : min R 0 = 0 := min_eq_right hR0
    have hJ := jPlus_le R
    rw [max_eq_left hR0] at hJ
    have hJ0 := jPlus_nonneg R
    have hθm : -θ ^ 2 ≤ θ * (θ - m) := by nlinarith
    have hT : -(θ ^ 2 * R ^ 2 / 2) ≤ θ * (θ - m) * jPlus R := by
      have := mul_le_mul_of_nonneg_right hθm hJ0
      have h' : θ ^ 2 * jPlus R ≤ θ ^ 2 * (R ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left hJ (by positivity)
      nlinarith
    have e1 : c₁ * (θ ^ 2 * R ^ 2) ≤ 1 / 2 * (θ ^ 2 * R ^ 2) :=
      mul_le_mul_of_nonneg_right hc1half hA
    have e2 : c₁ * (d * θ * ‖W‖ ^ 2) ≤ c * (d * θ * ‖W‖ ^ 2) :=
      mul_le_mul_of_nonneg_right (hc1κ.trans (hκcb.trans hc)) hB
    unfold ibpIntegrand ibpTermMinus
    rw [hmin]
    simp only [mul_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, add_zero, sub_zero]
    linarith
  · -- the region `{R < 0}`
    have hmin : min R 0 = R := min_eq_left hR0.le
    have hJ : jPlus R = 0 := jPlus_of_nonpos hR0.le
    set μ := 2 * (1 + R) * t - 1 with hμ
    have hμ2 : (1 + ε₀) * μ ^ 2 ≤ 4 * c * e := by
      have := mixedCoeff_sq_le (t := t) hR.le hR0.le
      nlinarith
    have hsq : 0 < sqrt θ := sqrt_pos.2 hθ
    have hsq2 : sqrt θ ^ 2 = θ := sq_sqrt hθ.le
    set X : E := sqrt θ • W with hX
    set Y : E := (R / sqrt θ) • g with hY
    have hQ := quadForm_lower_bound hcb heb hc he hε hμ2 X Y
    have hX2 : ‖X‖ ^ 2 = θ * ‖W‖ ^ 2 := by
      rw [hX, norm_smul, mul_pow, norm_eq_abs, sq_abs, hsq2]
    have hY2 : ‖Y‖ ^ 2 = R ^ 2 * ‖g‖ ^ 2 / θ := by
      rw [hY, norm_smul, mul_pow, norm_eq_abs, sq_abs, div_pow, hsq2]
      ring
    have hXY : inner ℝ X Y = R * inner ℝ W g := by
      rw [hX, hY, real_inner_smul_left, real_inner_smul_right]
      field_simp
    have hid : ibpIntegrand θ m R d c t e W g =
        θ ^ 2 * R ^ 2 * (1 + t * (1 - m / θ)) +
          d * (c * ‖X‖ ^ 2 + e * ‖Y‖ ^ 2 + μ * inner ℝ X Y) := by
      unfold ibpIntegrand ibpTermMinus
      rw [hmin, hJ, hX2, hY2, hXY, hμ, real_inner_comm g W]
      field_simp
      ring
    rw [hid]
    have hY0 : 0 ≤ ‖Y‖ ^ 2 := by positivity
    have e1 : c₁ * (θ ^ 2 * R ^ 2) ≤ θ ^ 2 * R ^ 2 * (1 + t * (1 - m / θ)) := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (hc1ε.trans h1) hA
    have e2 : c₁ * (d * θ * ‖W‖ ^ 2) ≤ d * (κ * (‖X‖ ^ 2 + ‖Y‖ ^ 2)) := by
      rw [hX2]
      have : c₁ * (d * θ * ‖W‖ ^ 2) ≤ κ * (d * θ * ‖W‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hc1κ hB
      nlinarith [mul_nonneg hd.le (mul_nonneg hκpos hY0)]
    have e3 : d * (κ * (‖X‖ ^ 2 + ‖Y‖ ^ 2)) ≤
        d * (c * ‖X‖ ^ 2 + e * ‖Y‖ ^ 2 + μ * inner ℝ X Y) :=
      mul_le_mul_of_nonneg_left hQ hd.le
    linarith

end Dockery.Internal.ALG1
