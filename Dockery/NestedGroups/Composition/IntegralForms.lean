/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.NestedGroups.Composition.StepIntegrals
public import Dockery.NestedGroups.Composition.Terms
public import Dockery.NestedGroups.Composition.GradientSplit
public import Dockery.NestedGroups.Composition.DensityRecovery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The integral form of the composition estimate

The bounds of the composition estimate (joint paper, §3.3.2–§3.3.4) written with integrals
over `λ ∈ [0, 1]` of products of the coefficient functions with the step functions
`q_λ, W_λ, P_λ, X(λ)` (`stepFn`; joint paper, (3.3.3)), and their equivalence with the finite
cell sums of the pointwise layer. Species are indexed `0, …, N` (Lean `i` is the joint paper's
`i + 1`); the cells are `(λ_{i+1}, λ_i]` with `λ_0 = 1`, `λ_{N+1} = 0`, and
`cellInt lam g i = ∫_{λ_{i+1}}^{λ_i} g`.

* `integral_firstLine_eq`, `integral_secondLine_eq`: the two `λ`-integrals of the lower bound
  below are the cell sums of `Dockery.Internal.ALG4.qForm_add_inner_vecL_ge` (with
  `Dc_i, fc_i, tc_i` the cell integrals of `D, f, t'` as in the joint paper's (3.3.4), and
  `C = θt'`).
* `qForm_add_inner_vecL_ge_integral`: **the lower bound for `Q + h·L`** in integral form (cf. the
  joint paper's Lemma 3.3.1, (3.3.6)–(3.3.7), with `I₁` bounded as in Claim 1 of Lemma 3.3.2).
* `integral_firstLine_split`: `D = zD + (1 - z)D` in the first integral, as in (3.3.5).
* `gradientSplit_ge`: **the gain `G = Î₂`** ((3.3.9), Claim 2): the fraction `z` of the `D` square,
  with the `f` and `p(D - f)` terms, has integral at least `|h|² ∑_k δ_k G(λ_k)`.
* `omittedMass_ge`: **the omitted mass** (Claim 3): `∫₀¹ [ωA(1 - X)|W_λ|²/2 + C(1 - X) h·W_λ] ≥
  -|h|² ∑_k δ_k K(λ_k)` whenever `ωC̄²/(2A) ≤ K(λ_k)` on `[λ_k, 1]`; `kSup` is the supremum
  `K(L) = -Î₃` of (3.3.10) and `le_kSup` shows it is such a bound for a continuous density.
* `integral_omitted_eq_sum`: the cost `∫₀¹ (1 - X) ωC̄²/(2A)` as a cell sum (the converse
  direction, used by `omittedMass_ge`).
* `densityRemainder_ge`: **the weight part** (Claim 4, `B_*` of (3.3.10)): the remaining `W_λ`
  square costs at most `(e^r - 1)² P² (∫₀¹ ωC̄²/(2A₁)) |h|²`.
* `integral_totalDensity_eq`, `norm_sq_totalDensity_le`: **the mean `W°`** (Claim 4,
  `SW = ∑ γ_iU_iW_i`) and its Jensen inequality
  `|W°|² ≤ (t(0)|W_N|² + ∫₀¹ t'X|W_λ|²)/t̄`, `t̄ = t(0) + ∫₀¹ t'X`;
  `reserve_density_integral`: `ηθ|W°|² ≤ ηθ|W_N|² + ηe^r ∫₀¹ C X|W_λ|²` (the reserve part of
  Claim 4).

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §3.3.2 ((3.3.3)–(3.3.7), Lemma 3.3.1), §3.3.3
  ((3.3.8)–(3.3.10)), §3.3.4 (proof of Lemma 3.3.2, Claims 1–4).
-/

public section

namespace Dockery.Internal.ALG8

open Set MeasureTheory

/-- The cell integral `∫_{λ_{i+1}}^{λ_i} g`. -/
@[expose] noncomputable def cellInt (lam : ℕ → ℝ) (g : ℝ → ℝ) (i : ℕ) : ℝ :=
  ∫ l in lam (i + 1)..lam i, g l

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {N : ℕ} {lam : ℕ → ℝ}

/-! ### The two `λ`-integrals of the lower bound as cell sums -/

/-- The first `λ`-integral of the lower bound is the cell sum of `ALG4.qForm_add_inner_vecL_ge`. -/
theorem integral_firstLine_eq {Dl fl : ℝ → ℝ} {p : ℝ} (P : ℕ → ℝ) (q W : ℕ → E) (h : E)
    (hlam0 : lam 0 = 1) (hlamN : lam (N + 1) = 0) (hanti : ∀ i ≤ N, lam (i + 1) ≤ lam i)
    (hD : IntervalIntegrable Dl volume 0 1) (hf : IntervalIntegrable fl volume 0 1) :
    ∫ l in (0 : ℝ)..1, (Dl l / 2 * ‖stepFn N lam W l‖ ^ 2 +
        fl l / 2 * stepFn N lam P l * ‖stepFn N lam q l‖ ^ 2 +
        p * (Dl l - fl l) * stepFn N lam P l * inner ℝ h (stepFn N lam q l)) =
      ∑ i ∈ Finset.range (N + 1), (cellInt lam Dl i / 2 * ‖W i‖ ^ 2 +
        cellInt lam fl i / 2 * P i * ‖q i‖ ^ 2 +
        p * (cellInt lam Dl i - cellInt lam fl i) * P i * inner ℝ h (q i)) := by
  set a : ℕ → ℝ := fun i => ‖W i‖ ^ 2 / 2 + p * P i * inner ℝ h (q i)
  set b : ℕ → ℝ := fun i => P i * ‖q i‖ ^ 2 / 2 - p * P i * inner ℝ h (q i)
  have e : (fun l => Dl l / 2 * ‖stepFn N lam W l‖ ^ 2 +
        fl l / 2 * stepFn N lam P l * ‖stepFn N lam q l‖ ^ 2 +
        p * (Dl l - fl l) * stepFn N lam P l * inner ℝ h (stepFn N lam q l)) =
      fun l => Dl l * stepFn N lam a l + fl l * stepFn N lam b l := by
    funext l; simp only [stepFn, a, b]; ring
  rw [e, intervalIntegral.integral_add (intervalIntegrable_mul_stepFn a hlam0 hlamN hanti hD)
    (intervalIntegrable_mul_stepFn b hlam0 hlamN hanti hf), integral_mul_stepFn a hlam0 hlamN
    hanti hD, integral_mul_stepFn b hlam0 hlamN hanti hf, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [cellInt, a, b]; ring

/-- The second `λ`-integral of the lower bound (`C = θt'`, `X(λ) = x_{iN}` on the cell `i`) is the
cell sum of `ALG4.qForm_add_inner_vecL_ge`. -/
theorem integral_secondLine_eq {tl : ℝ → ℝ} {θ κ : ℝ} (x : ℕ → ℕ → ℝ) (W : ℕ → E) (h : E)
    (hlam0 : lam 0 = 1) (hlamN : lam (N + 1) = 0) (hanti : ∀ i ≤ N, lam (i + 1) ≤ lam i)
    (ht : IntervalIntegrable tl volume 0 1) :
    ∫ l in (0 : ℝ)..1, θ * tl l * (1 - stepFn N lam (fun i => x i N) l -
        stepFn N lam (fun i => x i N) l * κ) * inner ℝ h (stepFn N lam W l) =
      ∑ i ∈ Finset.range (N + 1),
        θ * cellInt lam tl i * (1 - x i N - x i N * κ) * inner ℝ h (W i) := by
  set v : ℕ → ℝ := fun i => (1 - x i N - x i N * κ) * inner ℝ h (W i)
  have e : (fun l => θ * tl l * (1 - stepFn N lam (fun i => x i N) l -
        stepFn N lam (fun i => x i N) l * κ) * inner ℝ h (stepFn N lam W l)) =
      fun l => (θ * tl l) * stepFn N lam v l := by
    funext l; simp only [stepFn, v]; ring
  rw [e, integral_mul_stepFn v hlam0 hlamN hanti (ht.const_mul θ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_const_mul]
  simp only [cellInt, v]
  ring

/-- **The lower bound for `Q + h·L`**, in integral form: with the cell representation
((3.3.4) of the joint paper) of `D_i, f_i, γ_i` by the integrals of `D, f, t'` over the cells
(`hD`, `hf44`, `hγ`, `htN`), `C = θt'` and `X(λ) = x_{iN}` on the cell `i`,
`Q + h·L ≥ -|h|² ∑_{k>1} δ_k ℓ(λ_k, M_k) + |W_N|²/2 + pP|h|² + (pP - θt(0)κ) h·W_N
  + ∫₀¹ [D/2 |W_λ|² + f/2 P_λ|q_λ|² + p(D - f)P_λ h·q_λ] dλ + ∫₀¹ C(1 - X - Xκ) h·W_λ dλ`.
The remaining hypotheses are those of `Dockery.Internal.ALG4.qForm_add_inner_vecL_ge`. -/
theorem qForm_add_inner_vecL_ge_integral
    {θ p tN tbar κ t0 H1 F1 : ℝ} {γ D f fd Δ P F Fd dk H : ℕ → ℝ}
    {x V : ℕ → ℕ → ℝ} {Dl fl tl : ℝ → ℝ} (q W : ℕ → E) (h : E)
    (hlam0 : lam 0 = 1) (hlamN : lam (N + 1) = 0) (hanti : ∀ i ≤ N, lam (i + 1) ≤ lam i)
    (hDl : IntervalIntegrable Dl volume 0 1) (hfl : IntervalIntegrable fl volume 0 1)
    (htl : IntervalIntegrable tl volume 0 1)
    (hW : ∀ i ≤ N, W i = q i - h)
    (hf : ∀ j ≤ N, f j = F j - F (j + 1)) (hfd : ∀ j ≤ N, fd j = Fd j - Fd (j + 1))
    (hFN : F (N + 1) = 0) (hFdN : Fd (N + 1) = 0)
    (h31 : ∀ k < N, Fd (k + 1) = F (k + 1) * (dk (k + 1) - p * (1 - lam (k + 1))))
    (htel1 : ∀ i j, i < j → j ≤ N → 1 - x i j = ∑ k ∈ Finset.Ico i j, V i k)
    (htel2 : ∀ i j, i < j → j ≤ N → (1 - P i) - x i j * (1 - P j) =
      ∑ k ∈ Finset.Ico i j, V i k * ((1 - P k) + (1 - P (k + 1)) - lam (k + 1)))
    (hΔ : ∀ i < N, 0 ≤ Δ i) (hfpos : ∀ j ≤ N, 0 ≤ f j)
    (hV : ∀ k < N, ∀ i ≤ k, 0 ≤ V i k) (hx : ∀ i j, i < j → j ≤ N → 0 ≤ x i j)
    (hslow : ∀ k < N, ∑ i ∈ Finset.range (k + 1), Δ i * F (k + 1) * V i k ≤
      (P (k + 1) - P k) * H (k + 1) /
        ((1 + lam (k + 1)) * (1 - (P k + P (k + 1)) / 2)))
    (hfast : ∀ j ≤ N, P j ≤ ∑ i ∈ Finset.range j, Δ i * (1 - x i j)) (hP0 : P 0 = 0)
    (hD : ∀ i ≤ N, D i = cellInt lam Dl i + (if i = 0 then 2 * θ - H1 else 0) +
      (if i = N then 1 else 0))
    (hH1 : H1 ≤ 2 * θ) (hf44 : ∀ i ≤ N, f i = cellInt lam fl i + (if i = 0 then θ - F1 else 0))
    (hγ : ∀ i < N, γ i = cellInt lam tl i) (htN : tN = cellInt lam tl N + t0)
    (hxN : x N N = 1) (hκ : 1 / tbar = 1 + κ) :
    -(‖h‖ ^ 2 * ∑ k ∈ Finset.range N, (P (k + 1) - P k) *
        ALG4.ellCost (H (k + 1)) (dk (k + 1)) p (lam (k + 1)) ((P k + P (k + 1)) / 2)) +
      ‖W N‖ ^ 2 / 2 + p * P N * ‖h‖ ^ 2 + (p * P N - θ * t0 * κ) * inner ℝ h (W N) +
      (∫ l in (0 : ℝ)..1, (Dl l / 2 * ‖stepFn N lam W l‖ ^ 2 +
        fl l / 2 * stepFn N lam P l * ‖stepFn N lam q l‖ ^ 2 +
        p * (Dl l - fl l) * stepFn N lam P l * inner ℝ h (stepFn N lam q l))) +
      (∫ l in (0 : ℝ)..1, θ * tl l * (1 - stepFn N lam (fun i => x i N) l -
        stepFn N lam (fun i => x i N) l * κ) * inner ℝ h (stepFn N lam W l)) ≤
    ALG4.qForm N D Δ f x q W + inner ℝ h (ALG4.vecL N θ p tN tbar γ D f fd Δ P x q W) := by
  rw [integral_firstLine_eq P q W h hlam0 hlamN hanti hDl hfl,
    integral_secondLine_eq x W h hlam0 hlamN hanti htl]
  exact ALG4.qForm_add_inner_vecL_ge (Dc := cellInt lam Dl) (fc := cellInt lam fl)
    (tc := cellInt lam tl) q W h hW hf hfd hFN hFdN h31 htel1 htel2 hΔ hfpos hV hx hslow hfast
    hP0 hD hH1 hf44 hγ htN hxN hκ

/-- Splitting the `D` square of the first integral as `zD + (1 - z)D`. -/
theorem integral_firstLine_split {Dl fl z : ℝ → ℝ} {p : ℝ} (P : ℕ → ℝ) (q W : ℕ → E) (h : E)
    (hlam0 : lam 0 = 1) (hlamN : lam (N + 1) = 0) (hanti : ∀ i ≤ N, lam (i + 1) ≤ lam i)
    (hD : IntervalIntegrable Dl volume 0 1) (hf : IntervalIntegrable fl volume 0 1)
    (hzD : IntervalIntegrable (fun l => z l * Dl l) volume 0 1) :
    ∫ l in (0 : ℝ)..1, (Dl l / 2 * ‖stepFn N lam W l‖ ^ 2 +
        fl l / 2 * stepFn N lam P l * ‖stepFn N lam q l‖ ^ 2 +
        p * (Dl l - fl l) * stepFn N lam P l * inner ℝ h (stepFn N lam q l)) =
      (∫ l in (0 : ℝ)..1, (z l * Dl l / 2 * ‖stepFn N lam W l‖ ^ 2 +
        fl l / 2 * stepFn N lam P l * ‖stepFn N lam q l‖ ^ 2 +
        p * (Dl l - fl l) * stepFn N lam P l * inner ℝ h (stepFn N lam q l))) +
      ∫ l in (0 : ℝ)..1, (1 - z l) * Dl l / 2 * ‖stepFn N lam W l‖ ^ 2 := by
  set a : ℕ → ℝ := fun i => ‖W i‖ ^ 2 / 2
  set b : ℕ → ℝ := fun i => P i * ‖q i‖ ^ 2 / 2 - p * P i * inner ℝ h (q i)
  set c : ℕ → ℝ := fun i => p * P i * inner ℝ h (q i)
  have hi := fun (g : ℝ → ℝ) (v : ℕ → ℝ) (hg : IntervalIntegrable g volume 0 1) =>
    intervalIntegrable_mul_stepFn v hlam0 hlamN hanti hg
  have e1 : (fun l => z l * Dl l / 2 * ‖stepFn N lam W l‖ ^ 2 +
        fl l / 2 * stepFn N lam P l * ‖stepFn N lam q l‖ ^ 2 +
        p * (Dl l - fl l) * stepFn N lam P l * inner ℝ h (stepFn N lam q l)) =
      fun l => (z l * Dl l * stepFn N lam a l + fl l * stepFn N lam b l) +
        Dl l * stepFn N lam c l := by
    funext l; simp only [stepFn, a, b, c]; ring
  have e2 : (fun l => (1 - z l) * Dl l / 2 * ‖stepFn N lam W l‖ ^ 2) =
      fun l => Dl l * stepFn N lam a l - z l * Dl l * stepFn N lam a l := by
    funext l; simp only [stepFn, a]; ring
  have i1 : IntervalIntegrable (fun l => (z l * Dl l * stepFn N lam a l +
      fl l * stepFn N lam b l) + Dl l * stepFn N lam c l) volume 0 1 :=
    ((hi _ a hzD).add (hi _ b hf)).add (hi _ c hD)
  have i2 : IntervalIntegrable (fun l => Dl l * stepFn N lam a l -
      z l * Dl l * stepFn N lam a l) volume 0 1 := (hi _ a hD).sub (hi _ a hzD)
  rw [e1, e2, ← intervalIntegral.integral_add i1 i2]
  refine intervalIntegral.integral_congr fun l _ => ?_
  simp only [stepFn, a, b, c]
  ring

/-! ### The gradient split and the gain `G` -/

/-- **The gain `G`**, integral form (joint paper, Lemma 3.3.2, Claim 2): with `σ = D/f`, `d₀ = zσ`,
`c = p|1 - σ|`, `W_λ = q_λ - h`, the fraction `z` of the `D` square together with the `f` and
`p(D - f)` terms of the first integral is at least `|h|² ∑_{k>1} δ_k G(λ_k)`, `G = Î₂` of (3.3.9)
(`Dockery.Internal.ALG5.gIntegral`). Integrability: `zD, D, f` on `[0, 1]`, the integrand
`(f/2)Φ_λ(y)` for every fixed value `y = P_i` (`hphi`), and the integrands of `G`
(`hintk`). -/
theorem gradientSplit_ge {Dl fl z : ℝ → ℝ} {p : ℝ} (P : ℕ → ℝ) (q W : ℕ → E) (h : E)
    (hlam0 : lam 0 = 1) (hlamN : lam (N + 1) = 0) (hanti : ∀ i ≤ N, lam (i + 1) ≤ lam i)
    (hW : ∀ i ≤ N, W i = q i - h) (hp : 0 ≤ p)
    (hfpos : ∀ l ∈ Icc (0 : ℝ) 1, 0 < fl l) (hDpos : ∀ l ∈ Icc (0 : ℝ) 1, 0 ≤ Dl l)
    (hzpos : ∀ l ∈ Icc (0 : ℝ) 1, 0 ≤ z l)
    (hP0 : P 0 = 0) (hmono : ∀ k < N, P k ≤ P (k + 1))
    (hle : ∀ k < N, P (k + 1) ≤ 1 - lam (k + 1))
    (hD : IntervalIntegrable Dl volume 0 1) (hf : IntervalIntegrable fl volume 0 1)
    (hzD : IntervalIntegrable (fun l => z l * Dl l) volume 0 1)
    (hphi : ∀ i ≤ N, IntervalIntegrable (fun l => fl l / 2 *
      ALG5.phi (p * |1 - Dl l / fl l|) (z l * (Dl l / fl l)) (P i)) volume 0 1)
    (hintk : ∀ k < N, IntervalIntegrable (fun l => fl l * ((1 - p * |1 - Dl l / fl l|) ^ 2 *
      (z l * (Dl l / fl l)) ^ 2 / (z l * (Dl l / fl l) + 1 - lam (k + 1)) ^ 2 -
        (p * |1 - Dl l / fl l|) ^ 2)) volume 0 (lam (k + 1))) :
    ‖h‖ ^ 2 * ∑ k ∈ Finset.range N, (P (k + 1) - P k) *
        ALG5.gIntegral fl (fun l => p * |1 - Dl l / fl l|) (fun l => z l * (Dl l / fl l))
          (lam (k + 1)) ≤
      ∫ l in (0 : ℝ)..1, (z l * Dl l / 2 * ‖stepFn N lam W l‖ ^ 2 +
        fl l / 2 * stepFn N lam P l * ‖stepFn N lam q l‖ ^ 2 +
        p * (Dl l - fl l) * stepFn N lam P l * inner ℝ h (stepFn N lam q l)) := by
  set c : ℝ → ℝ := fun l => p * |1 - Dl l / fl l|
  set d₀ : ℝ → ℝ := fun l => z l * (Dl l / fl l)
  have hPnn : ∀ i ≤ N, 0 ≤ P i := by
    intro i hi
    induction i with
    | zero => rw [hP0]
    | succ j ih => exact (ih (by omega)).trans (hmono j (by omega))
  have hd : ∀ l ∈ Icc (0 : ℝ) 1, 0 ≤ d₀ l := fun l hl =>
    mul_nonneg (hzpos l hl) (div_nonneg (hDpos l hl) (hfpos l hl).le)
  -- the step version of the `Φ` integrand
  have hint : IntervalIntegrable (fun l => fl l / 2 * ALG5.phi (c l) (d₀ l) (stepFn N lam P l))
      volume 0 1 :=
    intervalIntegrable_of_cells (fun i l => fl l / 2 * ALG5.phi (c l) (d₀ l) (P i)) hlam0 hlamN
      hanti (fun i hi => intervalIntegrable_cell hlam0 hlamN hanti (hphi i hi) hi)
      (fun i hi y hy => by rw [stepFn_eq_of_mem P hanti hi hy])
  have hG := ALG5.sum_delta_gIntegral_le (n := N) (lam := lam) (P := P) (f := fl) (c := c)
    (d₀ := d₀) (Pl := stepFn N lam P) (fun l hl => (hfpos l (Ioc_subset_Icc_self hl)).le)
    (fun l hl => hd l (Ioc_subset_Icc_self hl))
    (fun k hk => lam_mem_Icc hlam0 hlamN hanti (by omega)) hP0 hmono hle
    (exists_stepFn_eq P hlam0 hanti) hint hintk
  -- the pointwise bound
  have hpt : ∀ l ∈ Icc (0 : ℝ) 1, ‖h‖ ^ 2 * (fl l / 2 * ALG5.phi (c l) (d₀ l)
      (stepFn N lam P l)) ≤ z l * Dl l / 2 * ‖stepFn N lam W l‖ ^ 2 +
        fl l / 2 * stepFn N lam P l * ‖stepFn N lam q l‖ ^ 2 +
        p * (Dl l - fl l) * stepFn N lam P l * inner ℝ h (stepFn N lam q l) := by
    intro l hl
    have hi := cellIndex_le (N := N) (lam := lam) l
    simp only [stepFn]
    set i := cellIndex N lam l
    rw [hW i hi]
    have h1 := ALG5.half_mul_phi_le (hfpos l hl).le (hd l hl) (hPnn i hi) ‖q i‖ ‖h‖ (c := c l)
    have h2 := ALG5.three_terms_ge (hfpos l hl) (hDpos l hl) (hzpos l hl) hp (hPnn i hi) (q i) h
    simp only [c, d₀] at h1
    nlinarith [h1, h2]
  -- integrability of the right side
  set a : ℕ → ℝ := fun i => ‖W i‖ ^ 2 / 2
  set b : ℕ → ℝ := fun i => P i * ‖q i‖ ^ 2 / 2 - p * P i * inner ℝ h (q i)
  set e : ℕ → ℝ := fun i => p * P i * inner ℝ h (q i)
  have hi := fun (g : ℝ → ℝ) (v : ℕ → ℝ) (hg : IntervalIntegrable g volume 0 1) =>
    intervalIntegrable_mul_stepFn v hlam0 hlamN hanti hg
  have hR : IntervalIntegrable (fun l => z l * Dl l / 2 * ‖stepFn N lam W l‖ ^ 2 +
        fl l / 2 * stepFn N lam P l * ‖stepFn N lam q l‖ ^ 2 +
        p * (Dl l - fl l) * stepFn N lam P l * inner ℝ h (stepFn N lam q l)) volume 0 1 := by
    have := ((hi _ a hzD).add (hi _ b hf)).add (hi _ e hD)
    refine this.congr fun l _ => ?_
    simp only [stepFn, a, b, e]
    ring
  calc ‖h‖ ^ 2 * ∑ k ∈ Finset.range N, (P (k + 1) - P k) *
        ALG5.gIntegral fl c d₀ (lam (k + 1))
      ≤ ‖h‖ ^ 2 * ∫ l in (0 : ℝ)..1, fl l / 2 * ALG5.phi (c l) (d₀ l) (stepFn N lam P l) :=
        mul_le_mul_of_nonneg_left hG (sq_nonneg _)
    _ = ∫ l in (0 : ℝ)..1, ‖h‖ ^ 2 * (fl l / 2 * ALG5.phi (c l) (d₀ l) (stepFn N lam P l)) :=
        (intervalIntegral.integral_const_mul _ _).symm
    _ ≤ _ := intervalIntegral.integral_mono_on zero_le_one (hint.const_mul _) hR hpt

/-! ### The omitted mass -/

/-- The supremum `K(L) = sup_{L ≤ λ ≤ 1} g(λ)` (cf. `Î₃` of the joint paper's (3.3.10)). -/
@[expose] noncomputable def kSup (g : ℝ → ℝ) (L : ℝ) : ℝ := sSup (g '' Icc L 1)

/-- For `g` continuous on `[0, 1]` and `L ≥ 0`, `K(L)` bounds `g` on `[L, 1]` (no junk value of
`sSup`: the image of `[L, 1]` is bounded above). -/
theorem le_kSup {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) {L : ℝ} (hL : 0 ≤ L) {l : ℝ}
    (hl : l ∈ Icc L 1) : g l ≤ kSup g L := by
  have hsub : Icc L 1 ⊆ Icc 0 1 := Icc_subset_Icc hL le_rfl
  have hbdd : BddAbove (g '' Icc L 1) :=
    (isCompact_Icc.image_of_continuousOn (hg.mono hsub)).bddAbove
  exact le_csSup hbdd (mem_image_of_mem g hl)

/-- The mass ratios `X_i = U_i/U_N` lie in `[0, 1]`. -/
theorem massRatio_mem {m : ℕ → ℝ} (hm : ∀ j ≤ N, 0 < m j) {i : ℕ} (hi : i ≤ N) :
    0 ≤ ALG5.cumMass m i / ALG5.cumMass m N ∧ ALG5.cumMass m i / ALG5.cumMass m N ≤ 1 := by
  have hU := ALG5.cumMass_pos hm
  have hUi := ALG5.cumMass_pos (m := m) (i := i) fun j hj => hm j (by omega)
  refine ⟨div_nonneg hUi.le hU.le, (div_le_one hU).2 ?_⟩
  simp only [ALG5.cumMass]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
    fun j hj _ => (hm j (by simp at hj; omega)).le

/-- The omitted-mass cost as a cell sum:
`∫₀¹ (1 - X(λ)) g(λ) dλ = ∑_i (1 - U_i/U_N) ∫_{λ_{i+1}}^{λ_i} g`. -/
theorem integral_omitted_eq_sum {g : ℝ → ℝ} (m : ℕ → ℝ) (hlam0 : lam 0 = 1)
    (hlamN : lam (N + 1) = 0) (hanti : ∀ i ≤ N, lam (i + 1) ≤ lam i)
    (hg : IntervalIntegrable g volume 0 1) :
    ∫ l in (0 : ℝ)..1, g l * (1 - stepFn N lam
        (fun i => ALG5.cumMass m i / ALG5.cumMass m N) l) =
      ∑ i ∈ Finset.range (N + 1),
        (1 - ALG5.cumMass m i / ALG5.cumMass m N) * cellInt lam g i := by
  rw [show (fun l => g l * (1 - stepFn N lam
      (fun i => ALG5.cumMass m i / ALG5.cumMass m N) l)) =
    fun l => g l * stepFn N lam (fun i => 1 - ALG5.cumMass m i / ALG5.cumMass m N) l from rfl,
    integral_mul_stepFn _ hlam0 hlamN hanti hg]
  exact Finset.sum_congr rfl fun i _ => by rw [cellInt, mul_comm]

/-- **The omitted-mass cost**, integral form (joint paper, Lemma 3.3.2, Claim 3): with
`X(λ) = U_i/U_N` on the cell `i`, `ω ≥ 0`, `A > 0`, and `K_k` bounding the cost density `ωC̄²/(2A)`
on `[λ_k, 1]` (e.g. `K = kSup`, `le_kSup`), completing the square of `ωA(1 - X)|W_λ|²/2` with
`C(1 - X) h·W_λ`, `C = ωC̄`, costs at most `|h|² ∑_{k>1} δ_k K(λ_k)`, `δ_k = P_k - P_{k-1}`. -/
theorem omittedMass_ge {m K : ℕ → ℝ} {ω : ℝ} {A Cb : ℝ → ℝ} (W : ℕ → E) (h : E)
    (hlam0 : lam 0 = 1) (hlamN : lam (N + 1) = 0) (hanti : ∀ i ≤ N, lam (i + 1) ≤ lam i)
    (hm : ∀ j ≤ N, 0 < m j) (hω : 0 ≤ ω) (hA : ∀ l ∈ Icc (0 : ℝ) 1, 0 < A l)
    (hAI : IntervalIntegrable (fun l => ω * A l) volume 0 1)
    (hCI : IntervalIntegrable (fun l => ω * Cb l) volume 0 1)
    (hgI : IntervalIntegrable (fun l => ω * Cb l ^ 2 / (2 * A l)) volume 0 1)
    (hK : ∀ k < N, ∀ l ∈ Icc (lam (k + 1)) 1, ω * Cb l ^ 2 / (2 * A l) ≤ K (k + 1)) :
    -(‖h‖ ^ 2 * ∑ k ∈ Finset.range N,
        (ALG5.meanTau lam m (k + 1) - ALG5.meanTau lam m k) * K (k + 1)) ≤
      ∫ l in (0 : ℝ)..1, (ω * A l * (1 - stepFn N lam
          (fun i => ALG5.cumMass m i / ALG5.cumMass m N) l) * ‖stepFn N lam W l‖ ^ 2 / 2 +
        ω * Cb l * (1 - stepFn N lam (fun i => ALG5.cumMass m i / ALG5.cumMass m N) l) *
          inner ℝ h (stepFn N lam W l)) := by
  set X : ℕ → ℝ := fun i => ALG5.cumMass m i / ALG5.cumMass m N
  set g : ℝ → ℝ := fun l => ω * Cb l ^ 2 / (2 * A l)
  -- the cost as a cell sum, bounded by `∑ δ K`
  have hI : ∀ k < N, ∀ i ≤ k, cellInt lam g i ≤ K (k + 1) * (lam i - lam (i + 1)) := by
    intro k hk i hik
    have hcell := intervalIntegrable_cell hlam0 hlamN hanti hgI (show i ≤ N by omega)
    have h1 : cellInt lam g i ≤ ∫ _ in lam (i + 1)..lam i, K (k + 1) := by
      refine intervalIntegral.integral_mono_on (hanti i (by omega)) hcell
        intervalIntegrable_const fun l hl => hK k hk l ⟨?_, ?_⟩
      · exact (lam_le_of_le hanti (show i + 1 ≤ k + 1 by omega) (by omega)).trans hl.1
      · exact hl.2.trans (lam_mem_Icc hlam0 hlamN hanti (show i ≤ N + 1 by omega)).2
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    linarith
  have hcost := ALG5.sum_cost_le (lam := lam) (m := m) (I := cellInt lam g) (K := K) hm hI
  rw [← integral_omitted_eq_sum m hlam0 hlamN hanti hgI] at hcost
  -- the pointwise square completion
  have hpt : ∀ l ∈ Icc (0 : ℝ) 1, -(‖h‖ ^ 2 * (g l * (1 - stepFn N lam X l))) ≤
      ω * A l * (1 - stepFn N lam X l) * ‖stepFn N lam W l‖ ^ 2 / 2 +
        ω * Cb l * (1 - stepFn N lam X l) * inner ℝ h (stepFn N lam W l) := by
    intro l hl
    have hX := (massRatio_mem hm (cellIndex_le (N := N) (lam := lam) l)).2
    have := ALG5.sq_completion_omitted hω (hA l hl) hX h (stepFn N lam W l) (Cb := Cb l)
    simp only [stepFn, g, X] at this ⊢
    linarith
  set a : ℕ → ℝ := fun i => (1 - X i) * ‖W i‖ ^ 2 / 2
  set b : ℕ → ℝ := fun i => (1 - X i) * inner ℝ h (W i)
  have hR : IntervalIntegrable (fun l => ω * A l * (1 - stepFn N lam X l) *
      ‖stepFn N lam W l‖ ^ 2 / 2 + ω * Cb l * (1 - stepFn N lam X l) *
        inner ℝ h (stepFn N lam W l)) volume 0 1 := by
    have := (intervalIntegrable_mul_stepFn a hlam0 hlamN hanti hAI).add
      (intervalIntegrable_mul_stepFn b hlam0 hlamN hanti hCI)
    refine this.congr fun l _ => ?_
    simp only [stepFn, a, b]
    ring
  have hL : IntervalIntegrable (fun l => -(‖h‖ ^ 2 * (g l * (1 - stepFn N lam X l))))
      volume 0 1 :=
    ((intervalIntegrable_mul_stepFn (fun i => 1 - X i) hlam0 hlamN hanti hgI).const_mul
      (‖h‖ ^ 2)).neg
  have hmono := intervalIntegral.integral_mono_on zero_le_one hL hR hpt
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at hmono
  have := mul_le_mul_of_nonneg_left hcost (sq_nonneg ‖h‖)
  linarith

/-! ### The remaining square at `W_λ` -/

/-- **The remaining `W_λ` square**, integral form (joint paper, Lemma 3.3.2, Claim 4): with
`C = ωC̄`, `A₁ = A - 2ηe^rC̄ > 0`, `X ∈ [0, 1]`, `0 ≤ κ ≤ (e^r - 1)P`, the remaining `W_λ` square
after the density reserve costs at most `(e^r - 1)² P² (∫₀¹ ωC̄²/(2A₁)) |h|²` (`X ≤ 1` used in the
cost). -/
theorem densityRemainder_ge {ω η r κ P : ℝ} {A Cb : ℝ → ℝ} (X : ℕ → ℝ) (W : ℕ → E) (h : E)
    (hlam0 : lam 0 = 1) (hlamN : lam (N + 1) = 0) (hanti : ∀ i ≤ N, lam (i + 1) ≤ lam i)
    (hω : 0 ≤ ω) (hA1 : ∀ l ∈ Icc (0 : ℝ) 1, 0 < A l - 2 * η * Real.exp r * Cb l)
    (hX0 : ∀ i ≤ N, 0 ≤ X i) (hX1 : ∀ i ≤ N, X i ≤ 1) (hκ0 : 0 ≤ κ)
    (hκ : κ ≤ (Real.exp r - 1) * P)
    (hAI : IntervalIntegrable (fun l => ω * A l) volume 0 1)
    (hCI : IntervalIntegrable (fun l => ω * Cb l) volume 0 1)
    (hgI : IntervalIntegrable (fun l => ω * Cb l ^ 2 / (2 * (A l - 2 * η * Real.exp r * Cb l)))
      volume 0 1) :
    -((Real.exp r - 1) ^ 2 * P ^ 2 *
        (∫ l in (0 : ℝ)..1, ω * Cb l ^ 2 / (2 * (A l - 2 * η * Real.exp r * Cb l))) *
          ‖h‖ ^ 2) ≤
      ∫ l in (0 : ℝ)..1, ((ω * A l * stepFn N lam X l / 2 -
          η * Real.exp r * (ω * Cb l) * stepFn N lam X l) * ‖stepFn N lam W l‖ ^ 2 -
        ω * Cb l * stepFn N lam X l * κ * inner ℝ h (stepFn N lam W l)) := by
  set g : ℝ → ℝ := fun l => ω * Cb l ^ 2 / (2 * (A l - 2 * η * Real.exp r * Cb l))
  have hpt : ∀ l ∈ Icc (0 : ℝ) 1,
      -((Real.exp r - 1) ^ 2 * P ^ 2 * g l * ‖h‖ ^ 2) ≤
      (ω * A l * stepFn N lam X l / 2 -
          η * Real.exp r * (ω * Cb l) * stepFn N lam X l) * ‖stepFn N lam W l‖ ^ 2 -
        ω * Cb l * stepFn N lam X l * κ * inner ℝ h (stepFn N lam W l) := by
    intro l hl
    have hi := cellIndex_le (N := N) (lam := lam) l
    exact ALG5.cost_Wl hω (hA1 l hl) (hX0 _ hi) (hX1 _ hi) hκ0 hκ h _
  set a : ℕ → ℝ := fun i => X i * ‖W i‖ ^ 2
  set b : ℕ → ℝ := fun i => X i * κ * inner ℝ h (W i)
  have hR : IntervalIntegrable (fun l => (ω * A l * stepFn N lam X l / 2 -
          η * Real.exp r * (ω * Cb l) * stepFn N lam X l) * ‖stepFn N lam W l‖ ^ 2 -
        ω * Cb l * stepFn N lam X l * κ * inner ℝ h (stepFn N lam W l)) volume 0 1 := by
    have := ((intervalIntegrable_mul_stepFn a hlam0 hlamN hanti
      ((hAI.div_const 2).sub (hCI.const_mul (η * Real.exp r))))).sub
      (intervalIntegrable_mul_stepFn b hlam0 hlamN hanti hCI)
    refine this.congr fun l _ => ?_
    simp only [stepFn, a, b]
    ring
  have hL : IntervalIntegrable (fun l => -((Real.exp r - 1) ^ 2 * P ^ 2 * g l * ‖h‖ ^ 2))
      volume 0 1 := by
    have := ((hgI.const_mul ((Real.exp r - 1) ^ 2 * P ^ 2)).mul_const (‖h‖ ^ 2)).neg
    exact this
  have hmono := intervalIntegral.integral_mono_on zero_le_one hL hR hpt
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_const_mul] at hmono
  exact hmono

/-! ### The total density and Jensen's inequality -/

variable [CompleteSpace E]

/-- **The mean `W°`** as cell sums: `t̄ = t(0) + ∫₀¹ t'X`, `∫₀¹ t'X W_λ` and `∫₀¹ t'X|W_λ|²` are the
sums of `(∫_{cell} t') X_i` times `1`, `W_i`, `|W_i|²`. -/
theorem integral_totalDensity_eq {tl : ℝ → ℝ} (X : ℕ → ℝ) (W : ℕ → E) (hlam0 : lam 0 = 1)
    (hlamN : lam (N + 1) = 0) (hanti : ∀ i ≤ N, lam (i + 1) ≤ lam i)
    (ht : IntervalIntegrable tl volume 0 1) :
    (∫ l in (0 : ℝ)..1, tl l * stepFn N lam X l) =
        ∑ i ∈ Finset.range (N + 1), cellInt lam tl i * X i ∧
      (∫ l in (0 : ℝ)..1, (tl l * stepFn N lam X l) • stepFn N lam W l) =
        ∑ i ∈ Finset.range (N + 1), (cellInt lam tl i * X i) • W i ∧
      (∫ l in (0 : ℝ)..1, tl l * stepFn N lam X l * ‖stepFn N lam W l‖ ^ 2) =
        ∑ i ∈ Finset.range (N + 1), cellInt lam tl i * X i * ‖W i‖ ^ 2 := by
  refine ⟨integral_mul_stepFn X hlam0 hlamN hanti ht, ?_, ?_⟩
  · have e : (fun l => (tl l * stepFn N lam X l) • stepFn N lam W l) =
        fun l => tl l • stepFn N lam (fun i => X i • W i) l := by
      funext l; simp only [stepFn, mul_smul]
    rw [e, integral_smul_stepFn _ hlam0 hlamN hanti ht]
    exact Finset.sum_congr rfl fun i _ => by rw [cellInt, mul_smul]
  · have e : (fun l => tl l * stepFn N lam X l * ‖stepFn N lam W l‖ ^ 2) =
        fun l => tl l * stepFn N lam (fun i => X i * ‖W i‖ ^ 2) l := by
      funext l; simp only [stepFn]; ring
    rw [e, integral_mul_stepFn _ hlam0 hlamN hanti ht]
    exact Finset.sum_congr rfl fun i _ => by rw [cellInt]; ring

/-- **Jensen's inequality for `W°`**, integral form: for `t' ≥ 0` on `[0, 1]`, `X ≥ 0`,
`t(0) ≥ 0` and `t̄ = t(0) + ∫₀¹ t'X > 0`, the mean `W° = (t(0)W_N + ∫₀¹ t'X W_λ)/t̄` satisfies
`|W°|² ≤ (t(0)|W_N|² + ∫₀¹ t'X|W_λ|²)/t̄`. -/
theorem norm_sq_totalDensity_le {tl : ℝ → ℝ} {t0 tbar : ℝ} (X : ℕ → ℝ) (W : ℕ → E)
    (hlam0 : lam 0 = 1) (hlamN : lam (N + 1) = 0) (hanti : ∀ i ≤ N, lam (i + 1) ≤ lam i)
    (ht : IntervalIntegrable tl volume 0 1) (htnn : ∀ l ∈ Icc (0 : ℝ) 1, 0 ≤ tl l)
    (hX : ∀ i ≤ N, 0 ≤ X i) (ht0 : 0 ≤ t0)
    (htbar : tbar = t0 + ∫ l in (0 : ℝ)..1, tl l * stepFn N lam X l) (htpos : 0 < tbar) :
    ‖tbar⁻¹ • (t0 • W N + ∫ l in (0 : ℝ)..1, (tl l * stepFn N lam X l) • stepFn N lam W l)‖ ^ 2
      ≤ (t0 * ‖W N‖ ^ 2 +
          ∫ l in (0 : ℝ)..1, tl l * stepFn N lam X l * ‖stepFn N lam W l‖ ^ 2) / tbar := by
  obtain ⟨e1, e2, e3⟩ := integral_totalDensity_eq X W hlam0 hlamN hanti ht
  rw [e2, e3]
  rw [e1] at htbar
  set c : ℕ → ℝ := fun i => cellInt lam tl i * X i
  have hc : ∀ i ≤ N, 0 ≤ c i := fun i hi => mul_nonneg
    (intervalIntegral.integral_nonneg (hanti i hi) fun l hl => htnn l
      ⟨(lam_mem_Icc hlam0 hlamN hanti (show i + 1 ≤ N + 1 by omega)).1.trans hl.1,
        hl.2.trans (lam_mem_Icc hlam0 hlamN hanti (show i ≤ N + 1 by omega)).2⟩) (hX i hi)
  -- weights over `0, …, N + 1`, the last one `t(0)` at `W_N`
  set γ : ℕ → ℝ := fun j => if j = N + 1 then t0 else c j
  set V : ℕ → E := fun j => if j = N + 1 then W N else W j
  have hS : ∀ (φ : ℕ → ℝ → E → ℝ),
      ∑ j ∈ Finset.range (N + 2), φ j (γ j) (V j) =
        ∑ i ∈ Finset.range (N + 1), φ i (c i) (W i) + φ (N + 1) t0 (W N) := by
    intro φ
    rw [Finset.sum_range_succ]
    congr 1
    · exact Finset.sum_congr rfl fun i hi => by
        have : i ≠ N + 1 := by simp at hi; omega
        simp only [γ, V, this, ↓reduceIte]
    · simp only [γ, V, ↓reduceIte]
  have hSv : ∑ j ∈ Finset.range (N + 2), γ j • V j =
      ∑ i ∈ Finset.range (N + 1), c i • W i + t0 • W N := by
    rw [Finset.sum_range_succ]
    congr 1
    · exact Finset.sum_congr rfl fun i hi => by
        have : i ≠ N + 1 := by simp at hi; omega
        simp only [γ, V, this, ↓reduceIte]
    · simp only [γ, V, ↓reduceIte]
  have hγ : ∀ j ∈ Finset.range (N + 2), 0 ≤ γ j := by
    intro j hj
    by_cases h : j = N + 1
    · simp only [γ, h, ↓reduceIte]; exact ht0
    · simp only [γ, h, ↓reduceIte]; exact hc j (by simp at hj; omega)
  have hsum : ∑ j ∈ Finset.range (N + 2), γ j = tbar := by
    rw [hS (fun _ a _ => a), htbar]; ring
  have hJ := ALG5.norm_sq_wmean_le (Finset.range (N + 2)) γ V hγ (hsum ▸ htpos)
  rw [hsum, hSv, hS (fun _ a v => a * ‖v‖ ^ 2)] at hJ
  rw [add_comm (t0 • W N), div_eq_inv_mul, add_comm (t0 * ‖W N‖ ^ 2)]
  exact hJ

/-- **The density reserve**, integral form (joint paper, Lemma 3.3.2, Claim 4): with `C = θt'`,
`t(0) ≤ t̄` and `1/t̄ ≤ e^r` (and `ηθ ≥ 0`), `ηθ|W°|² ≤ ηθ|W_N|² + ηe^r ∫₀¹ C X |W_λ|²`. -/
theorem reserve_density_integral {tl : ℝ → ℝ} {t0 tbar η θ r : ℝ} (X : ℕ → ℝ) (W : ℕ → E)
    (hlam0 : lam 0 = 1) (hlamN : lam (N + 1) = 0) (hanti : ∀ i ≤ N, lam (i + 1) ≤ lam i)
    (ht : IntervalIntegrable tl volume 0 1) (htnn : ∀ l ∈ Icc (0 : ℝ) 1, 0 ≤ tl l)
    (hX : ∀ i ≤ N, 0 ≤ X i) (ht0 : 0 ≤ t0)
    (htbar : tbar = t0 + ∫ l in (0 : ℝ)..1, tl l * stepFn N lam X l) (htpos : 0 < tbar)
    (hη : 0 ≤ η) (hθ : 0 ≤ θ) (hr : tbar⁻¹ ≤ Real.exp r) :
    η * θ * ‖tbar⁻¹ • (t0 • W N +
        ∫ l in (0 : ℝ)..1, (tl l * stepFn N lam X l) • stepFn N lam W l)‖ ^ 2 ≤
      η * θ * ‖W N‖ ^ 2 + η * Real.exp r *
        ∫ l in (0 : ℝ)..1, θ * tl l * stepFn N lam X l * ‖stepFn N lam W l‖ ^ 2 := by
  have hJ := norm_sq_totalDensity_le X W hlam0 hlamN hanti ht htnn hX ht0 htbar htpos
  set J := ∫ l in (0 : ℝ)..1, tl l * stepFn N lam X l * ‖stepFn N lam W l‖ ^ 2
  have hJnn : 0 ≤ J := intervalIntegral.integral_nonneg zero_le_one fun l hl =>
    mul_nonneg (mul_nonneg (htnn l hl) (hX _ (cellIndex_le l))) (sq_nonneg _)
  have hθJ : ∫ l in (0 : ℝ)..1, θ * tl l * stepFn N lam X l * ‖stepFn N lam W l‖ ^ 2 =
      θ * J := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun l _ => by ring
  rw [hθJ]
  have hint : 0 ≤ ∫ l in (0 : ℝ)..1, tl l * stepFn N lam X l :=
    intervalIntegral.integral_nonneg zero_le_one fun l hl =>
      mul_nonneg (htnn l hl) (hX _ (cellIndex_le l))
  have ht0le : t0 ≤ tbar := by linarith
  have h1 : (t0 * ‖W N‖ ^ 2 + J) / tbar ≤ ‖W N‖ ^ 2 + Real.exp r * J := by
    rw [add_div]
    have ha : t0 * ‖W N‖ ^ 2 / tbar ≤ ‖W N‖ ^ 2 := by
      rw [div_le_iff₀ htpos]
      nlinarith [sq_nonneg ‖W N‖]
    have hb : J / tbar ≤ Real.exp r * J := by
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right hr hJnn
    linarith
  have hηθ : 0 ≤ η * θ := mul_nonneg hη hθ
  calc η * θ * ‖tbar⁻¹ • (t0 • W N +
        ∫ l in (0 : ℝ)..1, (tl l * stepFn N lam X l) • stepFn N lam W l)‖ ^ 2
      ≤ η * θ * (‖W N‖ ^ 2 + Real.exp r * J) :=
        mul_le_mul_of_nonneg_left (hJ.trans h1) hηθ
    _ = _ := by ring

end Dockery.Internal.ALG8
