/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.NestedGroups.Dissipation.IdentityIBP
public import Dockery.NestedGroups.Dissipation.IdentityAlgebra
public import Dockery.NestedGroups.Weights.Gradients

/-!
# The dissipation identity for the nested-group weights, pointwise

The dissipation identity (joint paper (3.2.1), Appendix A), for the concrete weights
`wᵢ = e^{r(1 − λᵢ)}` and coefficients `fᵢ = Fᵢ − Fᵢ₊₁` along the normalized profile: since
`∇ log Uⱼ = qⱼ + pPⱼh`, for `i ≤ j` we have `∇(fⱼwᵢ/Uⱼ) = (wᵢ/Uⱼ)[ḟⱼh − fⱼqⱼ + pfⱼ(τᵢ − Pⱼ)h]`
(compare (A.4)), and `−Sh·W° = −ξh·W° − θh·∇log S + θ|h|²` (compare (A.3)). The integrand
produced by the integrations by parts (`Dockery.Internal.KEY.neg_integral_entropyRate_eq`) is
rewritten, at each interior point, as `ξ² + d (Q + h·L − ξ h·W°)` with `Q`, `L` of the identity
(`Dockery.Internal.KEY.identity33_pointwise`, with (3.1.4a)–(3.1.5) for the concrete coefficients).

Species are `Fin (M + 1)` here (Lean `0` = paper `1`); `ℕ`-indexed data are the extensions by
zero (`extN`).

## Main statements

* `Dockery.Internal.KEY.h32_concrete`: (3.1.4a)–(3.1.5) for `F = F(λ)`.
* `Dockery.Internal.KEY.pair_term`: the gradient of `fᵢwⱼ/Uᵢ` against `∇uⱼ`.
* `Dockery.Internal.KEY.integrand_eq_concrete`: the integrand equals `ξ² + d(Q + h·L − ξh·W°)`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §3.1.3, §3.2
  and Appendix A.
-/

public section

namespace Dockery.Internal.KEY

open Set Dockery.Internal.ALG1 Dockery.Internal.ALG2 Dockery.Proof InnerProductSpace
open scoped RealInnerProductSpace Gradient

/-! ### Indices -/

/-- Extension by zero of a `Fin (M + 1)`-indexed family to `ℕ`. -/
@[expose] def extN {α : Type*} [Zero α] {M : ℕ} (φ : Fin (M + 1) → α) (k : ℕ) : α :=
  if h : k < M + 1 then φ ⟨k, h⟩ else 0

theorem extN_val {α : Type*} [Zero α] {M : ℕ} (φ : Fin (M + 1) → α) (i : Fin (M + 1)) :
    extN φ i = φ i := by
  simp [extN, i.isLt]

theorem extN_of_lt {α : Type*} [Zero α] {M : ℕ} (φ : Fin (M + 1) → α) {k : ℕ}
    (h : k < M + 1) : extN φ k = φ ⟨k, h⟩ := by
  simp [extN, h]

theorem sum_Iic_eq_sum_range {β : Type*} [AddCommMonoid β] {M : ℕ} (i : Fin (M + 1))
    (φ : ℕ → β) : ∑ k ∈ Finset.Iic i, φ k = ∑ k ∈ Finset.range (i + 1), φ k := by
  rw [Nat.range_succ_eq_Iic, ← Fin.map_valEmbedding_Iic, Finset.sum_map]
  rfl

theorem sum_sum_Iic_eq {β : Type*} [AddCommMonoid β] {M : ℕ} (φ : ℕ → ℕ → β) :
    ∑ i : Fin (M + 1), ∑ j ∈ Finset.Iic i, φ i j =
      ∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (i + 1), φ i j := by
  rw [← Fin.sum_univ_eq_sum_range (fun i ↦ ∑ j ∈ Finset.range (i + 1), φ i j)]
  exact Finset.sum_congr rfl fun i _ ↦ sum_Iic_eq_sum_range i (φ i)

theorem sum_range_eq_sum_fin {β : Type*} [AddCommMonoid β] {M : ℕ} (φ : Fin (M + 1) → β) :
    ∑ k ∈ Finset.range (M + 1), extN φ k = ∑ k, φ k := by
  rw [← Fin.sum_univ_eq_sum_range (extN φ)]
  simp [extN_val]

/-! ### (3.1.4a)–(3.1.5) for the concrete coefficients -/

/-- (3.1.4a)–(3.1.5) at a rate `0 < λ`: `λ⁻¹(Ḟ + p(1 − λ)F) = (1 + λ⁻¹)F − θt(λ)`, `F = F(λ)`,
`Ḟ = ∂_ω F(λ)` (from the initial-value problem (3.1.6)). -/
theorem h32_concrete {ω l : ℝ} (h0 : 0 ≤ ω) (h1 : ω ≤ 14 / 25) (hl : 0 < l) :
    l⁻¹ * (deriv (fun ω' ↦ bigF ω' l) ω + pOf ω * (1 - l) * bigF ω l) =
      (1 + l⁻¹) * bigF ω l - thetaOf ω * tOf ω l := by
  have hlt : ω < 1 + tConst := by unfold tConst; linarith
  have hB := bigB_pos h0 h1 hl.le
  rw [(hasDerivAt_bigF_omega hl hlt hB.ne').deriv]
  have hF : bigF ω l = l * (thetaOf ω * tOf ω l * bigB ω l) / (1 + l) := by
    rw [bigF, bigH_eq_theta_mul hlt]
  rw [hF]
  exact coeff_identity_32 hl hB.ne' (by rw [smallD])

/-! ### One term of the double sum -/

/-- **One term of the gradient part** (compare joint paper (A.4)). With `U ≠ 0` (in use,
`U = ∑_{k ∈ s} wₖvₖ`), `ℓ = ⟪h, ·⟫`, `Dvₖ(∇vⱼ) = ⟪∇vₖ, ∇vⱼ⟫`, the derivative of `f wⱼ/U`
(computed by `hasFDerivAt_ratio` with `∇f = ḟ h`, `∇wₖ = pτₖwₖ h`) applied to `∇vⱼ`, times
`dⱼ`, equals `−d λⱼ⁻¹ ⟪wⱼ∇vⱼ, U⁻¹(f q − ḟ h − pf(τⱼ − P) h)⟫` (`λⱼ = d/dⱼ`). -/
theorem pair_term {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {N : ℕ}
    (s : Finset (Fin N)) (j : Fin N) (gv : Fin N → F) (h : F) (ℓ : F →L[ℝ] ℝ)
    (Dv : Fin N → F →L[ℝ] ℝ) (w v τ : Fin N → ℝ) {U f fd p dj d₀ : ℝ}
    (hℓ : ∀ y, ℓ y = ⟪h, y⟫) (hDv : ∀ k, Dv k (gv j) = ⟪gv k, gv j⟫)
    (hU0 : U ≠ 0) (hd₀ : d₀ ≠ 0) (hdj : dj ≠ 0) :
    dj * (((U)⁻¹ • (w j • (fd • ℓ) + f • ((p * τ j * w j) • ℓ)) -
        (f * w j / U ^ 2) • ∑ k ∈ s, (w k • Dv k + v k • ((p * τ k * w k) • ℓ))) (gv j)) =
      -d₀ * ((d₀ / dj)⁻¹ * ⟪w j • gv j, U⁻¹ • (f • (U⁻¹ • ∑ k ∈ s, w k • gv k) - fd • h -
        (p * f * (τ j - (∑ k ∈ s, τ k * (w k * v k)) / U)) • h)⟫) := by
  have hsum : (∑ k ∈ s, (w k • Dv k + v k • ((p * τ k * w k) • ℓ))) (gv j) =
      ∑ k ∈ s, w k * ⟪gv j, gv k⟫ + p * ⟪h, gv j⟫ * ∑ k ∈ s, τ k * (w k * v k) := by
    rw [sum_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [add_apply, smul_apply, smul_eq_mul, hℓ, hDv, real_inner_comm (gv k)]
    ring
  have hin : ⟪gv j, ∑ k ∈ s, w k • gv k⟫ = ∑ k ∈ s, w k * ⟪gv j, gv k⟫ := by
    rw [inner_sum]
    exact Finset.sum_congr rfl fun k _ ↦ real_inner_smul_right _ _ _
  rw [sub_apply, smul_apply, smul_apply, hsum]
  simp only [smul_apply, add_apply, smul_eq_mul, hℓ, real_inner_smul_left, real_inner_smul_right,
    inner_sub_right, hin, real_inner_comm (gv j) h]
  generalize ∑ k ∈ s, w k * ⟪gv j, gv k⟫ = A
  generalize ∑ k ∈ s, τ k * (w k * v k) = B
  field_simp
  ring

/-! ### The right-hand sides of `pointwise_bound` -/

/-- `Q + h · L` of (3.2.1) for the coefficients of joint §3.1 at `ω` (rates `lam`, masses
`mm`, vectors `q`, `h`): the right-hand side of `pointwise_bound`, verbatim. -/
@[expose] noncomputable def qlPB {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (M : ℕ) (ω : ℝ) (lam mm : ℕ → ℝ) (q : ℕ → F) (h : F) : ℝ :=
  let θ := thetaOf ω
  let Fc : ℕ → ℝ := fun k ↦ if k = 0 then θ else if k ≤ M then bigF ω (lam k) else 0
  let Fd : ℕ → ℝ := fun k ↦ if k = 0 then θ else
    if k ≤ M then deriv (fun ω' ↦ bigF ω' (lam k)) ω else 0
  let t : ℕ → ℝ := fun k ↦ tOf ω (lam k)
  let W : ℕ → F := fun i ↦ q i - h
  let tbar : ℝ := ∑ i ∈ Finset.range M, (t i - t (i + 1)) * massRatio mm i M + t M
  ALG4.qForm M (fun i ↦ (1 + (lam i)⁻¹) * Fc i - (1 + (lam (i + 1))⁻¹) * Fc (i + 1))
      (fun i ↦ (lam (i + 1))⁻¹ - (lam i)⁻¹) (fun j ↦ Fc j - Fc (j + 1)) (massRatio mm) q W +
    inner ℝ h (ALG4.vecL M θ (pOf ω) (t M) tbar (fun i ↦ t i - t (i + 1))
      (fun i ↦ (1 + (lam i)⁻¹) * Fc i - (1 + (lam (i + 1))⁻¹) * Fc (i + 1))
      (fun j ↦ Fc j - Fc (j + 1)) (fun j ↦ Fd j - Fd (j + 1))
      (fun i ↦ (lam (i + 1))⁻¹ - (lam i)⁻¹) (meanTau lam mm) (massRatio mm) q W)

/-- `W° = t̄⁻¹(∑_{i<M} γᵢ x_{iM} Wᵢ + t_M W_M)` in the form of `pointwise_bound`. -/
@[expose] noncomputable def woPB {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (M : ℕ) (ω : ℝ) (lam mm : ℕ → ℝ) (q : ℕ → F) (h : F) : F :=
  let t : ℕ → ℝ := fun k ↦ tOf ω (lam k)
  let W : ℕ → F := fun i ↦ q i - h
  let tbar : ℝ := ∑ i ∈ Finset.range M, (t i - t (i + 1)) * massRatio mm i M + t M
  tbar⁻¹ • (∑ i ∈ Finset.range M, ((t i - t (i + 1)) * massRatio mm i M) • W i + t M • W M)

/-! ### The nested-group data at a point, indexed by `ℕ` -/

section Concrete

variable {n M : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- `λₖ = d₁/dₖ`. -/
@[expose] noncomputable def lamSeq (d₁ : ℝ) (d : Fin (M + 1) → ℝ) : ℕ → ℝ :=
  extN fun k ↦ d₁ / d k

/-- `m*ₖ = wₖuₖ` at `x`. -/
@[expose] noncomputable def mmSeq (w v : Fin (M + 1) → E → ℝ) (x : E) : ℕ → ℝ :=
  extN fun k ↦ w k x * v k x

/-- `Gₖ = wₖ∇uₖ` at `x`. -/
@[expose] noncomputable def gradSeq (w v : Fin (M + 1) → E → ℝ) (x : E) : ℕ → E :=
  extN fun k ↦ w k x • ∇ (v k) x

/-- `qᵢ = Uᵢ⁻¹ ∑_{k ≤ i} Gₖ`. -/
@[expose] noncomputable def qSeq (w v : Fin (M + 1) → E → ℝ) (x : E) (i : ℕ) : E :=
  (cumMass (mmSeq w v x) i)⁻¹ • ∑ k ∈ Finset.range (i + 1), gradSeq w v x k

theorem mmSeq_pos {w v : Fin (M + 1) → E → ℝ} {x : E} (hw : ∀ k, 0 < w k x)
    (hv : ∀ k, 0 < v k x) : ∀ k ≤ M, 0 < mmSeq w v x k := fun k hk ↦ by
  rw [mmSeq, extN_of_lt _ (by omega)]
  exact mul_pos (hw _) (hv _)

theorem cumMass_mmSeq (w v : Fin (M + 1) → E → ℝ) (x : E) (i : Fin (M + 1)) :
    cumMass (mmSeq w v x) i = cumMassFn w v i x := by
  unfold cumMass cumMassFn
  rw [← sum_Iic_eq_sum_range]
  simp [mmSeq, extN_val]

theorem cumMass_smul_qSeq {w v : Fin (M + 1) → E → ℝ} {x : E} (hw : ∀ k, 0 < w k x)
    (hv : ∀ k, 0 < v k x) : ∀ i ≤ M, cumMass (mmSeq w v x) i • qSeq w v x i =
      ∑ k ∈ Finset.range (i + 1), gradSeq w v x k := fun i hi ↦ by
  rw [qSeq, smul_smul, mul_inv_cancel₀ (cumMass_pos fun j hj ↦ mmSeq_pos hw hv j (by omega)).ne',
    one_smul]

/-- `tₖ m*ₖ = uₖ` and `tₖ Gₖ = ∇uₖ`, hence `(∑ tₖm*ₖ)⁻¹ ∑ tₖGₖ = ∇S/S`. -/
theorem grad_ratio_concrete {d : Fin (M + 1) → ℝ} (d₁ : ℝ) {θ : E → ℝ}
    {v : Fin (M + 1) → E → ℝ} {x : E} (hvd : ∀ k, HasFDerivAt (v k) (fderiv ℝ (v k) x) x) :
    (∑ k ∈ Finset.range (M + 1),
        tOf (omegaOf θ x) (lamSeq d₁ d k) * mmSeq (weightW d₁ d θ) v x k)⁻¹ •
      ∑ k ∈ Finset.range (M + 1), tOf (omegaOf θ x) (lamSeq d₁ d k) •
        gradSeq (weightW d₁ d θ) v x k =
      (∑ k, v k x)⁻¹ • ∇ (fun y ↦ ∑ k, v k y) x := by
  have htw : ∀ k : Fin (M + 1), tOf (omegaOf θ x) (lamSeq d₁ d k) * weightW d₁ d θ k x = 1 := by
    intro k
    rw [lamSeq, extN_val, tOf, weightW, ← Real.exp_add]
    simp
  have e1 := sum_range_eq_sum_fin (fun k : Fin (M + 1) ↦ v k x)
  have e2 := sum_range_eq_sum_fin (fun k : Fin (M + 1) ↦ ∇ (v k) x)
  have h1 : ∀ k, tOf (omegaOf θ x) (lamSeq d₁ d k) * mmSeq (weightW d₁ d θ) v x k =
      extN (fun k : Fin (M + 1) ↦ v k x) k := by
    intro k
    by_cases hk : k < M + 1
    · rw [mmSeq, extN_of_lt _ hk, extN_of_lt _ hk, ← mul_assoc]
      have := htw ⟨k, hk⟩
      simp only at this
      rw [this, one_mul]
    · simp [mmSeq, extN, hk]
  have h2 : ∀ k, tOf (omegaOf θ x) (lamSeq d₁ d k) • gradSeq (weightW d₁ d θ) v x k =
      extN (fun k : Fin (M + 1) ↦ ∇ (v k) x) k := by
    intro k
    by_cases hk : k < M + 1
    · rw [gradSeq, extN_of_lt _ hk, extN_of_lt _ hk, smul_smul]
      have := htw ⟨k, hk⟩
      simp only at this
      rw [this, one_smul]
    · simp [gradSeq, extN, hk]
  have hS : HasFDerivAt (fun y ↦ ∑ k, v k y) (∑ k, fderiv ℝ (v k) x) x :=
    HasFDerivAt.fun_sum fun k _ ↦ hvd k
  simp only [h1, h2, e1, e2]
  congr 1
  rw [gradient, hS.fderiv, map_sum]
  rfl

/-- `D(S/θ − 1)(∇θ) = S ⟪h, ∇S/S − h⟫`, `h = ∇θ/θ` (so `∫(S/θ − 1)dΔθ = −d∫Sh·W°` after
integration by parts, joint paper (A.3)). -/
theorem fderiv_ratio_theta {θ S : E → ℝ} {x : E} (hθd : HasFDerivAt θ (fderiv ℝ θ x) x)
    (hSd : HasFDerivAt S (fderiv ℝ S x) x) (hθx : θ x ≠ 0) (hSx : S x ≠ 0) :
    fderiv ℝ (fun y ↦ S y / θ y - 1) x (∇ θ x) =
      S x * ⟪(θ x)⁻¹ • ∇ θ x, (S x)⁻¹ • ∇ S x - (θ x)⁻¹ • ∇ θ x⟫ := by
  have hinv := (hasDerivAt_inv hθx).comp_hasFDerivAt x hθd
  have h := (hSd.fun_mul hinv).sub_const 1
  have hd : HasFDerivAt (fun y ↦ S y / θ y - 1)
      (S x • ((-(θ x ^ 2)⁻¹) • fderiv ℝ θ x) + (θ x)⁻¹ • fderiv ℝ S x) x :=
    h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by simp [div_eq_mul_inv])
  rw [hd.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, ← inner_gradient_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm (∇ S x)]
  field_simp
  ring

/-- **The dissipation identity at an interior point, for the nested-group weights**.
With `S = ∑ uₖ`, `ξ = S − θ`, `h = ∇θ/θ`, `W° = ∇S/S − h`, the integrand of
`neg_integral_entropyRate_eq` for `wⱼ = weightW`, `fᵢ = coefF` equals
`ξ² + d (Q + h·L − ξ h·W°)` with `Q + h·L = qlPB` (the right side of `pointwise_bound`) at
`ω = log((1 + T)θ(x))`, `λₖ = d₁/dₖ`, `m*ₖ = wₖuₖ`, `qᵢ = Uᵢ⁻¹∑_{k≤i} wₖ∇uₖ`. -/
theorem integrand_eq_concrete {d : Fin (M + 1) → ℝ} (hd_pos : ∀ i, 0 < d i) {θ : E → ℝ}
    {v : Fin (M + 1) → E → ℝ} {x : E} (hθd : HasFDerivAt θ (fderiv ℝ θ x) x) (hθx : 0 < θ x)
    (hω : 0 ≤ omegaOf θ x ∧ omegaOf θ x ≤ 14 / 25)
    (hvd : ∀ k, HasFDerivAt (v k) (fderiv ℝ (v k) x) x) (hvpos : ∀ k, 0 < v k x) :
    (∑ k, v k x - θ x) ^ 2 -
        d ⟨0, M.succ_pos⟩ * fderiv ℝ (fun y ↦ (∑ k, v k y) / θ y - 1) x (∇ θ x) -
        ∑ i, ∑ j ∈ Finset.Iic i, d j * fderiv ℝ (fun y ↦ coefF (d ⟨0, M.succ_pos⟩) d θ i y *
          weightW (d ⟨0, M.succ_pos⟩) d θ j y /
            cumMassFn (weightW (d ⟨0, M.succ_pos⟩) d θ) v i y) x (∇ (v j) x) =
      (∑ k, v k x - θ x) ^ 2 + d ⟨0, M.succ_pos⟩ *
        (qlPB M (omegaOf θ x) (lamSeq (d ⟨0, M.succ_pos⟩) d)
            (mmSeq (weightW (d ⟨0, M.succ_pos⟩) d θ) v x)
            (qSeq (weightW (d ⟨0, M.succ_pos⟩) d θ) v x) ((θ x)⁻¹ • ∇ θ x) -
          (∑ k, v k x - θ x) * ⟪(θ x)⁻¹ • ∇ θ x,
            (∑ k, v k x)⁻¹ • ∇ (fun y ↦ ∑ k, v k y) x - (θ x)⁻¹ • ∇ θ x⟫) := by
  set d₀ := d ⟨0, M.succ_pos⟩ with hd₀def
  have hd₀ : 0 < d₀ := hd_pos _
  set w := weightW d₀ d θ with hwdef
  set ω := omegaOf θ x with hωdef
  set p := pOf ω with hpdef
  set lam := lamSeq d₀ d with hlamdef
  set mm := mmSeq w v x with hmmdef
  set G := gradSeq w v x with hGdef
  set hv := (θ x)⁻¹ • ∇ θ x with hvdef
  set ℓ : E →L[ℝ] ℝ := (θ x)⁻¹ • fderiv ℝ θ x with hℓdef
  have hθω : thetaOf ω = θ x := thetaOf_omegaOf hθx
  have hlam_val : ∀ k : Fin (M + 1), lam k = d₀ / d k := fun k ↦ extN_val _ k
  have hlam_lt : ∀ k (hk : k < M + 1), lam k = d₀ / d ⟨k, hk⟩ := fun k hk ↦ extN_of_lt _ hk
  have hwpos : ∀ k, 0 < w k x := fun k ↦ weightW_pos _ _ _ _ _
  -- the coefficients `Fₖ`, `Ḟₖ` in the form of `pointwise_bound`
  have hFc : ∀ k, coefBigF d₀ d θ k x =
      (if k = 0 then thetaOf ω else if k ≤ M then bigF ω (lam k) else 0) := by
    intro k
    by_cases hk0 : k = 0
    · simp [coefBigF, hk0, hθω]
    by_cases hkM : k ≤ M
    · have hk : k < M + 1 := by omega
      simp [coefBigF, hk0, hkM, hk, hlam_lt k hk, hωdef]
    · simp [coefBigF, hk0, hkM, show ¬k < M + 1 by omega]
  have hFd : ∀ k, coefBigFd d₀ d θ k x = (if k = 0 then thetaOf ω else
      if k ≤ M then deriv (fun ω' ↦ bigF ω' (lam k)) ω else 0) := by
    intro k
    by_cases hk0 : k = 0
    · simp [coefBigFd, hk0, hθω]
    by_cases hkM : k ≤ M
    · have hk : k < M + 1 := by omega
      simp [coefBigFd, hk0, hkM, hk, hlam_lt k hk, hωdef]
    · simp [coefBigFd, hk0, hkM, show ¬k < M + 1 by omega]
  set Fc : ℕ → ℝ := fun k ↦ if k = 0 then thetaOf ω else if k ≤ M then bigF ω (lam k) else 0
    with hFcdef
  set Fd : ℕ → ℝ := fun k ↦ if k = 0 then thetaOf ω else
    if k ≤ M then deriv (fun ω' ↦ bigF ω' (lam k)) ω else 0 with hFddef
  set t : ℕ → ℝ := fun k ↦ tOf ω (lam k) with htdef
  -- derivatives
  have hℓ : ∀ y, ℓ y = ⟪hv, y⟫ := fun y ↦ by
    simp [hℓdef, hvdef, real_inner_smul_left]
  have hwd : ∀ j, HasFDerivAt (w j) ((p * (1 - d₀ / d j) * w j x) • ℓ) x := fun j ↦
    hasFDerivAt_weightW hθd hθx hω.2 d₀ d j
  have hFbd : ∀ k, HasFDerivAt (coefBigF d₀ d θ k) (coefBigFd d₀ d θ k x • ℓ) x := fun k ↦
    hasFDerivAt_coefBigF hθd hθx hω.2 hd₀.ne' hd_pos k
  have hfd : ∀ i : Fin (M + 1), HasFDerivAt (coefF d₀ d θ i) ((Fd i - Fd (i + 1)) • ℓ) x := by
    intro i
    have h := (hFbd i).sub (hFbd (i + 1))
    rw [hFd, hFd, ← sub_smul] at h
    exact h
  have hUd : ∀ i, HasFDerivAt (cumMassFn w v i) (∑ k ∈ Finset.Iic i,
      (w k x • fderiv ℝ (v k) x + v k x • ((p * (1 - d₀ / d k) * w k x) • ℓ))) x :=
    fun i ↦ HasFDerivAt.fun_sum fun k _ ↦ (hwd k).fun_mul (hvd k)
  have hUpos : ∀ i, 0 < cumMassFn w v i x := cumMassFn_pos hwpos hvpos
  -- index conversions
  have hcm : ∀ i : Fin (M + 1), cumMass mm i = cumMassFn w v i x := cumMass_mmSeq w v x
  have hGs : ∀ i : Fin (M + 1), ∑ k ∈ Finset.range (i + 1), G k =
      ∑ k ∈ Finset.Iic i, w k x • ∇ (v k) x := by
    intro i
    rw [← sum_Iic_eq_sum_range]
    simp [hGdef, gradSeq, extN_val]
  have hP : ∀ i : Fin (M + 1), meanTau lam mm i =
      (∑ k ∈ Finset.Iic i, (1 - d₀ / d k) * (w k x * v k x)) / cumMassFn w v i x := by
    intro i
    unfold meanTau
    rw [hcm, ← sum_Iic_eq_sum_range]
    simp [hlamdef, lamSeq, hmmdef, mmSeq, extN_val]
  have hfi : ∀ i : Fin (M + 1), coefF d₀ d θ i x = Fc i - Fc (i + 1) := fun i ↦ by
    simp only [coefF, hFc, hFcdef]
  -- one term of the double sum
  set Φ : ℕ → ℕ → ℝ := fun i j ↦ (lam j)⁻¹ * ⟪G j, (cumMass mm i)⁻¹ •
      ((Fc i - Fc (i + 1)) • ((cumMass mm i)⁻¹ • ∑ k ∈ Finset.range (i + 1), G k) -
        (Fd i - Fd (i + 1)) • hv -
        (p * (Fc i - Fc (i + 1)) * ((1 - lam j) - meanTau lam mm i)) • hv)⟫ with hΦ
  have hpair : ∀ i : Fin (M + 1), ∀ j ∈ Finset.Iic i, d j * fderiv ℝ (fun y ↦
      coefF d₀ d θ i y * w j y / cumMassFn w v i y) x (∇ (v j) x) = -d₀ * Φ i j := by
    intro i j _
    rw [(hasFDerivAt_ratio (hfd i) (hwd j) (hUd i) (hUpos i).ne').fderiv]
    have e := pair_term (Finset.Iic i) j (fun k ↦ ∇ (v k) x) hv ℓ (fun k ↦ fderiv ℝ (v k) x)
      (fun k ↦ w k x) (fun k ↦ v k x) (fun k ↦ 1 - d₀ / d k) (f := coefF d₀ d θ i x)
      (fd := Fd i - Fd (i + 1)) (p := p) hℓ (fun k ↦ (inner_gradient_left _ _ _).symm)
      (hUpos i).ne' hd₀.ne' (hd_pos j).ne'
    beta_reduce at e
    rw [e, hΦ]
    beta_reduce
    rw [hlam_val, hcm, hGs, hP, hfi]
    simp only [hGdef, gradSeq, extN_val]
  -- the double sum
  have hdouble : ∑ i, ∑ j ∈ Finset.Iic i, d j * fderiv ℝ (fun y ↦
      coefF d₀ d θ i y * w j y / cumMassFn w v i y) x (∇ (v j) x) =
      -d₀ * ∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (i + 1), Φ i j := by
    rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl (hpair i)]
    rw [sum_sum_Iic_eq (fun i j ↦ -d₀ * Φ i j)]
    simp only [Finset.mul_sum]
  -- the dissipation identity, pointwise
  have hm := mmSeq_pos hwpos hvpos
  have hlam : ∀ k ≤ M, 0 < lam k := fun k hk ↦ by
    rw [hlam_lt k (by omega)]; exact div_pos hd₀ (hd_pos _)
  have hlam0 : lam 0 = 1 := by rw [hlam_lt 0 M.succ_pos]; exact div_self hd₀.ne'
  have ht : ∀ k ≤ M, 0 < t k := fun k _ ↦ Real.exp_pos _
  have ht0 : t 0 = 1 := by simp [htdef, hlam0, tOf]
  have h32 : ∀ i ≤ M, (lam i)⁻¹ * (Fd i + p * (1 - lam i) * Fc i) =
      (1 + (lam i)⁻¹) * Fc i - thetaOf ω * t i := by
    intro i hi
    by_cases hi0 : i = 0
    · subst hi0
      simp only [hFcdef, hFddef, htdef, hlam0, ↓reduceIte]
      simp [tOf]
      ring
    · simp only [hFcdef, hFddef, htdef, hi0, hi, ↓reduceIte]
      exact h32_concrete hω.1 hω.2 (hlam i hi)
  have hid := identity33_pointwise (θ := thetaOf ω) (p := p) (lam := lam) (t := t) (F := Fc)
    (Fd := Fd) (mm := mm) G hv hm hlam hlam0 ht ht0 (by simp [hFcdef]) (by simp [hFddef])
    (by simp [hFcdef]) (by simp [hFddef]) h32
  rw [tbar_eq hm, grad_ratio_concrete d₀ hvd] at hid
  have hql : ∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (i + 1), Φ i j -
      thetaOf ω * ⟪hv, (∑ k, v k x)⁻¹ • ∇ (fun y ↦ ∑ k, v k y) x - hv⟫ =
      qlPB M ω lam mm (qSeq w v x) hv := hid
  have hSd : HasFDerivAt (fun y ↦ ∑ k, v k y) (fderiv ℝ (fun y ↦ ∑ k, v k y) x) x :=
    (HasFDerivAt.fun_sum fun k _ ↦ hvd k).differentiableAt.hasFDerivAt
  have hSpos : (∑ k, v k x) ≠ 0 := (Finset.sum_pos (fun k _ ↦ hvpos k) Finset.univ_nonempty).ne'
  rw [hdouble, fderiv_ratio_theta hθd hSd hθx.ne' hSpos, ← hql, hθω]
  ring

/-- `W°` of `pointwise_bound` is `∇S/S − h` for the nested-group data (`wo_eq`). -/
theorem wo_concrete {d : Fin (M + 1) → ℝ} {θ : E → ℝ} {v : Fin (M + 1) → E → ℝ} {x : E}
    (hvd : ∀ k, HasFDerivAt (v k) (fderiv ℝ (v k) x) x) (hvpos : ∀ k, 0 < v k x) (d₁ : ℝ) :
    woPB M (omegaOf θ x) (lamSeq d₁ d) (mmSeq (weightW d₁ d θ) v x) (qSeq (weightW d₁ d θ) v x)
        ((θ x)⁻¹ • ∇ θ x) =
      (∑ k, v k x)⁻¹ • ∇ (fun y ↦ ∑ k, v k y) x - (θ x)⁻¹ • ∇ θ x := by
  have hwpos : ∀ k, 0 < weightW d₁ d θ k x := fun k ↦ weightW_pos _ _ _ _ _
  have h := wo_eq (t := fun k ↦ tOf (omegaOf θ x) (lamSeq d₁ d k))
    (gradSeq (weightW d₁ d θ) v x) (qSeq (weightW d₁ d θ) v x) ((θ x)⁻¹ • ∇ θ x)
    (mmSeq_pos hwpos hvpos) (fun k _ ↦ Real.exp_pos _) (cumMass_smul_qSeq hwpos hvpos)
  rw [grad_ratio_concrete d₁ hvd] at h
  exact h.symm

end Concrete

end Dockery.Internal.KEY
