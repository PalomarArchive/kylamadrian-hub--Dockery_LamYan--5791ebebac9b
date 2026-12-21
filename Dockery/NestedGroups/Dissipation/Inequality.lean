/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.NestedGroups.Dissipation.IdentityConcrete
public import Dockery.NestedGroups.Composition.PointwiseBound
public import Dockery.DensityEstimate.ScalarProfile
public import Dockery.NestedGroups.Assembly.ScalarProfile

/-!
# The dissipation inequality for the scalar-profile criterion

The composition inequality (joint paper (3.3.1), here with the reserve `η = 0.141`) in the
dissipation identity (3.2.1) gives `−ℰ' ≥ 10⁻⁴ d ∫_Ω P|h|² + B_η` (compare (3.4.1)), and the density
estimate (`DensityIntegrated`) bounds `B_η` below by `c ∫_Ω (S − θ)²`. Since
`P ≥ τ₂ ∑_{i>1} wᵢuᵢ/U_N` with `τ₂ > 0`, `wᵢ ≥ 1`, `U_N` bounded (input A2) and `|h|² = |∇θ|²/θ²`,
this gives, for `t ≥ 1` and the normalized profile,
`κ (∫_Ω (S − θ)² + ∑_{i>1} ∫_Ω uᵢ|∇θ|²) ≤ −ℰ'(t)`.

Ingredients: the dissipation identity (`neg_integral_entropyRate_eq`, `integrand_eq_concrete`),
the composition inequality (`pointwise_bound`, with input P9), the integrated density estimate
(`densityEstimate_integrated`).

## Main statements

* `Dockery.Internal.KEY.pointwise_dissipation`: the integrand of `−ℰ'` dominates the integrand of
  `B_η` plus `10⁻⁴ d P|h|²` at every interior point.
* `Dockery.Internal.KEY.dissipation_key`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §§3.1–3.4.
-/

public section

namespace Dockery.Internal.KEY

open Set MeasureTheory TauCeti.PDE InnerProductSpace Dockery.Internal.ALG1 Dockery.Internal.ALG2
  Dockery.Proof
open scoped NNReal RealInnerProductSpace Laplacian Gradient

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

theorem continuousOn_pOf_omega {s : Set E} {θ : E → ℝ} (hθ : ContinuousOn θ s)
    (hpos : ∀ x ∈ s, 0 < θ x) (hω : ∀ x ∈ s, omegaOf θ x ≤ 14 / 25) :
    ContinuousOn (fun x ↦ pOf (omegaOf θ x)) s := by
  have hc := continuousOn_omegaOf hθ hpos
  unfold pOf sOf
  exact (continuousOn_const.sub hc).div (continuousOn_const.add (continuousOn_const.sub hc))
    fun x hx ↦ ne_of_gt (by have := hω x hx; unfold tConst; linarith)

/-- The derivative of a weight `wᵢ` is bounded continuous in `Ω`. -/
theorem bcOn_fderiv_weightW {Ω : Set E} (hΩo : IsOpen Ω) (hcpt : IsCompact (closure Ω))
    {θ : E → ℝ} (hθc : ContinuousOn θ (closure Ω)) (hθ1 : ContDiffOn ℝ 1 θ Ω)
    (hpos : ∀ x ∈ closure Ω, 0 < θ x)
    (hω : ∀ x ∈ closure Ω, 0 ≤ omegaOf θ x ∧ omegaOf θ x ≤ 14 / 25)
    (hDθ : BCOn Ω (fderiv ℝ θ)) {N : ℕ} (d₁ : ℝ) (d : Fin N → ℝ) (i : Fin N) :
    BCOn Ω (fderiv ℝ (weightW d₁ d θ i)) := by
  have bs : BCOn Ω (fun x ↦ pOf (omegaOf θ x) * (1 - d₁ / d i) * weightW d₁ d θ i x *
      (θ x)⁻¹) :=
    (BCOn.of_compact hcpt ((((continuousOn_pOf_omega hθc hpos fun x hx ↦ (hω x hx).2).mul
      continuousOn_const).mul (continuousOn_weightW hθc hpos hω d₁ d i)).mul
        (hθc.inv₀ fun x hx ↦ (hpos x hx).ne'))).mono subset_closure
  refine (bs.smul hDθ).congr fun x hx ↦ ?_
  have hθd : HasFDerivAt θ (fderiv ℝ θ x) x :=
    ((hθ1.differentiableOn one_ne_zero x hx).differentiableAt (hΩo.mem_nhds hx)).hasFDerivAt
  rw [(hasFDerivAt_weightW hθd (hpos x (subset_closure hx)) (hω x (subset_closure hx)).2 d₁ d
    i).fderiv, smul_smul]

/-- The derivative of a coefficient `fᵢ` is bounded continuous in `Ω`. -/
theorem bcOn_fderiv_coefF {Ω : Set E} (hΩo : IsOpen Ω) (hcpt : IsCompact (closure Ω))
    {θ : E → ℝ} (hθc : ContinuousOn θ (closure Ω)) (hθ1 : ContDiffOn ℝ 1 θ Ω)
    (hpos : ∀ x ∈ closure Ω, 0 < θ x)
    (hω : ∀ x ∈ closure Ω, 0 ≤ omegaOf θ x ∧ omegaOf θ x ≤ 14 / 25)
    (hDθ : BCOn Ω (fderiv ℝ θ)) {N : ℕ} {d₁ : ℝ} (hd₁ : d₁ ≠ 0) {d : Fin N → ℝ}
    (hd_pos : ∀ i, 0 < d i) (i : Fin N) : BCOn Ω (fderiv ℝ (coefF d₁ d θ i)) := by
  have bk : ∀ k : ℕ, BCOn Ω (fun x ↦ coefBigFd d₁ d θ k x * (θ x)⁻¹) := fun k ↦
    (BCOn.of_compact hcpt ((continuousOn_coefBigFd hθc hpos (fun x hx ↦ (hω x hx).2) hd₁ hd_pos
      k).mul (hθc.inv₀ fun x hx ↦ (hpos x hx).ne'))).mono subset_closure
  refine (((bk i).smul hDθ).sub ((bk (i + 1)).smul hDθ)).congr fun x hx ↦ ?_
  have hθd : HasFDerivAt θ (fderiv ℝ θ x) x :=
    ((hθ1.differentiableOn one_ne_zero x hx).differentiableAt (hΩo.mem_nhds hx)).hasFDerivAt
  have hx' := hω x (subset_closure hx)
  have h := (hasFDerivAt_coefBigF hθd (hpos x (subset_closure hx)) hx'.2 hd₁ hd_pos i).sub
    (hasFDerivAt_coefBigF hθd (hpos x (subset_closure hx)) hx'.2 hd₁ hd_pos (i + 1))
  have e : fderiv ℝ (coefF d₁ d θ i) x = _ := h.fderiv
  rw [e, smul_smul, smul_smul]

/-- `∑ᵢ fᵢ = θ` (joint paper (3.1.4); it follows from `F₁ = θ`). -/
theorem sum_coefF {N : ℕ} (hN : 0 < N) (d₁ : ℝ) (d : Fin N → ℝ) (θ : E → ℝ) (x : E) :
    ∑ i, coefF d₁ d θ i x = θ x := by
  have h := Fin.sum_univ_eq_sum_range
    (fun k ↦ coefBigF d₁ d θ k x - coefBigF d₁ d θ (k + 1) x) N
  change ∑ i : Fin N, (coefBigF d₁ d θ i x - coefBigF d₁ d θ (i + 1) x) = θ x
  rw [h, Finset.sum_range_sub']
  simp [coefBigF, hN.ne']

/-- **The pointwise dissipation inequality**. At an interior point with
`0 ≤ ω ≤ 0.56`, the integrand of `−ℰ'` (after the integrations by parts of (3.2.1)) is at least
the integrand of `B_η` (`η = 0.141`) plus `10⁻⁴ d P|h|²`. Uses input P9 through
`pointwise_bound`. -/
theorem pointwise_dissipation (hP9 : Dockery.InputP9) {M : ℕ} {d : Fin (M + 1) → ℝ}
    (hd_pos : ∀ i, 0 < d i) (hd_mono : StrictMono d) {θ : E → ℝ} {v : Fin (M + 1) → E → ℝ}
    {x : E} (hθd : HasFDerivAt θ (fderiv ℝ θ x) x) (hθx : 0 < θ x)
    (hω : 0 ≤ omegaOf θ x ∧ omegaOf θ x ≤ 14 / 25)
    (hvd : ∀ k, HasFDerivAt (v k) (fderiv ℝ (v k) x) x) (hvpos : ∀ k, 0 < v k x) :
    ((∑ k, v k x) - θ x) ^ 2 + d ⟨0, M.succ_pos⟩ * (0.141 * θ x *
        ‖(∑ k, v k x)⁻¹ • ∇ (fun y ↦ ∑ k, v k y) x - (θ x)⁻¹ • ∇ θ x‖ ^ 2 -
        ((∑ k, v k x) - θ x) * ⟪(θ x)⁻¹ • ∇ θ x,
          (∑ k, v k x)⁻¹ • ∇ (fun y ↦ ∑ k, v k y) x - (θ x)⁻¹ • ∇ θ x⟫) +
      1 / 10000 * d ⟨0, M.succ_pos⟩ * meanTau (lamSeq (d ⟨0, M.succ_pos⟩) d)
          (mmSeq (weightW (d ⟨0, M.succ_pos⟩) d θ) v x) M * ‖(θ x)⁻¹ • ∇ θ x‖ ^ 2 ≤
      (∑ k, v k x - θ x) ^ 2 -
        d ⟨0, M.succ_pos⟩ * fderiv ℝ (fun y ↦ (∑ k, v k y) / θ y - 1) x (∇ θ x) -
        ∑ i, ∑ j ∈ Finset.Iic i, d j * fderiv ℝ (fun y ↦ coefF (d ⟨0, M.succ_pos⟩) d θ i y *
          weightW (d ⟨0, M.succ_pos⟩) d θ j y /
            cumMassFn (weightW (d ⟨0, M.succ_pos⟩) d θ) v i y) x (∇ (v j) x) := by
  set d₀ := d ⟨0, M.succ_pos⟩ with hd₀def
  have hd₀ : 0 < d₀ := hd_pos _
  rw [integrand_eq_concrete hd_pos hθd hθx hω hvd hvpos]
  have hlam_lt : ∀ k (hk : k < M + 1), lamSeq d₀ d k = d₀ / d ⟨k, hk⟩ := fun k hk ↦
    extN_of_lt _ hk
  have hwpos : ∀ k, 0 < weightW d₀ d θ k x := fun k ↦ weightW_pos _ _ _ _ _
  have hpb : 1 / 10000 * meanTau (lamSeq d₀ d) (mmSeq (weightW d₀ d θ) v x) M *
        ‖(θ x)⁻¹ • ∇ θ x‖ ^ 2 + 0.141 * thetaOf (omegaOf θ x) *
        ‖woPB M (omegaOf θ x) (lamSeq d₀ d) (mmSeq (weightW d₀ d θ) v x)
          (qSeq (weightW d₀ d θ) v x) ((θ x)⁻¹ • ∇ θ x)‖ ^ 2 ≤
      qlPB M (omegaOf θ x) (lamSeq d₀ d) (mmSeq (weightW d₀ d θ) v x)
        (qSeq (weightW d₀ d θ) v x) ((θ x)⁻¹ • ∇ θ x) :=
    pointwise_bound hP9 hω.1 hω.2
      (fun k hk ↦ by rw [hlam_lt k (by omega)]; exact div_pos hd₀ (hd_pos _))
      (by rw [hlam_lt 0 M.succ_pos]; exact div_self hd₀.ne')
      (fun k hk ↦ by
        rw [hlam_lt k (by omega), hlam_lt (k + 1) (by omega)]
        exact div_lt_div_of_pos_left hd₀ (hd_pos _) (hd_mono (Fin.mk_lt_mk.2 (by omega))))
      (mmSeq_pos hwpos hvpos) _ _
  rw [wo_concrete hvd hvpos, thetaOf_omegaOf hθx] at hpb
  have := mul_le_mul_of_nonneg_left hpb hd₀.le
  linarith

/-- **The dissipation inequality** (`n ≥ 2`). For the normalized profile
(`20/33 ≤ θ ≤ e^{0.56}·20/33`) and the time-derivative extension `ut` of input A2, there is
`κ > 0` such that for all `t ≥ 1`,
`κ (∫_Ω (S − θ)² + ∑_{i ≠ 1} ∫_Ω uᵢ|∇θ|²) ≤ −ℰ'(t)`, `ℰ'(t) = ∫_Ω entropyRate`. -/
theorem dissipation_key (hA2 : Dockery.InputA2) (hP9 : Dockery.InputP9)
    (hn : 0 < n) (hn2 : 2 ≤ n) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2AlphaDomain hn Ω α)
    (hΩc : IsConnected Ω) {m : EuclideanSpace ℝ (Fin n) → ℝ}
    (hm : ∃ K : ℝ≥0, HolderOnWith K α m (closure Ω))
    {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ} (hd_pos : ∀ i, 0 < d i) (hd_mono : StrictMono d)
    {u₀ : Fin N → EuclideanSpace ℝ (Fin n) → ℝ} (hu₀_cont : ∀ i, ContinuousOn (u₀ i) (closure Ω))
    (hu₀_nonneg : ∀ i, ∀ x ∈ closure Ω, 0 ≤ u₀ i x) (hu₀_ne : ∀ i, ∃ x ∈ closure Ω, u₀ i x ≠ 0)
    {u : Fin N → ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : Dockery.IsClassicalSolution Ω m d u₀ u)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθ : Dockery.IsPositiveSteadyState Ω m (d ⟨0, by omega⟩) θ)
    (h24b : ∀ x ∈ closure Ω, m x < 2 * θ x)
    (hnorm : ∀ x ∈ closure Ω, 20 / 33 ≤ θ x ∧ θ x ≤ Real.exp 0.56 * (20 / 33))
    (ut : Fin N → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (hut : ∀ i, ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ ut i q.1 q.2)
      (Ioi 0 ×ˢ closure Ω))
    (hderiv : ∀ i, ∀ t > (0 : ℝ), ∀ x ∈ Ω, HasDerivAt (fun s ↦ u i s x) (ut i t x) t) :
    ∃ κ > 0, ∀ t ≥ (1 : ℝ),
      κ * ((∫ x in Ω, (∑ j, u j t x - θ x) ^ 2) +
        ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin N),
          ∫ x in Ω, u i t x * ‖fderiv ℝ θ x‖ ^ 2) ≤
      -∫ x in Ω, entropyRate (weightW (d ⟨0, by omega⟩) d θ) (coefF (d ⟨0, by omega⟩) d θ)
        (fun j ↦ u j t) (fun j ↦ ut j t) x := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hM : 1 ≤ M := by omega
  set i₀ : Fin (M + 1) := ⟨0, M.succ_pos⟩ with hi₀
  set i₁ : Fin (M + 1) := ⟨1, by omega⟩ with hi₁
  set d₀ := d i₀ with hd₀def
  have hd₀ : 0 < d₀ := hd_pos _
  have hΩo : IsOpen Ω := hΩ.isOpen
  have hΩb : Bornology.IsBounded Ω := hΩ.isBounded
  have hcpt : IsCompact (closure Ω) := hΩb.isCompact_closure
  have hms : MeasurableSet Ω := hΩo.measurableSet
  obtain ⟨⟨hC2, hθc, Dθ, hDθc, hDθeq, -, -⟩, hθpos⟩ := id hθ
  obtain ⟨K, hK⟩ := id hm
  have hmc : ContinuousOn m (closure Ω) := hK.continuousOn hα₀
  have hω : ∀ x ∈ closure Ω, 0 ≤ omegaOf θ x ∧ omegaOf θ x ≤ 14 / 25 := fun x hx ↦
    omegaOf_mem (hnorm x hx)
  obtain ⟨Cθ, hCθ⟩ := hcpt.exists_bound_of_continuousOn hDθc
  have bDθ : BCOn Ω (fderiv ℝ θ) :=
    BCOn.of_bound (hC2.continuousOn_fderiv_of_isOpen hΩo (by norm_num)) Cθ fun x hx ↦ by
      rw [← hDθeq hx]; exact hCθ x (subset_closure hx)
  have hθ1 : ContDiffOn ℝ 1 θ Ω := hC2.of_le (by norm_num)
  have hθd : ∀ x ∈ Ω, HasFDerivAt θ (fderiv ℝ θ x) x := fun x hx ↦
    ((hC2.differentiableOn (by norm_num) x hx).differentiableAt (hΩo.mem_nhds hx)).hasFDerivAt
  -- input A2: positivity and a uniform bound
  obtain ⟨hnn, ⟨C, hC⟩, hpos, -⟩ := exists_timeDeriv_of_inputA2 hA2 hn hα₀ hα₁ hΩ hΩc hm
    hd_pos hu₀_cont hu₀_nonneg hu₀_ne hu
  -- the density estimate, integrated
  obtain ⟨c₁, hc₁, hDE⟩ := densityEstimate_integrated hn hn2 hα₀ hα₁ hΩ hΩc hm hd₀ hθ hnorm h24b
  -- the weights: `1 ≤ wₖ ≤ Wb` on `Ω̄`
  set w := weightW d₀ d θ with hwdef
  have hwc : ∀ j, ContinuousOn (w j) (closure Ω) := fun j ↦
    continuousOn_weightW hθc hθpos hω _ d j
  obtain ⟨Wb, hWb0, hWb⟩ := exists_bound_family hcpt hwc
  have hd_le : ∀ k, d₀ ≤ d k := fun k ↦ hd_mono.monotone (Fin.mk_le_mk.2 (Nat.zero_le _))
  have hw1 : ∀ k, ∀ x ∈ closure Ω, 1 ≤ w k x := fun k x hx ↦ by
    have hr := Dockery.Internal.ALG8.rOf_nonneg (hω x hx).1 (hω x hx).2
    have hl : d₀ / d k ≤ 1 := (div_le_one (hd_pos k)).2 (hd_le k)
    exact Real.one_le_exp (mul_nonneg hr (by linarith))
  -- `τ₂ = 1 − d₁/d₂ > 0`
  set τ₁ : ℝ := 1 - d₀ / d i₁ with hτ₁
  have hτ₁pos : 0 < τ₁ := by
    have : d₀ < d i₁ := hd_mono (Fin.mk_lt_mk.2 (by omega))
    have : d₀ / d i₁ < 1 := (div_lt_one (hd_pos _)).2 this
    linarith
  have hτ : ∀ k : Fin (M + 1), k ≠ i₀ → τ₁ ≤ 1 - d₀ / d k := fun k hk ↦ by
    have hk1 : i₁ ≤ k := Fin.mk_le_mk.2 (by
      have : (k : ℕ) ≠ 0 := fun h ↦ hk (Fin.ext h)
      omega)
    have : d₀ / d k ≤ d₀ / d i₁ :=
      div_le_div_of_nonneg_left hd₀.le (hd_pos _) (hd_mono.monotone hk1)
    linarith
  -- constants
  set C' := max C 0 with hC'
  set Ub : ℝ := (M + 1) * (Wb * C') + 1 with hUb
  have hUb : 0 < Ub := by positivity
  set θmax : ℝ := Real.exp 0.56 * (20 / 33) with hθmax
  have hθmax : 0 < θmax := by positivity
  set c₂ : ℝ := 1 / 10000 * d₀ * τ₁ / (Ub * θmax ^ 2) with hc₂
  have hc₂pos : 0 < c₂ := by positivity
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂pos, fun t ht ↦ ?_⟩
  have ht0 : (0 : ℝ) < t := lt_of_lt_of_le one_pos ht
  -- the data at time `t`
  set v : Fin (M + 1) → E → ℝ := fun j ↦ u j t with hvdef
  set vt : Fin (M + 1) → E → ℝ := fun j ↦ ut j t with hvtdef
  have hv2 : ∀ j, ContDiffOn ℝ 2 (v j) Ω := fun j ↦ (hu j).2.2.1.2.1 t ht0
  have hvc : ∀ j, ContinuousOn (v j) (closure Ω) := fun j ↦
    continuousOn_slice_of_continuousOn_prod (G := u j) (hu j).1 (mem_Ici.2 ht0.le)
  have hvpos : ∀ j, ∀ x ∈ closure Ω, 0 < v j x := fun j x hx ↦ hpos j t ht0 x hx
  choose Dz hDzc hDzeq hDzb using fun j ↦ (hu j).2.2.2.1
  have hDvc : ∀ j, ContinuousOn (Dz j t) (closure Ω) := fun j ↦
    ContinuousOn.comp (f := fun x : E ↦ (t, x)) (hDzc j)
      (continuous_const.prodMk continuous_id).continuousOn fun _ hx ↦ ⟨ht0, hx⟩
  have hDvb : ∀ j, ∀ x ∈ frontier Ω, Dz j t x (inwardUnitNormal Ω x) = 0 := fun j x hx ↦ by
    have := hDzb j t ht0 x hx
    rwa [map_neg, neg_eq_zero] at this
  have hvtc : ∀ j, ContinuousOn (vt j) (closure Ω) := fun j ↦
    continuousOn_slice_of_continuousOn_prod (G := ut j) (hut j) ht0
  have hvt : ∀ j, ∀ x ∈ Ω, vt j x = d j * Δ (v j) x + (m x - ∑ k, v k x) * v j x :=
    fun j x hx ↦ by
      rw [← (hu j).2.2.2.2 t ht0 x hx, (hderiv j t ht0 x hx).deriv]
  have hvd : ∀ j, ∀ x ∈ Ω, HasFDerivAt (v j) (fderiv ℝ (v j) x) x := fun j x hx ↦
    (((hv2 j).differentiableOn (by norm_num) x hx).differentiableAt
      (hΩo.mem_nhds hx)).hasFDerivAt
  have bDv : ∀ j, BCOn Ω (fderiv ℝ (v j)) := fun j ↦
    ((BCOn.of_compact hcpt (hDvc j)).mono subset_closure).congr fun x hx ↦
      (hDzeq j t ht0 hx).symm
  -- the dissipation identity after the integrations by parts
  obtain ⟨hYi, hEq⟩ := neg_integral_entropyRate_eq hn2 hα₀ hα₁ hΩ hd₀ hθ hmc hd_pos hv2 hvc
    hvpos hDvc (fun j ↦ hDzeq j t ht0) hDvb hvtc hvt
    (fun j ↦ contDiffOn_weightW hθ1 (fun x hx ↦ hθpos x (subset_closure hx))
      (fun x hx ↦ (hω x (subset_closure hx)).2) d₀ d j) hwc
    (fun j x _ ↦ weightW_pos _ _ _ _ _)
    (fun j ↦ bcOn_fderiv_weightW hΩo hcpt hθc hθ1 hθpos hω bDθ d₀ d j)
    (fun i ↦ contDiffOn_coefF hθ1 (fun x hx ↦ hθpos x (subset_closure hx))
      (fun x hx ↦ (hω x (subset_closure hx)).2) hd₀.ne' hd_pos i)
    (fun i ↦ continuousOn_coefF hθc hθpos hω (Nat.succ_pos M) hd_pos i)
    (fun i ↦ bcOn_fderiv_coefF hΩo hcpt hθc hθ1 hθpos hω bDθ hd₀.ne' hd_pos i)
    (fun x _ ↦ sum_coefF M.succ_pos d₀ d θ x)
  -- the density estimate for `S = ∑ uⱼ(t)`
  set S : E → ℝ := fun y ↦ ∑ k, v k y with hSdef
  have hS1 : ContDiffOn ℝ 1 S Ω := ContDiffOn.sum fun k _ ↦ (hv2 k).of_le (by norm_num)
  have hSc : ContinuousOn S (closure Ω) := continuousOn_finsetSum _ fun k _ ↦ hvc k
  have hSpos : ∀ x ∈ closure Ω, 0 < S x := fun x hx ↦
    Finset.sum_pos (fun k _ ↦ hvpos k x hx) Finset.univ_nonempty
  have hSb : ∃ B, ∀ x ∈ Ω, ‖fderiv ℝ S x‖ ≤ B := by
    obtain ⟨B, -, hB⟩ := (BCOn.finset_sum Finset.univ fun k _ ↦ bDv k).exists_nonneg
    exact ⟨B, fun x hx ↦ by
      rw [(HasFDerivAt.fun_sum fun k _ ↦ hvd k x hx).fderiv]; exact hB x hx⟩
  obtain ⟨hZi, hZ⟩ := hDE S hS1 hSc hSpos hSb
  -- the gradient terms
  set gP : Fin (M + 1) → E → ℝ := fun i x ↦ v i x * ‖fderiv ℝ θ x‖ ^ 2 with hgP
  have hgPi : ∀ i, IntegrableOn (gP i) Ω := fun i ↦
    (((BCOn.of_compact hcpt (hvc i)).mono subset_closure).mul (bDθ.norm.pow 2)).integrableOn
      hΩo hΩb
  -- the pointwise inequality
  have hpt : ∀ x ∈ Ω, ((S x - θ x) ^ 2 + d₀ * (0.141 * θ x *
        ‖(S x)⁻¹ • ∇ S x - (θ x)⁻¹ • ∇ θ x‖ ^ 2 -
        (S x - θ x) * ⟪(θ x)⁻¹ • ∇ θ x, (S x)⁻¹ • ∇ S x - (θ x)⁻¹ • ∇ θ x⟫)) +
        c₂ * ∑ i ∈ Finset.univ.erase i₀, gP i x ≤
      (∑ k, v k x - θ x) ^ 2 - d₀ * fderiv ℝ (fun y ↦ (∑ k, v k y) / θ y - 1) x (∇ θ x) -
        ∑ i, ∑ j ∈ Finset.Iic i, d j * fderiv ℝ (fun y ↦ coefF d₀ d θ i y * w j y /
          cumMassFn w v i y) x (∇ (v j) x) := by
    intro x hx
    have hxc : x ∈ closure Ω := subset_closure hx
    have hθx := hθpos x hxc
    have h1 := pointwise_dissipation hP9 hd_pos hd_mono (hθd x hx) hθx (hω x hxc)
      (fun k ↦ hvd k x hx) (fun k ↦ hvpos k x hxc)
    refine le_trans ?_ h1
    gcongr ?_ + ?_
    · exact le_rfl
    -- `10⁻⁴ d P |h|² ≥ c₂ ∑_{i ≠ 1} uᵢ |Dθ|²`
    set P := meanTau (lamSeq d₀ d) (mmSeq w v x) M with hPdef
    have hU : cumMass (mmSeq w v x) M = ∑ k, w k x * v k x :=
      sum_range_eq_sum_fin (fun k ↦ w k x * v k x)
    have hUpos : 0 < ∑ k, w k x * v k x :=
      Finset.sum_pos (fun k _ ↦ mul_pos (weightW_pos _ _ _ _ _) (hvpos k x hxc))
        Finset.univ_nonempty
    have hUle : ∑ k, w k x * v k x ≤ Ub := by
      have : ∑ k, w k x * v k x ≤ ∑ _k : Fin (M + 1), Wb * C' :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul (hWb k x hxc)
          ((hC k t ht0.le x hxc).trans (le_max_left _ _)) (hvpos k x hxc).le hWb0
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      push_cast at this
      linarith
    have hnum : τ₁ * ∑ i ∈ Finset.univ.erase i₀, v i x ≤
        ∑ k ∈ Finset.range (M + 1), (1 - lamSeq d₀ d k) * mmSeq w v x k := by
      have e : ∑ k ∈ Finset.range (M + 1), (1 - lamSeq d₀ d k) * mmSeq w v x k =
          ∑ k, (1 - d₀ / d k) * (w k x * v k x) := by
        rw [← sum_range_eq_sum_fin (fun k ↦ (1 - d₀ / d k) * (w k x * v k x))]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk : k < M + 1 := Finset.mem_range.1 hk
        rw [lamSeq, mmSeq, extN_of_lt _ hk, extN_of_lt _ hk, extN_of_lt _ hk]
      rw [e, Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have h0 : 0 ≤ (1 - d₀ / d i₀) * (w i₀ x * v i₀ x) := by
        rw [hd₀def, div_self hd₀.ne', sub_self, zero_mul]
      refine le_add_of_nonneg_of_le h0 (Finset.sum_le_sum fun k hk ↦ ?_)
      have hk0 := (Finset.mem_erase.1 hk).1
      calc τ₁ * v k x ≤ (1 - d₀ / d k) * (1 * v k x) :=
            by rw [one_mul]; exact mul_le_mul_of_nonneg_right (hτ k hk0) (hvpos k x hxc).le
        _ ≤ (1 - d₀ / d k) * (w k x * v k x) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hw1 k x hxc)
              (hvpos k x hxc).le) (by linarith [hτ k hk0])
    have hP : τ₁ * (∑ i ∈ Finset.univ.erase i₀, v i x) / Ub ≤ P := by
      rw [hPdef, meanTau, hU]
      have hn0 : 0 ≤ τ₁ * ∑ i ∈ Finset.univ.erase i₀, v i x :=
        mul_nonneg hτ₁pos.le (Finset.sum_nonneg fun i _ ↦ (hvpos i x hxc).le)
      calc τ₁ * (∑ i ∈ Finset.univ.erase i₀, v i x) / Ub
          ≤ τ₁ * (∑ i ∈ Finset.univ.erase i₀, v i x) / ∑ k, w k x * v k x :=
            div_le_div_of_nonneg_left hn0 hUpos hUle
        _ ≤ _ := div_le_div_of_nonneg_right hnum hUpos.le
    have hh : ‖fderiv ℝ θ x‖ ^ 2 / θmax ^ 2 ≤ ‖(θ x)⁻¹ • ∇ θ x‖ ^ 2 := by
      have e : ‖(θ x)⁻¹ • ∇ θ x‖ ^ 2 = ‖fderiv ℝ θ x‖ ^ 2 / θ x ^ 2 := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hθx.le, gradient,
          LinearIsometryEquiv.norm_map]
        field_simp
      rw [e]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (pow_le_pow_left₀ hθx.le (hnorm x hxc).2 2)
    have hsum : ∑ i ∈ Finset.univ.erase i₀, gP i x =
        (∑ i ∈ Finset.univ.erase i₀, v i x) * ‖fderiv ℝ θ x‖ ^ 2 := by
      rw [Finset.sum_mul]
    rw [hsum]
    have hP0 : 0 ≤ P := le_trans (div_nonneg (mul_nonneg hτ₁pos.le
      (Finset.sum_nonneg fun i _ ↦ (hvpos i x hxc).le)) hUb.le) hP
    calc c₂ * ((∑ i ∈ Finset.univ.erase i₀, v i x) * ‖fderiv ℝ θ x‖ ^ 2)
        = 1 / 10000 * d₀ * (τ₁ * (∑ i ∈ Finset.univ.erase i₀, v i x) / Ub) *
            (‖fderiv ℝ θ x‖ ^ 2 / θmax ^ 2) := by
          rw [hc₂]; field_simp
      _ ≤ 1 / 10000 * d₀ * P * ‖(θ x)⁻¹ • ∇ θ x‖ ^ 2 := by
          gcongr
  -- integrate
  have hsumi : IntegrableOn (fun x ↦ ∑ i ∈ Finset.univ.erase i₀, gP i x) Ω :=
    integrable_finsetSum _ fun i _ ↦ hgPi i
  have hlow := setIntegral_mono_on (hZi.add (hsumi.const_mul c₂)) hYi hms hpt
  simp only [Pi.add_apply] at hlow
  rw [integral_add hZi (hsumi.const_mul c₂), integral_const_mul,
    integral_finsetSum _ fun i _ ↦ hgPi i] at hlow
  replace hlow := le_of_le_of_eq hlow hEq.symm
  have hS0 : 0 ≤ ∫ x in Ω, (∑ j, u j t x - θ x) ^ 2 :=
    setIntegral_nonneg hms fun x _ ↦ sq_nonneg _
  have hP0 : 0 ≤ ∑ i ∈ Finset.univ.erase i₀, ∫ x in Ω, u i t x * ‖fderiv ℝ θ x‖ ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ setIntegral_nonneg hms fun x hx ↦
      mul_nonneg (hvpos i x (subset_closure hx)).le (sq_nonneg _)
  have hZ' : c₁ * ∫ x in Ω, (∑ j, u j t x - θ x) ^ 2 ≤ _ := hZ
  have hm1 : min c₁ c₂ * ∫ x in Ω, (∑ j, u j t x - θ x) ^ 2 ≤
      c₁ * ∫ x in Ω, (∑ j, u j t x - θ x) ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) hS0
  have hm2 : min c₁ c₂ * ∑ i ∈ Finset.univ.erase i₀, ∫ x in Ω, u i t x * ‖fderiv ℝ θ x‖ ^ 2 ≤
      c₂ * ∑ i ∈ Finset.univ.erase i₀, ∫ x in Ω, u i t x * ‖fderiv ℝ θ x‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) hP0
  have hlow' : c₁ * (∫ x in Ω, (∑ j, u j t x - θ x) ^ 2) +
      c₂ * ∑ i ∈ Finset.univ.erase i₀, ∫ x in Ω, u i t x * ‖fderiv ℝ θ x‖ ^ 2 ≤
      -∫ x in Ω, entropyRate w (coefF d₀ d θ) v vt x := (add_le_add_left hZ' _).trans hlow
  rw [mul_add]
  exact (add_le_add hm1 hm2).trans hlow'

end Dockery.Internal.KEY
