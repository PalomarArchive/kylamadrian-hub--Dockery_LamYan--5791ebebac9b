/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.NestedGroups.Composition.PointwiseBoundEta
public import Dockery.NestedGroups.Dissipation.AllDims
public import Dockery.NestedGroups.Entropy.AllDims
public import Dockery.NestedGroups.Assembly.ScalarProfileAllDims
public import Dockery.WellPosedness.MaxPrinciple.Strong
public import Dockery.WellPosedness.Compactness.Main
public import Dockery.Certificates.Interval.Eta282.Certificate

/-!
# Theorem B relative to the density inequality (Proposition 3.4.1 of the joint paper)

"Assume (H) and `Θ ≤ 0.56`, let `η = 0.282` […]. If there is `c₁ > 0` such that along every
solution the density inequality holds […], then (S) holds" (Proposition 3.4.1), combined with
the rescaling of §3.1.1 ("Both hypotheses of Theorem B, `Θ ≤ 0.56` and `(M − 1)Θ < 1.128`, and
its conclusion are invariant under this change").

This file is **conditional**: the density inequality (3.6.2) at the constant reserve
`η = 0.282 = 141/500` (the conclusion of Corollary 3.6.2) is the hypothesis `DensityHyp`.
The reduction itself uses neither a sign condition on `m` nor `n = 1`: in the proof of
Theorem C (§3.5) these enter only through the one-dimensional density estimate
(Lemma 3.5.2), which is replaced here by `DensityHyp`.

## Main statements

* `Dockery.Internal.THMB.DensityHyp`: the integrated density inequality (3.6.2), constant
  `η = 0.282`, under `m ≤ Mθ`, `θ x ≤ e^Θ θ y`, `Θ ≤ 0.56`, `(M − 1)Θ < 4η`.
* `Dockery.Internal.THMB.dissipation_key_B`: the dissipation inequality (3.4.1).
* `Dockery.Internal.THMB.thmB_of_normalized`: the rescaling of §3.1.1.
* `Dockery.Internal.THMB.thmB_of_density`: Theorem B with exactly the binders of the
  statement plus the hypothesis `DensityHyp`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §3.1.1, §3.4 (Proposition 3.4.1), §3.6
  (Corollary 3.6.2 and the proof of Theorem B).
-/

public section

namespace Dockery.Internal.THMB

open Dockery.Internal.Port3

section DensityHyp

open Set MeasureTheory TauCeti.PDE
open scoped NNReal

/-- **The density inequality (3.6.2) at the constant reserve `η = 0.282`**, integrated over `Ω`
and with only the `(S − θ)²` part of the right side (the part consumed by Proposition 3.4.1);
this is the conclusion of Corollary 3.6.2 ("If `η > 0` is constant and `(M − 1)Θ < 4η`, then
for every `S ∈ C¹(Ω̄)`, `S > 0`, […] (3.6.5)"), with `d = d₁` and `θ = θ_d`. Used as a
hypothesis in this file. -/
@[expose] def DensityHyp : Prop :=
  ∀ {n : ℕ} (hn : 0 < n), ∀ {α : ℝ≥0}, 0 < α → α < 1 →
    ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))}, IsC2AlphaDomain hn Ω α → IsConnected Ω →
    ∀ {m : EuclideanSpace ℝ (Fin n) → ℝ}, (∃ K : ℝ≥0, HolderOnWith K α m (closure Ω)) →
    ∀ {d : ℝ}, 0 < d → ∀ {θ : EuclideanSpace ℝ (Fin n) → ℝ},
    Dockery.IsPositiveSteadyState Ω m d θ →
    ∀ {M Θ : ℝ}, (∀ x ∈ closure Ω, m x ≤ M * θ x) →
    (∀ x ∈ closure Ω, ∀ y ∈ closure Ω, θ x ≤ Real.exp Θ * θ y) → Θ ≤ 0.56 →
    (M - 1) * Θ < 4 * 0.282 →
    ∃ c₁ > 0, ∀ S : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ 1 S Ω →
      ContinuousOn S (closure Ω) → (∀ x ∈ closure Ω, 0 < S x) →
      (∃ B, ∀ x ∈ Ω, ‖fderiv ℝ S x‖ ≤ B) →
      IntegrableOn (fun x ↦ (S x - θ x) ^ 2 + d * (0.282 * θ x *
          ‖(S x)⁻¹ • gradient S x - (θ x)⁻¹ • gradient θ x‖ ^ 2 -
          (S x - θ x) * inner ℝ ((θ x)⁻¹ • gradient θ x)
            ((S x)⁻¹ • gradient S x - (θ x)⁻¹ • gradient θ x))) Ω ∧
      c₁ * ∫ x in Ω, (S x - θ x) ^ 2 ≤ ∫ x in Ω, ((S x - θ x) ^ 2 + d * (0.282 * θ x *
          ‖(S x)⁻¹ • gradient S x - (θ x)⁻¹ • gradient θ x‖ ^ 2 -
          (S x - θ x) * inner ℝ ((θ x)⁻¹ • gradient θ x)
            ((S x)⁻¹ • gradient S x - (θ x)⁻¹ • gradient θ x)))

end DensityHyp

section DissipationB

open Set MeasureTheory TauCeti.PDE InnerProductSpace Dockery.Internal.ALG1 Dockery.Internal.ALG2
  Dockery.Proof
open scoped NNReal RealInnerProductSpace Laplacian Gradient
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
open Dockery.Internal.KEY
open Dockery.Internal.N1
open Dockery.Internal.Wire3

/-- **The dissipation inequality (3.4.1)** (Proposition 3.4.1, with the composition inequality of
§3.3 at the reserve `η = 0.282` and the density inequality `DensityHyp`; `m` of any sign, any
`n`). For the normalized profile (`20/33 ≤ θ ≤ e^{0.56}·20/33`) and the time-derivative
extension `ut` of input A2, there is `κ > 0` such that for all `t ≥ 1`,
`κ (∫_Ω (S − θ)² + ∑_{i ≠ 1} ∫_Ω uᵢ|∇θ|²) ≤ −ℰ'(t)`, `ℰ'(t) = ∫_Ω entropyRate`. -/
theorem dissipation_key_B (h41 : lemma41p 0.282) (hdens : DensityHyp)
    (hn : 0 < n) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2AlphaDomain hn Ω α)
    (hΩc : IsConnected Ω) {m : EuclideanSpace ℝ (Fin n) → ℝ}
    (hm : ∃ K : ℝ≥0, HolderOnWith K α m (closure Ω))
    {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ} (hd_pos : ∀ i, 0 < d i) (hd_mono : StrictMono d)
    {u₀ : Fin N → EuclideanSpace ℝ (Fin n) → ℝ} (hu₀_cont : ∀ i, ContinuousOn (u₀ i) (closure Ω))
    (hu₀_nonneg : ∀ i, ∀ x ∈ closure Ω, 0 ≤ u₀ i x) (hu₀_ne : ∀ i, ∃ x ∈ closure Ω, u₀ i x ≠ 0)
    {u : Fin N → ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : Dockery.IsClassicalSolution Ω m d u₀ u)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθ : Dockery.IsPositiveSteadyState Ω m (d ⟨0, by omega⟩) θ)
    {Mr Θ : ℝ} (hMr : ∀ x ∈ closure Ω, m x ≤ Mr * θ x)
    (hΘ : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, θ x ≤ Real.exp Θ * θ y)
    (h13a : Θ ≤ 0.56) (h13b : (Mr - 1) * Θ < 1.128)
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
  -- Corollary 3.6.2 (integrated, `η = 0.282`), taken as the hypothesis `hdens`
  obtain ⟨c₁, hc₁, hDE⟩ := hdens hn hα₀ hα₁ hΩ hΩc hm (hd_pos ⟨0, by omega⟩) hθ hMr hΘ h13a
    (by linarith)
  clear hMr hΘ h13a h13b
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
  obtain ⟨hnn, ⟨C, hC⟩, hpos, -⟩ := exists_timeDeriv_all hn hα₀ hα₁ hΩ hΩc hm
    hd_pos hu₀_cont hu₀_nonneg hu₀_ne hu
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
  -- the dissipation identity (3.2.1) after the integrations by parts
  obtain ⟨hYi, hEq⟩ := neg_integral_entropyRate_eq_all hα₀ hα₁ hΩ hd₀ hθ hmc hd_pos hv2 hvc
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
  -- the density inequality for `S = ∑ uⱼ(t)`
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
  have hpt : ∀ x ∈ Ω, ((S x - θ x) ^ 2 + d₀ * (0.282 * θ x *
        ‖(S x)⁻¹ • ∇ S x - (θ x)⁻¹ • ∇ θ x‖ ^ 2 -
        (S x - θ x) * ⟪(θ x)⁻¹ • ∇ θ x, (S x)⁻¹ • ∇ S x - (θ x)⁻¹ • ∇ θ x⟫)) +
        c₂ * ∑ i ∈ Finset.univ.erase i₀, gP i x ≤
      (∑ k, v k x - θ x) ^ 2 - d₀ * fderiv ℝ (fun y ↦ (∑ k, v k y) / θ y - 1) x (∇ θ x) -
        ∑ i, ∑ j ∈ Finset.Iic i, d j * fderiv ℝ (fun y ↦ coefF d₀ d θ i y * w j y /
          cumMassFn w v i y) x (∇ (v j) x) := by
    intro x hx
    have hxc : x ∈ closure Ω := subset_closure hx
    have hθx := hθpos x hxc
    have h1 := pointwise_dissipationp (by norm_num) h41 hd_pos hd_mono (hθd x hx) hθx (hω x hxc)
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

end DissipationB

section NormalizedB

open Set Filter Topology TauCeti.PDE ReactionDiffusionLib.LamLou
open scoped NNReal Laplacian
open Dockery.Proof
open Dockery.Internal.N1

/-- Theorem B with the normalization `20/33 ≤ θ ≤ e^{0.56} · 20/33` on `Ω̄` (§3.1.1,
`θ_♭ = 1/(1 + T)`, `T = 0.65`). -/
@[expose] def ThmBNormalized : Prop :=
  ∀ {n : ℕ} (hn : 0 < n), ∀ {α : ℝ≥0}, 0 < α → α < 1 →
    ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))}, IsC2AlphaDomain hn Ω α → IsConnected Ω →
    ∀ {m : EuclideanSpace ℝ (Fin n) → ℝ}, (∃ K : ℝ≥0, HolderOnWith K α m (closure Ω)) →
    (∃ x ∈ Ω, ∃ y ∈ Ω, m x ≠ m y) →
    ∀ {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ}, (∀ i, 0 < d i) → StrictMono d →
    ∀ {u₀ : Fin N → EuclideanSpace ℝ (Fin n) → ℝ}, (∀ i, ContinuousOn (u₀ i) (closure Ω)) →
    (∀ i, ∀ x ∈ closure Ω, 0 ≤ u₀ i x) → (∀ i, ∃ x ∈ closure Ω, u₀ i x ≠ 0) →
    ∀ {u : Fin N → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}, Dockery.IsClassicalSolution Ω m d u₀ u →
    ∀ {θ : EuclideanSpace ℝ (Fin n) → ℝ},
    Dockery.IsPositiveSteadyState Ω m (d ⟨0, by omega⟩) θ →
    ∀ {M Θ : ℝ}, (∀ x ∈ closure Ω, m x ≤ M * θ x) →
    (∀ x ∈ closure Ω, ∀ y ∈ closure Ω, θ x ≤ Real.exp Θ * θ y) →
    Θ ≤ 0.56 → (M - 1) * Θ < 1.128 →
    (∀ x ∈ closure Ω, 20 / 33 ≤ θ x ∧ θ x ≤ Real.exp 0.56 * (20 / 33)) →
    Dockery.ExclusionLimit Ω ⟨0, by omega⟩ u θ

/-- **The rescaling of §3.1.1**: the normalized form implies Theorem B, with exactly the binders
of the statement of Theorem B. `M` and `Θ` are unchanged by the rescaling. -/
theorem thmB_of_normalized (hnorm : ThmBNormalized)
    {n : ℕ} (hn : 0 < n) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2AlphaDomain hn Ω α)
    (hΩc : IsConnected Ω) {m : EuclideanSpace ℝ (Fin n) → ℝ}
    (hm : ∃ K : ℝ≥0, HolderOnWith K α m (closure Ω)) (hm_nc : ∃ x ∈ Ω, ∃ y ∈ Ω, m x ≠ m y)
    {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ} (hd_pos : ∀ i, 0 < d i) (hd_mono : StrictMono d)
    {u₀ : Fin N → EuclideanSpace ℝ (Fin n) → ℝ} (hu₀_cont : ∀ i, ContinuousOn (u₀ i) (closure Ω))
    (hu₀_nonneg : ∀ i, ∀ x ∈ closure Ω, 0 ≤ u₀ i x) (hu₀_ne : ∀ i, ∃ x ∈ closure Ω, u₀ i x ≠ 0)
    {u : Fin N → ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : Dockery.IsClassicalSolution Ω m d u₀ u)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθ : Dockery.IsPositiveSteadyState Ω m (d ⟨0, by omega⟩) θ)
    {M Θ : ℝ} (hM : ∀ x ∈ closure Ω, m x ≤ M * θ x)
    (hΘ : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, θ x ≤ Real.exp Θ * θ y)
    (h13a : Θ ≤ 0.56) (h13b : (M - 1) * Θ < 1.128) :
    Dockery.ExclusionLimit Ω ⟨0, by omega⟩ u θ := by
  have hΩo : IsOpen Ω := hΩ.isOpen
  have hcpt : IsCompact (closure Ω) := hΩ.isBounded.isCompact_closure
  obtain ⟨x₁, hx₁, -⟩ := id hm_nc
  have hne : (closure Ω).Nonempty := ⟨x₁, subset_closure hx₁⟩
  obtain ⟨x₀, hx₀, hmin⟩ := hcpt.exists_isMinOn hne hθ.1.2.1
  have hθ₀ : 0 < θ x₀ := hθ.2 x₀ hx₀
  have h24a : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, θ x ≤ Real.exp 0.56 * θ y := fun x hx y hy ↦
    (hΘ x hx y hy).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 h13a)
      (hθ.2 y hy).le)
  set κ : ℝ := θ x₀ * (33 / 20) with hκdef
  have hκ : 0 < κ := by positivity
  have hκi : 0 < κ⁻¹ := inv_pos.2 hκ
  have hκθ : κ⁻¹ * θ x₀ = 20 / 33 := by
    rw [hκdef]; field_simp
  obtain ⟨K, hK⟩ := hm
  refine exclusionLimit_of_rescale hκ (hnorm hn hα₀ hα₁ hΩ hΩc
    ⟨K * ‖κ⁻¹‖₊, holderOnWith_const_mul hK κ⁻¹⟩ ?_ hN (d := fun i ↦ κ⁻¹ * d i)
    (fun i ↦ mul_pos hκi (hd_pos i)) (fun a b hab ↦ mul_lt_mul_of_pos_left (hd_mono hab) hκi)
    (u₀ := fun i x ↦ κ⁻¹ * u₀ i x) (fun i ↦ continuousOn_const.mul (hu₀_cont i))
    (fun i x hx ↦ mul_nonneg hκi.le (hu₀_nonneg i x hx)) (fun i ↦ ?_)
    (isClassicalSolution_rescale hκ hΩo hu) (isPositiveSteadyState_rescale hκ hθ)
    (M := M) (Θ := Θ) (fun x hx ↦ ?_) (fun x hx y hy ↦ ?_) h13a h13b (fun x hx ↦ ?_))
  · obtain ⟨x, hx, y, hy, hxy⟩ := hm_nc
    exact ⟨x, hx, y, hy, fun h ↦ hxy (mul_left_cancel₀ hκi.ne' h)⟩
  · obtain ⟨x, hx, hx0⟩ := hu₀_ne i
    exact ⟨x, hx, mul_ne_zero hκi.ne' hx0⟩
  · have := mul_le_mul_of_nonneg_left (hM x hx) hκi.le
    linarith
  · have := mul_le_mul_of_nonneg_left (hΘ x hx y hy) hκi.le
    linarith
  · have h1 : κ⁻¹ * θ x₀ ≤ κ⁻¹ * θ x := mul_le_mul_of_nonneg_left (hmin hx) hκi.le
    have h2 := mul_le_mul_of_nonneg_left (h24a x hx x₀ hx₀) hκi.le
    constructor
    · linarith
    · rw [← hκθ]; linarith

end NormalizedB

section TheoremB

open Set Filter Topology TauCeti.PDE ReactionDiffusionLib.LamLou
open scoped NNReal Laplacian
open Dockery.Proof
open Dockery.Internal.N1
open Dockery.Internal.Wire3

/-- **Theorem B** (joint paper, §1.1), relative to inputs A3, the strong maximum principle,
the composition inequality at `η = 0.282` and the density inequality `DensityHyp`. -/
theorem thmB_rel (hA3 : Dockery.InputA3) (hSMP : Dockery.InputSMP) (h41 : lemma41p 0.282)
    (hdens : DensityHyp)
    {n : ℕ} (hn : 0 < n) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2AlphaDomain hn Ω α)
    (hΩc : IsConnected Ω) {m : EuclideanSpace ℝ (Fin n) → ℝ}
    (hm : ∃ K : ℝ≥0, HolderOnWith K α m (closure Ω)) (hm_nc : ∃ x ∈ Ω, ∃ y ∈ Ω, m x ≠ m y)
    {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ} (hd_pos : ∀ i, 0 < d i) (hd_mono : StrictMono d)
    {u₀ : Fin N → EuclideanSpace ℝ (Fin n) → ℝ} (hu₀_cont : ∀ i, ContinuousOn (u₀ i) (closure Ω))
    (hu₀_nonneg : ∀ i, ∀ x ∈ closure Ω, 0 ≤ u₀ i x) (hu₀_ne : ∀ i, ∃ x ∈ closure Ω, u₀ i x ≠ 0)
    {u : Fin N → ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : Dockery.IsClassicalSolution Ω m d u₀ u)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθ : Dockery.IsPositiveSteadyState Ω m (d ⟨0, by omega⟩) θ)
    {M Θ : ℝ} (hM : ∀ x ∈ closure Ω, m x ≤ M * θ x)
    (hΘ : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, θ x ≤ Real.exp Θ * θ y)
    (h13a : Θ ≤ 0.56) (h13b : (M - 1) * Θ < 1.128) :
    Dockery.ExclusionLimit Ω ⟨0, by omega⟩ u θ := by
  refine thmB_of_normalized ?_ hn hα₀ hα₁ hΩ hΩc hm hm_nc hN hd_pos hd_mono
    hu₀_cont hu₀_nonneg hu₀_ne hu hθ hM hΘ h13a h13b
  unfold ThmBNormalized
  intro n hn α hα₀ hα₁ Ω hΩ hΩc m hm hm_nc N hN d hd_pos hd_mono u₀ hu₀_cont hu₀_nonneg
    hu₀_ne u hu θ hθ M Θ hM hΘ h13a h13b hnorm
  exact exclusionLimit_of_key_all_noA2 hA3 hSMP hn hα₀ hα₁ hΩ hΩc hm hm_nc hN hd_pos hd_mono
      hu₀_cont hu₀_nonneg hu₀_ne hu hθ hnorm fun ut hut hderiv ↦
    dissipation_key_B h41 hdens hn hα₀ hα₁ hΩ hΩc hm hN hd_pos hd_mono
      hu₀_cont hu₀_nonneg hu₀_ne hu hθ hM hΘ h13a h13b hnorm ut hut hderiv

/-- **Theorem B relative to the density inequality**: exactly the binders of the statement of
Theorem B (§1.1, condition (1.3)) plus the hypothesis `DensityHyp` (Corollary 3.6.2 at
`η = 0.282`). Conditional helper; the remaining inputs are discharged. -/
theorem thmB_of_density (hdens : DensityHyp)
    {n : ℕ} (hn : 0 < n) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2AlphaDomain hn Ω α)
    (hΩc : IsConnected Ω) {m : EuclideanSpace ℝ (Fin n) → ℝ}
    (hm : ∃ K : ℝ≥0, HolderOnWith K α m (closure Ω)) (hm_nc : ∃ x ∈ Ω, ∃ y ∈ Ω, m x ≠ m y)
    {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ} (hd_pos : ∀ i, 0 < d i) (hd_mono : StrictMono d)
    {u₀ : Fin N → EuclideanSpace ℝ (Fin n) → ℝ} (hu₀_cont : ∀ i, ContinuousOn (u₀ i) (closure Ω))
    (hu₀_nonneg : ∀ i, ∀ x ∈ closure Ω, 0 ≤ u₀ i x) (hu₀_ne : ∀ i, ∃ x ∈ closure Ω, u₀ i x ≠ 0)
    {u : Fin N → ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : Dockery.IsClassicalSolution Ω m d u₀ u)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθ : Dockery.IsPositiveSteadyState Ω m (d ⟨0, by omega⟩) θ)
    {M Θ : ℝ} (hM : ∀ x ∈ closure Ω, m x ≤ M * θ x)
    (hΘ : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, θ x ≤ Real.exp Θ * θ y)
    (h13a : Θ ≤ 0.56) (h13b : (M - 1) * Θ < 1.128) :
    Dockery.ExclusionLimit Ω ⟨0, by omega⟩ u θ :=
  thmB_rel Internal.A3All.inputA3_holds Internal.SMP.inputSMP_holds
    (lemma41p_eta282_iff.2 inputP9_eta282_holds) hdens
    hn hα₀ hα₁ hΩ hΩc hm hm_nc hN hd_pos hd_mono hu₀_cont hu₀_nonneg hu₀_ne hu hθ hM hΘ h13a h13b

end TheoremB

end Dockery.Internal.THMB
