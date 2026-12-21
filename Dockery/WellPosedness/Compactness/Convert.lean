/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.WellPosedness.Compactness.Absorb
public import Dockery.WellPosedness.Compactness.Limit
import PaperLib.Analysis.ParabolicEllipticSchauder.HolderHierarchy

/-!
# From PaperLib norms to uniform window bounds

`hasUniformWindowBounds_of_rep`: if on every unit window `[t, t + 1]`, `t ≥ 1`, a function `z` is
represented on `Ω̄` by a time-rescaled `V_t` in PaperLib's `C^{2+δ,1+δ/2}(Ω̄ × [0, d])` with norm
`≤ Z` (one `Z` for all `t`), then `z` has uniform window bounds (`HasUniformWindowBounds Ω 1 z`),
with exponent `δ/2`. The jets are read off the spatial slices of the representatives (which are
`C²` on `ℝⁿ`); two representatives agree with their derivatives on `Ω̄`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §2.1, proof of Proposition 2.1
  (compactness of time translates).
-/

public section

namespace Dockery.Internal.A3

open Set Filter Topology TauCeti TauCeti.PDE TauCeti.ParabolicSpaceTime
open scoped NNReal Gradient

variable {n : ℕ}

/-- `𝔼` is `EuclideanSpace ℝ (Fin n)` for the ambient `n`. -/
local macro "𝔼" : term => `(EuclideanSpace ℝ (Fin $(Lean.mkIdent `n)))

/-- The standard basis vector `eᵢ`. -/
local notation "e" i => EuclideanSpace.single i (1 : ℝ)

theorem sum_single_eq (v : 𝔼) : ∑ k, v k • (e k) = v := by
  simpa [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
    (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v

theorem abs_apply_le (v : 𝔼) (k : Fin n) : |v k| ≤ ‖v‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v k

/-- `‖L‖ ≤ ∑ₖ |L eₖ|`. -/
theorem norm_clm_le_sum (L : 𝔼 →L[ℝ] ℝ) : ‖L‖ ≤ ∑ k, |L (e k)| := by
  refine L.opNorm_le_bound (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) fun v ↦ ?_
  have h : L v = ∑ k, v k * L (e k) := by
    conv_lhs => rw [← sum_single_eq v]
    simp [map_sum]
  rw [h, Real.norm_eq_abs, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (abs_apply_le v k) (abs_nonneg _)

/-- `‖B‖ ≤ ∑ₖ ∑ₗ |B eₖ eₗ|`. -/
theorem norm_clm₂_le_sum (B : 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ) : ‖B‖ ≤ ∑ k, ∑ l, |B (e k) (e l)| := by
  refine B.opNorm_le_bound₂ (by positivity) fun v w ↦ ?_
  rw [Dockery.Internal.A2.clm_apply_eq_sum B v w, Real.norm_eq_abs, Finset.sum_mul,
    Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [Finset.sum_mul, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
  rw [abs_mul, abs_mul]
  have h1 := abs_apply_le v k
  have h2 := abs_apply_le w l
  have : 0 ≤ |B (e k) (e l)| := abs_nonneg _
  calc |v k| * |w l| * |B (e k) (e l)| ≤ ‖v‖ * ‖w‖ * |B (e k) (e l)| := by gcongr
    _ = |B (e k) (e l)| * ‖v‖ * ‖w‖ := by ring

variable {δ T : ℝ} {Ω : Set 𝔼} {V : ParabolicSpaceTime 𝔼 → ℝ}

theorem holderNorm_le_c21 (hV : MemParabolicC21Holder δ Ω T V) :
    parabolicHolderNorm δ Ω T V ≤ parabolicC21HolderNorm δ Ω T V := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hlt⟩ := memParabolicC21Holder_iff.mp hV
  rw [parabolicHolderNorm_apply, parabolicC21HolderNorm_apply]
  refine ENNReal.toReal_mono hlt.ne ?_
  rw [parabolicC21HolderENorm_apply]
  exact (le_self_add.trans le_self_add).trans le_self_add

theorem holderNorm_grad_le_c21 (hV : MemParabolicC21Holder δ Ω T V) (k : Fin n) :
    parabolicHolderNorm δ Ω T (fun p ↦ parabolicSpatialGrad V p k) ≤
      parabolicC21HolderNorm δ Ω T V := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hlt⟩ := memParabolicC21Holder_iff.mp hV
  rw [parabolicHolderNorm_apply, parabolicC21HolderNorm_apply]
  refine ENNReal.toReal_mono hlt.ne ?_
  rw [parabolicC21HolderENorm_apply]
  have h1 := le_self_add.trans (Finset.single_le_sum
    (f := fun k ↦ parabolicHolderENorm δ Ω T (fun p ↦ parabolicSpatialGrad V p k) +
      parabolicGradTimeENorm δ Ω T k V) (fun _ _ ↦ bot_le) (Finset.mem_univ k))
  exact (h1.trans le_add_self).trans (le_self_add.trans le_self_add)

theorem holderNorm_second_le_c21 (hV : MemParabolicC21Holder δ Ω T V) (k l : Fin n) :
    parabolicHolderNorm δ Ω T (parabolicSpatialSecondPartial k l V) ≤
      parabolicC21HolderNorm δ Ω T V := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hlt⟩ := memParabolicC21Holder_iff.mp hV
  rw [parabolicHolderNorm_apply, parabolicC21HolderNorm_apply]
  refine ENNReal.toReal_mono hlt.ne ?_
  rw [parabolicC21HolderENorm_apply]
  have h1 := (Finset.single_le_sum
    (f := fun l' ↦ parabolicHolderENorm δ Ω T (parabolicSpatialSecondPartial k l' V))
    (fun _ _ ↦ bot_le) (Finset.mem_univ l)).trans (Finset.single_le_sum
      (f := fun k' ↦ ∑ l' : Fin n,
        parabolicHolderENorm δ Ω T (parabolicSpatialSecondPartial k' l' V))
      (fun _ _ ↦ bot_le) (Finset.mem_univ k))
  exact (h1.trans le_add_self).trans le_self_add

/-- Pointwise bounds `|g p| ≤ Z`, `|g p − g q| ≤ Z dist^δ` from a parabolic Hölder norm `≤ Z`. -/
theorem holder_bounds {g : ParabolicSpaceTime 𝔼 → ℝ} (hg : MemParabolicHolder δ Ω T g) {Z : ℝ}
    (hZ : parabolicHolderNorm δ Ω T g ≤ Z) {p q : ParabolicSpaceTime 𝔼}
    (hp : p ∈ closure (parabolicCylinder Ω T)) (hq : q ∈ closure (parabolicCylinder Ω T)) :
    |g p| ≤ Z ∧ |g p - g q| ≤ Z * dist p q ^ δ :=
  ⟨(abs_le_parabolicHolderNorm hg hp).trans hZ,
    (abs_sub_le_parabolicHolderNorm hg hp hq).trans
      (mul_le_mul_of_nonneg_right hZ (by positivity))⟩

/-- The jet of the spatial slice of `V` at time `τ`. -/
noncomputable def sliceJet (V : ParabolicSpaceTime 𝔼 → ℝ) (τ : ℝ) (x : 𝔼) : Jet n :=
  (V (ofCoords x τ), fderiv ℝ (fun y ↦ V (ofCoords y τ)) x,
    fderiv ℝ (fderiv ℝ (fun y ↦ V (ofCoords y τ))) x)

/-- **Jet bounds of the slices** of a `C^{2+δ,1+δ/2}` function. -/
theorem sliceJet_bounds (hT : 0 < T) (hV : MemParabolicC21Holder δ Ω T V) {τ τ' : ℝ}
    (hτ : τ ∈ Icc 0 T) (hτ' : τ' ∈ Icc 0 T) {x y : 𝔼} (hx : x ∈ closure Ω)
    (hy : y ∈ closure Ω) :
    ‖sliceJet V τ x‖ ≤ (1 + n + n ^ 2) * parabolicC21HolderNorm δ Ω T V ∧
      ‖sliceJet V τ x - sliceJet V τ' y‖ ≤
        (1 + n + n ^ 2) * parabolicC21HolderNorm δ Ω T V *
          dist (ofCoords x τ) (ofCoords y τ') ^ δ := by
  set Z := parabolicC21HolderNorm δ Ω T V with hZdef
  have hZ0 : 0 ≤ Z := by rw [hZdef, parabolicC21HolderNorm_apply]; exact ENNReal.toReal_nonneg
  obtain ⟨-, -, -, hslice, -⟩ := memParabolicC21Holder_iff.mp hV
  have hp : ofCoords x τ ∈ closure (parabolicCylinder Ω T) := by
    rw [mem_closure_parabolicCylinder_iff hT, space_ofCoords, time_ofCoords]; exact ⟨hx, hτ⟩
  have hq : ofCoords y τ' ∈ closure (parabolicCylinder Ω T) := by
    rw [mem_closure_parabolicCylinder_iff hT, space_ofCoords, time_ofCoords]; exact ⟨hy, hτ'⟩
  set D := dist (ofCoords x τ) (ofCoords y τ') ^ δ
  have hD : 0 ≤ D := by positivity
  have h0 := holder_bounds hV.memParabolicHolder (holderNorm_le_c21 hV) hp hq
  have hg : ∀ k, |parabolicSpatialGrad V (ofCoords x τ) k| ≤ Z ∧
      |parabolicSpatialGrad V (ofCoords x τ) k - parabolicSpatialGrad V (ofCoords y τ') k| ≤
        Z * D := fun k ↦
    holder_bounds (hV.memParabolicHolder_grad k) (holderNorm_grad_le_c21 hV k) hp hq
  have hs : ∀ k l, |parabolicSpatialSecondPartial k l V (ofCoords x τ)| ≤ Z ∧
      |parabolicSpatialSecondPartial k l V (ofCoords x τ) -
        parabolicSpatialSecondPartial k l V (ofCoords y τ')| ≤ Z * D := fun k l ↦
    holder_bounds (hV.memParabolicHolder_secondPartial k l)
      (holderNorm_second_le_c21 hV k l) hp hq
  have egrad : ∀ (z : 𝔼) (σ : ℝ) (k : Fin n),
      fderiv ℝ (fun y ↦ V (ofCoords y σ)) z (e k) = parabolicSpatialGrad V (ofCoords z σ) k := by
    intro z σ k
    rw [parabolicSpatialGrad_apply, time_ofCoords, space_ofCoords, gradient_apply_eq_fderiv]
  have esec : ∀ (z : 𝔼) (σ : ℝ), σ ∈ Icc 0 T → ∀ k l : Fin n,
      fderiv ℝ (fderiv ℝ (fun y ↦ V (ofCoords y σ))) z (e k) (e l) =
        parabolicSpatialSecondPartial k l V (ofCoords z σ) := by
    intro z σ hσ k l
    rw [Dockery.Internal.A2.fderiv_fderiv_apply_eq_spatialSecondPartial (hslice σ hσ),
      parabolicSpatialSecondPartial_apply, time_ofCoords, space_ofCoords]
  have hcard : ∀ c : ℝ, ∑ _k : Fin n, c = n * c := fun c ↦ by simp
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hZn : Z ≤ (1 + n + n ^ 2) * Z := by nlinarith
  have hZn1 : n * Z ≤ (1 + n + n ^ 2) * Z := by nlinarith
  have hZn2 : n * (n * Z) ≤ (1 + n + n ^ 2) * Z := by nlinarith
  constructor
  · refine norm_prod_le_iff.2 ⟨?_, norm_prod_le_iff.2 ⟨?_, ?_⟩⟩
    · simpa [sliceJet, Real.norm_eq_abs] using h0.1.trans hZn
    · refine (norm_clm_le_sum _).trans (le_trans ?_ hZn1)
      simp only [sliceJet, egrad]
      exact (Finset.sum_le_sum fun k _ ↦ (hg k).1).trans_eq (hcard Z)
    · refine (norm_clm₂_le_sum _).trans (le_trans ?_ hZn2)
      simp only [sliceJet, esec x τ hτ]
      refine (Finset.sum_le_sum fun k _ ↦ ?_).trans_eq (hcard _)
      exact (Finset.sum_le_sum fun l _ ↦ (hs k l).1).trans_eq (hcard Z)
  · have hZD : Z * D ≤ (1 + n + n ^ 2) * Z * D := by nlinarith
    have hZD1 : n * (Z * D) ≤ (1 + n + n ^ 2) * Z * D := by nlinarith
    have hZD2 : n * (n * (Z * D)) ≤ (1 + n + n ^ 2) * Z * D := by nlinarith
    refine norm_prod_le_iff.2 ⟨?_, norm_prod_le_iff.2 ⟨?_, ?_⟩⟩
    · simpa [sliceJet, Real.norm_eq_abs] using h0.2.trans hZD
    · refine (norm_clm_le_sum _).trans (le_trans ?_ hZD1)
      simp only [sliceJet, Prod.snd_sub, Prod.fst_sub, sub_apply, egrad]
      exact (Finset.sum_le_sum fun k _ ↦ (hg k).2).trans_eq (hcard _)
    · refine (norm_clm₂_le_sum _).trans (le_trans ?_ hZD2)
      simp only [sliceJet, Prod.snd_sub, sub_apply, esec x τ hτ,
        esec y τ' hτ']
      refine (Finset.sum_le_sum fun k _ ↦ ?_).trans_eq (hcard _)
      exact (Finset.sum_le_sum fun l _ ↦ (hs k l).2).trans_eq (hcard _)

/-- Two `C²` functions equal on `Ω̄` have equal first and second derivatives on `Ω̄`. -/
theorem jet_eq_of_eqOn (hΩo : IsOpen Ω) {f g : 𝔼 → ℝ} (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) (h : EqOn f g (closure Ω)) {x : 𝔼} (hx : x ∈ closure Ω) :
    fderiv ℝ f x = fderiv ℝ g x ∧ fderiv ℝ (fderiv ℝ f) x = fderiv ℝ (fderiv ℝ g) x := by
  have h1 : EqOn (fderiv ℝ f) (fderiv ℝ g) Ω := fun y hy ↦
    (eventuallyEq_of_mem (hΩo.mem_nhds hy) fun z hz ↦ h (subset_closure hz)).fderiv_eq
  have h2 : EqOn (fderiv ℝ (fderiv ℝ f)) (fderiv ℝ (fderiv ℝ g)) Ω := fun y hy ↦
    (eventuallyEq_of_mem (hΩo.mem_nhds hy) h1).fderiv_eq
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) (by norm_num)
  have hg1 : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (m := 1) (by norm_num)
  exact ⟨h1.of_subset_closure (hf.continuous_fderiv (by norm_num)).continuousOn
      (hg.continuous_fderiv (by norm_num)).continuousOn subset_closure subset_rfl hx,
    h2.of_subset_closure (hf1.continuous_fderiv (by norm_num)).continuousOn
      (hg1.continuous_fderiv (by norm_num)).continuousOn subset_closure subset_rfl hx⟩

/-- **Uniform window bounds from uniformly bounded representatives.** -/
theorem hasUniformWindowBounds_of_rep (hΩo : IsOpen Ω) {R : ℝ}
    (hR : ∀ x ∈ closure Ω, ‖x‖ ≤ R) {z : ℝ → 𝔼 → ℝ} {d Z : ℝ} (hd : 0 < d) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1)
    (hrep : ∀ t ≥ (1 : ℝ), ∃ V : ParabolicSpaceTime 𝔼 → ℝ, MemParabolicC21Holder δ Ω d V ∧
      (∀ s ∈ Icc t (t + 1), ∀ y ∈ closure Ω, z s y = V (ofCoords y (d * (s - t)))) ∧
      parabolicC21HolderNorm δ Ω d V ≤ Z) :
    HasUniformWindowBounds Ω 1 z := by
  choose! V hV hVr hVn using hrep
  set w : ℝ → 𝔼 → ℝ := fun t y ↦ V t (ofCoords y 0) with hw_def
  have hsl : ∀ t ≥ (1 : ℝ), ∀ σ ∈ Icc 0 d, ContDiff ℝ 2 (fun y ↦ V t (ofCoords y σ)) :=
    fun t ht σ hσ ↦ (memParabolicC21Holder_iff.mp (hV t ht)).2.2.2.1 σ hσ
  have hw2 : ∀ t ≥ (1 : ℝ), ContDiff ℝ 2 (w t) := fun t ht ↦ hsl t ht 0 ⟨le_rfl, hd.le⟩
  have hzw : ∀ t ≥ (1 : ℝ), ∀ y ∈ closure Ω, z t y = w t y := fun t ht y hy ↦ by
    have := hVr t ht t ⟨le_rfl, by linarith⟩ y hy
    rwa [sub_self, mul_zero] at this
  set K : ℝ := 1 + n + n ^ 2
  have hK : 0 ≤ K := by positivity
  set Z' := max Z 0
  set D := max (2 * R) 0
  set c : ℝ := 1 + D ^ (δ / 2) + d ^ (δ / 2)
  have hc1 : 1 ≤ c := by have : 0 ≤ D ^ (δ / 2) := by positivity
                         have : 0 ≤ d ^ (δ / 2) := by positivity
                         linarith
  refine ⟨fun t ↦ fderiv ℝ (w t), fun t ↦ fderiv ℝ (fderiv ℝ (w t)), K * Z' * c, δ / 2,
    by positivity, fun t ht x hx ↦ ⟨?_, ?_⟩, fun t ht s hs s' hs' x hx y hy ↦ ?_⟩
  · exact ((hw2 t ht).differentiable (by norm_num) x).hasFDerivAt.congr_of_eventuallyEq
      (eventuallyEq_of_mem (hΩo.mem_nhds hx) fun y hy ↦ hzw t ht y (subset_closure hy))
  · exact (((hw2 t ht).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
      x).hasFDerivAt
  have hmemτ : ∀ s ∈ Icc t (t + 1), d * (s - t) ∈ Icc 0 d := fun s hs ↦
    ⟨mul_nonneg hd.le (by linarith [hs.1]), by nlinarith [hs.2]⟩
  have hJ : ∀ s ∈ Icc t (t + 1), ∀ x ∈ closure Ω,
      ((z s x, fderiv ℝ (w s) x, fderiv ℝ (fderiv ℝ (w s)) x) : Jet n) =
        sliceJet (V t) (d * (s - t)) x := by
    intro s hs x hx
    obtain ⟨h1, h2⟩ := jet_eq_of_eqOn hΩo (hw2 s (by linarith [hs.1])) (hsl t ht _ (hmemτ s hs))
      (fun y hy ↦ (hzw s (by linarith [hs.1]) y hy).symm.trans (hVr t ht s hs y hy)) hx
    simp only [sliceJet]
    rw [hVr t ht s hs x hx, h1, h2]
  have hb := sliceJet_bounds hd (hV t ht) (hmemτ s hs) (hmemτ s' hs') hx hy
  have hZt : parabolicC21HolderNorm δ Ω d (V t) ≤ Z' := (hVn t ht).trans (le_max_left _ _)
  have hZt0 : 0 ≤ parabolicC21HolderNorm δ Ω d (V t) := by
    rw [parabolicC21HolderNorm_apply]; exact ENNReal.toReal_nonneg
  rw [hJ s hs x hx, hJ s' hs' y hy]
  -- the parabolic distance
  have hdist : dist (ofCoords x (d * (s - t))) (ofCoords y (d * (s' - t))) ^ δ ≤
      c * (‖x - y‖ ^ (δ / 2) + |s - s'| ^ (δ / 2)) := by
    rw [dist_ofCoords, dist_eq_norm]
    have hde : |d * (s - t) - d * (s' - t)| = d * |s - s'| := by
      rw [show d * (s - t) - d * (s' - t) = d * (s - s') by ring, abs_mul, abs_of_pos hd]
    rw [hde]
    have h1 : (‖x - y‖ + √(d * |s - s'|)) ^ δ ≤ ‖x - y‖ ^ δ + √(d * |s - s'|) ^ δ :=
      Real.rpow_add_le_add_rpow (norm_nonneg _) (Real.sqrt_nonneg _) hδ0.le hδ1
    have h2 : √(d * |s - s'|) ^ δ = d ^ (δ / 2) * |s - s'| ^ (δ / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
        Real.mul_rpow hd.le (abs_nonneg _)]
      ring_nf
    have h3 : ‖x - y‖ ^ δ ≤ D ^ (δ - δ / 2) * ‖x - y‖ ^ (δ / 2) :=
      Dockery.Internal.A2.rpow_le_rpow_mul (norm_nonneg _)
        (le_max_of_le_left (by have := norm_sub_le x y; have := hR x hx; have := hR y hy
                               linarith)) (by positivity) (by linarith)
    rw [show δ - δ / 2 = δ / 2 by ring] at h3
    rw [h2] at h1
    have a1 : 0 ≤ ‖x - y‖ ^ (δ / 2) := by positivity
    have a2 : 0 ≤ |s - s'| ^ (δ / 2) := by positivity
    have a3 : 0 ≤ D ^ (δ / 2) := by positivity
    have a4 : 0 ≤ d ^ (δ / 2) := by positivity
    nlinarith
  constructor
  · calc _ ≤ K * parabolicC21HolderNorm δ Ω d (V t) := hb.1
      _ ≤ K * Z' := mul_le_mul_of_nonneg_left hZt hK
      _ ≤ K * Z' * c := le_mul_of_one_le_right (by positivity) hc1
  · calc _ ≤ K * parabolicC21HolderNorm δ Ω d (V t) *
          dist (ofCoords x (d * (s - t))) (ofCoords y (d * (s' - t))) ^ δ := hb.2
      _ ≤ K * Z' * (c * (‖x - y‖ ^ (δ / 2) + |s - s'| ^ (δ / 2))) := by
          gcongr
      _ = K * Z' * c * (‖x - y‖ ^ (δ / 2) + |s - s'| ^ (δ / 2)) := by ring

end Dockery.Internal.A3
