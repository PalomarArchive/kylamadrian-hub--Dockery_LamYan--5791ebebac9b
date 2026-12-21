/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.WellPosedness.OneDimension.Annulus.Holder
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Restriction of `C^{2+δ,1+δ/2}` functions from the annulus to the ray

For `v` on `Ā × [0, S]` (`A` the annulus over `Ω ⊆ ℝ¹`) the restriction along the ray
`ι(x) = (x₀ + s, 0)` is `(Rv)(x, t) = v(ι x, t)` (`rayRestrict`). Since `ι` is an affine isometry
with linear part `e₀ ↦ e₀`, `∂ₓ(Rv) = (∂₁v) ∘ ι`, `∂ₓ²(Rv) = (∂₁₁v) ∘ ι`, `∂ₜ(Rv) = (∂ₜv) ∘ ι`
(`gradient_comp_rayEmb`, `spatialSecondPartial_comp_rayEmb`), and `ι(Ω̄) ⊆ Ā`, so every term of
PaperLib's `C^{2+δ,1+δ/2}(Ω̄ × [0, S])` norm of `Rv` is bounded by a term of that of `v`
(`memParabolicC21Holder_rayRestrict`). The interior-in-time version follows by commuting `R` with
time shifts (`memParabolicInteriorC21Holder_rayRestrict`, `parabolicC21HolderNorm_rayRestrict_le`).

## Main statements

* `Dockery.Internal.ANN.rayRestrict`.
* `Dockery.Internal.ANN.memParabolicC21Holder_rayRestrict`.
* `Dockery.Internal.ANN.memParabolicInteriorC21Holder_rayRestrict`,
  `Dockery.Internal.ANN.parabolicC21HolderNorm_rayRestrict_le`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §1, (1.1) (case `n = 1`).
-/

public section

noncomputable section

namespace Dockery.Internal.ANN

open Set Filter Topology TauCeti TauCeti.PDE TauCeti.ParabolicSpaceTime
open ReactionDiffusionLib.ObliqueProblem.BaseProblemOneDim
open scoped NNReal ENNReal ContDiff InnerProductSpace

/-- `E₁` is `ℝ¹`. -/
local notation "E₁" => EuclideanSpace ℝ (Fin 1)
/-- `E₂` is `ℝ²`. -/
local notation "E₂" => EuclideanSpace ℝ (Fin 2)

/-! ### The ray embedding: calculus -/

/-- The linear part of the ray embedding, `x ↦ x₀ e₀`. -/
@[expose] def rayLin : E₁ →L[ℝ] E₂ := proj₁.smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))

theorem rayEmb_eq (s : ℝ) (x : E₁) :
    rayEmb s x = (x 0 + s) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
  ext i
  fin_cases i <;> simp [rayEmb]

theorem hasFDerivAt_rayEmb (s : ℝ) (x : E₁) : HasFDerivAt (rayEmb s) rayLin x := by
  have h := (proj₁.hasFDerivAt (x := x)).add_const s |>.smul_const
    (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
  have he : rayEmb s = fun y ↦ (proj₁ y + s) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    funext y
    rw [rayEmb_eq, proj₁_apply]
  rw [he]
  exact h

theorem contDiff_rayEmb (s : ℝ) {k : WithTop ℕ∞} : ContDiff ℝ k (rayEmb s) := by
  have he : rayEmb s = fun y ↦ (proj₁ y + s) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    funext y
    rw [rayEmb_eq, proj₁_apply]
  rw [he]
  exact (proj₁.contDiff.add contDiff_const).smul contDiff_const

theorem rayLin_single : rayLin (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) =
    EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
  simp [rayLin, proj₁_apply]

variable {s : ℝ}

theorem gradient_comp_rayEmb {v : E₂ → ℝ} {x : E₁} (hv : DifferentiableAt ℝ v (rayEmb s x)) :
    gradient (fun y ↦ v (rayEmb s y)) x 0 = gradient v (rayEmb s x) 0 := by
  have hc := hv.hasFDerivAt.comp x (hasFDerivAt_rayEmb s x)
  rw [gradient_apply_eq_fderiv, gradient_apply_eq_fderiv,
    show (fun y ↦ v (rayEmb s y)) = v ∘ rayEmb s from rfl, hc.fderiv]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
  rw [rayLin_single]

theorem spatialSecondPartial_comp_rayEmb {v : E₂ → ℝ} (hv : ContDiff ℝ 2 v) (x : E₁) :
    spatialSecondPartial 0 0 (fun y ↦ v (rayEmb s y)) x =
      spatialSecondPartial 0 0 v (rayEmb s x) := by
  have hvd : Differentiable ℝ v := hv.differentiable (by norm_num)
  have hfun : (fun y ↦ gradient (fun y' ↦ v (rayEmb s y')) y 0) =
      fun y ↦ gradient v (rayEmb s y) 0 := by
    funext y
    exact gradient_comp_rayEmb (hvd _)
  have hG : Differentiable ℝ (fun w : E₂ ↦ gradient v w 0) := by
    have h1 : ContDiff ℝ 1 (gradient v) := contDiff_gradient (k := 1) (hv.of_le (by norm_num))
    exact ((EuclideanSpace.proj 0).contDiff.comp h1).differentiable (by norm_num)
  have hc := (hG (rayEmb s x)).hasFDerivAt.comp x (hasFDerivAt_rayEmb s x)
  simp only [spatialSecondPartial_def]
  rw [hfun, show (fun y ↦ gradient v (rayEmb s y) 0) = (fun w ↦ gradient v w 0) ∘ rayEmb s
    from rfl, hc.fderiv]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
  rw [rayLin_single]

/-! ### The restriction of space-time functions -/

/-- The ray map of space-time, `(x, t) ↦ (ι x, t)`. -/
@[expose] def rayMap (s : ℝ) (p : ParabolicSpaceTime E₁) : ParabolicSpaceTime E₂ :=
  ofCoords (rayEmb s p.space) p.time

/-- The restriction of `u` on space-time over `ℝ²` to the ray, `(Ru)(x, t) = u(ι x, t)`. -/
@[expose] def rayRestrict (s : ℝ) (u : ParabolicSpaceTime E₂ → ℝ) :
    ParabolicSpaceTime E₁ → ℝ :=
  fun p ↦ u (rayMap s p)

theorem dist_rayMap (s : ℝ) (p q : ParabolicSpaceTime E₁) :
    dist (rayMap s p) (rayMap s q) = dist p q := by
  rw [rayMap, rayMap, dist_ofCoords, dist_eq, (isometry_rayEmb s).dist_eq]

theorem continuous_rayMap (s : ℝ) : Continuous (rayMap s) :=
  continuous_ofCoords.comp (((continuous_rayEmb s).comp continuous_space).prodMk continuous_time)

theorem rayRestrict_ofCoords (u : ParabolicSpaceTime E₂ → ℝ) (x : E₁) (t : ℝ) :
    rayRestrict s u (ofCoords x t) = u (ofCoords (rayEmb s x) t) := by
  simp [rayRestrict, rayMap]

variable {Ω : Set E₁}

theorem mapsTo_rayMap (hs : ∀ x ∈ closure Ω, 1 ≤ x 0 + s) {S : ℝ} (hS : 0 < S) :
    MapsTo (rayMap s) (closure (parabolicCylinder Ω S))
      (closure (parabolicCylinder (annulus Ω s) S)) := by
  intro p hp
  rw [mem_closure_parabolicCylinder_iff hS] at hp ⊢
  simp only [rayMap, space_ofCoords, time_ofCoords]
  exact ⟨rayEmb_mem_closure hs hp.1, hp.2⟩

/-- Spatial gradient of the restriction. -/
theorem parabolicSpatialGrad_rayRestrict {u : ParabolicSpaceTime E₂ → ℝ}
    {p : ParabolicSpaceTime E₁} (hu : ContDiff ℝ 2 (fun w ↦ u (ofCoords w p.time))) (i : Fin 1) :
    parabolicSpatialGrad (rayRestrict s u) p i = parabolicSpatialGrad u (rayMap s p) 0 := by
  obtain rfl : i = 0 := Subsingleton.elim i 0
  simp only [parabolicSpatialGrad_apply, rayRestrict_ofCoords, rayMap, space_ofCoords,
    time_ofCoords]
  exact gradient_comp_rayEmb (v := fun w ↦ u (ofCoords w p.time))
    ((hu.differentiable (by norm_num)) _)

/-- Second spatial derivative of the restriction. -/
theorem parabolicSpatialSecondPartial_rayRestrict {u : ParabolicSpaceTime E₂ → ℝ}
    {p : ParabolicSpaceTime E₁} (hu : ContDiff ℝ 2 (fun w ↦ u (ofCoords w p.time)))
    (i j : Fin 1) :
    parabolicSpatialSecondPartial i j (rayRestrict s u) p =
      parabolicSpatialSecondPartial 0 0 u (rayMap s p) := by
  obtain rfl : i = 0 := Subsingleton.elim i 0
  obtain rfl : j = 0 := Subsingleton.elim j 0
  simp only [parabolicSpatialSecondPartial_apply, rayRestrict_ofCoords, rayMap, space_ofCoords,
    time_ofCoords]
  exact spatialSecondPartial_comp_rayEmb (v := fun w ↦ u (ofCoords w p.time)) hu _

/-- Time derivative of the restriction. -/
theorem parabolicTimeDeriv_rayRestrict (u : ParabolicSpaceTime E₂ → ℝ)
    (p : ParabolicSpaceTime E₁) :
    parabolicTimeDeriv (rayRestrict s u) p = parabolicTimeDeriv u (rayMap s p) := by
  simp only [parabolicTimeDeriv_apply, rayRestrict_ofCoords, rayMap, space_ofCoords,
    time_ofCoords]

/-- **Restriction to the ray in PaperLib's `C^{2+δ,1+δ/2}` class, with the norm bound.** -/
theorem memParabolicC21Holder_rayRestrict (hs : ∀ x ∈ closure Ω, 1 ≤ x 0 + s) {S δ : ℝ}
    {v : ParabolicSpaceTime E₂ → ℝ} (hv : MemParabolicC21Holder δ (annulus Ω s) S v) :
    MemParabolicC21Holder δ Ω S (rayRestrict s v) ∧
      parabolicC21HolderENorm δ Ω S (rayRestrict s v) ≤
        parabolicC21HolderENorm δ (annulus Ω s) S v := by
  obtain ⟨hδ0, hδ1, hS, hC2, hdt, hc, hgc, hsc, htc, hfin⟩ := memParabolicC21Holder_iff.1 hv
  have hmap := mapsTo_rayMap hs hS (Ω := Ω)
  have htime : ∀ p ∈ closure (parabolicCylinder Ω S), p.time ∈ Icc 0 S := fun p hp ↦
    ((mem_closure_parabolicCylinder_iff hS).1 hp).2
  have hsl : ∀ p ∈ closure (parabolicCylinder Ω S),
      ContDiff ℝ 2 (fun w ↦ v (ofCoords w p.time)) := fun p hp ↦ hC2 _ (htime p hp)
  have hgrad : ∀ i, ∀ p ∈ closure (parabolicCylinder Ω S),
      parabolicSpatialGrad (rayRestrict s v) p i = parabolicSpatialGrad v (rayMap s p) 0 :=
    fun i p hp ↦ parabolicSpatialGrad_rayRestrict (hsl p hp) i
  have hsec : ∀ i j, ∀ p ∈ closure (parabolicCylinder Ω S),
      parabolicSpatialSecondPartial i j (rayRestrict s v) p =
        parabolicSpatialSecondPartial 0 0 v (rayMap s p) :=
    fun i j p hp ↦ parabolicSpatialSecondPartial_rayRestrict (hsl p hp) i j
  have hdist : ∀ p q, dist (rayMap s p) (rayMap s q) ≤ dist p q := fun p q ↦
    (dist_rayMap s p q).le
  have hcm := (continuous_rayMap s).continuousOn (s := closure (parabolicCylinder Ω S))
  -- the norm bound
  have hle : parabolicC21HolderENorm δ Ω S (rayRestrict s v) ≤
      parabolicC21HolderENorm δ (annulus Ω s) S v := by
    rw [parabolicC21HolderENorm_def, parabolicC21HolderENorm_def, Fin.sum_univ_one,
      Fin.sum_univ_one, Fin.sum_univ_one]
    refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
    · exact parabolicHolderENorm_le_of_comp hδ0.le hmap hdist fun _ _ ↦ rfl
    · refine le_trans (add_le_add ?_ ?_) (Finset.single_le_sum
        (f := fun i : Fin 2 ↦ parabolicHolderENorm δ (annulus Ω s) S
          (fun p ↦ parabolicSpatialGrad v p i) + parabolicGradTimeENorm δ (annulus Ω s) S i v)
        (fun _ _ ↦ zero_le) (Finset.mem_univ 0))
      · exact parabolicHolderENorm_le_of_comp hδ0.le hmap hdist fun p hp ↦ hgrad 0 p hp
      · rw [parabolicGradTimeENorm_def, parabolicGradTimeENorm_def]
        refine iSup₂_le fun x hx ↦ iSup₂_le fun t ht ↦ iSup₂_le fun r hr ↦ ?_
        rw [parabolicSpatialGrad_rayRestrict (by simpa only [time_ofCoords] using hC2 t ht),
          parabolicSpatialGrad_rayRestrict (by simpa only [time_ofCoords] using hC2 r hr.1)]
        simp only [rayMap, space_ofCoords, time_ofCoords]
        exact le_iSup₂_of_le (rayEmb s x) (rayEmb_mem_closure hs hx)
          (le_iSup₂_of_le t ht (le_iSup₂_of_le r hr le_rfl))
    · refine le_trans ?_ (Finset.single_le_sum (f := fun i : Fin 2 ↦ ∑ j : Fin 2,
        parabolicHolderENorm δ (annulus Ω s) S (parabolicSpatialSecondPartial i j v))
        (fun _ _ ↦ zero_le) (Finset.mem_univ 0))
      refine le_trans ?_ (Finset.single_le_sum (f := fun j : Fin 2 ↦
        parabolicHolderENorm δ (annulus Ω s) S (parabolicSpatialSecondPartial 0 j v))
        (fun _ _ ↦ zero_le) (Finset.mem_univ 0))
      exact parabolicHolderENorm_le_of_comp hδ0.le hmap hdist fun p hp ↦ hsec 0 0 p hp
    · exact parabolicHolderENorm_le_of_comp hδ0.le hmap hdist fun p _ ↦
        parabolicTimeDeriv_rayRestrict v p
  refine ⟨memParabolicC21Holder_iff.2 ⟨hδ0, hδ1, hS, fun t ht ↦ ?_, fun x hx t ht ↦ ?_,
    hc.comp hcm hmap, fun i ↦ ?_, fun i j ↦ ?_, ?_, hle.trans_lt hfin⟩, hle⟩
  · have h := (hC2 t ht).comp (contDiff_rayEmb s)
    simpa only [rayRestrict_ofCoords, Function.comp_def] using h
  · simpa only [rayRestrict_ofCoords] using hdt _ (rayEmb_mem_closure hs hx) t ht
  · exact ((hgc 0).comp hcm hmap).congr fun p hp ↦ hgrad i p hp
  · exact ((hsc 0 0).comp hcm hmap).congr fun p hp ↦ hsec i j p hp
  · exact (htc.comp hcm hmap).congr fun p _ ↦ parabolicTimeDeriv_rayRestrict v p

theorem rayRestrict_timeShift (u : ParabolicSpaceTime E₂ → ℝ) (τ : ℝ) :
    (fun p ↦ rayRestrict s u (timeShift τ p)) = rayRestrict s (fun p ↦ u (timeShift τ p)) := by
  funext p
  simp [rayRestrict, rayMap]

/-- **Restriction to the ray, interior-in-time class.** -/
theorem memParabolicInteriorC21Holder_rayRestrict (hs : ∀ x ∈ closure Ω, 1 ≤ x 0 + s)
    {T δ : ℝ} {u : ParabolicSpaceTime E₂ → ℝ}
    (hu : MemParabolicInteriorC21Holder δ (annulus Ω s) T u) :
    MemParabolicInteriorC21Holder δ Ω T (rayRestrict s u) := by
  obtain ⟨hδ0, hδ1, hT, h⟩ := memParabolicInteriorC21Holder_iff.1 hu
  refine memParabolicInteriorC21Holder_iff.2 ⟨hδ0, hδ1, hT, fun τ hτ ↦ ?_⟩
  rw [rayRestrict_timeShift]
  exact (memParabolicC21Holder_rayRestrict hs (h τ hτ)).1

/-- **Restriction to the ray, interior-in-time norm bound.** -/
theorem parabolicC21HolderNorm_rayRestrict_le (hs : ∀ x ∈ closure Ω, 1 ≤ x 0 + s)
    {T δ : ℝ} {u : ParabolicSpaceTime E₂ → ℝ}
    (hu : MemParabolicInteriorC21Holder δ (annulus Ω s) T u) {τ : ℝ} (hτ : τ ∈ Ioo 0 T) :
    parabolicC21HolderNorm δ Ω (T - τ) (fun p ↦ rayRestrict s u (timeShift τ p)) ≤
      parabolicC21HolderNorm δ (annulus Ω s) (T - τ) (fun p ↦ u (timeShift τ p)) := by
  obtain ⟨-, -, -, h⟩ := memParabolicInteriorC21Holder_iff.1 hu
  have hτu := h τ hτ
  have hfin := (memParabolicC21Holder_iff.1 hτu).2.2.2.2.2.2.2.2.2
  rw [rayRestrict_timeShift, parabolicC21HolderNorm_def, parabolicC21HolderNorm_def]
  exact ENNReal.toReal_mono hfin.ne (memParabolicC21Holder_rayRestrict hs hτu).2

end Dockery.Internal.ANN
