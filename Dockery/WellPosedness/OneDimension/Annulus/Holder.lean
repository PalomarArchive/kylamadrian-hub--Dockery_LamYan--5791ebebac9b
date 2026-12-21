/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.WellPosedness.OneDimension.Annulus.Lift
public import PaperLib.Analysis.ParabolicEllipticSchauder.HolderHierarchy

/-!
# Hölder norms under the annulus lift

PaperLib's parabolic Hölder norm `‖·‖_{C^{δ,δ/2}(Ω̄ × [0, T])}` does not increase under
composition with a map of parabolic space-time that is `1`-Lipschitz and maps the closed cylinder
into the closed cylinder (`parabolicHolderENorm_le_of_comp`). Applied to the lift
`Φ(y, t) = (ρ y, t)` (`ρ` the radial projection, `1`-Lipschitz) this gives, for data `f` on
`Ω̄ × [0, T]` and the lifted data `f̃ = f ∘ Φ` on the annulus `A`:
`f̃ ∈ C^{δ,δ/2}` with `‖f̃‖ ≤ ‖f‖` (`memParabolicHolder_lift`, `parabolicHolderNorm_lift_le`), and
`‖g ∘ ρ‖_{C⁰(Ā)} ≤ ‖g‖_{C⁰(Ω̄)}` (`spatialC0Norm_lift_le`). The smooth drift is in PaperLib's
coefficient class (`isHolderRegularParabolicCoeffs_lift`).

## Main statements

* `Dockery.Internal.ANN.parabolicHolderENorm_le_of_comp`.
* `Dockery.Internal.ANN.liftST`, `Dockery.Internal.ANN.memParabolicHolder_lift`,
  `Dockery.Internal.ANN.parabolicHolderNorm_lift_le`, `Dockery.Internal.ANN.spatialC0Norm_lift_le`,
  `Dockery.Internal.ANN.isHolderRegularParabolicCoeffs_lift`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §1, (1.1) (case `n = 1`).
-/

public section

noncomputable section

namespace Dockery.Internal.ANN

open Set Filter Topology TauCeti TauCeti.PDE TauCeti.ParabolicSpaceTime
open scoped NNReal ENNReal

/-- `E₁` is `ℝ¹`. -/
local notation "E₁" => EuclideanSpace ℝ (Fin 1)
/-- `E₂` is `ℝ²`. -/
local notation "E₂" => EuclideanSpace ℝ (Fin 2)

/-- **Hölder norms under `1`-Lipschitz maps of space-time.** -/
theorem parabolicHolderENorm_le_of_comp {m k : ℕ} {Ω' : Set (EuclideanSpace ℝ (Fin m))}
    {Ω : Set (EuclideanSpace ℝ (Fin k))} {S T δ : ℝ} (hδ : 0 ≤ δ)
    {Φ : ParabolicSpaceTime (EuclideanSpace ℝ (Fin m)) →
      ParabolicSpaceTime (EuclideanSpace ℝ (Fin k))}
    (hmap : MapsTo Φ (closure (parabolicCylinder Ω' S)) (closure (parabolicCylinder Ω T)))
    (hdist : ∀ p q, dist (Φ p) (Φ q) ≤ dist p q)
    {g : ParabolicSpaceTime (EuclideanSpace ℝ (Fin k)) → ℝ}
    {h : ParabolicSpaceTime (EuclideanSpace ℝ (Fin m)) → ℝ}
    (heq : ∀ p ∈ closure (parabolicCylinder Ω' S), h p = g (Φ p)) :
    parabolicHolderENorm δ Ω' S h ≤ parabolicHolderENorm δ Ω T g := by
  rw [parabolicHolderENorm_def, parabolicHolderENorm_def]
  refine add_le_add (iSup₂_le fun p hp ↦ ?_) (iSup₂_le fun p hp ↦ iSup₂_le fun q hq ↦ ?_)
  · rw [heq p hp]
    exact le_iSup₂_of_le (Φ p) (hmap hp) le_rfl
  · rw [heq p hp, heq q hq.1]
    by_cases hΦ : Φ q = Φ p
    · rw [hΦ, sub_self, abs_zero, zero_div, ENNReal.ofReal_zero]
      exact bot_le
    · have hpq : 0 < dist (Φ p) (Φ q) := dist_pos.2 (Ne.symm hΦ)
      refine le_trans ?_ (le_iSup₂_of_le (Φ p) (hmap hp)
        (le_iSup₂_of_le (Φ q) ⟨hmap hq.1, hΦ⟩ le_rfl))
      exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (abs_nonneg _)
        (Real.rpow_pos_of_pos hpq _) (Real.rpow_le_rpow dist_nonneg (hdist p q) hδ))

/-- The lift of space-time to the annulus, `(y, t) ↦ (ρ y, t)`. -/
@[expose] def liftMap (s : ℝ) (p : ParabolicSpaceTime E₂) : ParabolicSpaceTime E₁ :=
  ofCoords (radialProj s p.space) p.time

/-- The lift of a space-time function to the annulus, `f̃(y, t) = f(ρ y, t)`. -/
@[expose] def liftST (s : ℝ) (f : ParabolicSpaceTime E₁ → ℝ) : ParabolicSpaceTime E₂ → ℝ :=
  fun p ↦ f (liftMap s p)

theorem dist_liftMap_le (s : ℝ) (p q : ParabolicSpaceTime E₂) :
    dist (liftMap s p) (liftMap s q) ≤ dist p q := by
  rw [liftMap, liftMap, dist_ofCoords, dist_eq]
  exact add_le_add_left (dist_radialProj_le s _ _) _

theorem continuous_liftMap (s : ℝ) : Continuous (liftMap s) :=
  continuous_ofCoords.comp
    (((continuous_radialProj s).comp continuous_space).prodMk continuous_time)

variable {Ω : Set E₁} {s : ℝ}

theorem mapsTo_liftMap {T : ℝ} (hT : 0 < T) :
    MapsTo (liftMap s) (closure (parabolicCylinder (annulus Ω s) T))
      (closure (parabolicCylinder Ω T)) := by
  intro p hp
  rw [mem_closure_parabolicCylinder_iff hT] at hp ⊢
  simp only [liftMap, space_ofCoords, time_ofCoords]
  exact ⟨closure_annulus_subset hp.1, hp.2⟩

theorem parabolicHolderENorm_lift_le {T δ : ℝ} (hδ : 0 ≤ δ) (hT : 0 < T)
    (f : ParabolicSpaceTime E₁ → ℝ) :
    parabolicHolderENorm δ (annulus Ω s) T (liftST s f) ≤ parabolicHolderENorm δ Ω T f :=
  parabolicHolderENorm_le_of_comp hδ (mapsTo_liftMap hT) (dist_liftMap_le s)
    fun _ _ ↦ rfl

theorem memParabolicHolder_lift {T δ : ℝ} (hT : 0 < T) {f : ParabolicSpaceTime E₁ → ℝ}
    (hf : MemParabolicHolder δ Ω T f) : MemParabolicHolder δ (annulus Ω s) T (liftST s f) := by
  obtain ⟨hδ0, hδ1, hfc, hfn⟩ := memParabolicHolder_iff.1 hf
  exact memParabolicHolder_iff.2 ⟨hδ0, hδ1,
    hfc.comp (continuous_liftMap s).continuousOn (mapsTo_liftMap hT),
    (parabolicHolderENorm_lift_le hδ0.le hT f).trans_lt hfn⟩

theorem parabolicHolderNorm_lift_le {T δ : ℝ} (hT : 0 < T) {f : ParabolicSpaceTime E₁ → ℝ}
    (hf : MemParabolicHolder δ Ω T f) :
    parabolicHolderNorm δ (annulus Ω s) T (liftST s f) ≤ parabolicHolderNorm δ Ω T f := by
  obtain ⟨hδ0, -, -, hfn⟩ := memParabolicHolder_iff.1 hf
  rw [parabolicHolderNorm_def, parabolicHolderNorm_def]
  exact ENNReal.toReal_mono hfn.ne (parabolicHolderENorm_lift_le hδ0.le hT f)

theorem spatialC0ENorm_ne_top {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsCompact (closure U)) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContinuousOn g (closure U)) : spatialC0ENorm U g ≠ ⊤ := by
  obtain ⟨M, hM⟩ := hU.exists_bound_of_continuousOn hg
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := M)) ?_
  rw [spatialC0ENorm_def]
  exact iSup₂_le fun x hx ↦ ENNReal.ofReal_le_ofReal (by simpa [Real.norm_eq_abs] using hM x hx)

theorem spatialC0Norm_lift_le (hΩ : IsCompact (closure Ω)) {g : E₁ → ℝ}
    (hg : ContinuousOn g (closure Ω)) :
    spatialC0Norm (annulus Ω s) (fun y ↦ g (radialProj s y)) ≤ spatialC0Norm Ω g := by
  rw [spatialC0Norm_def, spatialC0Norm_def]
  refine ENNReal.toReal_mono (spatialC0ENorm_ne_top hΩ hg) ?_
  rw [spatialC0ENorm_def, spatialC0ENorm_def]
  refine iSup₂_le fun y hy ↦ ?_
  exact le_iSup₂_of_le (radialProj s y) (closure_annulus_subset hy) le_rfl

/-- **The coefficients of the lifted problem are in PaperLib's Hölder class.** -/
theorem isHolderRegularParabolicCoeffs_lift {T δ : ℝ} (hT : 0 < T) (hδ1 : δ < 1)
    (hΩ : Bornology.IsBounded Ω) {c : ParabolicSpaceTime E₁ → ℝ}
    (hc : MemParabolicHolder δ Ω T c) :
    IsHolderRegularParabolicCoeffs δ (annulus Ω s) T (fun p ↦ smoothDrift p.space)
      (liftST s c) := by
  refine isHolderRegularParabolicCoeffs_iff.2 ⟨fun i ↦ MemParabolicHolder.of_contDiff
    (memParabolicHolder_iff.1 hc).1 hδ1 hT (isBounded_annulus hΩ) ?_,
    memParabolicHolder_lift hT hc⟩
  have h : ContDiff ℝ 1 (fun q : E₂ × ℝ ↦ EuclideanSpace.proj i (smoothDrift q.1)) :=
    (EuclideanSpace.proj i).contDiff.comp (contDiff_smoothDrift.comp contDiff_fst)
  have he : ((fun p : ParabolicSpaceTime E₂ ↦ smoothDrift p.space i) ∘ coordsHomeomorph.symm) =
      fun q : E₂ × ℝ ↦ EuclideanSpace.proj i (smoothDrift q.1) := by
    funext q
    simp
  rw [he]
  exact h

end Dockery.Internal.ANN
