/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.WellPosedness.Solutions.Regular
public import Dockery.WellPosedness.OneDimension.Interface
import PaperLib.Analysis.ParabolicEllipticSchauder.HolderHierarchy
import PaperLib.Analysis.ParabolicEllipticSchauder.TimeShift

/-!
# Quantitative window representation

For a classical solution `u` of (1.1), a species `i` and a Hölder exponent `δ ≤ α`, there is ONE
constant `C` (chosen before the window) such that on every physical window `[a, a + 3/2]`,
`a > 0`: if `|uᵢ(a, ·)| ≤ B` and the source `fᵢ = (m − S) uᵢ` is bounded by `Bf` and
`IsWinHolder δ`-continuous with constant `Kf` on `[a, a + 3/2] × Ω̄`, then on
`[a + 1/2, a + 3/2]` the species is `uᵢ(s, y) = V(y, dᵢ (s − a − 1/2))` with `V` in PaperLib's
`C^{2+δ,1+δ/2}(Ω̄ × [0, dᵢ])` and `‖V‖ ≤ C (B + Bf + Kf)`.

The constant comes from `Dockery.Internal.N1D.InteriorSmoothing` (fixed before the source and
the solution, as in PaperLib's `parabolic_neumann_interior_smoothing`).

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §1, (1.1); §2.1, proof of Proposition 2.1
  (compactness of time translates).
* O. A. Ladyženskaja, V. A. Solonnikov and N. N. Ural'ceva, *Linear and Quasi-linear Equations of
  Parabolic Type*, AMS, 1968, Ch. IV, §10.
-/

public section

namespace Dockery.Internal.A3

open Set Filter Topology TauCeti TauCeti.PDE TauCeti.ParabolicSpaceTime Dockery.Internal.Bridge
open scoped NNReal Laplacian

variable {n : ℕ}

/-- `𝔼` is `EuclideanSpace ℝ (Fin n)` for the ambient `n`. -/
local macro "𝔼" : term => `(EuclideanSpace ℝ (Fin $(Lean.mkIdent `n)))

/-- Physical-coordinate parabolic `δ`-Hölder bound with constant `H` on `[a, b] × Ω̄`. -/
@[expose] def IsWinHolder (δ : ℝ) (Ω : Set 𝔼) (g : ℝ → 𝔼 → ℝ) (a b H : ℝ) : Prop :=
  ∀ s ∈ Icc a b, ∀ s' ∈ Icc a b, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
    |g s x - g s' y| ≤ H * (‖x - y‖ ^ δ + |s - s'| ^ (δ / 2))

/-- `spatialC0Norm Ω f ≤ B` from a pointwise bound on `Ω̄`. -/
theorem spatialC0Norm_le {Ω : Set 𝔼} {f : 𝔼 → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ x ∈ closure Ω, |f x| ≤ B) : spatialC0Norm Ω f ≤ B := by
  rw [spatialC0Norm_def, spatialC0ENorm_def]
  refine ENNReal.toReal_le_of_le_ofReal hB (iSup₂_le fun x hx ↦ ?_)
  exact ENNReal.ofReal_le_ofReal (hf x hx)

/-- **Norm of a rescaled source.** `F(P) = g(P.time / d + a, P.space) / d`. -/
theorem parabolicHolderNorm_rescaled_le {Ω : Set 𝔼} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {a b d : ℝ} (hab : a < b) (hd : 0 < d) {g : ℝ → 𝔼 → ℝ} {B K : ℝ} (hB : 0 ≤ B)
    (hK : 0 ≤ K) (hgB : ∀ s ∈ Icc a b, ∀ x ∈ closure Ω, |g s x| ≤ B)
    (hgK : IsWinHolder δ Ω g a b K) :
    MemParabolicHolder δ Ω (d * (b - a)) (fun P ↦ g (P.time / d + a) P.space / d) ∧
      parabolicHolderNorm δ Ω (d * (b - a)) (fun P ↦ g (P.time / d + a) P.space / d) ≤
        B / d + (K / d + K / d / d ^ (δ / 2)) := by
  have hT : 0 < d * (b - a) := mul_pos hd (sub_pos.2 hab)
  have hmem : ∀ t ∈ Icc (0 : ℝ) (d * (b - a)), t / d + a ∈ Icc a b := fun t ht ↦
    ⟨by have := div_nonneg ht.1 hd.le; linarith,
      by have : t / d ≤ b - a := by rw [div_le_iff₀ hd]; linarith [ht.2]
         linarith⟩
  have hsup : ∀ x ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) (d * (b - a)),
      |(fun P : ParabolicSpaceTime 𝔼 ↦ g (P.time / d + a) P.space / d) (ofCoords x t)| ≤
        B / d := by
    intro x hx t ht
    simp only [time_ofCoords, space_ofCoords, abs_div, abs_of_pos hd]
    exact div_le_div_of_nonneg_right (hgB _ (hmem t ht) x hx) hd.le
  have hsp : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) (d * (b - a)),
      |(fun P : ParabolicSpaceTime 𝔼 ↦ g (P.time / d + a) P.space / d) (ofCoords x t) -
        (fun P : ParabolicSpaceTime 𝔼 ↦ g (P.time / d + a) P.space / d) (ofCoords y t)| ≤
        K / d * ‖x - y‖ ^ δ := by
    intro x hx y hy t ht
    simp only [time_ofCoords, space_ofCoords]
    rw [← sub_div, abs_div, abs_of_pos hd, div_le_iff₀ hd]
    have := hgK _ (hmem t ht) _ (hmem t ht) x hx y hy
    rw [sub_self, abs_zero, Real.zero_rpow (by positivity), add_zero] at this
    calc _ ≤ K * ‖x - y‖ ^ δ := this
      _ = K / d * ‖x - y‖ ^ δ * d := by field_simp
  have htm : ∀ x ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) (d * (b - a)), ∀ s ∈ Icc (0 : ℝ) (d * (b - a)),
      |(fun P : ParabolicSpaceTime 𝔼 ↦ g (P.time / d + a) P.space / d) (ofCoords x t) -
        (fun P : ParabolicSpaceTime 𝔼 ↦ g (P.time / d + a) P.space / d) (ofCoords x s)| ≤
        K / d / d ^ (δ / 2) * |t - s| ^ (δ / 2) := by
    intro x hx t ht s hs
    simp only [time_ofCoords, space_ofCoords]
    rw [← sub_div, abs_div, abs_of_pos hd, div_le_iff₀ hd]
    have := hgK _ (hmem t ht) _ (hmem s hs) x hx x hx
    rw [sub_self, norm_zero, Real.zero_rpow hδ0.ne', zero_add,
      add_sub_add_right_eq_sub, ← sub_div, abs_div, abs_of_pos hd,
      Real.div_rpow (abs_nonneg _) hd.le] at this
    have hdp : 0 < d ^ (δ / 2) := by positivity
    calc _ ≤ K * (|t - s| ^ (δ / 2) / d ^ (δ / 2)) := this
      _ = K / d / d ^ (δ / 2) * |t - s| ^ (δ / 2) * d := by field_simp
  exact ⟨memParabolicHolder_of_spatial_and_time_rpow hδ0 hδ1 hT (by positivity) (by positivity)
      (by positivity) hsup hsp htm,
    parabolicHolderNorm_le_of_spatial_and_time_rpow hδ0 hT (by positivity) (by positivity)
      (by positivity) hsup hsp htm⟩

variable {hn : 0 < n} {α : ℝ≥0} {Ω : Set 𝔼} {N : ℕ} {m : 𝔼 → ℝ} {d : Fin N → ℝ}
  {u₀ : Fin N → 𝔼 → ℝ} {u : Fin N → ℝ → 𝔼 → ℝ}

/-- **Quantitative window representation** (constant fixed before the window). -/
theorem exists_rep_bound (hIS : Dockery.Internal.N1D.InteriorSmoothing n) (hα₀ : 0 < α)
    (hα₁ : α < 1) (hΩ : IsC2AlphaDomain hn Ω α) (hd : ∀ i, 0 < d i)
    (hu : Dockery.IsClassicalSolution Ω m d u₀ u) (i : Fin N) {δ : ℝ} (hδ0 : 0 < δ)
    (hδα : δ ≤ α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a > (0 : ℝ), ∀ B Bf Kf : ℝ, 0 ≤ B → 0 ≤ Bf → 0 ≤ Kf →
      (∀ x ∈ closure Ω, |u i a x| ≤ B) →
      (∀ s ∈ Icc a (a + 3 / 2), ∀ x ∈ closure Ω,
        |(m x - ∑ j, u j s x) * u i s x| ≤ Bf) →
      IsWinHolder δ Ω (fun s x ↦ (m x - ∑ j, u j s x) * u i s x) a (a + 3 / 2) Kf →
      ∃ V : ParabolicSpaceTime 𝔼 → ℝ, MemParabolicC21Holder δ Ω (d i) V ∧
        (∀ s ∈ Icc (a + 1 / 2) (a + 3 / 2), ∀ y ∈ closure Ω,
          u i s y = V (ofCoords y (d i * (s - (a + 1 / 2))))) ∧
        parabolicC21HolderNorm δ Ω (d i) V ≤ C * (B + Bf + Kf) := by
  set δi := d i with hδi_def
  have hδi : 0 < δi := hd i
  have hδ1 : δ < 1 := hδα.trans_lt (by exact_mod_cast hα₁)
  have hT : 0 < δi * (3 / 2) := by positivity
  have hcoef : IsHolderRegularParabolicCoeffs δ Ω (δi * (3 / 2)) (fun _ ↦ 0) (fun _ ↦ 0) :=
    isHolderRegularParabolicCoeffs_iff.2
      ⟨fun _ ↦ MemParabolicHolder.of_contDiff hδ0 hδ1 hT hΩ.isBounded (by exact contDiff_const),
        MemParabolicHolder.of_contDiff hδ0 hδ1 hT hΩ.isBounded (by exact contDiff_const)⟩
  obtain ⟨Cint, hCint0, hsm⟩ :=
    hIS hα₀ hα₁ hΩ hT hδ0 hδα hcoef (K := 0) (fun _ _ _ _ ↦ by simp)
  set τ : ℝ := δi / 2 with hτ_def
  have hτ : τ ∈ Ioo 0 (δi * (3 / 2)) := ⟨by positivity, by rw [hτ_def]; linarith⟩
  have hdp : 0 < δi ^ (δ / 2) := by positivity
  set cd : ℝ := 1 / δi + 1 / δi + 1 / δi / δi ^ (δ / 2) with hcd
  have hcd0 : 0 ≤ cd := by positivity
  refine ⟨Cint τ * (1 + cd), mul_nonneg (hCint0 τ hτ) (by positivity),
    fun a ha B Bf Kf hB hBf hKf hu0 hfB hfK ↦ ?_⟩
  set z : ℝ → 𝔼 → ℝ := fun τ x ↦ u i (τ / δi + a) x with hz_def
  have hz : IsNeumannSlab 0 (δi * (3 / 2)) Ω z := by
    have h2 := IsNeumannSlab.rescale hδi (Dockery.Internal.A2.IsNeumannSlab.shift (c := a)
      (IsNeumannSlab.of_isClassicalSolution hu i (a := a) (b := a + 3 / 2) ha.le))
    have e1 : δi * (a - a) = 0 := by ring
    have e2 : δi * (a + 3 / 2 - a) = δi * (3 / 2) := by ring
    rw [e1, e2] at h2
    exact h2
  obtain ⟨hFm, hFn⟩ := parabolicHolderNorm_rescaled_le hδ0 hδ1
    (show a < a + 3 / 2 by linarith) hδi hBf hKf hfB hfK
  have e3 : δi * (a + 3 / 2 - a) = δi * (3 / 2) := by ring
  rw [e3] at hFm hFn
  have heq : ∀ t ∈ Ioo 0 (δi * (3 / 2)), ∀ x ∈ Ω, deriv (fun s ↦ z s x) t =
      Δ (z t) x - (fun _ ↦ (0 : ℝ)) (ofCoords x t) * z t x +
        (fun P : ParabolicSpaceTime 𝔼 ↦ (fun s x ↦ (m x - ∑ j, u j s x) * u i s x)
          (P.time / δi + a) P.space / δi) (ofCoords x t) := by
    intro t ht x hx
    have hs : t / δi + a > 0 := by have := div_pos ht.1 hδi; linarith
    have hud := ((hu i).2.2.1.1 _ hs x hx).hasDerivAt
    have hlin : HasDerivAt (fun r : ℝ ↦ r / δi + a) (1 / δi) t :=
      ((hasDerivAt_id t).div_const δi).add_const a
    have hcomp := hud.comp t hlin
    have hcomp' : HasDerivAt (fun s ↦ z s x)
        (deriv (fun s ↦ u i s x) (t / δi + a) * (1 / δi)) t := hcomp
    rw [hcomp'.deriv, (hu i).2.2.2.2 _ hs x hx]
    simp only [time_ofCoords, space_ofCoords, zero_mul, sub_zero, z]
    field_simp
    rfl
  have hz0 : ContinuousOn (z 0) (closure Ω) :=
    (hu i).1.comp (continuousOn_const.prodMk continuousOn_id)
      fun y hy ↦ ⟨mem_Ici.2 (by simp only [zero_div, zero_add]; exact ha.le), hy⟩
  obtain ⟨U, hUreg, hUbd, hzU⟩ := hsm _ z hFm hz heq hz0
  have e : δi * (3 / 2) - τ = δi := by rw [hτ_def]; ring
  refine ⟨fun P ↦ U (timeShift τ P), ?_, fun s hs y hy ↦ ?_, ?_⟩
  · have h := (memParabolicInteriorC21Holder_iff.mp hUreg).2.2.2 τ hτ
    rwa [e] at h
  · have h1 : u i s y = z (δi * (s - a)) y := by
      simp only [hz_def]
      congr 1
      field_simp
      ring
    rw [h1, hzU _ ⟨mul_nonneg hδi.le (by linarith [hs.1]),
      mul_le_mul_of_nonneg_left (by linarith [hs.2]) hδi.le⟩ y hy]
    change U _ = U (timeShift τ (ofCoords y (δi * (s - (a + 1 / 2)))))
    rw [timeShift_ofCoords]
    congr 2
    rw [hτ_def]
    ring
  · have hb := hUbd τ hτ
    rw [e] at hb
    have h0 : spatialC0Norm Ω (z 0) ≤ B :=
      spatialC0Norm_le hB fun x hx ↦ by simpa [z] using hu0 x hx
    have hsum : B + (Bf / δi + (Kf / δi + Kf / δi / δi ^ (δ / 2))) ≤
        (1 + cd) * (B + Bf + Kf) := by
      have hq : 0 ≤ 1 / δi / δi ^ (δ / 2) := by positivity
      have hcd1 : 1 / δi ≤ cd := by rw [hcd]; linarith [one_div_pos.2 hδi]
      have hcd2 : 1 / δi + 1 / δi / δi ^ (δ / 2) ≤ cd := by rw [hcd]; linarith [one_div_pos.2 hδi]
      have h1 : Bf / δi ≤ cd * Bf := by
        rw [show Bf / δi = 1 / δi * Bf by ring]
        exact mul_le_mul_of_nonneg_right hcd1 hBf
      have h2 : Kf / δi + Kf / δi / δi ^ (δ / 2) ≤ cd * Kf := by
        rw [show Kf / δi + Kf / δi / δi ^ (δ / 2) = (1 / δi + 1 / δi / δi ^ (δ / 2)) * Kf by ring]
        exact mul_le_mul_of_nonneg_right hcd2 hKf
      nlinarith
    calc parabolicC21HolderNorm δ Ω δi (fun P ↦ U (timeShift τ P))
        ≤ Cint τ * (spatialC0Norm Ω (z 0) + parabolicHolderNorm δ Ω (δi * (3 / 2))
          (fun P ↦ (fun s x ↦ (m x - ∑ j, u j s x) * u i s x) (P.time / δi + a) P.space / δi)) :=
        hb
      _ ≤ Cint τ * (B + (Bf / δi + (Kf / δi + Kf / δi / δi ^ (δ / 2)))) :=
        mul_le_mul_of_nonneg_left (add_le_add h0 hFn) (hCint0 τ hτ)
      _ ≤ Cint τ * ((1 + cd) * (B + Bf + Kf)) :=
        mul_le_mul_of_nonneg_left hsum (hCint0 τ hτ)
      _ = Cint τ * (1 + cd) * (B + Bf + Kf) := by ring

end Dockery.Internal.A3
