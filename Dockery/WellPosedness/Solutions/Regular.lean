/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.WellPosedness.Solutions.Window
public import Dockery.WellPosedness.Solutions.HessianContinuity
public import Dockery.WellPosedness.Neumann.PaperLibBridge
import PaperLib.Analysis.ParabolicEllipticSchauder.HolderHierarchy
import PaperLib.Analysis.ParabolicEllipticSchauder.TimeShift

/-!
# Classical regularity up to `∂Ω` at positive times, locally in time

For a classical solution `u` of (1.1) (`n ≥ 2`) and `t₁ > 0` there are `ε > 0` and functions
`G`, `H`, continuous on `(t₁ − ε, t₁ + ε) × Ω̄`, with `G = ∂ₜuᵢ` and `H = D²_x uᵢ` on
`(t₁ − ε, t₁ + ε) × Ω` (`exists_local_regular`).

Proof (the nonlinearity as a source, author's route of 2026-12-18): on the window
`[a, b] = [t₁/2, t₁ + 1]` the source `fᵢ = (m − S) uᵢ` is parabolic `α`-Hölder
(`Dockery.Internal.A2.isOmegaHolder_source`). After the change of time `τ = dᵢ (t − a)`,
`z(τ) = uᵢ(a + τ/dᵢ)` solves `∂_τ z = Δz + fᵢ/dᵢ` with Neumann data, so it coincides with
PaperLib's interior-regular solution (`Dockery.Internal.Bridge.exists_paperLib_interior_regular`,
`TauCeti.PDE.parabolic_neumann_interior_smoothing`), which is `C^{2+α,1+α/2}` on `Ω̄ × [τ₀, T]`;
the time derivative and the second partials of that solution are continuous up to `∂Ω`.

## References

* O. A. Ladyženskaja, V. A. Solonnikov and N. N. Ural'ceva, *Linear and Quasi-linear Equations of
  Parabolic Type*, AMS, 1968, Ch. IV, §10.
* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §1, (H) (global classical solutions of (1.1);
  classical regularity at positive times).
-/

public section

namespace Dockery.Internal.A2

open Set Filter Topology TauCeti TauCeti.PDE TauCeti.ParabolicSpaceTime Dockery.Internal.Bridge
open scoped NNReal Laplacian

variable {n : ℕ}

/-- `𝔼` is `EuclideanSpace ℝ (Fin n)` for the ambient `n`. -/
local macro "𝔼" : term => `(EuclideanSpace ℝ (Fin $(Lean.mkIdent `n)))

/-- Time translation preserves the class. -/
theorem IsNeumannSlab.shift {a b c : ℝ} {Ω : Set 𝔼} {z : ℝ → 𝔼 → ℝ}
    (hz : IsNeumannSlab a b Ω z) : IsNeumannSlab (a - c) (b - c) Ω (fun τ x ↦ z (τ + c) x) := by
  have hI : ∀ τ ∈ Ioo (a - c) (b - c), τ + c ∈ Ioo a b := fun τ hτ ↦
    ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  refine ⟨?_, fun τ hτ x hx ↦ ?_, fun τ hτ ↦ hz.2.2.1 _ (hI τ hτ),
    fun τ hτ ↦ hz.2.2.2 _ (hI τ hτ)⟩
  · exact hz.1.comp (f := fun q : ℝ × 𝔼 ↦ (q.1 + c, q.2))
      ((continuous_fst.add continuous_const).prodMk continuous_snd).continuousOn
      fun q hq ↦ ⟨⟨show a ≤ q.1 + c by linarith [hq.1.1],
        show q.1 + c ≤ b by linarith [hq.1.2]⟩, hq.2⟩
  · exact ((hz.2.1 _ (hI τ hτ) x hx).hasDerivAt.comp_add_const τ c).differentiableAt

/-- The rescaled source `P ↦ g(P.time / d + a, P.space) / d` is parabolic Hölder. -/
theorem memParabolicHolder_rescaled {Ω : Set 𝔼} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {a b d : ℝ} (hab : a < b) (hd : 0 < d) {g : ℝ × 𝔼 → ℝ}
    (hg : IsOmegaHolder α (Icc a b ×ˢ closure Ω) g) :
    MemParabolicHolder α Ω (d * (b - a)) (fun P ↦ g (P.time / d + a, P.space) / d) := by
  obtain ⟨⟨B, hB⟩, K, hK0, hK⟩ := hg
  have hmem : ∀ t ∈ Icc (0 : ℝ) (d * (b - a)), ∀ x ∈ closure Ω,
      (t / d + a, x) ∈ Icc a b ×ˢ closure Ω := fun t ht x hx ↦
    ⟨⟨by have := div_nonneg ht.1 hd.le; linarith,
      by have : t / d ≤ b - a := by rw [div_le_iff₀ hd]; linarith [ht.2]
         linarith⟩, hx⟩
  have hα2 : α / 2 ≠ 0 := by positivity
  refine memParabolicHolder_of_spatial_and_time_rpow (B_sup := max B 0 / d) (B_sp := K / d)
    (B_tm := K / d / d ^ (α / 2)) hα0 hα1 (by nlinarith) (by positivity) (by positivity)
    (by positivity) (fun x hx t ht ↦ ?_) (fun x hx y hy t ht ↦ ?_) (fun x hx t ht s hs ↦ ?_)
  · simp only [time_ofCoords, space_ofCoords, abs_div, abs_of_pos hd]
    exact div_le_div_of_nonneg_right ((hB _ (hmem t ht x hx)).trans (le_max_left _ _)) hd.le
  · simp only [time_ofCoords, space_ofCoords]
    rw [← sub_div, abs_div, abs_of_pos hd, div_le_iff₀ hd]
    have := hK _ (hmem t ht x hx) _ (hmem t ht y hy)
    simp only [omega, sub_self, abs_zero, Real.zero_rpow hα2, add_zero] at this
    calc _ ≤ K * ‖x - y‖ ^ α := this
      _ = K / d * ‖x - y‖ ^ α * d := by field_simp
  · simp only [time_ofCoords, space_ofCoords]
    rw [← sub_div, abs_div, abs_of_pos hd, div_le_iff₀ hd]
    have := hK _ (hmem t ht x hx) _ (hmem s hs x hx)
    simp only [omega, sub_self, norm_zero, Real.zero_rpow hα0.ne', zero_add,
      add_sub_add_right_eq_sub, ← sub_div, abs_div, abs_of_pos hd,
      Real.div_rpow (abs_nonneg _) hd.le] at this
    calc _ ≤ K * (|t - s| ^ (α / 2) / d ^ (α / 2)) := this
      _ = K / d / d ^ (α / 2) * |t - s| ^ (α / 2) * d := by
        have : 0 < d ^ (α / 2) := by positivity
        field_simp

variable {hn : 0 < n} {α : ℝ≥0} {Ω : Set 𝔼} {N : ℕ} {m : 𝔼 → ℝ} {d : Fin N → ℝ}
  {u₀ : Fin N → 𝔼 → ℝ} {u : Fin N → ℝ → 𝔼 → ℝ}

/-- **Representation on a window** (`n ≥ 2`): for `0 < a < b`, `δ = dᵢ` and
`τ₀ ∈ (0, δ (b − a))`, `uᵢ(s, y) = V(y, δ (s − a) − τ₀)` on `[a, b] × Ω̄` for a `V` in PaperLib's
`C^{2+α,1+α/2}(Ω̄ × [0, δ (b − a) − τ₀])`. -/
theorem exists_window_rep (hn2 : 2 ≤ n) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hΩ : IsC2AlphaDomain hn Ω α) (hm : ∃ K : ℝ≥0, HolderOnWith K α m (closure Ω))
    (hd : ∀ i, 0 < d i) (hu₀c : ∀ i, ContinuousOn (u₀ i) (closure Ω))
    (hu₀ : ∀ i, ∀ x ∈ closure Ω, 0 ≤ u₀ i x) (hu : Dockery.IsClassicalSolution Ω m d u₀ u)
    (i : Fin N) {a b τ₀ : ℝ} (ha : 0 < a) (hab : a < b) (hτ₀ : τ₀ ∈ Ioo 0 (d i * (b - a))) :
    ∃ V : ParabolicSpaceTime 𝔼 → ℝ, MemParabolicC21Holder (α : ℝ) Ω (d i * (b - a) - τ₀) V ∧
      ∀ s ∈ Icc a b, ∀ y ∈ closure Ω, u i s y = V (ofCoords y (d i * (s - a) - τ₀)) := by
  set δ := d i with hδ_def
  have hδ : 0 < δ := hd i
  set T := δ * (b - a) with hT_def
  have hT : 0 < T := mul_pos hδ (sub_pos.2 hab)
  have hα0r : (0 : ℝ) < α := by exact_mod_cast hα₀
  have hα1r : (α : ℝ) < 1 := by exact_mod_cast hα₁
  have hg := isOmegaHolder_source hn2 hα₀ hα₁ hΩ hm hd hu₀c hu₀ hu (b := b) ha i
  have hF := memParabolicHolder_rescaled hα0r hα1r hab hδ hg
  set z : ℝ → 𝔼 → ℝ := fun τ x ↦ u i (τ / δ + a) x with hz_def
  have hz : IsNeumannSlab 0 T Ω z := by
    have h2 := IsNeumannSlab.rescale hδ (IsNeumannSlab.shift (c := a)
      (IsNeumannSlab.of_isClassicalSolution hu i (a := a) (b := b) ha.le))
    have e : δ * (a - a) = 0 := by ring
    rw [e] at h2
    exact h2
  have heq : ∀ τ ∈ Ioo 0 T, ∀ x ∈ Ω, deriv (fun s ↦ z s x) τ =
      Δ (z τ) x - (fun _ ↦ (0 : ℝ)) (ofCoords x τ) * z τ x +
        (fun P : ParabolicSpaceTime 𝔼 ↦
          (fun p : ℝ × 𝔼 ↦ (m p.2 - ∑ j, u j p.1 p.2) * u i p.1 p.2)
            (P.time / δ + a, P.space) / δ) (ofCoords x τ) := by
    intro τ hτ x hx
    have hs : τ / δ + a > 0 := by have := div_pos hτ.1 hδ; linarith
    have hud := ((hu i).2.2.1.1 _ hs x hx).hasDerivAt
    have hlin : HasDerivAt (fun r : ℝ ↦ r / δ + a) (1 / δ) τ :=
      ((hasDerivAt_id τ).div_const δ).add_const a
    have hcomp := hud.comp τ hlin
    have hcomp' : HasDerivAt (fun s ↦ z s x)
        (deriv (fun s ↦ u i s x) (τ / δ + a) * (1 / δ)) τ := hcomp
    rw [hcomp'.deriv, (hu i).2.2.2.2 _ hs x hx]
    simp only [time_ofCoords, space_ofCoords, zero_mul, sub_zero, z]
    field_simp
    rfl
  have hz0 : ContinuousOn (z 0) (closure Ω) :=
    (hu i).1.comp (continuousOn_const.prodMk continuousOn_id)
      fun y hy ↦ ⟨mem_Ici.2 (by simp only [zero_div, zero_add]; exact ha.le), hy⟩
  have hcoef : IsHolderRegularParabolicCoeffs (α : ℝ) Ω T (fun _ ↦ 0) (fun _ ↦ 0) :=
    isHolderRegularParabolicCoeffs_iff.2
      ⟨fun _ ↦ MemParabolicHolder.of_contDiff hα0r hα1r hT hΩ.isBounded (by exact contDiff_const),
        MemParabolicHolder.of_contDiff hα0r hα1r hT hΩ.isBounded (by exact contDiff_const)⟩
  obtain ⟨-, -, U, hUreg, -, -, hzU⟩ := exists_paperLib_interior_regular hn2 hα₀ hα₁ hΩ hT hα0r
    le_rfl hcoef hF (K := 0) (fun _ _ _ _ ↦ by simp) hz heq hz0
  refine ⟨fun P ↦ U (timeShift τ₀ P), (memParabolicInteriorC21Holder_iff.mp hUreg).2.2.2 τ₀ hτ₀,
    fun s hs y hy ↦ ?_⟩
  have h1 : u i s y = z (δ * (s - a)) y := by
    simp only [hz_def]
    congr 1
    field_simp
    ring
  rw [h1, hzU _ ⟨mul_nonneg hδ.le (by linarith [hs.1]),
    mul_le_mul_of_nonneg_left (by linarith [hs.2]) hδ.le⟩ y hy]
  change U _ = U (timeShift τ₀ (ofCoords y (δ * (s - a) - τ₀)))
  rw [timeShift_ofCoords, sub_add_cancel]

/-- **Local classical regularity up to the boundary** (`n ≥ 2`): near every `t₁ > 0`, `∂ₜuᵢ`
and `D²_x uᵢ` have continuous extensions to `Ω̄`. -/
theorem exists_local_regular (hn2 : 2 ≤ n) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hΩ : IsC2AlphaDomain hn Ω α) (hm : ∃ K : ℝ≥0, HolderOnWith K α m (closure Ω))
    (hd : ∀ i, 0 < d i) (hu₀c : ∀ i, ContinuousOn (u₀ i) (closure Ω))
    (hu₀ : ∀ i, ∀ x ∈ closure Ω, 0 ≤ u₀ i x) (hu : Dockery.IsClassicalSolution Ω m d u₀ u)
    (i : Fin N) {t₁ : ℝ} (ht₁ : 0 < t₁) :
    ∃ ε > 0, ε < t₁ ∧ ∃ (G : ℝ → 𝔼 → ℝ)
      (H : ℝ → 𝔼 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ 𝔼) ℝ),
      ContinuousOn (fun q : ℝ × 𝔼 ↦ G q.1 q.2) (Ioo (t₁ - ε) (t₁ + ε) ×ˢ closure Ω) ∧
      ContinuousOn (fun q : ℝ × 𝔼 ↦ H q.1 q.2) (Ioo (t₁ - ε) (t₁ + ε) ×ˢ closure Ω) ∧
      ∀ t ∈ Ioo (t₁ - ε) (t₁ + ε), ∀ x ∈ Ω,
        G t x = deriv (fun s ↦ u i s x) t ∧ H t x = iteratedFDeriv ℝ 2 (u i t) x := by
  set a := t₁ / 2 with ha_def
  set b := t₁ + 1 with hb_def
  set δ := d i with hδ_def
  have hδ : 0 < δ := hd i
  have ha : 0 < a := by positivity
  have hab : a < b := by rw [ha_def, hb_def]; linarith
  set τ₀ := δ * (t₁ / 4) with hτ₀_def
  have hτ₀ : τ₀ ∈ Ioo 0 (δ * (b - a)) := ⟨by positivity, by
    rw [hτ₀_def]; exact mul_lt_mul_of_pos_left (by rw [ha_def, hb_def]; linarith) hδ⟩
  obtain ⟨V, hV, hrep⟩ := exists_window_rep hn2 hα₀ hα₁ hΩ hm hd hu₀c hu₀ hu i ha hab hτ₀
  obtain ⟨-, -, hTτ, hslice, hdiffV, -, -, hpartc, htdc, -⟩ := memParabolicC21Holder_iff.mp hV
  set ε := min (t₁ / 4) (1 / 2) with hε_def
  have hε : 0 < ε := lt_min (by positivity) (by norm_num)
  have hε4 : ε ≤ t₁ / 4 := min_le_left _ _
  have hε2 : ε ≤ 1 / 2 := min_le_right _ _
  set σ : ℝ → ℝ := fun t ↦ δ * (t - a) - τ₀ with hσ_def
  have hσc : Continuous σ := by fun_prop
  have hσI : ∀ t ∈ Ioo (t₁ - ε) (t₁ + ε), σ t ∈ Ioo 0 (δ * (b - a) - τ₀) := fun t ht ↦ by
    constructor
    · simp only [hσ_def, hτ₀_def, ha_def]
      have : t₁ / 4 < t - t₁ / 2 := by linarith [ht.1]
      nlinarith
    · simp only [hσ_def, hb_def, hτ₀_def, ha_def]
      have : t < t₁ + 1 := by linarith [ht.2]
      nlinarith
  have hwin : ∀ t ∈ Ioo (t₁ - ε) (t₁ + ε), t ∈ Ioo a b := fun t ht ↦
    ⟨by rw [ha_def]; linarith [ht.1], by rw [hb_def]; linarith [ht.2]⟩
  have hmaps : MapsTo (fun q : ℝ × 𝔼 ↦ ofCoords q.2 (σ q.1))
      (Ioo (t₁ - ε) (t₁ + ε) ×ˢ closure Ω)
      (closure (parabolicCylinder Ω (δ * (b - a) - τ₀))) :=
    fun q hq ↦ (mem_closure_parabolicCylinder_iff hTτ).2
      ⟨by rw [space_ofCoords]; exact hq.2,
        by rw [time_ofCoords]; exact Ioo_subset_Icc_self (hσI q.1 hq.1)⟩
  have hcont : Continuous (fun q : ℝ × 𝔼 ↦ ofCoords q.2 (σ q.1)) :=
    continuous_ofCoords.comp (continuous_snd.prodMk (hσc.comp continuous_fst))
  refine ⟨ε, hε, by linarith, fun t x ↦ δ * parabolicTimeDeriv V (ofCoords x (σ t)),
    fun t x ↦ iteratedFDeriv ℝ 2 (fun y ↦ V (ofCoords y (σ t))) x, ?_, ?_, ?_⟩
  · exact continuousOn_const.mul (htdc.comp hcont.continuousOn hmaps)
  · have hpart : ∀ j k : Fin n, ContinuousOn (fun q : ℝ × 𝔼 ↦
        fderiv ℝ (fderiv ℝ (fun y ↦ V (ofCoords y (σ q.1)))) q.2 (EuclideanSpace.single j 1)
          (EuclideanSpace.single k 1)) (Ioo (t₁ - ε) (t₁ + ε) ×ˢ closure Ω) := fun j k ↦ by
      refine ((hpartc j k).comp hcont.continuousOn hmaps).congr fun q hq ↦ ?_
      have hσq := hσI q.1 hq.1
      simp only [Function.comp_apply]
      rw [fderiv_fderiv_apply_eq_spatialSecondPartial (hslice _ (Ioo_subset_Icc_self hσq)),
        parabolicSpatialSecondPartial_apply, space_ofCoords, time_ofCoords]
    have hH := continuousOn_iteratedFDeriv_two (X := ℝ × 𝔼)
      (w := fun q y ↦ V (ofCoords y (σ q.1))) (φ := fun q ↦ q.2) hpart
    beta_reduce at hH
    exact hH
  · intro t ht x hx
    have htw := hwin t ht
    have hσt := hσI t ht
    constructor
    · have hev : (fun s ↦ u i s x) =ᶠ[𝓝 t] (fun s ↦ V (ofCoords x (σ s))) := by
        filter_upwards [Ioo_mem_nhds htw.1 htw.2] with s hs
        exact hrep s (Ioo_subset_Icc_self hs) x (subset_closure hx)
      have hgd : DifferentiableAt ℝ (fun r ↦ V (ofCoords x r)) (σ t) :=
        hdiffV x (subset_closure hx) (σ t) ⟨hσt.1, hσt.2.le⟩
      have hσd : HasDerivAt σ (δ * 1) t :=
        (((hasDerivAt_id t).sub_const a).const_mul δ).sub_const τ₀
      have hc : HasDerivAt (fun s ↦ V (ofCoords x (σ s)))
          (deriv (fun r ↦ V (ofCoords x r)) (σ t) * (δ * 1)) t := hgd.hasDerivAt.comp t hσd
      rw [hev.deriv_eq, hc.deriv]
      simp only [parabolicTimeDeriv_apply, space_ofCoords, time_ofCoords]
      ring
    · have hev : u i t =ᶠ[𝓝 x] (fun y ↦ V (ofCoords y (σ t))) := by
        filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy
        exact hrep t (Ioo_subset_Icc_self htw) y (subset_closure hy)
      exact ((hev.iteratedFDeriv ℝ 2).eq_of_nhds).symm

end Dockery.Internal.A2
