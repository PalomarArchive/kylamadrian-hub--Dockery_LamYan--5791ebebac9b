/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.WellPosedness.Compactness.Absorb
public import Dockery.WellPosedness.Compactness.Interp
public import Dockery.WellPosedness.Solutions.ConsumedAllDims
public import Dockery.WellPosedness.OneDimension.Annulus.Smoothing
import PaperLib.Analysis.ParabolicEllipticSchauder.HolderHierarchy

/-!
# Uniform window bounds by absorption, every `n ≥ 1`

Mirrors of the `n ≥ 2` absorption lemmas of `Dockery.Internal.A3` (file
`Dockery.WellPosedness.Compactness.Absorb`), obtained by a mechanical rewrite; the only changes are
the three tools, now available for every `n ≥ 1`:

* time-Hölder window constants: `Dockery.Internal.A2All.exists_time_holder_window_all`
  (for `Dockery.Internal.A2.exists_time_holder_window`);
* interior smoothing with the constant fixed first: `Dockery.Internal.ANN.interiorSmoothing_all'`
  (annulus lift; for `Dockery.Internal.N1D.interiorSmoothing_of_two_le`);
* interpolation: `Dockery.Internal.A3All.exists_interp_all` (for PaperLib's inequality on
  `Dockery.Internal.Bridge.neumannBundle`).

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §1, (1.1); §2.1, proof of Proposition 2.1
  (compactness of time translates).
* O. A. Ladyženskaja, V. A. Solonnikov and N. N. Ural'ceva, *Linear and Quasi-linear Equations of
  Parabolic Type*, AMS, 1968, Ch. IV, §10.
-/

public section

namespace Dockery.Internal.A3All

open Set Filter Topology TauCeti TauCeti.PDE TauCeti.ParabolicSpaceTime Dockery.Internal.Bridge
open Dockery.Internal.A3
open scoped NNReal

variable {n : ℕ}

/-- `𝔼` is `EuclideanSpace ℝ (Fin n)` for the ambient `n`. -/
local macro "𝔼" : term => `(EuclideanSpace ℝ (Fin $(Lean.mkIdent `n)))

variable {hn : 0 < n} {α : ℝ≥0} {Ω : Set 𝔼} {N : ℕ} {m : 𝔼 → ℝ} {d : Fin N → ℝ}
  {u₀ : Fin N → 𝔼 → ℝ} {u : Fin N → ℝ → 𝔼 → ℝ}

/-- **Qualitative window constants** (every `n ≥ 1`). -/
theorem exists_qual_all (hα₀ : 0 < α) (hα₁ : α < 1) (hΩ : IsC2AlphaDomain hn Ω α)
    (hm : ∃ K : ℝ≥0, HolderOnWith K α m (closure Ω)) (hd : ∀ i, 0 < d i)
    (hu₀c : ∀ i, ContinuousOn (u₀ i) (closure Ω)) (hu₀ : ∀ i, ∀ x ∈ closure Ω, 0 ≤ u₀ i x)
    (hu : Dockery.IsClassicalSolution Ω m d u₀ u) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {a b : ℝ} (ha : 0 < a) : ∃ Q, 0 ≤ Q ∧ ∀ j, IsWinHolder δ Ω (u j) a b Q := by
  obtain ⟨L, hL0, hL⟩ := Dockery.Internal.A2.exists_lipschitz_window hΩ hu (b := b) ha
  obtain ⟨K, hK0, hK⟩ := Dockery.Internal.A2All.exists_time_holder_window_all hα₀ hα₁ hΩ hm hd
    hu₀c hu₀ hu (b := b) ha
  obtain ⟨R, hR⟩ := hΩ.isBounded.closure.exists_norm_le
  obtain ⟨Mw, -, hMw⟩ := Dockery.Internal.A2.exists_abs_le_window hΩ hu b
  have hω : ∀ j, Dockery.Internal.A2.IsOmegaHolder δ (Icc a b ×ˢ closure Ω)
      (fun p ↦ u j p.1 p.2) := by
    intro j
    refine Dockery.Internal.A2.IsOmegaHolder.of_lip_sqrt hδ0 hδ1 (B := Mw) (D := 2 * R)
      (T := b - a) hL0 hK0 (g := fun p ↦ u j p.1 p.2) ?_ (fun p hp q hq ↦ ?_)
      (fun p hp q hq ↦ ?_) (fun p hp q hq ↦ ?_)
    · exact fun p hp ↦ hMw j p.1 ⟨ha.le.trans hp.1.1, hp.1.2⟩ p.2 hp.2
    · have := norm_sub_le p.2 q.2
      have := hR p.2 hp.2; have := hR q.2 hq.2
      linarith
    · rw [abs_le]; constructor <;> linarith [hp.1.1, hp.1.2, hq.1.1, hq.1.2]
    · have e : u j p.1 p.2 - u j q.1 q.2 =
          (u j p.1 p.2 - u j p.1 q.2) + (u j p.1 q.2 - u j q.1 q.2) := by ring
      rw [e]
      exact (abs_add_le _ _).trans (add_le_add (hL j p.1 hp.1 p.2 hp.2 q.2 hq.2)
        (hK j q.1 hq.1 p.1 hp.1 q.2 hq.2))
  choose Kj hKj0 hKj using fun j ↦ (hω j).2
  refine ⟨∑ j, Kj j, Finset.sum_nonneg fun j _ ↦ hKj0 j, fun j s hs s' hs' x hx y hy ↦ ?_⟩
  have := hKj j (s, x) ⟨hs, hx⟩ (s', y) ⟨hs', hy⟩
  simp only [Dockery.Internal.A2.omega] at this
  refine this.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact Finset.single_le_sum (f := Kj) (fun j _ ↦ hKj0 j) (Finset.mem_univ j)


/-- **One absorption step** (every `n ≥ 1`). -/
theorem exists_step_all (hα₀ : 0 < α) (hα₁ : α < 1) (hΩ : IsC2AlphaDomain hn Ω α)
    (hm : ∃ K : ℝ≥0, HolderOnWith K α m (closure Ω)) (hd : ∀ i, 0 < d i)
    (hu : Dockery.IsClassicalSolution Ω m d u₀ u) {δ : ℝ} (hδ0 : 0 < δ) (hδα : δ ≤ α)
    (hδh : δ < 1 / 2) {M : ℝ} (hM0 : 0 ≤ M)
    (huM : ∀ j, ∀ t ≥ (0 : ℝ), ∀ x ∈ closure Ω, |u j t x| ≤ M) :
    ∃ E, 0 ≤ E ∧ ∀ a > (0 : ℝ), ∀ H₁ H₂, 0 ≤ H₁ → 0 ≤ H₂ →
      (∀ j, IsWinHolder δ Ω (u j) a (a + 1) H₁) →
      (∀ j, IsWinHolder δ Ω (u j) (a + 1 / 2) (a + 3 / 2) H₂) →
      ∀ j, IsWinHolder δ Ω (u j) (a + 1 / 2) (a + 3 / 2) ((H₁ + H₂) / 4 + E) := by
  obtain ⟨Z₀, Z₁, hZ₀, hZ₁, hrep⟩ := exists_rep_affine
    (Dockery.Internal.ANN.interiorSmoothing_all' n) hα₀ hα₁ hΩ hm hd hu hδ0 hδα hM0 huM
  obtain ⟨CI, hCI1, hinterp⟩ := exists_interp_all hα₀ hα₁ hΩ hδ0 hδh
  set cs : ℝ := ∑ i, max 1 (d i ^ (δ / 2))
  have hcs : ∀ i, max 1 (d i ^ (δ / 2)) ≤ cs := fun i ↦
    Finset.single_le_sum (f := fun i ↦ max 1 (d i ^ (δ / 2)))
      (fun i _ ↦ zero_le_one.trans (le_max_left _ _)) (Finset.mem_univ i)
  have hcs0 : 0 ≤ cs := Finset.sum_nonneg fun i _ ↦ zero_le_one.trans (le_max_left _ _)
  set ε : ℝ := min 1 (1 / (4 * (cs * Z₁ + 1)))
  have hε0 : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεZ : cs * Z₁ * ε ≤ 1 / 4 := by
    have h1 : ε ≤ 1 / (4 * (cs * Z₁ + 1)) := min_le_right _ _
    have h2 : cs * Z₁ * ε ≤ cs * Z₁ * (1 / (4 * (cs * Z₁ + 1))) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : cs * Z₁ * (1 / (4 * (cs * Z₁ + 1))) ≤ 1 / 4 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  set E : ℝ := M + cs * (ε * Z₀ + CI * ε⁻¹ * M)
  refine ⟨E, by positivity, fun a ha H₁ H₂ hH₁ hH₂ h1 h2 i ↦ ?_⟩
  have huMw : ∀ j, ∀ s ∈ Icc a (a + 3 / 2), ∀ x ∈ closure Ω, |u j s x| ≤ M := fun j s hs x hx ↦
    huM j s (ha.le.trans hs.1) x hx
  have hglue : ∀ j, IsWinHolder δ Ω (u j) a (a + 3 / 2) (H₁ + H₂ + 4 * M) := fun j ↦
    IsWinHolder.glue hδ0 (by linarith) hM0 hH₁ hH₂ (huMw j) (h1 j) (h2 j)
  obtain ⟨V, hV, hVr, hVn⟩ := hrep i a ha _ (by positivity) hglue
  have hdi := hd i
  have hVsup : ∀ p ∈ closure (parabolicCylinder Ω (d i)), |V p| ≤ M := by
    intro p hp
    rw [mem_closure_parabolicCylinder_iff hdi] at hp
    have ht1 : p.time / d i ≤ 1 := by rw [div_le_one hdi]; exact hp.2.2
    have ht0 : 0 ≤ p.time / d i := div_nonneg hp.2.1 hdi.le
    have hs : a + 1 / 2 + p.time / d i ∈ Icc (a + 1 / 2) (a + 3 / 2) :=
      ⟨by linarith, by linarith⟩
    have h := hVr _ hs p.space hp.1
    have e : d i * (a + 1 / 2 + p.time / d i - (a + 1 / 2)) = p.time := by
      field_simp; ring
    rw [e, ofCoords_space_time] at h
    rw [← h]
    exact huM i _ (by linarith) p.space hp.1
  have hI := hinterp hdi hM0 hε0 hε1 hV hVsup
  set P := parabolicHolderNorm δ Ω (d i) V with hPdef
  have hP0 : 0 ≤ P := by rw [hPdef, parabolicHolderNorm_apply]; exact ENNReal.toReal_nonneg
  have hVH : ∀ p ∈ closure (parabolicCylinder Ω (d i)), ∀ q ∈ closure (parabolicCylinder Ω (d i)),
      |V p - V q| ≤ P * dist p q ^ δ := fun p hp q hq ↦
    abs_sub_le_parabolicHolderNorm hV.memParabolicHolder hp hq
  have hw := isWinHolder_of_rep (g := u i) (c := a + 1 / 2) hδ0 (by linarith) hdi hP0 hVH
    fun s hs y hy ↦ hVr s ⟨hs.1, by linarith [hs.2]⟩ y hy
  refine hw.mono ?_ le_rfl (by linarith)
  have hci1 : 1 ≤ max 1 (d i ^ (δ / 2)) := le_max_left _ _
  have hP : P ≤ ε * (Z₀ + Z₁ * (H₁ + H₂ + 4 * M)) + CI * ε⁻¹ * M := by
    have := mul_le_mul_of_nonneg_left hVn hε0.le
    linarith
  have hQ0 : 0 ≤ ε * (Z₀ + Z₁ * (H₁ + H₂ + 4 * M)) + CI * ε⁻¹ * M := by positivity
  calc P * max 1 (d i ^ (δ / 2))
      ≤ (ε * (Z₀ + Z₁ * (H₁ + H₂ + 4 * M)) + CI * ε⁻¹ * M) * cs :=
        mul_le_mul hP (hcs i) (zero_le_one.trans hci1) hQ0
    _ = cs * Z₁ * ε * (H₁ + H₂ + 4 * M) + cs * (ε * Z₀ + CI * ε⁻¹ * M) := by ring
    _ ≤ 1 / 4 * (H₁ + H₂ + 4 * M) + cs * (ε * Z₀ + CI * ε⁻¹ * M) := by
        gcongr
    _ = (H₁ + H₂) / 4 + E := by ring


/-- **Uniform window constants** (every `n ≥ 1`): one constant on every `[t, t + 1]`, `t ≥ 1/2`. -/
theorem exists_uniform_winHolder_all (hα₀ : 0 < α) (hα₁ : α < 1)
    (hΩ : IsC2AlphaDomain hn Ω α) (hm : ∃ K : ℝ≥0, HolderOnWith K α m (closure Ω))
    (hd : ∀ i, 0 < d i) (hu₀c : ∀ i, ContinuousOn (u₀ i) (closure Ω))
    (hu₀ : ∀ i, ∀ x ∈ closure Ω, 0 ≤ u₀ i x) (hu : Dockery.IsClassicalSolution Ω m d u₀ u)
    {δ : ℝ} (hδ0 : 0 < δ) (hδα : δ ≤ α) (hδh : δ < 1 / 2) {M : ℝ} (hM0 : 0 ≤ M)
    (huM : ∀ j, ∀ t ≥ (0 : ℝ), ∀ x ∈ closure Ω, |u j t x| ≤ M) :
    ∃ X, 0 ≤ X ∧ ∀ t ≥ (1 / 2 : ℝ), ∀ j, IsWinHolder δ Ω (u j) t (t + 1) X := by
  obtain ⟨E, hE0, hstep⟩ := exists_step_all hα₀ hα₁ hΩ hm hd hu hδ0 hδα hδh hM0 huM
  have hδ1 : δ ≤ 1 := by linarith
  obtain ⟨Q, hQ0, hQ⟩ := exists_qual_all hα₀ hα₁ hΩ hm hd hu₀c hu₀ hu hδ0 hδ1
    (a := 1 / 2) (b := 3) (by norm_num)
  set X := max Q (2 * E)
  have hX0 : 0 ≤ X := hQ0.trans (le_max_left _ _)
  have key : ∀ k : ℕ, ∀ b₀ ∈ Icc (1 / 2 : ℝ) 1, ∀ j,
      IsWinHolder δ Ω (u j) (b₀ + k / 2) (b₀ + k / 2 + 1) X := by
    intro k
    induction k with
    | zero =>
      intro b₀ hb j
      simp only [Nat.cast_zero, zero_div, add_zero]
      exact (hQ j).mono (le_max_left _ _) hb.1 (by linarith [hb.2])
    | succ k ih =>
      intro b₀ hb
      set a := b₀ + (k : ℝ) / 2 with ha_def
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have ha : 0 < a := by rw [ha_def]; linarith [hb.1]
      obtain ⟨Q', hQ'0, hQ'⟩ := exists_qual_all hα₀ hα₁ hΩ hm hd hu₀c hu₀ hu hδ0 hδ1
        (a := a + 1 / 2) (b := a + 3 / 2) (by linarith)
      have hfix := fixpoint_of_step
        (P := fun h ↦ ∀ j, IsWinHolder δ Ω (u j) (a + 1 / 2) (a + 3 / 2) h)
        (fun h h' hP hle j ↦ (hP j).mono hle le_rfl le_rfl)
        (fun c hc j ↦ IsWinHolder.of_forall_add fun η hη ↦ hc η hη j)
        (κ := X / 4 + E) (by positivity) hQ'0
        (fun h hh hP ↦ by
          have := hstep a ha X h hX0 hh (ih b₀ hb) hP
          exact fun j ↦ (this j).mono (le_of_eq (by ring)) le_rfl le_rfl) hQ'
      intro j
      have e1 : b₀ + ((k + 1 : ℕ) : ℝ) / 2 = a + 1 / 2 := by push_cast; rw [ha_def]; ring
      rw [e1]
      refine (hfix j).mono ?_ le_rfl (by linarith)
      have : 2 * E ≤ X := le_max_right _ _
      linarith
  refine ⟨X, hX0, fun t ht j ↦ ?_⟩
  set k := ⌊2 * t - 1⌋₊
  have hk1 : (k : ℝ) ≤ 2 * t - 1 := Nat.floor_le (by linarith)
  have hk2 : 2 * t - 1 < k + 1 := Nat.lt_floor_add_one _
  have h := key k (t - k / 2) ⟨by linarith, by linarith⟩ j
  have e : t - (k : ℝ) / 2 + k / 2 = t := by ring
  rwa [e] at h


/-- **Uniform representatives** (every `n ≥ 1`): one bound `Z` on every unit window `[t, t + 1]`,
`t ≥ 1`. -/
theorem exists_uniform_rep_all (hα₀ : 0 < α) (hα₁ : α < 1)
    (hΩ : IsC2AlphaDomain hn Ω α) (hm : ∃ K : ℝ≥0, HolderOnWith K α m (closure Ω))
    (hd : ∀ i, 0 < d i) (hu₀c : ∀ i, ContinuousOn (u₀ i) (closure Ω))
    (hu₀ : ∀ i, ∀ x ∈ closure Ω, 0 ≤ u₀ i x) (hu : Dockery.IsClassicalSolution Ω m d u₀ u)
    {δ : ℝ} (hδ0 : 0 < δ) (hδα : δ ≤ α) (hδh : δ < 1 / 2) :
    ∃ Z, ∀ i, ∀ t ≥ (1 : ℝ), ∃ V : ParabolicSpaceTime 𝔼 → ℝ,
      MemParabolicC21Holder δ Ω (d i) V ∧
      (∀ s ∈ Icc t (t + 1), ∀ y ∈ closure Ω, u i s y = V (ofCoords y (d i * (s - t)))) ∧
      parabolicC21HolderNorm δ Ω (d i) V ≤ Z := by
  obtain ⟨C, hC⟩ := Dockery.Internal.A2.exists_le_of_isClassicalSolution hα₀ hα₁ hΩ hm hd hu₀c
    hu₀ hu
  have hnn := Dockery.Internal.A2.nonneg_of_isClassicalSolution hα₀ hα₁ hΩ hm hd hu₀ hu
  set M := max C 0
  have hM0 : 0 ≤ M := le_max_right _ _
  have huM : ∀ j, ∀ t ≥ (0 : ℝ), ∀ x ∈ closure Ω, |u j t x| ≤ M := fun j t ht x hx ↦ by
    rw [abs_of_nonneg (hnn j t ht x hx)]
    exact (hC j t ht x hx).trans (le_max_left _ _)
  obtain ⟨X, hX0, hX⟩ := exists_uniform_winHolder_all hα₀ hα₁ hΩ hm hd hu₀c hu₀ hu hδ0 hδα
    hδh hM0 huM
  obtain ⟨Z₀, Z₁, hZ₀, hZ₁, hrep⟩ := exists_rep_affine
    (Dockery.Internal.ANN.interiorSmoothing_all' n) hα₀ hα₁ hΩ hm hd hu hδ0 hδα hM0 huM
  refine ⟨Z₀ + Z₁ * (X + X + 4 * M), fun i t ht ↦ ?_⟩
  have hglue : ∀ j, IsWinHolder δ Ω (u j) (t - 1 / 2) (t - 1 / 2 + 3 / 2) (X + X + 4 * M) :=
    fun j ↦ IsWinHolder.glue hδ0 (by linarith) hM0 hX0 hX0
      (fun s hs x hx ↦ huM j s (by linarith [hs.1]) x hx) (hX (t - 1 / 2) (by linarith) j)
      ((hX t (by linarith) j).mono le_rfl (by linarith) (by linarith))
  obtain ⟨V, hV, hVr, hVn⟩ := hrep i (t - 1 / 2) (by linarith) _ (by positivity) hglue
  refine ⟨V, hV, fun s hs y hy ↦ ?_, hVn⟩
  have h := hVr s ⟨by linarith [hs.1], by linarith [hs.2]⟩ y hy
  rwa [show t - 1 / 2 + 1 / 2 = t by ring] at h


end Dockery.Internal.A3All
