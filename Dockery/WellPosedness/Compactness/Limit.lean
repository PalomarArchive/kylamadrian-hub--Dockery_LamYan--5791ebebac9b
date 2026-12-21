/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Frozen.Defs.IsParabolicC21On
public import Dockery.Frozen.Defs.HasNeumannTrace
public import Dockery.WellPosedness.Compactness.ArzelaAscoli
public import Dockery.WellPosedness.Compactness.Calculus

/-!
# Entire limits of time translates under uniform window bounds

`HasUniformWindowBounds Ω t₀ z`: on every unit window `[t, t + 1] × Ω̄`, `t ≥ t₀`, the function
`z`, an extension `Dz` of `D_x z` and an extension `D2z` of `D_x² z` are bounded by one constant
`C` and are `β`-Hölder in `(t, x)` with constant `C`, uniformly in `t`.

`exists_entire_limit`: if every species of a solution of (1.1) on `(t₀, ∞) × Ω` with Neumann
trace satisfies uniform window bounds, then along a subsequence of any `t_k → ∞` the translates
`u(t_k + ·)` converge, with `∇u`, uniformly on every `[a, b] × Ω̄` to an entire classical
solution `w` of (1.1) on `ℝ × Ω` with Neumann trace on `ℝ × ∂Ω` — the conclusion of
`Dockery.InputA3`.

Proof: Arzelà–Ascoli and a diagonal argument (`Dockery.Internal.A3.Compactness`) for the jets
`(u, Dz, D2z)` on `[-j, j] × Ω̄`; uniform limits of derivatives
(`hasFDerivAt_of_tendstoUniformlyOnFilter`, `hasDerivAt_of_tendstoUniformlyOnFilter`) give the
derivatives of `w` and the equation.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §1, (1.1); §2.1, proof of Proposition 2.1
  (time translates converge along a subsequence on compact time intervals to a bounded
  entire solution).
-/

public section

namespace Dockery.Internal.A3

open Set Filter Topology TauCeti.PDE ReactionDiffusionLib.LamLou
open scoped NNReal Laplacian

variable {n : ℕ}

/-- `𝔼` is `EuclideanSpace ℝ (Fin n)` for the ambient `n`. -/
local macro "𝔼" : term => `(EuclideanSpace ℝ (Fin $(Lean.mkIdent `n)))

/-- Values `(z, D_x z, D_x² z)` of a function and of its first two spatial derivatives. -/
abbrev Jet (n : ℕ) : Type :=
  ℝ × (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) ×
    (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)

instance properSpace_clm₂ (n : ℕ) :
    ProperSpace (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  FiniteDimensional.proper_real
    (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)

instance properSpace_jet (n : ℕ) : ProperSpace (Jet n) := prod_properSpace

/-- **Uniform window bounds.** Extensions `Dz`, `D2z` of `D_x z`, `D_x² z` (derivatives in `Ω`
for `t ≥ t₀`) such that on every window `[t, t + 1] × Ω̄`, `t ≥ t₀`, the jet `(z, Dz, D2z)` is
bounded by `C` and `β`-Hölder in `x` and in `t` with constant `C`. -/
@[expose] def HasUniformWindowBounds (Ω : Set 𝔼) (t₀ : ℝ) (z : ℝ → 𝔼 → ℝ) : Prop :=
  ∃ (Dz : ℝ → 𝔼 → 𝔼 →L[ℝ] ℝ) (D2z : ℝ → 𝔼 → 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ) (C β : ℝ), 0 < β ∧
    (∀ t ≥ t₀, ∀ x ∈ Ω, HasFDerivAt (z t) (Dz t x) x ∧ HasFDerivAt (Dz t) (D2z t x) x) ∧
    ∀ t ≥ t₀, ∀ s ∈ Icc t (t + 1), ∀ s' ∈ Icc t (t + 1), ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      ‖((z s x, Dz s x, D2z s x) : Jet n)‖ ≤ C ∧
      ‖((z s x, Dz s x, D2z s x) : Jet n) - (z s' y, Dz s' y, D2z s' y)‖ ≤
        C * (‖x - y‖ ^ β + |s - s'| ^ β)

/-- From windows to all times `≥ t₀`: a `2|C| r^β` modulus in `r = max(‖x − y‖, |s − s'|)`. -/
theorem norm_sub_le_of_window {V : Type*} [SeminormedAddCommGroup V] {S : Set 𝔼}
    {t₀ C β : ℝ} (hβ : 0 < β) {g : ℝ → 𝔼 → V}
    (hg : ∀ t ≥ t₀, ∀ s ∈ Icc t (t + 1), ∀ s' ∈ Icc t (t + 1), ∀ x ∈ S, ∀ y ∈ S,
      ‖g s x‖ ≤ C ∧ ‖g s x - g s' y‖ ≤ C * (‖x - y‖ ^ β + |s - s'| ^ β))
    {s s' : ℝ} (hs : t₀ ≤ s) (hs' : t₀ ≤ s') {x y : 𝔼} (hx : x ∈ S) (hy : y ∈ S) :
    ‖g s x‖ ≤ C ∧ ‖g s x - g s' y‖ ≤ 2 * |C| * max ‖x - y‖ |s - s'| ^ β := by
  have hb : ∀ {s : ℝ} {x : 𝔼}, t₀ ≤ s → x ∈ S → ‖g s x‖ ≤ C := fun hs hx ↦
    (hg _ hs _ ⟨le_rfl, by linarith⟩ _ ⟨le_rfl, by linarith⟩ _ hx _ hx).1
  refine ⟨hb hs hx, ?_⟩
  have key : ∀ {s s' : ℝ} {x y : 𝔼}, t₀ ≤ s → s ≤ s' → x ∈ S → y ∈ S →
      ‖g s x - g s' y‖ ≤ 2 * |C| * max ‖x - y‖ |s - s'| ^ β := by
    intro s s' x y hs hss' hx hy
    have hr0 : 0 ≤ max ‖x - y‖ |s - s'| := le_max_of_le_left (norm_nonneg _)
    rcases le_or_gt s' (s + 1) with h1 | h1
    · have h := (hg s hs s ⟨le_rfl, by linarith⟩ s' ⟨hss', h1⟩ x hx y hy).2
      have ha : ‖x - y‖ ^ β ≤ max ‖x - y‖ |s - s'| ^ β :=
        Real.rpow_le_rpow (norm_nonneg _) (le_max_left _ _) hβ.le
      have hb' : |s - s'| ^ β ≤ max ‖x - y‖ |s - s'| ^ β :=
        Real.rpow_le_rpow (abs_nonneg _) (le_max_right _ _) hβ.le
      have hp : 0 ≤ ‖x - y‖ ^ β + |s - s'| ^ β := by positivity
      calc ‖g s x - g s' y‖ ≤ C * (‖x - y‖ ^ β + |s - s'| ^ β) := h
        _ ≤ |C| * (‖x - y‖ ^ β + |s - s'| ^ β) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) hp
        _ ≤ |C| * (max ‖x - y‖ |s - s'| ^ β + max ‖x - y‖ |s - s'| ^ β) :=
          mul_le_mul_of_nonneg_left (add_le_add ha hb') (abs_nonneg C)
        _ = 2 * |C| * max ‖x - y‖ |s - s'| ^ β := by ring
    · have hC1 : ‖g s x‖ ≤ |C| := (hb hs hx).trans (le_abs_self C)
      have hC2 : ‖g s' y‖ ≤ |C| := (hb (by linarith) hy).trans (le_abs_self C)
      have hr1 : 1 ≤ max ‖x - y‖ |s - s'| := by
        refine le_max_of_le_right ?_
        rw [abs_sub_comm, abs_of_pos (by linarith)]
        linarith
      have h1r : 1 ≤ max ‖x - y‖ |s - s'| ^ β := Real.one_le_rpow hr1 hβ.le
      calc ‖g s x - g s' y‖ ≤ ‖g s x‖ + ‖g s' y‖ := norm_sub_le _ _
        _ ≤ 2 * |C| * 1 := by linarith
        _ ≤ 2 * |C| * max ‖x - y‖ |s - s'| ^ β :=
          mul_le_mul_of_nonneg_left h1r (by positivity)
  rcases le_total s s' with h | h
  · exact key hs h hx hy
  · rw [norm_sub_rev, norm_sub_rev x y, abs_sub_comm s s']
    exact key hs' h hy hx

/-- Every real number lies in some `(-j, j)`. -/
theorem exists_nat_mem_Ioo (s : ℝ) : ∃ j : ℕ, s ∈ Ioo (-(j : ℝ)) j := by
  refine ⟨⌈|s|⌉₊ + 1, ?_, ?_⟩
  · have h1 := neg_abs_le s
    have h2 := Nat.le_ceil |s|
    push_cast
    linarith
  · have h1 := le_abs_self s
    have h2 := Nat.le_ceil |s|
    push_cast
    linarith

/-- Continuity on `ℝ × S` from continuity on every `[-j, j] × S`. -/
theorem continuousOn_univ_prod {V : Type*} [TopologicalSpace V] {S : Set 𝔼} {f : ℝ × 𝔼 → V}
    (h : ∀ j : ℕ, ContinuousOn f (Icc (-(j : ℝ)) j ×ˢ S)) : ContinuousOn f (univ ×ˢ S) := by
  intro q hq
  obtain ⟨j, hj⟩ := exists_nat_mem_Ioo q.1
  have hmem : Icc (-(j : ℝ)) j ×ˢ S ∈ 𝓝[univ ×ˢ S] q := by
    rw [mem_nhdsWithin]
    refine ⟨Ioo (-(j : ℝ)) j ×ˢ univ, isOpen_Ioo.prod isOpen_univ, ⟨hj, trivial⟩, ?_⟩
    rintro p ⟨⟨hp1, -⟩, -, hp2⟩
    exact ⟨Ioo_subset_Icc_self hp1, hp2⟩
  exact (h j q ⟨Ioo_subset_Icc_self hj, hq.2⟩).mono_of_mem_nhdsWithin hmem

section Proj

variable {N : ℕ}

theorem norm_jet_fst_sub_le (v v' : Fin N → Jet n) (i : Fin N) :
    ‖(v i).1 - (v' i).1‖ ≤ ‖v - v'‖ :=
  (norm_fst_le (v i - v' i)).trans (norm_le_pi_norm (v - v') i)

theorem norm_jet_snd_fst_sub_le (v v' : Fin N → Jet n) (i : Fin N) :
    ‖(v i).2.1 - (v' i).2.1‖ ≤ ‖v - v'‖ :=
  ((norm_fst_le (v i - v' i).2).trans (norm_snd_le (v i - v' i))).trans
    (norm_le_pi_norm (v - v') i)

theorem norm_jet_snd_snd_sub_le (v v' : Fin N → Jet n) (i : Fin N) :
    ‖(v i).2.2 - (v' i).2.2‖ ≤ ‖v - v'‖ :=
  ((norm_snd_le (v i - v' i).2).trans (norm_snd_le (v i - v' i))).trans
    (norm_le_pi_norm (v - v') i)

end Proj

/-- **Extraction of a convergent subsequence of jets.** -/
theorem exists_subseq_jet {Ω : Set 𝔼} (hΩc : IsCompact (closure Ω)) {N : ℕ}
    (J : Fin N → ℝ → 𝔼 → Jet n) {t₀ : ℝ} {C β : Fin N → ℝ} (hβ : ∀ i, 0 < β i)
    (hbd : ∀ i, ∀ t ≥ t₀, ∀ s ∈ Icc t (t + 1), ∀ s' ∈ Icc t (t + 1), ∀ x ∈ closure Ω,
      ∀ y ∈ closure Ω, ‖J i s x‖ ≤ C i ∧
        ‖J i s x - J i s' y‖ ≤ C i * (‖x - y‖ ^ β i + |s - s'| ^ β i))
    (tk : ℕ → ℝ) (htk : Tendsto tk atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (G : ℝ × 𝔼 → (Fin N → Jet n)) (R : ℝ),
      (∀ j : ℕ, TendstoUniformlyOn (fun k p i ↦ J i (tk (φ k) + p.1) p.2) G atTop
        (Icc (-(j : ℝ)) j ×ˢ closure Ω)) ∧
      (∀ j : ℕ, ∀ᶠ k in atTop, ∀ p ∈ Icc (-(j : ℝ)) j ×ˢ closure Ω,
        ‖(fun i ↦ J i (tk (φ k) + p.1) p.2)‖ ≤ R) ∧
      (∀ p ∈ (univ : Set ℝ) ×ˢ closure Ω, ‖G p‖ ≤ R) ∧
      ContinuousOn G (univ ×ˢ closure Ω) := by
  have hwin : ∀ i, ∀ {s s' : ℝ} {x y : 𝔼}, t₀ ≤ s → t₀ ≤ s' → x ∈ closure Ω → y ∈ closure Ω →
      ‖J i s x‖ ≤ C i ∧ ‖J i s x - J i s' y‖ ≤ 2 * |C i| * max ‖x - y‖ |s - s'| ^ β i :=
    fun i _ _ _ _ hs hs' hx hy ↦ norm_sub_le_of_window (V := Jet n) (hβ i) (hbd i) hs hs' hx hy
  set R : ℝ := ∑ i, |C i| with hR
  let b : ℝ → ℝ := fun r ↦ ∑ i, 2 * |C i| * r ^ β i
  have hb : Tendsto b (𝓝 0) (𝓝 0) := by
    simpa [b] using tendsto_finsetSum Finset.univ fun i _ ↦
      tendsto_holderModulus (C := 2 * |C i|) (hβ i)
  let K : ℕ → Set (ℝ × 𝔼) := fun j ↦ Icc (-(j : ℝ)) j ×ˢ closure Ω
  let g : ℕ → ℝ × 𝔼 → (Fin N → Jet n) := fun k p i ↦ J i (tk k + p.1) p.2
  have hev : ∀ j : ℕ, ∀ᶠ k in atTop, ∀ p ∈ K j, ∀ q ∈ K j,
      ‖g k p‖ ≤ R ∧ ‖g k p - g k q‖ ≤ b (dist p q) := by
    intro j
    filter_upwards [htk.eventually_ge_atTop (t₀ + j)] with k hk p hp q hq
    have hp1 : t₀ ≤ tk k + p.1 := by linarith [hp.1.1]
    have hq1 : t₀ ≤ tk k + q.1 := by linarith [hq.1.1]
    constructor
    · refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)).2
        fun i ↦ ?_
      exact ((hwin i hp1 hp1 hp.2 hp.2).1.trans (le_abs_self _)).trans
        (Finset.single_le_sum (f := fun i ↦ |C i|) (fun i _ ↦ abs_nonneg _)
          (Finset.mem_univ i))
    · have hd : max ‖p.2 - q.2‖ |tk k + p.1 - (tk k + q.1)| = dist p q := by
        rw [show tk k + p.1 - (tk k + q.1) = p.1 - q.1 by ring, Prod.dist_eq, Real.dist_eq,
          dist_eq_norm, max_comm]
      have hnn : ∀ i, 0 ≤ 2 * |C i| * dist p q ^ β i := fun i ↦
        mul_nonneg (by positivity) (Real.rpow_nonneg dist_nonneg _)
      refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ ↦ hnn i)).2 fun i ↦ ?_
      have h := (hwin i hp1 hq1 hp.2 hq.2).2
      rw [hd] at h
      exact h.trans (Finset.single_le_sum (f := fun i ↦ 2 * |C i| * dist p q ^ β i)
        (fun i _ ↦ hnn i) (Finset.mem_univ i))
  obtain ⟨φ, hφ, G, hG⟩ := exists_subseq_tendstoUniformlyOn_of_modulus
    (fun j ↦ isCompact_Icc.prod hΩc) g fun j ↦ ⟨R, b, hb, hev j⟩
  have hevφ : ∀ j : ℕ, ∀ᶠ k in atTop, ∀ p ∈ K j, ∀ q ∈ K j,
      ‖g (φ k) p‖ ≤ R ∧ ‖g (φ k) p - g (φ k) q‖ ≤ b (dist p q) := fun j ↦
    hφ.tendsto_atTop.eventually (hev j)
  have hGb : ∀ p ∈ (univ : Set ℝ) ×ˢ closure Ω, ‖G p‖ ≤ R := by
    intro p hp
    obtain ⟨j, hj⟩ := exists_nat_mem_Ioo p.1
    have hpK : p ∈ K j := ⟨Ioo_subset_Icc_self hj, hp.2⟩
    refine le_of_tendsto ((hG j).tendsto_at hpK).norm ?_
    filter_upwards [hevφ j] with k hk
    exact (hk p hpK p hpK).1
  refine ⟨φ, hφ, G, R, hG, fun j ↦ ?_, hGb, continuousOn_univ_prod fun j ↦ ?_⟩
  · filter_upwards [hevφ j] with k hk p hp
    exact (hk p hp p hp).1
  · exact (hG j).continuousOn (((hevφ j).mono fun k hk ↦
      continuousOn_of_modulus hb fun p hp q hq ↦ (hk p hp q hq).2).frequently)

end Dockery.Internal.A3
