/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Convergence.RateRatioLimit

/-!
# From the entropy inequality to competitive exclusion

Given an entropy `ℋ ≥ 0` on `[c, ∞)` with `K ∫_Ω D(t) ≤ −ℋ'(t)` and
`(S − θ)² + phiTwo(θ, ∇θ, u, ∇u) ≤ D(t)` on `Ω`, compactness of time translates (Input A3) gives
the selection (S) of the joint paper (§1) by the limit argument closing the proof of the
rate-ratio criterion. Along any `t_k → ∞`:

1. `S = θ` on the limit trajectory (`V = (S − θ)²`);
2. `phiTwo = 0` on the limit trajectory (`V = phiTwo`, uniform convergence through
   `uniform_comp_of_compact` on a compact box where `∑ u ≥ min θ/2`);
3. `limit_vanishing`: `wᵢ = 0` for `i ≠ 1`, hence `w₁ = θ`.

## Main statements

* `Dockery.Proof.exclusionLimit_two`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §1, (S).
-/

public section

namespace Dockery.Proof

open Set Finset Filter Topology MeasureTheory InnerProductSpace TauCeti.PDE
  ReactionDiffusionLib.LamLou
open scoped NNReal Gradient Laplacian RealInnerProductSpace

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- `|B² − A²| < ε` when `|B − A| < min 1 (ε/(1+2K))` and `|B| ≤ K`. -/
theorem abs_sq_sub_sq_lt_two {A B K ε : ℝ} (hK : 0 ≤ K) (hB : |B| ≤ K)
    (hAB : |B - A| < min 1 (ε / (1 + 2 * K))) : |B ^ 2 - A ^ 2| < ε := by
  have h1 : |B - A| < 1 := hAB.trans_le (min_le_left _ _)
  have h2 : |B - A| < ε / (1 + 2 * K) := hAB.trans_le (min_le_right _ _)
  have hpos : 0 < 1 + 2 * K := by linarith
  have h3 : |B - A| * (1 + 2 * K) < ε := by rwa [lt_div_iff₀ hpos] at h2
  have hfac : B ^ 2 - A ^ 2 = (B - A) * (2 * B - (B - A)) := by ring
  rw [hfac, abs_mul]
  have h4 : |2 * B - (B - A)| ≤ 1 + 2 * K := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_two]
    linarith
  calc |B - A| * |2 * B - (B - A)| ≤ |B - A| * (1 + 2 * K) :=
        mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
    _ < ε := h3

theorem norm_gradient_eq (f : E → ℝ) (x : E) : ‖∇ f x‖ = ‖fderiv ℝ f x‖ := by
  rw [gradient, LinearIsometryEquiv.norm_map]

theorem norm_gradient_sub (f g : E → ℝ) (x y : E) :
    ‖∇ f x - ∇ g y‖ = ‖fderiv ℝ f x - fderiv ℝ g y‖ := by
  rw [gradient, gradient, ← map_sub, LinearIsometryEquiv.norm_map]

/-- **The limit argument of the rate-ratio criterion** (no strong maximum principle). -/
theorem exclusionLimit_two (hA3 : Dockery.InputA3) (hn : 0 < n) {α : ℝ≥0} (hα₀ : 0 < α)
    (hα₁ : α < 1) {Ω : Set E} (hΩ : IsC2AlphaDomain hn Ω α) (hΩc : IsConnected Ω)
    {m : E → ℝ} (hm : ∃ K : ℝ≥0, HolderOnWith K α m (closure Ω))
    (hm_nc : ∃ x ∈ Ω, ∃ y ∈ Ω, m x ≠ m y) {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ}
    (hd_pos : ∀ i, 0 < d i) {u₀ : Fin N → E → ℝ}
    (hu₀_cont : ∀ i, ContinuousOn (u₀ i) (closure Ω))
    (hu₀_nonneg : ∀ i, ∀ x ∈ closure Ω, 0 ≤ u₀ i x) {u : Fin N → ℝ → E → ℝ}
    (hu : Dockery.IsClassicalSolution Ω m d u₀ u)
    (hu_nonneg : ∀ i, ∀ t ≥ (0 : ℝ), ∀ x ∈ closure Ω, 0 ≤ u i t x)
    (hu_bdd : ∃ C : ℝ, ∀ i, ∀ t ≥ (0 : ℝ), ∀ x ∈ closure Ω, u i t x ≤ C)
    (hu_pos : ∀ i, ∀ t > (0 : ℝ), ∀ x ∈ closure Ω, 0 < u i t x) {θ : E → ℝ}
    (hθ : Dockery.IsPositiveSteadyState Ω m (d ⟨0, by omega⟩) θ) {k : Fin N → ℝ} {κ : ℝ}
    (hk : RateData k κ ⟨0, by omega⟩) {mp : ℝ} (hmp : 0 < mp) {c : ℝ} (hc : 0 < c)
    {ℋ ℋ' : ℝ → ℝ} {Kd : ℝ} (hKd : 0 < Kd) (hderiv : ∀ t ≥ c, HasDerivAt ℋ (ℋ' t) t)
    (hlow : ∀ t ≥ c, 0 ≤ ℋ t) {D : ℝ → E → ℝ} (hD : ∀ t ≥ c, IntegrableOn (D t) Ω)
    (hDdom : ∀ t ≥ c, ∀ x ∈ Ω, (∑ j, u j t x - θ x) ^ 2 +
      phiTwo k mp (θ x, ∇ θ x, fun i ↦ u i t x, fun i ↦ ∇ (u i t) x) ≤ D t x)
    (hdiss : ∀ t ≥ c, Kd * ∫ x in Ω, D t x ≤ -ℋ' t) :
    Dockery.ExclusionLimit Ω ⟨0, by omega⟩ u θ := by
  classical
  set i₀ : Fin N := ⟨0, by omega⟩ with hi₀
  have hNe : Nonempty (Fin N) := ⟨i₀⟩
  have hΩo : IsOpen Ω := hΩ.isOpen
  have hcpt : IsCompact (closure Ω) := hΩ.isBounded.isCompact_closure
  have hne : (closure Ω).Nonempty := hΩc.nonempty.closure
  obtain ⟨C₀, hC₀⟩ := hu_bdd
  set C : ℝ := max C₀ 0 with hC
  have hu_le : ∀ i, ∀ t ≥ (0 : ℝ), ∀ x ∈ closure Ω, u i t x ≤ C :=
    fun i t ht x hx ↦ (hC₀ i t ht x hx).trans (le_max_left _ _)
  obtain ⟨⟨hθC2, hθcont, Dθ, hDθc, hDθeq, -, -⟩, hθpos⟩ := id hθ
  obtain ⟨y₁, hy₁, hθmin⟩ := hcpt.exists_isMinOn hne hθcont
  obtain ⟨y₂, hy₂, hθmax⟩ := hcpt.exists_isMaxOn hne hθcont
  set θ₁ : ℝ := θ y₁ with hθ₁
  set θ₂ : ℝ := θ y₂ with hθ₂
  have hθ₁pos : 0 < θ₁ := hθpos y₁ hy₁
  have hθbd : ∀ x ∈ closure Ω, θ₁ ≤ θ x ∧ θ x ≤ θ₂ := fun x hx ↦ ⟨hθmin hx, hθmax hx⟩
  obtain ⟨G₀', hG₀'⟩ := hcpt.exists_bound_of_continuousOn hDθc
  set G₀ : ℝ := max G₀' 0 with hG₀
  have hDθ_le : ∀ x ∈ Ω, ‖∇ θ x‖ ≤ G₀ := fun x hx ↦ by
    rw [norm_gradient_eq, ← hDθeq hx]; exact (hG₀' x (subset_closure hx)).trans (le_max_left _ _)
  have hθd : ∀ x ∈ Ω, DifferentiableAt ℝ θ x := fun x hx ↦
    (hθC2.contDiffAt (hΩo.mem_nhds hx)).differentiableAt (by norm_num)
  have hgθc : ContinuousOn (fun x ↦ ∇ θ x) Ω :=
    (toDual ℝ E).symm.continuous.comp_continuousOn
      (hθC2.continuousOn_fderiv_of_isOpen hΩo (by norm_num))
  obtain ⟨x₀, hx₀, hDx₀⟩ := exists_fderiv_ne_zero_of_nonconstant hΩo hΩc.isPreconnected hθ hm_nc
  have hu_t : ∀ j, ∀ t ≥ (0 : ℝ), ContinuousOn (u j t) (closure Ω) := fun j t ht ↦
    (hu j).1.comp (f := fun x ↦ (t, x)) (Continuous.continuousOn (by fun_prop))
      fun x hx ↦ ⟨mem_Ici.2 ht, hx⟩
  have hposReg : ∀ t ≥ c, ∀ x ∈ Ω,
      ((θ x, ∇ θ x, fun i ↦ u i t x, fun i ↦ ∇ (u i t) x) : ℝ × E × (Fin N → ℝ) × (Fin N → E))
        ∈ posReg N E := fun t ht x hx ↦
    ⟨hθpos x (subset_closure hx), fun i ↦ (hu_pos i t (hc.trans_le ht) x (subset_closure hx)).le,
      sum_pos (fun i _ ↦ hu_pos i t (hc.trans_le ht) x (subset_closure hx)) univ_nonempty⟩
  have hΦnn : ∀ t ≥ c, ∀ x ∈ Ω,
      0 ≤ phiTwo k mp (θ x, ∇ θ x, fun i ↦ u i t x, fun i ↦ ∇ (u i t) x) := fun t ht x hx ↦
    phiTwo_nonneg k hmp hk.nonneg (hposReg t ht x hx)
  refine exclusionLimit_of_subseq fun tk htk ↦ ?_
  obtain ⟨Km, hKm⟩ := hm
  obtain ⟨φ, hφ, w, hw, hconv⟩ :=
    hA3 hn hα₀ hα₁ hΩ hΩc ⟨Km, hKm⟩ hd_pos hu₀_cont hu₀_nonneg u hu tk htk
  have htk' : Tendsto (fun k ↦ tk (φ k)) atTop atTop := htk.comp hφ.tendsto_atTop
  have hw_cont : ∀ j, ContinuousOn (fun q : ℝ × E ↦ w j q.1 q.2) (univ ×ˢ Ω) := fun j ↦
    (hw j).1.mono (prod_mono subset_rfl subset_closure)
  have hw_t : ∀ j s, ContinuousOn (w j s) (closure Ω) := fun j s ↦
    (hw j).1.comp (f := fun x ↦ (s, x)) (Continuous.continuousOn (by fun_prop))
      fun x hx ↦ ⟨mem_univ _, hx⟩
  -- bounds on the limit
  have hw_nonneg : ∀ j s, ∀ x ∈ closure Ω, 0 ≤ w j s x := by
    intro j s x hx
    by_contra hneg
    push Not at hneg
    obtain ⟨k, hk1, hk0⟩ := ((hconv s s (-w j s x) (by linarith)).and
      (htk'.eventually (eventually_ge_atTop (-s)))).exists
    have h1 := (hk1 j s ⟨le_rfl, le_rfl⟩).1 x hx
    have h2 := hu_nonneg j (tk (φ k) + s) (by linarith) x hx
    rw [abs_lt] at h1
    linarith [h1.1]
  have hw_le : ∀ j s, ∀ x ∈ closure Ω, w j s x ≤ C := by
    intro j s x hx
    by_contra hneg
    push Not at hneg
    obtain ⟨k, hk1, hk0⟩ := ((hconv s s (w j s x - C) (by linarith)).and
      (htk'.eventually (eventually_ge_atTop (-s)))).exists
    have h1 := (hk1 j s ⟨le_rfl, le_rfl⟩).1 x hx
    have h2 := hu_le j (tk (φ k) + s) (by linarith) x hx
    rw [abs_lt] at h1
    linarith [h1.2]
  -- Step 1: `S_w = θ` on `ℝ × Ω`
  have hθcontΩ : ContinuousOn (fun q : ℝ × E ↦ θ q.2) (univ ×ˢ Ω) :=
    (hθcont.mono subset_closure).comp continuousOn_snd fun q hq ↦ hq.2
  set Kb : ℝ := N * C + θ₂ with hKb
  have hKbnn : 0 ≤ Kb := by have := hθ₁pos.le.trans (hθbd y₁ hy₁).2; positivity
  have hSw : ∀ s, ∀ x ∈ Ω, (∑ j, w j s x - θ x) ^ 2 = 0 := by
    refine eq_zero_of_entropy_of_translates hΩo hKd hderiv hlow hD
      (fun t ht x hx ↦ ⟨sq_nonneg _, (le_add_of_nonneg_right (hΦnn t ht x hx)).trans
        (hDdom t ht x hx)⟩) hdiss ?_ htk' ?_
    · exact ((continuousOn_finsetSum _ fun j _ ↦ hw_cont j).sub hθcontΩ).pow 2
    · intro a b ε hε
      set e : ℝ := min 1 (ε / (1 + 2 * Kb)) with he
      have hepos : 0 < e := lt_min one_pos (by positivity)
      filter_upwards [hconv a b (e / (N + 1)) (by positivity),
        htk'.eventually (eventually_ge_atTop (-a))] with k hk hka s hs x hx
      have ht0 : 0 ≤ tk (φ k) + s := by linarith [hs.1]
      have hBA : |(∑ j, u j (tk (φ k) + s) x - θ x) - (∑ j, w j s x - θ x)| < e := by
        rw [sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
        calc ∑ j, |u j (tk (φ k) + s) x - w j s x| ≤ ∑ _j : Fin N, e / (N + 1) :=
              Finset.sum_le_sum fun j _ ↦ ((hk j s hs).1 x (subset_closure hx)).le
          _ = N * (e / (N + 1)) := by simp
          _ < e := by
              rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
              nlinarith
      have hB : |∑ j, u j (tk (φ k) + s) x - θ x| ≤ Kb := by
        refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ j, |u j (tk (φ k) + s) x| ≤ ∑ _j : Fin N, C := Finset.sum_le_sum fun j _ ↦ by
                rw [abs_of_nonneg (hu_nonneg j _ ht0 x (subset_closure hx))]
                exact hu_le j _ ht0 x (subset_closure hx)
            _ = N * C := by simp
        · rw [abs_of_pos (hθpos x (subset_closure hx))]
          exact (hθbd x (subset_closure hx)).2
      exact abs_sq_sub_sq_lt_two hKbnn hB hBA
  have hSw' : ∀ s, ∀ x ∈ Ω, ∑ j, w j s x = θ x := fun s x hx ↦ by
    have := hSw s x hx
    rw [sq_eq_zero_iff, sub_eq_zero] at this
    exact this
  -- Step 2: `phiTwo = 0` on the limit trajectory
  set pw : ℝ → E → ℝ × E × (Fin N → ℝ) × (Fin N → E) :=
    fun s x ↦ (θ x, ∇ θ x, fun i ↦ w i s x, fun i ↦ ∇ (w i s) x) with hpw
  have hpw_mem : ∀ s, ∀ x ∈ Ω, pw s x ∈ posReg N E := fun s x hx ↦
    ⟨hθpos x (subset_closure hx), fun i ↦ hw_nonneg i s x (subset_closure hx),
      by simp only [hpw]; rw [hSw' s x hx]; exact hθpos x (subset_closure hx)⟩
  have hpw_cont : ContinuousOn (fun q : ℝ × E ↦ pw q.1 q.2) (Set.univ ×ˢ Ω) := by
    have hsnd : MapsTo (fun q : ℝ × E ↦ q.2) (Set.univ ×ˢ Ω) Ω := fun q hq ↦ hq.2
    refine ((hθcont.mono subset_closure).comp continuousOn_snd hsnd).prodMk
      ((hgθc.comp continuousOn_snd hsnd).prodMk
        ((continuousOn_pi.2 hw_cont).prodMk (continuousOn_pi.2 fun i ↦ ?_)))
    exact (toDual ℝ E).symm.continuous.comp_continuousOn (hw i).2.1.2.2.2.2.1
  have hΦ0 : ∀ s, ∀ x ∈ Ω, phiTwo k mp (pw s x) = 0 := by
    refine eq_zero_of_entropy_of_translates hΩo hKd hderiv hlow hD
      (V := fun t x ↦ phiTwo k mp (θ x, ∇ θ x, fun i ↦ u i t x, fun i ↦ ∇ (u i t) x))
      (fun t ht x hx ↦ ⟨hΦnn t ht x hx, (le_add_of_nonneg_left (sq_nonneg _)).trans
        (hDdom t ht x hx)⟩) hdiss
      ((continuousOn_phiTwo k hmp hk.nonneg).comp hpw_cont fun q hq ↦ hpw_mem q.1 q.2 hq.2)
      htk' ?_
    intro a b ε hε
    -- a bound for `∇w` on `[a, b] × Ω`
    have hGw : ∀ i, ∃ B, ∀ s ∈ Icc a b, ∀ x ∈ Ω, ‖∇ (w i s) x‖ ≤ B := by
      intro i
      obtain ⟨Dz, hDzc, hDzeq, -⟩ := (hw i).2.2.1
      obtain ⟨B, hB⟩ := (isCompact_Icc.prod hcpt).exists_bound_of_continuousOn
        (hDzc.mono (prod_mono (subset_univ _) subset_rfl))
      exact ⟨B, fun s hs x hx ↦ by
        rw [norm_gradient_eq, ← hDzeq s (mem_univ _) hx]
        exact hB (s, x) ⟨hs, subset_closure hx⟩⟩
    choose Bw hBw using hGw
    set G : ℝ := max G₀ (∑ i, max (Bw i) 0 + 1) with hG
    have hBwG : ∀ i, Bw i + 1 ≤ G := fun i ↦ by
      have := single_le_sum (f := fun i ↦ max (Bw i) 0) (fun i _ ↦ le_max_right _ _)
        (mem_univ i)
      linarith [le_max_left (Bw i) 0, le_max_right G₀ (∑ i, max (Bw i) 0 + 1)]
    set K : Set (ℝ × E × (Fin N → ℝ) × (Fin N → E)) := pointBox θ₁ θ₂ G C (θ₁ / 2) with hK
    have hKreg : K ⊆ posReg N E := fun p hp ↦
      ⟨hθ₁pos.trans_le hp.1.1.1, fun i ↦ (hp.1.2.2.1 i (mem_univ i)).1,
        (half_pos hθ₁pos).trans_le hp.2⟩
    have hconvK := uniform_comp_of_compact (isCompact_pointBox θ₁ θ₂ G C (θ₁ / 2))
      ((continuousOn_phiTwo k hmp hk.nonneg).mono hKreg) (S := Icc a b ×ˢ Ω)
      (a := fun j q ↦ ((θ q.2, ∇ θ q.2, fun i ↦ u i (tk (φ j) + q.1) q.2,
        fun i ↦ ∇ (u i (tk (φ j) + q.1)) q.2) : ℝ × E × (Fin N → ℝ) × (Fin N → E)))
      (b := fun q ↦ pw q.1 q.2) ?_ ?_ ?_ ε hε
    · filter_upwards [hconvK] with j hj s hs x hx
      exact hj (s, x) ⟨hs, hx⟩
    · -- the limit lies in the box
      rintro ⟨s, x⟩ ⟨hs, hx⟩
      have hx' := subset_closure hx
      exact mem_pointBox (hθbd x hx').1 (hθbd x hx').2 ((hDθ_le x hx).trans (le_max_left _ _))
        (fun i ↦ hw_nonneg i s x hx') (fun i ↦ hw_le i s x hx')
        (by simp only [hpw]; rw [hSw' s x hx]; linarith [(hθbd x hx').1])
        (fun i ↦ by linarith [hBw i s hs x hx, hBwG i])
    · -- eventually the sequence lies in the box
      set δ₀ : ℝ := min 1 (θ₁ / (2 * (N + 1))) with hδ₀
      have hδ₀pos : 0 < δ₀ := lt_min one_pos (by positivity)
      filter_upwards [hconv a b δ₀ hδ₀pos, htk'.eventually (eventually_ge_atTop (-a))]
        with j hj hja
      rintro ⟨s, x⟩ ⟨hs, hx⟩
      have hx' := subset_closure hx
      have ht0 : 0 ≤ tk (φ j) + s := by linarith [hs.1]
      refine mem_pointBox (hθbd x hx').1 (hθbd x hx').2 ((hDθ_le x hx).trans (le_max_left _ _))
        (fun i ↦ hu_nonneg i _ ht0 x hx') (fun i ↦ hu_le i _ ht0 x hx') ?_ fun i ↦ ?_
      · have hsum : |∑ i, u i (tk (φ j) + s) x - ∑ i, w i s x| ≤ N * δ₀ := by
          rw [← Finset.sum_sub_distrib]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ i, |u i (tk (φ j) + s) x - w i s x| ≤ ∑ _i : Fin N, δ₀ :=
                Finset.sum_le_sum fun i _ ↦ ((hj i s hs).1 x hx').le
            _ = N * δ₀ := by simp
        have hNδ : (N : ℝ) * δ₀ ≤ θ₁ / 2 := by
          have h1 : δ₀ ≤ θ₁ / (2 * (N + 1)) := min_le_right _ _
          have h2 : (N : ℝ) * (θ₁ / (2 * (N + 1))) ≤ θ₁ / 2 := by
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
          exact (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)).trans h2
        rw [abs_le] at hsum
        rw [hSw' s x hx] at hsum
        linarith [(hθbd x hx').1, hsum.1]
      · have h1 := (hj i s hs).2 x hx
        rw [← norm_gradient_sub] at h1
        have h2 : ‖∇ (u i (tk (φ j) + s)) x‖ ≤ ‖∇ (w i s) x‖ + δ₀ := by
          have := norm_le_insert' (∇ (u i (tk (φ j) + s)) x) (∇ (w i s) x)
          linarith
        linarith [hBw i s hs x hx, hBwG i, min_le_left 1 (θ₁ / (2 * (N + 1)))]
    · -- uniform closeness of the point values
      intro δ hδ
      filter_upwards [hconv a b δ hδ] with j hj
      rintro ⟨s, x⟩ ⟨hs, hx⟩
      refine dist_pointValue_lt hδ (fun i ↦ (hj i s hs).1 x (subset_closure hx)) fun i ↦ ?_
      rw [norm_gradient_sub]
      exact (hj i s hs).2 x hx
  -- Step 3: identification of the limit
  have hwi : ∀ i, i ≠ i₀ → ∀ s, ∀ x ∈ Ω, w i s x = 0 := by
    intro i hi s
    refine limit_vanishing hk hmp hΩo hΩc.isPreconnected (fun x hx ↦ hθpos x (subset_closure hx))
      hθd hx₀ hDx₀ (w := fun i ↦ w i s) (fun j x hx ↦ ?_)
      (fun j x hx ↦ hw_nonneg j s x (subset_closure hx)) (hSw' s) (hΦ0 s) i hi
    exact (((hw j).2.1.2.1 s (mem_univ _)).contDiffAt (hΩo.mem_nhds hx)).differentiableAt
      (by norm_num)
  have hid : ∀ i, ∀ x ∈ closure Ω, w i 0 x = if i = i₀ then θ x else 0 := by
    intro i
    by_cases hi : i = i₀
    · subst hi
      simp only [ite_true]
      have hEq : EqOn (w i₀ 0) θ Ω := fun x hx ↦ by
        have h := hSw' 0 x hx
        rwa [Finset.sum_eq_single i₀ (fun j _ hj ↦ hwi j hj 0 x hx)
          (fun h ↦ (h (Finset.mem_univ _)).elim)] at h
      exact fun x hx ↦ hEq.of_subset_closure (hw_t i₀ 0) hθcont subset_closure subset_rfl hx
    · simp only [hi, ite_false]
      have hEq : EqOn (w i 0) 0 Ω := fun x hx ↦ hwi i hi 0 x hx
      exact fun x hx ↦ hEq.of_subset_closure (hw_t i 0) continuousOn_const subset_closure
        subset_rfl hx
  refine ⟨φ, hφ, fun ε hε ↦ ?_⟩
  filter_upwards [hconv 0 0 ε hε] with k hk i x hx
  rw [← hid i x hx]
  simpa using (hk i 0 ⟨le_rfl, le_rfl⟩).1 x hx

end Dockery.Proof
