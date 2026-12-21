/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Frozen.Inputs.InputA3
public import Dockery.Frozen.Inputs.InputSMP
public import Dockery.Convergence.LaSalleBasics
public import Dockery.Convergence.LaSalleLimit

/-!
# The limit argument after the entropy inequality

From the two time-integrability statements produced by the entropy inequality,
`∫_c^∞ ∫_Ω (S − θ)² < ∞` and `∫_c^∞ ∫_Ω uᵢ |Dθ|² < ∞` (`i ≠ 1`), together with the compactness
of time translates (input A3) and the strong maximum principle (input SMP), the solution
converges to `(θ, 0, …, 0)` uniformly on `Ω̄`: limits of time translates satisfy `S = θ` and
`uᵢ |Dθ|² = 0` (`i ≠ 1`), and the strong maximum principle gives `uᵢ = 0`. Proposition 2.1 of the
joint paper reaches the same conclusion from the first integral alone, by a principal-eigenvalue
argument.

## Main statements

* `Dockery.Proof.exclusionLimit_of_dissipation`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, Proposition 2.1 and
  (3.4.2).
-/

public section

namespace Dockery.Proof

open Set Filter Topology MeasureTheory TauCeti.PDE ReactionDiffusionLib.LamLou
open scoped NNReal Laplacian

/-- `|B² − A²| < ε` when `|B − A| < min 1 (ε/(1+2K))` and `|B| ≤ K`. -/
theorem abs_sq_sub_sq_lt {A B K ε : ℝ} (hK : 0 ≤ K) (hB : |B| ≤ K)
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

/-- **The limit argument**. For a classical solution `u ≥ 0`, bounded on
`[0, ∞) × Ω̄`, and a positive steady state `θ` (with `d = d₁`, `m` nonconstant), if
`t ↦ ∫_Ω (S − θ)²` and `t ↦ ∫_Ω uᵢ |Dθ|²` (`i ≠ 1`) are integrable on `(c, ∞)`, then the
convergence (S) holds, given inputs A3 and SMP. -/
theorem exclusionLimit_of_dissipation (hA3 : Dockery.InputA3) (hSMP : Dockery.InputSMP)
    {n : ℕ} (hn : 0 < n) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2AlphaDomain hn Ω α)
    (hΩc : IsConnected Ω) {m : EuclideanSpace ℝ (Fin n) → ℝ}
    (hm : ∃ K : ℝ≥0, HolderOnWith K α m (closure Ω)) (hm_nc : ∃ x ∈ Ω, ∃ y ∈ Ω, m x ≠ m y)
    {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ} (hd_pos : ∀ i, 0 < d i)
    {u₀ : Fin N → EuclideanSpace ℝ (Fin n) → ℝ} (hu₀_cont : ∀ i, ContinuousOn (u₀ i) (closure Ω))
    (hu₀_nonneg : ∀ i, ∀ x ∈ closure Ω, 0 ≤ u₀ i x)
    {u : Fin N → ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : Dockery.IsClassicalSolution Ω m d u₀ u)
    (hu_nonneg : ∀ i, ∀ t ≥ (0 : ℝ), ∀ x ∈ closure Ω, 0 ≤ u i t x)
    (hu_bdd : ∃ C : ℝ, ∀ i, ∀ t ≥ (0 : ℝ), ∀ x ∈ closure Ω, u i t x ≤ C)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hθ : Dockery.IsPositiveSteadyState Ω m (d ⟨0, by omega⟩) θ) {c : ℝ}
    (hS : IntegrableOn (fun t ↦ ∫ x in Ω, (∑ j, u j t x - θ x) ^ 2) (Ioi c))
    (hP : ∀ i : Fin N, i ≠ ⟨0, by omega⟩ →
      IntegrableOn (fun t ↦ ∫ x in Ω, u i t x * ‖fderiv ℝ θ x‖ ^ 2) (Ioi c)) :
    Dockery.ExclusionLimit Ω ⟨0, by omega⟩ u θ := by
  set i₀ : Fin N := ⟨0, by omega⟩ with hi₀
  have hΩo : IsOpen Ω := ((isC2AlphaDomain_iff hn Ω α).1 hΩ).1
  have hcpt : IsCompact (closure Ω) :=
    ((isC2AlphaDomain_iff hn Ω α).1 hΩ).2.1.isCompact_closure
  obtain ⟨C₀, hC₀⟩ := hu_bdd
  set C : ℝ := max C₀ 0 with hC
  have hCnn : 0 ≤ C := le_max_right _ _
  have hu_le : ∀ i, ∀ t ≥ (0 : ℝ), ∀ x ∈ closure Ω, u i t x ≤ C :=
    fun i t ht x hx ↦ (hC₀ i t ht x hx).trans (le_max_left _ _)
  obtain ⟨⟨hθC2, hθcont, Dθ, hDθc, hDθeq, -, -⟩, hθpos⟩ := id hθ
  obtain ⟨Θ₀, hΘ₀⟩ := hcpt.exists_bound_of_continuousOn hθcont
  set Θ : ℝ := max Θ₀ 0 with hΘ
  have hθ_le : ∀ x ∈ closure Ω, |θ x| ≤ Θ := fun x hx ↦ by
    have := hΘ₀ x hx; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _)
  obtain ⟨G₀, hG₀⟩ := hcpt.exists_bound_of_continuousOn hDθc
  set G : ℝ := max G₀ 0 with hG
  have hGnn : 0 ≤ G := le_max_right _ _
  have hDθ_le : ∀ x ∈ Ω, ‖fderiv ℝ θ x‖ ≤ G := fun x hx ↦ by
    rw [← hDθeq hx]; exact (hG₀ x (subset_closure hx)).trans (le_max_left _ _)
  have hfdθ_cont : ContinuousOn (fderiv ℝ θ) Ω :=
    (hDθc.mono subset_closure).congr fun x hx ↦ (hDθeq hx).symm
  obtain ⟨Km, hKm⟩ := hm
  have hmcont : ContinuousOn m (closure Ω) := hKm.continuousOn hα₀
  obtain ⟨M₀, hM₀⟩ := hcpt.exists_bound_of_continuousOn hmcont
  obtain ⟨x₀, hx₀, hDx₀⟩ := exists_fderiv_ne_zero_of_nonconstant hΩo hΩc.isPreconnected
    hθ hm_nc
  -- continuity of the trajectory at a fixed time
  have hu_t : ∀ j, ∀ t ≥ (0 : ℝ), ContinuousOn (u j t) (closure Ω) := fun j t ht ↦
    (hu j).1.comp (f := fun x ↦ (t, x)) (Continuous.continuousOn (by fun_prop))
      fun x hx ↦ ⟨mem_Ici.2 ht, hx⟩
  refine exclusionLimit_of_subseq fun tk htk ↦ ?_
  obtain ⟨φ, hφ, w, hw, hconv⟩ :=
    hA3 hn hα₀ hα₁ hΩ hΩc ⟨Km, hKm⟩ hd_pos hu₀_cont hu₀_nonneg u hu tk htk
  have htk' : Tendsto (fun k ↦ tk (φ k)) atTop atTop := htk.comp hφ.tendsto_atTop
  have hw_cont : ∀ j, ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ w j q.1 q.2)
      (univ ×ˢ Ω) := fun j ↦ (hw j).1.mono (prod_mono subset_rfl subset_closure)
  have hw_t : ∀ j s, ContinuousOn (w j s) (closure Ω) := fun j s ↦
    (hw j).1.comp (f := fun x ↦ (s, x)) (Continuous.continuousOn (by fun_prop))
      fun x hx ↦ ⟨mem_univ _, hx⟩
  -- the limit is nonnegative
  have hw_nonneg : ∀ j s, ∀ x ∈ closure Ω, 0 ≤ w j s x := by
    intro j s x hx
    by_contra hneg
    push Not at hneg
    obtain ⟨k, hk, hk0⟩ := ((hconv s s (-w j s x) (by linarith)).and
      (htk'.eventually (eventually_ge_atTop (-s)))).exists
    have h1 := (hk j s ⟨le_rfl, le_rfl⟩).1 x hx
    have h2 := hu_nonneg j (tk (φ k) + s) (by linarith) x hx
    rw [abs_lt] at h1
    linarith [h1.1]
  -- Step 1: `S_w = θ` on `ℝ × Ω`
  have hθcontΩ : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ θ q.2) (univ ×ˢ Ω) :=
    (hθcont.mono subset_closure).comp continuousOn_snd fun q hq ↦ hq.2
  set K : ℝ := N * C + Θ with hK
  have hKnn : 0 ≤ K := by positivity
  have hSw : ∀ s, ∀ x ∈ Ω, (∑ j, w j s x - θ x) ^ 2 = 0 := by
    refine eq_zero_of_integrable_of_translates hΩo (fun t _ x _ ↦ sq_nonneg _)
      (fun t ht ↦ ?_) hS ?_ htk' ?_
    · refine (ContinuousOn.integrableOn_compact hcpt ?_).mono_set subset_closure
      exact ((continuousOn_finsetSum _ fun j _ ↦ hu_t j t ht.le).sub hθcont).pow 2
    · exact ((continuousOn_finsetSum _ fun j _ ↦ hw_cont j).sub hθcontΩ).pow 2
    · intro a b ε hε
      set e : ℝ := min 1 (ε / (1 + 2 * K)) with he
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
      have hB : |∑ j, u j (tk (φ k) + s) x - θ x| ≤ K := by
        refine (abs_sub _ _).trans (add_le_add ?_ (hθ_le x (subset_closure hx)))
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ j, |u j (tk (φ k) + s) x| ≤ ∑ _j : Fin N, C := Finset.sum_le_sum fun j _ ↦ by
              rw [abs_of_nonneg (hu_nonneg j _ ht0 x (subset_closure hx))]
              exact hu_le j _ ht0 x (subset_closure hx)
          _ = N * C := by simp
      exact abs_sq_sub_sq_lt hKnn hB hBA
  have hSw' : ∀ s, ∀ x ∈ Ω, ∑ j, w j s x = θ x := fun s x hx ↦ by
    have := hSw s x hx
    rw [sq_eq_zero_iff, sub_eq_zero] at this
    exact this
  -- Step 2: `wᵢ |Dθ|² = 0` on `ℝ × Ω` for `i ≠ 1`
  have hwP : ∀ i, i ≠ i₀ → ∀ s, ∀ x ∈ Ω, w i s x * ‖fderiv ℝ θ x‖ ^ 2 = 0 := by
    intro i hi
    refine eq_zero_of_integrable_of_translates hΩo
      (fun t ht x hx ↦ mul_nonneg (hu_nonneg i t ht.le x (subset_closure hx)) (sq_nonneg _))
      (fun t ht ↦ ?_) (hP i hi) ?_ htk' ?_
    · have h1 : IntegrableOn (fun x ↦ u i t x * ‖Dθ x‖ ^ 2) Ω :=
        (ContinuousOn.integrableOn_compact hcpt
          ((hu_t i t ht.le).mul (hDθc.norm.pow 2))).mono_set subset_closure
      exact h1.congr_fun (fun x hx ↦ by simp only [hDθeq hx]) hΩo.measurableSet
    · exact (hw_cont i).mul ((hfdθ_cont.norm.pow 2).comp continuousOn_snd fun q hq ↦ hq.2)
    · intro a b ε hε
      filter_upwards [hconv a b (ε / (G ^ 2 + 1)) (by positivity)] with k hk s hs x hx
      have h1 := (hk i s hs).1 x (subset_closure hx)
      rw [← sub_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖fderiv ℝ θ x‖)]
      have hG2 : ‖fderiv ℝ θ x‖ ^ 2 ≤ G ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hDθ_le x hx) 2
      have hpos : 0 < G ^ 2 + 1 := by positivity
      calc |u i (tk (φ k) + s) x - w i s x| * ‖fderiv ℝ θ x‖ ^ 2
          ≤ |u i (tk (φ k) + s) x - w i s x| * (G ^ 2 + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        _ < ε / (G ^ 2 + 1) * (G ^ 2 + 1) := mul_lt_mul_of_pos_right h1 hpos
        _ = ε := div_mul_cancel₀ _ hpos.ne'
  -- Step 3: strong maximum principle, `wᵢ = 0` on `ℝ × Ω` for `i ≠ 1`
  have hwi : ∀ i, i ≠ i₀ → ∀ s, ∀ x ∈ Ω, w i s x = 0 := by
    intro i hi s x hx
    have hcb : ∃ C' : ℝ, ∀ t : ℝ, ∀ y ∈ Ω, |m y - ∑ j, w j t y| ≤ C' := by
      refine ⟨M₀ + Θ, fun t y hy ↦ ?_⟩
      rw [hSw' t y hy]
      refine (abs_sub _ _).trans (add_le_add ?_ (hθ_le y (subset_closure hy)))
      simpa [Real.norm_eq_abs] using hM₀ y (subset_closure hy)
    have hz0 : w i s x₀ = 0 := by
      have h := hwP i hi s x₀ hx₀
      have hne : ‖fderiv ℝ θ x₀‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hDx₀)
      exact (mul_eq_zero.1 h).resolve_right hne
    exact hSMP hΩo hΩc (d i) (hd_pos i) (fun t y ↦ m y - ∑ j, w j t y) hcb (w i) (hw i).2.1
      (fun t y hy ↦ hw_nonneg i t y (subset_closure hy)) (fun t y hy ↦ (hw i).2.2.2 t y hy)
      s x₀ hx₀ hz0 s le_rfl x hx
  -- Step 4: identification of `w(0)` on `Ω̄`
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
