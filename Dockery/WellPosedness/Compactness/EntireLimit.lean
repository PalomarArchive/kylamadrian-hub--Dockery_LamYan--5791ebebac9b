/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.WellPosedness.Compactness.Limit

/-!
# The entire limit solution

`exists_entire_limit`: let `u` solve (1.1) on `(t₀, ∞) × Ω` (`HasDerivAt` form) with a Neumann
trace, and let every species satisfy uniform window bounds (`HasUniformWindowBounds Ω t₀`).
Then for every `t_k → ∞` there are a subsequence and an entire classical solution `w` of (1.1)
on `ℝ × Ω` with Neumann trace on `ℝ × ∂Ω` such that `u(t_{φ k} + ·) → w` uniformly on every
`[a, b] × Ω̄` and `∇u(t_{φ k} + ·) → ∇w` uniformly on every `[a, b] × Ω` — the conclusion of
`Dockery.InputA3`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §1, (1.1); §2.1, proof of Proposition 2.1
  (compactness of time translates).
-/

public section

namespace Dockery.Internal.A3

open Set Filter Topology TauCeti.PDE ReactionDiffusionLib.LamLou
open scoped NNReal Laplacian

variable {n : ℕ}

/-- `𝔼` is `EuclideanSpace ℝ (Fin n)` for the ambient `n`. -/
local macro "𝔼" : term => `(EuclideanSpace ℝ (Fin $(Lean.mkIdent `n)))

/-- **Entire limits of time translates** (conclusion of `Dockery.InputA3`), assuming uniform
window bounds for every species. -/
theorem exists_entire_limit {Ω : Set 𝔼} (hΩo : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    {N : ℕ} {m : 𝔼 → ℝ} (hm : ContinuousOn m Ω) {d : Fin N → ℝ} {u : Fin N → ℝ → 𝔼 → ℝ}
    {t₀ : ℝ} (hN : ∀ i, Dockery.HasNeumannTrace (Ioi t₀) Ω (u i))
    (heq : ∀ i, ∀ t > t₀, ∀ x ∈ Ω, HasDerivAt (fun s ↦ u i s x)
      (d i * Δ (u i t) x + (m x - ∑ j, u j t x) * u i t x) t)
    (hB : ∀ i, HasUniformWindowBounds Ω t₀ (u i)) (tk : ℕ → ℝ)
    (htk : Tendsto tk atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w : Fin N → ℝ → 𝔼 → ℝ,
      (∀ i, ContinuousOn (fun q : ℝ × 𝔼 ↦ w i q.1 q.2) (univ ×ˢ closure Ω) ∧
        Dockery.IsParabolicC21On univ Ω (w i) ∧ Dockery.HasNeumannTrace univ Ω (w i) ∧
        ∀ t : ℝ, ∀ x ∈ Ω,
          deriv (fun s ↦ w i s x) t = d i * Δ (w i t) x + (m x - ∑ j, w j t x) * w i t x) ∧
      ∀ a b : ℝ, ∀ ε > (0 : ℝ), ∀ᶠ k in atTop, ∀ i, ∀ s ∈ Icc a b,
        (∀ x ∈ closure Ω, |u i (tk (φ k) + s) x - w i s x| < ε) ∧
        ∀ x ∈ Ω, ‖fderiv ℝ (u i (tk (φ k) + s)) x - fderiv ℝ (w i s) x‖ < ε := by
  choose Dz D2z C β hβ hder hbd using hB
  let J : Fin N → ℝ → 𝔼 → Jet n := fun i s x ↦ (u i s x, Dz i s x, D2z i s x)
  obtain ⟨φ, hφ, G, R, hG, hGR', hGR, hGc⟩ := exists_subseq_jet (J := J) hΩc hβ hbd tk htk
  have hTt : Tendsto (fun k ↦ tk (φ k)) atTop atTop := htk.comp hφ.tendsto_atTop
  have hTev : ∀ c : ℝ, ∀ᶠ k in atTop, c ≤ tk (φ k) := fun c ↦ hTt.eventually_ge_atTop c
  let w : Fin N → ℝ → 𝔼 → ℝ := fun i s x ↦ (G (s, x) i).1
  let Dw : Fin N → ℝ → 𝔼 → 𝔼 →L[ℝ] ℝ := fun i s x ↦ (G (s, x) i).2.1
  let D2w : Fin N → ℝ → 𝔼 → 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ := fun i s x ↦ (G (s, x) i).2.2
  have hc0 : ∀ i, Continuous fun v : Fin N → Jet n ↦ (v i).1 := fun i ↦
    continuous_fst.comp (continuous_apply i)
  have hc1 : ∀ i, Continuous fun v : Fin N → Jet n ↦ (v i).2.1 := fun i ↦
    (continuous_fst.comp continuous_snd).comp (continuous_apply i)
  have hc2 : ∀ i, Continuous fun v : Fin N → Jet n ↦ (v i).2.2 := fun i ↦
    (continuous_snd.comp continuous_snd).comp (continuous_apply i)
  -- pointwise and sliced uniform convergence
  have hpt : ∀ s, ∀ x ∈ closure Ω,
      Tendsto (fun k i ↦ J i (tk (φ k) + s) x) atTop (𝓝 (G (s, x))) := by
    intro s x hx
    obtain ⟨j, hj⟩ := exists_nat_mem_Ioo s
    exact (hG j).tendsto_at ⟨Ioo_subset_Icc_self hj, hx⟩
  have hsl : ∀ s, TendstoUniformlyOn (fun k y i ↦ J i (tk (φ k) + s) y) (fun y ↦ G (s, y))
      atTop (closure Ω) := by
    intro s
    obtain ⟨j, hj⟩ := exists_nat_mem_Ioo s
    exact ((hG j).comp fun y : 𝔼 ↦ (s, y)).mono fun y hy ↦ ⟨Ioo_subset_Icc_self hj, hy⟩
  have htl : ∀ x ∈ closure Ω, ∀ j : ℕ, TendstoUniformlyOn
      (fun k s i ↦ J i (tk (φ k) + s) x) (fun s ↦ G (s, x)) atTop (Icc (-(j : ℝ)) j) := by
    intro x hx j
    exact ((hG j).comp fun s : ℝ ↦ (s, x)).mono fun s hs ↦ ⟨hs, hx⟩
  have hGcΩ : ContinuousOn G (univ ×ˢ Ω) := hGc.mono (prod_mono subset_rfl subset_closure)
  have hGs : ∀ s, ContinuousOn (fun y ↦ G (s, y)) (closure Ω) := fun s ↦
    hGc.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦ ⟨trivial, hy⟩
  -- spatial derivatives of the limit
  have hwD : ∀ i s, ∀ x ∈ Ω, HasFDerivAt (w i s) (Dw i s x) x := by
    intro i s x hx
    have hU := (tendstoUniformlyOn_iff_tendstoUniformlyOnFilter.1
      (tendstoUniformlyOn_of_norm_sub_le (π := fun v : Fin N → Jet n ↦ (v i).2.1)
        (fun v v' ↦ norm_jet_snd_fst_sub_le v v' i) (hsl s))).mono_right
      (le_principal_iff.2 (mem_of_superset (hΩo.mem_nhds hx) subset_closure))
    refine hasFDerivAt_of_tendstoUniformlyOnFilter (f := fun k ↦ u i (tk (φ k) + s)) hU ?_ ?_
    · filter_upwards [(hTev (t₀ - s)).prod_mk (hΩo.mem_nhds hx)] with q hq
      exact (hder i _ (by linarith [hq.1]) q.2 hq.2).1
    · filter_upwards [hΩo.mem_nhds hx] with y hy
      exact ((hc0 i).tendsto _).comp (hpt s y (subset_closure hy))
  have hwD2 : ∀ i s, ∀ x ∈ Ω, HasFDerivAt (Dw i s) (D2w i s x) x := by
    intro i s x hx
    have hU := (tendstoUniformlyOn_iff_tendstoUniformlyOnFilter.1
      (tendstoUniformlyOn_of_norm_sub_le (π := fun v : Fin N → Jet n ↦ (v i).2.2)
        (fun v v' ↦ norm_jet_snd_snd_sub_le v v' i) (hsl s))).mono_right
      (le_principal_iff.2 (mem_of_superset (hΩo.mem_nhds hx) subset_closure))
    refine hasFDerivAt_of_tendstoUniformlyOnFilter (f := fun k ↦ Dz i (tk (φ k) + s)) hU ?_ ?_
    · filter_upwards [(hTev (t₀ - s)).prod_mk (hΩo.mem_nhds hx)] with q hq
      exact (hder i _ (by linarith [hq.1]) q.2 hq.2).2
    · filter_upwards [hΩo.mem_nhds hx] with y hy
      exact ((hc1 i).tendsto _).comp (hpt s y (subset_closure hy))
  -- time derivative of the limit
  have hwt : ∀ i, ∀ x ∈ Ω, ∀ s, HasDerivAt (fun s ↦ w i s x)
      (d i * bilinTrace (D2w i s x) + (m x - ∑ j, w j s x) * w i s x) s := by
    intro i x hx s
    have hx' : x ∈ closure Ω := subset_closure hx
    let Ψ : (Fin N → Jet n) → ℝ := fun v ↦
      d i * bilinTrace (v i).2.2 + (m x - ∑ j, (v j).1) * (v i).1
    have hΨ : Continuous Ψ :=
      (continuous_const.mul (continuous_bilinTrace.comp (hc2 i))).add
        ((continuous_const.sub (continuous_finsetSum _ fun j _ ↦ hc0 j)).mul (hc0 i))
    obtain ⟨j, hj⟩ := exists_nat_mem_Ioo s
    have hU : TendstoUniformlyOn (fun k s' ↦ Ψ (fun i ↦ J i (tk (φ k) + s') x))
        (fun s' ↦ Ψ (G (s', x))) atTop (Icc (-(j : ℝ)) j) := by
      refine tendstoUniformlyOn_comp_of_norm_le hΨ (R := R) ?_
        (fun s' _ ↦ hGR (s', x) ⟨trivial, hx'⟩) (htl x hx' j)
      filter_upwards [hGR' j] with k hk s' hs'
      exact hk (s', x) ⟨hs', hx'⟩
    refine hasDerivAt_of_tendstoUniformlyOnFilter (f := fun k s' ↦ u i (tk (φ k) + s') x)
      ((tendstoUniformlyOn_iff_tendstoUniformlyOnFilter.1 hU).mono_right
        (le_principal_iff.2 (Icc_mem_nhds hj.1 hj.2))) ?_ ?_
    · filter_upwards [(hTev (t₀ + 1 - s)).prod_mk
        (Ioo_mem_nhds (show s - 1 < s by linarith) (show s < s + 1 by linarith))] with q hq
      have hT : t₀ < tk (φ q.1) + q.2 := by linarith [hq.1, hq.2.1]
      refine (HasDerivAt.comp_const_add (tk (φ q.1)) q.2 (heq i _ hT x hx)).congr_deriv ?_
      rw [laplacian_eq_bilinTrace, fderiv_fderiv_eq hΩo (fun y hy ↦ (hder i _ hT.le y hy).1) hx
        (hder i _ hT.le x hx).2]
    · exact Eventually.of_forall fun s' ↦ ((hc0 i).tendsto _).comp (hpt s' x hx')
  refine ⟨φ, hφ, w, fun i ↦ ⟨(hc0 i).comp_continuousOn hGc, ⟨fun t _ x hx ↦
    (hwt i x hx t).differentiableAt, fun t _ ↦ contDiffOn_two_of_hasFDerivAt hΩo (hwD i t)
    (hwD2 i t) ((hc2 i).comp_continuousOn ((hGs t).mono subset_closure)),
    (hc0 i).comp_continuousOn hGcΩ, ?_, ?_, ?_⟩, ?_, fun t x hx ↦ ?_⟩, ?_⟩
  · -- continuity of `∂ₜ w`
    refine ContinuousOn.congr ?_ fun q hq ↦ (hwt i q.2 hq.2 q.1).deriv
    refine ((continuous_const.mul (continuous_bilinTrace.comp (hc2 i))).comp_continuousOn
      hGcΩ).add (((hm.comp continuousOn_snd
        fun q (hq : q ∈ (univ : Set ℝ) ×ˢ Ω) ↦ hq.2).sub ?_).mul
        ((hc0 i).comp_continuousOn hGcΩ))
    exact continuousOn_finsetSum _ fun j _ ↦ (hc0 j).comp_continuousOn hGcΩ
  · -- continuity of `D_x w`
    exact ((hc1 i).comp_continuousOn hGcΩ).congr fun q hq ↦ (hwD i q.1 q.2 hq.2).fderiv
  · -- continuity of `D_x² w`
    exact continuousOn_iteratedFDeriv_two_of_eq (f := fun q : ℝ × 𝔼 ↦ w i q.1) (p := Prod.snd)
      ((hc2 i).comp_continuousOn hGcΩ) fun q hq ↦
        fderiv_fderiv_eq hΩo (hwD i q.1) hq.2 (hwD2 i q.1 q.2 hq.2)
  · -- Neumann trace of `w`
    refine ⟨Dw i, (hc1 i).comp_continuousOn hGc, fun t _ x hx ↦ (hwD i t x hx).fderiv.symm, ?_⟩
    intro s _ x hx
    obtain ⟨Dz', hDz'c, hDz'eq, hDz'0⟩ := hN i
    have hagree : ∀ t > t₀, EqOn (Dz i t) (Dz' t) (closure Ω) := by
      intro t ht
      refine EqOn.of_subset_closure (fun y hy ↦ (hder i t ht.le y hy).1.fderiv.symm.trans
        (hDz'eq t ht hy).symm) ?_ ?_ subset_closure subset_rfl
      · have hJ : ContinuousOn (J i t) (closure Ω) := by
          refine continuousOn_of_modulus (X := 𝔼) (F := Jet n)
            (tendsto_holderModulus (C := 2 * |C i|) (hβ i)) fun y hy y' hy' ↦ ?_
          have h := (norm_sub_le_of_window (V := Jet n) (hβ i) (hbd i) ht.le ht.le hy hy').2
          rw [sub_self, abs_zero, max_eq_left (norm_nonneg _)] at h
          rw [dist_eq_norm]
          exact h
        exact (continuous_fst.comp continuous_snd).comp_continuousOn hJ
      · exact hDz'c.comp (continuous_const.prodMk continuous_id).continuousOn
          fun y hy ↦ ⟨ht, hy⟩
    have hlim : Tendsto (fun k ↦ Dz i (tk (φ k) + s) x (-inwardUnitNormal Ω x)) atTop
        (𝓝 (Dw i s x (-inwardUnitNormal Ω x))) :=
      ((continuous_id.clm_apply continuous_const).tendsto _).comp
        (((hc1 i).tendsto _).comp (hpt s x (frontier_subset_closure hx)))
    refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
    filter_upwards [hTev (t₀ + 1 - s)] with k hk
    have hT : t₀ < tk (φ k) + s := by linarith
    rw [hagree _ hT (frontier_subset_closure hx), hDz'0 _ hT x hx]
  · -- the equation for `w`
    rw [(hwt i x hx t).deriv, laplacian_eq_bilinTrace,
      fderiv_fderiv_eq hΩo (hwD i t) hx (hwD2 i t x hx)]
  · -- uniform convergence of `u` and `∇u`
    intro a b ε hε
    obtain ⟨j, hj⟩ := exists_nat_ge (max |a| |b|)
    have hsub : Icc a b ⊆ Icc (-(j : ℝ)) j := fun s hs ↦
      ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hs.1],
        by linarith [le_abs_self b, le_max_right |a| |b|, hs.2]⟩
    filter_upwards [(Metric.tendstoUniformlyOn_iff (f := G)
      (F := fun k p i ↦ J i (tk (φ k) + p.1) p.2)).1 (hG j) ε hε, hTev (t₀ + j)]
      with k hk hkT i s hs
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have h0 := hk (s, x) ⟨hsub hs, hx⟩
      rw [dist_comm] at h0
      have h : ‖(fun i ↦ J i (tk (φ k) + s) x) - G (s, x)‖ < ε :=
        (dist_eq_norm (fun i ↦ J i (tk (φ k) + s) x) (G (s, x))).symm.trans_lt h0
      have h' := norm_jet_fst_sub_le (fun i ↦ J i (tk (φ k) + s) x) (G (s, x)) i
      rw [Real.norm_eq_abs] at h'
      exact h'.trans_lt h
    · have h0 := hk (s, x) ⟨hsub hs, subset_closure hx⟩
      rw [dist_comm] at h0
      have h : ‖(fun i ↦ J i (tk (φ k) + s) x) - G (s, x)‖ < ε :=
        (dist_eq_norm (fun i ↦ J i (tk (φ k) + s) x) (G (s, x))).symm.trans_lt h0
      have hT : t₀ ≤ tk (φ k) + s := by linarith [(hsub hs).1]
      rw [(hder i _ hT x hx).1.fderiv, (hwD i s x hx).fderiv]
      exact (norm_jet_snd_fst_sub_le (fun i ↦ J i (tk (φ k) + s) x) (G (s, x)) i).trans_lt h

end Dockery.Internal.A3
