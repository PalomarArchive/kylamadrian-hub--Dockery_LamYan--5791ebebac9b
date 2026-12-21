/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.WellPosedness.Neumann.PaperLibBridge
public import Dockery.WellPosedness.Neumann.DivergenceAllDims
import PaperLib.Analysis.ParabolicEllipticSchauder.HolderHierarchy
import PaperLib.Analysis.ParabolicEllipticSchauder.NeumannSchauderProof.ParabolicInterpolation

/-!
# Parabolic `C^{δ,δ/2}` interpolation in every dimension `n ≥ 1`

PaperLib's interpolation inequality
`TauCeti.PDE.parabolicHolderNorm_le_add_parabolicC21HolderNorm`
(`‖v‖_δ ≤ ε ‖v‖_{C^{2+δ}} + C ε⁻¹ sup |v|` on `Ω̄ × [0, S]`) is stated on PaperLib's smooth
Neumann domains, available for `n ≥ 2` (`Dockery.Internal.Bridge.neumannBundle`). Its proof uses
the domain only through a uniform `C¹`-to-Lipschitz constant on `Ω̄`. Here:

* `parabolicHolderNorm_le_add_of_lipschitz`: the interpolation inequality on any set `Ω` with
  such a Lipschitz constant (the argument of PaperLib, verbatim up to the domain hypothesis);
* `exists_lipschitz_const_real`, `exists_spatial_lipschitz_const_one`: the Lipschitz constant for
  a set in `ℝ` (resp. `ℝ¹`) with finite boundary — two boundary points of distance `≥ g > 0`
  separate any two points of `Ω̄` whose segment leaves `Ω̄`;
* `exists_interp_all`: the interpolation inequality on a `C^{2,α}` domain for every `n ≥ 1`
  (`n = 1`: the boundary is finite, `Dockery.Internal.N1.frontier_finite_one`).

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §2.1, proof of Proposition 2.1
  (compactness of time translates; input A3).
* O. A. Ladyženskaja, V. A. Solonnikov and N. N. Ural'ceva, *Linear and Quasi-linear Equations of
  Parabolic Type*, AMS, 1968, Ch. II, §3 (interpolation inequalities).
-/

public section

namespace Dockery.Internal.A3All

open Set Filter Topology TauCeti TauCeti.PDE TauCeti.ParabolicSpaceTime
open scoped NNReal Gradient

/-- A preconnected set meeting a closed set `C` and its complement meets `frontier C`. -/
theorem exists_mem_frontier_of_isPreconnected {X : Type*} [TopologicalSpace X] {s C : Set X}
    (hs : IsPreconnected s) (hC : IsClosed C) {x z : X} (hx : x ∈ s) (hxC : x ∈ C)
    (hz : z ∈ s) (hzC : z ∉ C) : ∃ p ∈ s, p ∈ frontier C := by
  by_contra hcon
  push Not at hcon
  have hint : ∀ p ∈ s, p ∈ C → p ∈ interior C := fun p hp hpC ↦ by
    by_contra h
    exact hcon p hp ⟨subset_closure hpC, h⟩
  have hsub : s ⊆ interior C := hs.subset_of_closure_inter_subset isOpen_interior
    ⟨x, hx, hint x hx hxC⟩ fun p ⟨hp1, hp2⟩ ↦
      hint p hp2 (closure_minimal interior_subset hC hp1)
  exact hzC (interior_subset (hsub hz))

/-- A finite subset of `ℝ` has a positive lower bound `g` on the distance of distinct points. -/
theorem exists_pos_le_abs_sub {F : Set ℝ} (hF : F.Finite) :
    ∃ g > (0 : ℝ), ∀ p ∈ F, ∀ q ∈ F, p ≠ q → g ≤ |p - q| := by
  rcases (F.offDiag).eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun p hp q hq hpq ↦ ?_⟩
    have : (p, q) ∈ F.offDiag := ⟨hp, hq, hpq⟩
    rw [h] at this
    exact this.elim
  · obtain ⟨⟨p₀, q₀⟩, h₀, hmin⟩ :=
      Set.exists_min_image _ (fun pq : ℝ × ℝ ↦ |pq.1 - pq.2|) (hF.offDiag) h
    refine ⟨|p₀ - q₀|, abs_pos.2 (sub_ne_zero.2 h₀.2.2), fun p hp q hq hpq ↦ ?_⟩
    exact hmin (p, q) ⟨hp, hq, hpq⟩

/-- **Lipschitz constant on `Ω̄ ⊆ ℝ` with finite boundary**: there is `C ≥ 0` with
`|f x − f y| ≤ C (A + B) |x − y|` on `Ω̄` for every differentiable `f` with `|f| ≤ A` and
`|f'| ≤ B` on `Ω̄`. -/
theorem exists_lipschitz_const_real {Ω : Set ℝ} (hF : (frontier Ω).Finite) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : ℝ → ℝ} {A B : ℝ}, Differentiable ℝ f → 0 ≤ A → 0 ≤ B →
      (∀ x ∈ closure Ω, |f x| ≤ A) → (∀ x ∈ closure Ω, |deriv f x| ≤ B) →
      ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |f x - f y| ≤ C * (A + B) * |x - y| := by
  obtain ⟨g, hg, hgF⟩ := exists_pos_le_abs_sub hF
  refine ⟨max 1 (2 / g), by positivity, fun {f A B} hf hA hB hfA hfB x hx y hy ↦ ?_⟩
  have hC1 : 1 ≤ max 1 (2 / g) := le_max_left _ _
  have hC2 : 2 / g ≤ max 1 (2 / g) := le_max_right _ _
  by_cases hseg : uIcc x y ⊆ closure Ω
  · have h := (convex_uIcc x y).norm_image_sub_le_of_norm_deriv_le (f := f) (C := B)
      (fun z _ ↦ hf z) (fun z hz ↦ by rw [Real.norm_eq_abs]; exact hfB z (hseg hz))
      right_mem_uIcc left_mem_uIcc
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
    calc |f x - f y| ≤ B * |x - y| := h
      _ ≤ max 1 (2 / g) * (A + B) * |x - y| := by
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        nlinarith
  · obtain ⟨z, hz, hzC⟩ := not_subset.1 hseg
    obtain ⟨p, hp, hpF⟩ := exists_mem_frontier_of_isPreconnected isPreconnected_uIcc
      isClosed_closure left_mem_uIcc hx right_mem_uIcc hzC
    obtain ⟨q, hq, hqF⟩ := exists_mem_frontier_of_isPreconnected isPreconnected_uIcc
      isClosed_closure right_mem_uIcc hy left_mem_uIcc hzC
    have hpF' : p ∈ frontier Ω := frontier_closure_subset hpF
    have hqF' : q ∈ frontier Ω := frontier_closure_subset hqF
    have hpz : p ≠ z := fun h ↦ hzC (h ▸ frontier_subset_closure hpF')
    have hqz : q ≠ z := fun h ↦ hzC (h ▸ frontier_subset_closure hqF')
    rw [mem_uIcc] at hz hp hq
    have hpq : p ≠ q := by
      intro hpq
      subst hpq
      apply hpz
      rcases hz with hz | hz <;> rcases hp with hp | hp <;> rcases hq with hq | hq <;> linarith
    have hpqxy : |p - q| ≤ |x - y| := by
      rcases le_total x y with hxy | hxy
      · rw [abs_of_nonpos (by linarith : x - y ≤ 0), abs_le]
        constructor <;>
          rcases hz with hz | hz <;> rcases hp with hp | hp <;> rcases hq with hq | hq <;> linarith
      · rw [abs_of_nonneg (by linarith : 0 ≤ x - y), abs_le]
        constructor <;>
          rcases hz with hz | hz <;> rcases hp with hp | hp <;> rcases hq with hq | hq <;> linarith
    have hgxy : g ≤ |x - y| := (hgF p hpF' q hqF' hpq).trans hpqxy
    have h2A : |f x - f y| ≤ 2 * A := by
      have := abs_sub (f x) (f y)
      linarith [hfA x hx, hfA y hy]
    calc |f x - f y| ≤ 2 * A := h2A
      _ = 2 / g * A * g := by field_simp
      _ ≤ 2 / g * A * |x - y| := mul_le_mul_of_nonneg_left hgxy (by positivity)
      _ ≤ max 1 (2 / g) * (A + B) * |x - y| := by
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        have : 2 / g * A ≤ max 1 (2 / g) * A := mul_le_mul_of_nonneg_right hC2 hA
        nlinarith [le_trans zero_le_one hC1]

/-- `ℝ¹` local notation. -/
local notation "E₁" => EuclideanSpace ℝ (Fin 1)

theorem norm_lineEquiv (t : ℝ) : ‖Dockery.Internal.N1.lineEquiv t‖ = |t| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs,
    Dockery.Internal.N1.lineEquiv_apply, Real.sqrt_sq_eq_abs]

theorem lineEquiv_coord (x : E₁) : Dockery.Internal.N1.lineEquiv (x 0) = x := by
  ext j
  rw [Dockery.Internal.N1.lineEquiv_apply, Subsingleton.elim j 0]

/-- **Lipschitz constant on `Ω̄ ⊆ ℝ¹` with finite boundary** (PaperLib's form of
`exists_spatial_lipschitz_const_of_isSmoothNeumannDomain`). -/
theorem exists_spatial_lipschitz_const_one {Ω : Set E₁} (hF : (frontier Ω).Finite) :
    ∃ C_lip : ℝ, 0 ≤ C_lip ∧
      ∀ {v : E₁ → ℝ} {A B : ℝ}, ContDiff ℝ 1 v → 0 ≤ A → 0 ≤ B →
        (∀ x ∈ closure Ω, |v x| ≤ A) →
        (∀ x ∈ closure Ω, ‖gradient v x‖ ≤ B) →
        ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |v x - v y| ≤ C_lip * (A + B) * ‖x - y‖ := by
  set e := Dockery.Internal.N1.lineEquiv
  have hcl : closure (e ⁻¹' Ω) = e ⁻¹' closure Ω :=
    (e.toHomeomorph.preimage_closure Ω).symm
  have hfr : frontier (e ⁻¹' Ω) = e ⁻¹' frontier Ω :=
    (e.toHomeomorph.preimage_frontier Ω).symm
  have hF' : (frontier (e ⁻¹' Ω)).Finite := by
    rw [hfr]; exact hF.preimage e.injective.injOn
  obtain ⟨C, hC0, hC⟩ := exists_lipschitz_const_real hF'
  refine ⟨C, hC0, fun {v A B} hv hA hB hvA hvB x hx y hy ↦ ?_⟩
  have hvd : Differentiable ℝ v := hv.differentiable one_ne_zero
  have hder : ∀ t, HasDerivAt (fun s ↦ v (e s)) (fderiv ℝ v (e t) (e 1)) t := fun t ↦
    (hvd (e t)).hasFDerivAt.comp_hasDerivAt t e.hasFDerivAt.hasDerivAt
  have hf : Differentiable ℝ (fun s ↦ v (e s)) := fun t ↦ (hder t).differentiableAt
  have hfB : ∀ t ∈ closure (e ⁻¹' Ω), |deriv (fun s ↦ v (e s)) t| ≤ B := by
    intro t ht
    rw [hcl] at ht
    rw [(hder t).deriv]
    calc |fderiv ℝ v (e t) (e 1)| ≤ ‖fderiv ℝ v (e t)‖ * ‖e 1‖ := by
          rw [← Real.norm_eq_abs]; exact (fderiv ℝ v (e t)).le_opNorm _
      _ = ‖gradient v (e t)‖ := by
          rw [norm_lineEquiv, abs_one, mul_one, gradient, LinearIsometryEquiv.norm_map]
      _ ≤ B := hvB _ ht
  have hfA : ∀ t ∈ closure (e ⁻¹' Ω), |v (e t)| ≤ A := fun t ht ↦ by
    rw [hcl] at ht; exact hvA _ ht
  have hx' : x 0 ∈ closure (e ⁻¹' Ω) := by
    rw [hcl]; change e (x 0) ∈ closure Ω; rw [lineEquiv_coord]; exact hx
  have hy' : y 0 ∈ closure (e ⁻¹' Ω) := by
    rw [hcl]; change e (y 0) ∈ closure Ω; rw [lineEquiv_coord]; exact hy
  have h := hC hf hA hB hfA hfB (x 0) hx' (y 0) hy'
  have hxy : ‖x - y‖ = |x 0 - y 0| := by
    rw [← norm_lineEquiv, map_sub, lineEquiv_coord, lineEquiv_coord]
  simp only [lineEquiv_coord, e] at h
  rwa [hxy]

/-- **Interpolation from a Lipschitz constant** (PaperLib's
`parabolicHolderNorm_le_add_parabolicC21HolderNorm`, with the smooth Neumann domain replaced by
its only use, a uniform `C¹`-to-Lipschitz constant `C_lip` on `Ω̄`). -/
theorem parabolicHolderNorm_le_add_of_lipschitz {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {C_lip δ' : ℝ} (hClip_nn : 0 ≤ C_lip)
    (hlip : ∀ {v : EuclideanSpace ℝ (Fin n) → ℝ} {A B : ℝ}, ContDiff ℝ 1 v → 0 ≤ A → 0 ≤ B →
        (∀ x ∈ closure Ω, |v x| ≤ A) →
        (∀ x ∈ closure Ω, ‖gradient v x‖ ≤ B) →
        ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |v x - v y| ≤ C_lip * (A + B) * ‖x - y‖)
    (hδ'0 : 0 < δ') (hδ'half : δ' < 1 / 2) :
    ∃ C_interp : ℝ, 1 ≤ C_interp ∧
      ∀ {S B₀ ε : ℝ} {v : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ},
        0 < S → 0 ≤ B₀ → 0 < ε → ε ≤ 1 →
        MemParabolicC21Holder δ' Ω S v →
        (∀ p ∈ closure (parabolicCylinder Ω S), |v p| ≤ B₀) →
        parabolicHolderNorm δ' Ω S v ≤
          ε * parabolicC21HolderNorm δ' Ω S v + C_interp * ε⁻¹ * B₀ := by
  set C_high : ℝ := 2 * (C_lip * (n : ℝ) + 1)
  have hChigh_ge2 : 2 ≤ C_high := by dsimp [C_high]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  set C_low : ℝ := 5 + 2 * C_lip
  have hClow_ge5 : 5 ≤ C_low := by dsimp [C_low]; linarith
  set C_interp : ℝ := C_high * C_low
  have hCinterp_ge1 : 1 ≤ C_interp := by nlinarith
  refine ⟨C_interp, hCinterp_ge1, fun {S B₀ ε v} hS hB₀ hε0 hε1 hv hsup ↦ ?_⟩
  set M₂ := parabolicC21HolderNorm δ' Ω S v
  have hM₂_nn : 0 ≤ M₂ := by
    rw [show M₂ = parabolicC21HolderNorm δ' Ω S v from rfl, parabolicC21HolderNorm_apply]
    exact ENNReal.toReal_nonneg
  obtain ⟨_, _, _, hsp2, _, _, _, _, _, _⟩ := memParabolicC21Holder_iff.mp hv
  have hgrad_norm := gradient_norm_le_of_memParabolicC21Holder hv
  have hsp_lip : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) S,
      |v (ofCoords x t) - v (ofCoords y t)| ≤ C_lip * (B₀ + (n : ℝ) * M₂) * ‖x - y‖ := by
    intro x hx y hy t ht
    exact hlip ((hsp2 t ht).of_le (by norm_num)) hB₀ (by positivity)
      (fun z hz ↦ hsup (ofCoords z t) (by
        rw [mem_closure_parabolicCylinder_iff hS, space_ofCoords, time_ofCoords]; exact ⟨hz, ht⟩))
      (fun z hz ↦ hgrad_norm z hz t ht) x hx y hy
  have htm_lip := time_lipschitz_of_memParabolicC21Holder hv
  set σ : ℝ := ε / C_high
  have hσ_pos : 0 < σ := div_pos hε0 (by linarith)
  have hσ_le1 : σ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have h1_le_inv : 1 ≤ σ⁻¹ := (one_le_inv₀ hσ_pos).mpr hσ_le1
  have hσσ : σ ≤ σ⁻¹ := hσ_le1.trans h1_le_inv
  set B_sp : ℝ := C_lip * (n : ℝ) * M₂ * σ + (2 + 2 * C_lip) * B₀ * σ⁻¹
  have hBsp_nn : 0 ≤ B_sp := by positivity
  have hsp_bound : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) S,
      |v (ofCoords x t) - v (ofCoords y t)| ≤ B_sp * ‖x - y‖ ^ δ' := by
    intro x hx y hy t ht
    rcases eq_or_lt_of_le (norm_nonneg (x - y)) with hd0 | hd_pos
    · have hxy : x = y := sub_eq_zero.mp (norm_eq_zero.mp hd0.symm)
      subst hxy
      rw [sub_self, abs_zero, sub_self, norm_zero]
      exact mul_nonneg hBsp_nn (Real.rpow_nonneg le_rfl δ')
    · rcases le_or_gt ‖x - y‖ (σ ^ 2) with hd_le | hd_gt
      · have hexp1 : ‖x - y‖ = ‖x - y‖ ^ (1 - δ') * ‖x - y‖ ^ δ' := by
          conv_lhs => rw [← Real.rpow_one ‖x - y‖]
          rw [← Real.rpow_add hd_pos, sub_add_cancel]
        have hr1 : ‖x - y‖ ^ (1 - δ') ≤ (σ ^ 2) ^ (1 - δ') :=
          Real.rpow_le_rpow hd_pos.le hd_le (by linarith)
        have hr2 : (σ ^ 2) ^ (1 - δ') = σ ^ (2 - 2 * δ') := by
          rw [show (σ ^ 2 : ℝ) = σ ^ (2 : ℝ) by norm_num, ← Real.rpow_mul hσ_pos.le]
          congr 1; ring
        have hr3 : σ ^ (2 - 2 * δ') ≤ σ := by
          conv_rhs => rw [← Real.rpow_one σ]
          exact Real.rpow_le_rpow_of_exponent_ge hσ_pos hσ_le1 (by linarith)
        have hd_rpow : ‖x - y‖ ≤ σ * ‖x - y‖ ^ δ' := by
          calc ‖x - y‖
              = ‖x - y‖ ^ (1 - δ') * ‖x - y‖ ^ δ' := hexp1
            _ ≤ σ * ‖x - y‖ ^ δ' := mul_le_mul_of_nonneg_right (hr1.trans (hr2 ▸ hr3))
                  (Real.rpow_nonneg hd_pos.le δ')
        calc |v (ofCoords x t) - v (ofCoords y t)|
            ≤ C_lip * (B₀ + (n : ℝ) * M₂) * ‖x - y‖ := hsp_lip x hx y hy t ht
          _ ≤ C_lip * (B₀ + (n : ℝ) * M₂) * (σ * ‖x - y‖ ^ δ') :=
              mul_le_mul_of_nonneg_left hd_rpow (by positivity)
          _ = (C_lip * (n : ℝ) * M₂ * σ + C_lip * σ * B₀) * ‖x - y‖ ^ δ' := by ring
          _ ≤ B_sp * ‖x - y‖ ^ δ' := by
              have h1 : C_lip * σ * B₀ ≤ (2 + 2 * C_lip) * B₀ * σ⁻¹ := by
                calc C_lip * σ * B₀
                    ≤ (2 + 2 * C_lip) * σ * B₀ := by
                      have : C_lip ≤ 2 + 2 * C_lip := by linarith
                      gcongr
                  _ = (2 + 2 * C_lip) * B₀ * σ := by ring
                  _ ≤ (2 + 2 * C_lip) * B₀ * σ⁻¹ :=
                      mul_le_mul_of_nonneg_left hσσ (by positivity)
              exact mul_le_mul_of_nonneg_right (by dsimp [B_sp]; linarith)
                (Real.rpow_nonneg hd_pos.le δ')
      · have hr1 : (σ ^ 2) ^ δ' ≤ ‖x - y‖ ^ δ' :=
          Real.rpow_le_rpow (sq_pos_of_pos hσ_pos).le hd_gt.le hδ'0.le
        have hinv1 : 1 ≤ σ⁻¹ * (σ ^ 2) ^ δ' := by
          have hr2 : (σ ^ 2) ^ δ' = σ ^ (2 * δ') := by
            rw [show (σ ^ 2 : ℝ) = σ ^ (2 : ℝ) by norm_num, ← Real.rpow_mul hσ_pos.le]
          have hr3 : σ ^ (1 : ℝ) ≤ σ ^ (2 * δ') :=
            Real.rpow_le_rpow_of_exponent_ge hσ_pos hσ_le1 (by linarith)
          rw [hr2]
          calc (1 : ℝ) = σ⁻¹ * σ := (inv_mul_cancel₀ hσ_pos.ne').symm
            _ = σ⁻¹ * σ ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ ≤ σ⁻¹ * σ ^ (2 * δ') := mul_le_mul_of_nonneg_left hr3 (by positivity)
        have h2B : |v (ofCoords x t) - v (ofCoords y t)| ≤ 2 * B₀ := by
          have hxt := hsup (ofCoords x t) (by
            rw [mem_closure_parabolicCylinder_iff hS, space_ofCoords, time_ofCoords]
            exact ⟨hx, ht⟩)
          have hyt := hsup (ofCoords y t) (by
            rw [mem_closure_parabolicCylinder_iff hS, space_ofCoords, time_ofCoords]
            exact ⟨hy, ht⟩)
          linarith [abs_sub (v (ofCoords x t)) (v (ofCoords y t))]
        calc |v (ofCoords x t) - v (ofCoords y t)|
            ≤ 2 * B₀ * 1 := by linarith
          _ ≤ 2 * B₀ * (σ⁻¹ * (σ ^ 2) ^ δ') :=
              mul_le_mul_of_nonneg_left hinv1 (by positivity)
          _ ≤ 2 * B₀ * (σ⁻¹ * ‖x - y‖ ^ δ') :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr1 (by positivity))
                (by positivity)
          _ = 2 * B₀ * σ⁻¹ * ‖x - y‖ ^ δ' := by ring
          _ ≤ B_sp * ‖x - y‖ ^ δ' := by
              have hle : 2 * B₀ * σ⁻¹ ≤ B_sp := by
                have h1 : 0 ≤ C_lip * (n : ℝ) * M₂ * σ := by positivity
                have h2 : 0 ≤ 2 * C_lip * B₀ * σ⁻¹ := by positivity
                have h3 : B_sp =
                    C_lip * (n : ℝ) * M₂ * σ + 2 * B₀ * σ⁻¹ + 2 * C_lip * B₀ * σ⁻¹ := by
                  dsimp [B_sp]; ring
                linarith
              exact mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hd_pos.le δ')
  set B_tm : ℝ := M₂ * σ + 2 * B₀ * σ⁻¹
  have hBtm_nn : 0 ≤ B_tm := by positivity
  have htm_bound : ∀ x ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) S, ∀ s ∈ Icc (0 : ℝ) S,
      |v (ofCoords x t) - v (ofCoords x s)| ≤ B_tm * |t - s| ^ (δ' / 2) := by
    intro x hx t ht s hs
    rcases eq_or_lt_of_le (abs_nonneg (t - s)) with hd0 | hd_pos
    · have hts : t = s := sub_eq_zero.mp (abs_eq_zero.mp hd0.symm)
      subst hts
      rw [sub_self, abs_zero]
      exact mul_nonneg hBtm_nn (Real.rpow_nonneg (abs_nonneg _) (δ' / 2))
    · rcases le_or_gt |t - s| (σ ^ 4) with hd_le | hd_gt
      · have hexp1 : |t - s| = |t - s| ^ (1 - δ' / 2) * |t - s| ^ (δ' / 2) := by
          conv_lhs => rw [← Real.rpow_one |t - s|]
          rw [← Real.rpow_add hd_pos, sub_add_cancel]
        have hr1 : |t - s| ^ (1 - δ' / 2) ≤ (σ ^ 4) ^ (1 - δ' / 2) :=
          Real.rpow_le_rpow hd_pos.le hd_le (by linarith)
        have hr2 : (σ ^ 4) ^ (1 - δ' / 2) = σ ^ (4 - 2 * δ') := by
          rw [show (σ ^ 4 : ℝ) = σ ^ (4 : ℝ) by norm_num, ← Real.rpow_mul hσ_pos.le]
          congr 1; ring
        have hr3 : σ ^ (4 - 2 * δ') ≤ σ := by
          conv_rhs => rw [← Real.rpow_one σ]
          exact Real.rpow_le_rpow_of_exponent_ge hσ_pos hσ_le1 (by linarith)
        have hd_rpow : |t - s| ≤ σ * |t - s| ^ (δ' / 2) := by
          calc |t - s|
              = |t - s| ^ (1 - δ' / 2) * |t - s| ^ (δ' / 2) := hexp1
            _ ≤ σ * |t - s| ^ (δ' / 2) := mul_le_mul_of_nonneg_right (hr1.trans (hr2 ▸ hr3))
                  (Real.rpow_nonneg hd_pos.le (δ' / 2))
        calc |v (ofCoords x t) - v (ofCoords x s)|
            ≤ M₂ * |t - s| := htm_lip x hx t ht s hs
          _ ≤ M₂ * (σ * |t - s| ^ (δ' / 2)) := mul_le_mul_of_nonneg_left hd_rpow hM₂_nn
          _ = M₂ * σ * |t - s| ^ (δ' / 2) := by ring
          _ ≤ B_tm * |t - s| ^ (δ' / 2) := by
              have hle : M₂ * σ ≤ B_tm := by
                dsimp [B_tm]; linarith [show 0 ≤ 2 * B₀ * σ⁻¹ by positivity]
              exact mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hd_pos.le (δ' / 2))
      · have hr1 : (σ ^ 4) ^ (δ' / 2) ≤ |t - s| ^ (δ' / 2) :=
          Real.rpow_le_rpow (pow_pos hσ_pos 4).le hd_gt.le (by positivity)
        have hinv1 : 1 ≤ σ⁻¹ * (σ ^ 4) ^ (δ' / 2) := by
          have hr2 : (σ ^ 4) ^ (δ' / 2) = σ ^ (2 * δ') := by
            rw [show (σ ^ 4 : ℝ) = σ ^ (4 : ℝ) by norm_num, ← Real.rpow_mul hσ_pos.le]
            congr 1; ring
          have hr3 : σ ^ (1 : ℝ) ≤ σ ^ (2 * δ') :=
            Real.rpow_le_rpow_of_exponent_ge hσ_pos hσ_le1 (by linarith)
          rw [hr2]
          calc (1 : ℝ) = σ⁻¹ * σ := (inv_mul_cancel₀ hσ_pos.ne').symm
            _ = σ⁻¹ * σ ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ ≤ σ⁻¹ * σ ^ (2 * δ') := mul_le_mul_of_nonneg_left hr3 (by positivity)
        have h2B : |v (ofCoords x t) - v (ofCoords x s)| ≤ 2 * B₀ := by
          have hxt := hsup (ofCoords x t) (by
            rw [mem_closure_parabolicCylinder_iff hS, space_ofCoords, time_ofCoords]
            exact ⟨hx, ht⟩)
          have hxs := hsup (ofCoords x s) (by
            rw [mem_closure_parabolicCylinder_iff hS, space_ofCoords, time_ofCoords]
            exact ⟨hx, hs⟩)
          linarith [abs_sub (v (ofCoords x t)) (v (ofCoords x s))]
        calc |v (ofCoords x t) - v (ofCoords x s)|
            ≤ 2 * B₀ * 1 := by linarith
          _ ≤ 2 * B₀ * (σ⁻¹ * (σ ^ 4) ^ (δ' / 2)) :=
              mul_le_mul_of_nonneg_left hinv1 (by positivity)
          _ ≤ 2 * B₀ * (σ⁻¹ * |t - s| ^ (δ' / 2)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr1 (by positivity))
                (by positivity)
          _ = 2 * B₀ * σ⁻¹ * |t - s| ^ (δ' / 2) := by ring
          _ ≤ B_tm * |t - s| ^ (δ' / 2) := by
              have hle : 2 * B₀ * σ⁻¹ ≤ B_tm := by
                have h1 : 0 ≤ M₂ * σ := by positivity
                dsimp [B_tm]; linarith
              exact mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hd_pos.le (δ' / 2))
  have hnorm_le := parabolicHolderNorm_le_of_spatial_and_time_rpow hδ'0 hS hB₀ hBsp_nn hBtm_nn
    (fun x hx t ht ↦ hsup (ofCoords x t) (by
      rw [mem_closure_parabolicCylinder_iff hS, space_ofCoords, time_ofCoords]; exact ⟨hx, ht⟩))
    hsp_bound htm_bound
  have hM₂_term : (C_lip * (n : ℝ) * M₂ * σ + M₂ * σ) ≤ ε * M₂ := by
    have hcoeff : (C_lip * (n : ℝ) + 1) ≤ C_high := by dsimp [C_high]; linarith
    calc (C_lip * (n : ℝ) * M₂ * σ + M₂ * σ)
        = (C_lip * (n : ℝ) + 1) * M₂ * (ε / C_high) := by dsimp [σ]; ring
      _ = ((C_lip * (n : ℝ) + 1) / C_high) * (ε * M₂) := by ring
      _ ≤ 1 * (ε * M₂) := mul_le_mul_of_nonneg_right
            ((div_le_one (by linarith)).mpr hcoeff) (by positivity)
      _ = ε * M₂ := one_mul _
  have hB₀_term : B₀ + ((2 + 2 * C_lip) * B₀ * σ⁻¹ + 2 * B₀ * σ⁻¹) ≤ C_interp * ε⁻¹ * B₀ := by
    have hinv_eq : σ⁻¹ = C_high * ε⁻¹ := by dsimp [σ]; rw [inv_div, div_eq_mul_inv]
    calc B₀ + ((2 + 2 * C_lip) * B₀ * σ⁻¹ + 2 * B₀ * σ⁻¹)
        ≤ 1 * (B₀ * σ⁻¹) + ((4 + 2 * C_lip) * (B₀ * σ⁻¹)) := by
          have : B₀ ≤ B₀ * σ⁻¹ := le_mul_of_one_le_right hB₀ h1_le_inv
          linarith
      _ = C_low * (B₀ * (C_high * ε⁻¹)) := by dsimp [C_low]; rw [hinv_eq]; ring
      _ = C_interp * ε⁻¹ * B₀ := by dsimp [C_interp]; ring
  calc parabolicHolderNorm δ' Ω S v
      ≤ B₀ + (B_sp + B_tm) := hnorm_le
    _ = (C_lip * (n : ℝ) * M₂ * σ + M₂ * σ) +
          (B₀ + ((2 + 2 * C_lip) * B₀ * σ⁻¹ + 2 * B₀ * σ⁻¹)) := by
        dsimp [B_sp, B_tm]; ring
    _ ≤ ε * M₂ + C_interp * ε⁻¹ * B₀ := add_le_add hM₂_term hB₀_term

/-- **Interpolation inequality on a `C^{2,α}` domain, every `n ≥ 1`**:
`‖v‖_{C^{δ,δ/2}} ≤ ε ‖v‖_{C^{2+δ,1+δ/2}} + C ε⁻¹ sup |v|` on `Ω̄ × [0, S]`, with `C` depending
only on `Ω` and `δ` (`n ≥ 2`: PaperLib; `n = 1`: finite boundary). -/
theorem exists_interp_all {n : ℕ} {hn : 0 < n} {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2AlphaDomain hn Ω α) {δ : ℝ} (hδ0 : 0 < δ)
    (hδh : δ < 1 / 2) :
    ∃ C_interp : ℝ, 1 ≤ C_interp ∧
      ∀ {S B₀ ε : ℝ} {v : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ},
        0 < S → 0 ≤ B₀ → 0 < ε → ε ≤ 1 →
        MemParabolicC21Holder δ Ω S v →
        (∀ p ∈ closure (parabolicCylinder Ω S), |v p| ≤ B₀) →
        parabolicHolderNorm δ Ω S v ≤
          ε * parabolicC21HolderNorm δ Ω S v + C_interp * ε⁻¹ * B₀ := by
  obtain rfl | hn2 : n = 1 ∨ 2 ≤ n := by omega
  · obtain ⟨C_lip, hC0, hlip⟩ :=
      exists_spatial_lipschitz_const_one (Dockery.Internal.N1.frontier_finite_one hΩ)
    exact parabolicHolderNorm_le_add_of_lipschitz hC0 hlip hδ0 hδh
  · have h := parabolicHolderNorm_le_add_parabolicC21HolderNorm
      (Dockery.Internal.Bridge.isSmoothNeumannDomain_neumannBundle hn2 hα₀ hα₁ hΩ) hδ0 hδh
    simpa only [Dockery.Internal.Bridge.neumannBundle_interiorSet] using h

end Dockery.Internal.A3All
