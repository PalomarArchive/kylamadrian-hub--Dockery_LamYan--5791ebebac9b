/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Mixture.Dissipation.Integrand
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Regularity of the test functions `θGᵢ` and `R` at a fixed time

At a fixed positive time, `θGᵢ = c₀m₊(1 − 1/ρ) + θΨᵢ(θ/m₊, w/θ)` and `R = ∑ wᵢ/θ − 1` are smooth
functions `Φ(θ, w)` of the point values `p = (θ, w₁, …, w_N)` on the open set where all of them
are positive (`Ψ` is `C²` there by Input E1). Since `p` is `C¹` in `Ω`, continuous on the compact
`Ω̄` with values in that open set, and has bounded derivative on `Ω`, so is `Φ ∘ p`: these are the
hypotheses of the integrations by parts in space behind `−ℋ'` (joint paper, (C.3)).

## Main statements

* `Dockery.Proof.regular_comp`: chain rule bound on a compact image.
* `Dockery.Proof.SliceData`, `Dockery.Proof.SliceData.regular_gTil`,
  `Dockery.Proof.SliceData.regular_rho`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, Appendix C,
  §C.2, (C.3).
-/

public section

namespace Dockery.Proof

open Set Finset Topology InnerProductSpace

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **`Φ ∘ p` is regular.** If `Φ` is `C¹` on an open `U`, `p` is `C¹` on the open `Ω`,
continuous on the compact `Ω̄` with `p(Ω̄) ⊆ U` and `‖Dp‖ ≤ B` on `Ω`, then `Φ ∘ p` is `C¹` on `Ω`,
continuous on `Ω̄`, and has bounded derivative on `Ω`. -/
theorem regular_comp {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {Ω : Set E}
    (hΩo : IsOpen Ω) (hcpt : IsCompact (closure Ω)) {U : Set P} (hU : IsOpen U) {Φ : P → ℝ}
    (hΦ : ContDiffOn ℝ 1 Φ U) {p : E → P} (hp : ContDiffOn ℝ 1 p Ω)
    (hpc : ContinuousOn p (closure Ω)) (hpU : MapsTo p (closure Ω) U) {B : ℝ}
    (hDp : ∀ x ∈ Ω, ‖fderiv ℝ p x‖ ≤ B) :
    ContDiffOn ℝ 1 (fun x ↦ Φ (p x)) Ω ∧ ContinuousOn (fun x ↦ Φ (p x)) (closure Ω) ∧
      ∃ C, ∀ x ∈ Ω, ‖fderiv ℝ (fun x ↦ Φ (p x)) x‖ ≤ C := by
  have hpU' : MapsTo p Ω U := hpU.mono_left subset_closure
  refine ⟨hΦ.comp hp hpU', hΦ.continuousOn.comp hpc hpU, ?_⟩
  have hK : IsCompact (p '' closure Ω) := hcpt.image_of_continuousOn hpc
  have hDΦ : ContinuousOn (fderiv ℝ Φ) U := hΦ.continuousOn_fderiv_of_isOpen hU le_rfl
  obtain ⟨C₁, hC₁⟩ := hK.exists_bound_of_continuousOn (hDΦ.mono (image_subset_iff.2 hpU))
  refine ⟨max C₁ 0 * max B 0, fun x hx ↦ ?_⟩
  have hΦd : DifferentiableAt ℝ Φ (p x) :=
    (hΦ.contDiffAt (hU.mem_nhds (hpU' hx))).differentiableAt one_ne_zero
  have hpd : DifferentiableAt ℝ p x :=
    (hp.contDiffAt (hΩo.mem_nhds hx)).differentiableAt one_ne_zero
  have e : fderiv ℝ (fun x ↦ Φ (p x)) x = (fderiv ℝ Φ (p x)).comp (fderiv ℝ p x) :=
    fderiv_comp x hΦd hpd
  rw [e]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _)
    (le_max_right _ _))
  · exact (hC₁ _ ⟨x, subset_closure hx, rfl⟩).trans (le_max_left _ _)
  · exact (hDp x hx).trans (le_max_left _ _)

/-- `Ψᵢ = DΨ(·)[(0, eᵢ)]` is `C¹` on `(0, ∞) × (0, ∞)^N` (Input E1). -/
theorem contDiffOn_psiI (hE1 : Dockery.InputE1) {k : Fin N → ℝ} {κ : ℝ} {i₀ : Fin N}
    (hk : RateData k κ i₀) (i : Fin N) : ContDiffOn ℝ 1 (fun q ↦ psiI k q i) (posDom N) := by
  have h2 : ContDiffOn ℝ 2 (psiFun k) (posDom N) := (hE1 k i₀ hk.zero hk.pos).1
  exact (h2.fderiv_of_isOpen isOpen_posDom (by norm_num)).clm_apply contDiffOn_const

theorem contDiffOn_coord_div (j : Fin N) :
    ContDiffOn ℝ 1 (fun z : ℝ × (Fin N → ℝ) ↦ z.2 j / z.1) (posDom N) := by
  have h : ContDiff ℝ 1 (fun z : ℝ × (Fin N → ℝ) ↦ z.2 j) := by fun_prop
  exact h.contDiffOn.div contDiffOn_fst fun _ hz ↦ hz.1.ne'

/-- The map `(a, z) ↦ (a/m₊, z/a)` sends `(0, ∞) × (0, ∞)^N` smoothly into itself. -/
theorem contDiffOn_normalise {mp : ℝ} :
    ContDiffOn ℝ 1 (fun z : ℝ × (Fin N → ℝ) ↦ (z.1 / mp, fun j ↦ z.2 j / z.1)) (posDom N) := by
  exact (contDiffOn_fst.div_const mp).prodMk (contDiffOn_pi.2 contDiffOn_coord_div)

theorem mapsTo_normalise {mp : ℝ} (hmp : 0 < mp) :
    MapsTo (fun z : ℝ × (Fin N → ℝ) ↦ (z.1 / mp, fun j ↦ z.2 j / z.1)) (posDom N) (posDom N) :=
  fun _ hz ↦ ⟨div_pos hz.1 hmp, fun j ↦ div_pos (hz.2 j) hz.1⟩

/-- `Φ(a, z) = c(1 − (∑ zⱼ/a)⁻¹) + aΨᵢ(a/m₊, z/a)`, so that `θGᵢ = Φ(θ, w)`. -/
@[expose] noncomputable def gPhi (cm mp : ℝ) (k : Fin N → ℝ) (i : Fin N)
    (z : ℝ × (Fin N → ℝ)) : ℝ :=
  cm * (1 - (∑ j, z.2 j / z.1)⁻¹) + z.1 * psiI k (z.1 / mp, fun j ↦ z.2 j / z.1) i

theorem contDiffOn_sum_div [Nonempty (Fin N)] :
    ContDiffOn ℝ 1 (fun z : ℝ × (Fin N → ℝ) ↦ ∑ j, z.2 j / z.1) (posDom N) :=
  ContDiffOn.sum fun j _ ↦ contDiffOn_coord_div j

theorem sum_div_pos [Nonempty (Fin N)] {z : ℝ × (Fin N → ℝ)} (hz : z ∈ posDom N) :
    0 < ∑ j, z.2 j / z.1 :=
  sum_pos (fun j _ ↦ div_pos (hz.2 j) hz.1) univ_nonempty

theorem contDiffOn_gPhi (hE1 : Dockery.InputE1) {k : Fin N → ℝ} {κ : ℝ} {i₀ : Fin N}
    (hk : RateData k κ i₀) {mp : ℝ} (hmp : 0 < mp) (cm : ℝ) (i : Fin N) :
    ContDiffOn ℝ 1 (gPhi cm mp k i) (posDom N) := by
  have : Nonempty (Fin N) := ⟨i₀⟩
  have h1 : ContDiffOn ℝ 1 (fun z : ℝ × (Fin N → ℝ) ↦ cm * (1 - (∑ j, z.2 j / z.1)⁻¹))
      (posDom N) :=
    contDiffOn_const.mul (contDiffOn_const.sub
      (contDiffOn_sum_div.inv fun z hz ↦ (sum_div_pos hz).ne'))
  have h2 : ContDiffOn ℝ 1
      (fun z : ℝ × (Fin N → ℝ) ↦ psiI k (z.1 / mp, fun j ↦ z.2 j / z.1) i) (posDom N) :=
    (contDiffOn_psiI hE1 hk i).comp contDiffOn_normalise (mapsTo_normalise hmp)
  exact h1.add (contDiffOn_fst.mul h2)

/-- `p = (θ, w₁, …, w_N)`. -/
@[expose] noncomputable def pMap (θ : E → ℝ) (w : Fin N → E → ℝ) (y : E) : ℝ × (Fin N → ℝ) :=
  (θ y, fun i ↦ w i y)

/-- Regularity of `θ` and `w = u(t, ·)` at a fixed time: `C¹` in `Ω`, continuous and positive on
`Ω̄`, bounded derivatives on `Ω`. -/
structure SliceData (Ω : Set E) (θ : E → ℝ) (w : Fin N → E → ℝ) : Prop where
  θ_cd : ContDiffOn ℝ 1 θ Ω
  θ_c : ContinuousOn θ (closure Ω)
  θ_pos : ∀ x ∈ closure Ω, 0 < θ x
  θ_D : ∃ B, ∀ x ∈ Ω, ‖fderiv ℝ θ x‖ ≤ B
  w_cd : ∀ i, ContDiffOn ℝ 1 (w i) Ω
  w_c : ∀ i, ContinuousOn (w i) (closure Ω)
  w_pos : ∀ i, ∀ x ∈ closure Ω, 0 < w i x
  w_D : ∀ i, ∃ B, ∀ x ∈ Ω, ‖fderiv ℝ (w i) x‖ ≤ B

namespace SliceData

variable {Ω : Set E} {θ : E → ℝ} {w : Fin N → E → ℝ}

theorem pMap_cd (hS : SliceData Ω θ w) : ContDiffOn ℝ 1 (pMap θ w) Ω :=
  hS.θ_cd.prodMk (contDiffOn_pi.2 hS.w_cd)

theorem pMap_c (hS : SliceData Ω θ w) : ContinuousOn (pMap θ w) (closure Ω) :=
  hS.θ_c.prodMk (continuousOn_pi.2 hS.w_c)

theorem pMap_mapsTo (hS : SliceData Ω θ w) : MapsTo (pMap θ w) (closure Ω) (posDom N) :=
  fun x hx ↦ ⟨hS.θ_pos x hx, fun i ↦ hS.w_pos i x hx⟩

theorem pMap_D (hS : SliceData Ω θ w) (hΩo : IsOpen Ω) :
    ∃ B, ∀ x ∈ Ω, ‖fderiv ℝ (pMap θ w) x‖ ≤ B := by
  obtain ⟨Bθ, hBθ⟩ := hS.θ_D
  choose Bw hBw using hS.w_D
  refine ⟨max Bθ (∑ i, max (Bw i) 0), fun x hx ↦ ?_⟩
  have hθd : DifferentiableAt ℝ θ x :=
    (hS.θ_cd.contDiffAt (hΩo.mem_nhds hx)).differentiableAt one_ne_zero
  have hwd : ∀ i, DifferentiableAt ℝ (w i) x := fun i ↦
    ((hS.w_cd i).contDiffAt (hΩo.mem_nhds hx)).differentiableAt one_ne_zero
  have hd : HasFDerivAt (pMap θ w)
      ((fderiv ℝ θ x).prod (ContinuousLinearMap.pi fun i ↦ fderiv ℝ (w i) x)) x :=
    hθd.hasFDerivAt.prodMk (hasFDerivAt_pi.2 fun i ↦ (hwd i).hasFDerivAt)
  rw [hd.fderiv, ContinuousLinearMap.opNorm_prod, Prod.norm_def]
  refine max_le_max (hBθ x hx) (ContinuousLinearMap.norm_pi_le_of_le (fun i ↦ ?_)
    (sum_nonneg fun i _ ↦ le_max_right _ _))
  exact (hBw i x hx).trans ((le_max_left _ _).trans
    (single_le_sum (f := fun i ↦ max (Bw i) 0) (fun i _ ↦ le_max_right _ _) (mem_univ i)))

/-- **Regularity of `θGᵢ`** (the test function of the `i`-th integration by parts). -/
theorem regular_gTil [CompleteSpace E] (hS : SliceData Ω θ w) (hΩo : IsOpen Ω)
    (hcpt : IsCompact (closure Ω)) (hE1 : Dockery.InputE1) {k : Fin N → ℝ} {κ : ℝ}
    {i₀ : Fin N} (hk : RateData k κ i₀) {mp : ℝ} (hmp : 0 < mp) (cm : ℝ) (i : Fin N) :
    ContDiffOn ℝ 1 (gTil cm mp k θ w i) Ω ∧ ContinuousOn (gTil cm mp k θ w i) (closure Ω) ∧
      ∃ C, ∀ x ∈ Ω, ‖fderiv ℝ (gTil cm mp k θ w i) x‖ ≤ C := by
  obtain ⟨B, hB⟩ := hS.pMap_D hΩo
  exact regular_comp hΩo hcpt isOpen_posDom (contDiffOn_gPhi hE1 hk hmp cm i) hS.pMap_cd
    hS.pMap_c hS.pMap_mapsTo hB

/-- **Regularity of `R = ρ − 1`** (the test function of the integration by parts against `θ`). -/
theorem regular_rho [CompleteSpace E] (hS : SliceData Ω θ w) (hΩo : IsOpen Ω)
    (hcpt : IsCompact (closure Ω)) [Nonempty (Fin N)] :
    ContDiffOn ℝ 1 (fun y ↦ rhoMap θ w y - 1) Ω ∧
      ContinuousOn (fun y ↦ rhoMap θ w y - 1) (closure Ω) ∧
      ∃ C, ∀ x ∈ Ω, ‖fderiv ℝ (fun y ↦ rhoMap θ w y - 1) x‖ ≤ C := by
  obtain ⟨B, hB⟩ := hS.pMap_D hΩo
  exact regular_comp hΩo hcpt isOpen_posDom (contDiffOn_sum_div.sub contDiffOn_const)
    hS.pMap_cd hS.pMap_c hS.pMap_mapsTo hB

end SliceData

end Dockery.Proof
