/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.WellPosedness.Neumann.Divergence
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import ReactionDiffusionLib.ObliqueProblem.Internal.MaximumPrinciple.InteriorBall

/-!
# The zero-flux divergence theorem in every dimension `n ≥ 1`

`Dockery.Proof.integral_fderivDivergence_eq_zero_of_flux` (from PaperLib's Gauss–Green theorem)
needs `n ≥ 2`. This file proves the one-dimensional case by the fundamental theorem of calculus,
and then states both the divergence theorem with zero normal flux and Green's formula with the
Neumann condition for every `n ≥ 1`.

One-dimensional route. In a `C^{2,α}` chart around a boundary point `x₀`, the boundary is the
zero set of the first chart coordinate; for `n = 1` the chart is injective, so `x₀` is the only
boundary point in the chart domain. Hence `∂Ω` is discrete and compact, thus finite. Since the
inward normal has norm one, `⟪F, ν⟫ = 0` forces `F = 0` on `∂Ω`. In the coordinate `t ↦ t e₀`,
the function `G = F₀` on `Ω̄`, `G = 0` off `Ω̄`, is continuous, has derivative `div F` on `Ω` and
`0` off `Ω̄`, i.e. off a finite set; the fundamental theorem of calculus with a countable
exceptional set (`MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le`) on an interval
containing `Ω̄` gives `∫_Ω div F = G(b) - G(a) = 0`. No connectedness of `Ω` is needed.

## Main statements

* `Dockery.Internal.N1.integral_fderivDivergence_eq_zero_of_flux_one` (`n = 1`).
* `Dockery.Internal.N1.integral_fderivDivergence_eq_zero_of_flux_all` (`n ≥ 1`).
* `Dockery.Internal.N1.integral_mul_laplacian_eq_neg_inner_all` (`n ≥ 1`).

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, Appendix A and
  proof of Lemma 3.6.1 (integration by parts with the Neumann condition).
-/

public section

namespace Dockery.Internal.N1

open Set MeasureTheory TauCeti.PDE InnerProductSpace Filter Topology
open scoped NNReal RealInnerProductSpace Laplacian Gradient

/-- In a boundary-flattening chart `(U, Φ)` of an open set `Ω`, a boundary point `x ∈ U` has
first chart coordinate `0`. -/
theorem chart_coord_eq_zero_of_mem_frontier {n : ℕ} {hn : 0 < n}
    {Ω U : Set (EuclideanSpace ℝ (Fin n))}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hΩ : IsOpen Ω) (hU : IsOpen U)
    (hΦc : ContinuousOn Φ U) (hmem : ∀ x ∈ U, x ∈ Ω ↔ 0 < Φ x ⟨0, hn⟩)
    {x : EuclideanSpace ℝ (Fin n)} (hxU : x ∈ U) (hx : x ∈ frontier Ω) :
    Φ x ⟨0, hn⟩ = 0 := by
  set i0 : Fin n := ⟨0, hn⟩
  let P : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) := EuclideanSpace.proj i0
  have hP : ∀ y : EuclideanSpace ℝ (Fin n), P y = y i0 := fun _ ↦ rfl
  have hφc : ContinuousOn (fun y ↦ P (Φ y)) U := P.continuous.comp_continuousOn hΦc
  rw [hΩ.frontier_eq] at hx
  obtain ⟨hcl, hnot⟩ := hx
  have hle : Φ x i0 ≤ 0 := not_lt.1 fun h ↦ hnot ((hmem x hxU).2 h)
  refine le_antisymm hle (not_lt.1 fun hneg ↦ ?_)
  have hS : IsOpen (U ∩ (fun y ↦ P (Φ y)) ⁻¹' Iio 0) :=
    hφc.isOpen_inter_preimage hU isOpen_Iio
  obtain ⟨y, ⟨hyU, hyneg⟩, hyΩ⟩ :=
    mem_closure_iff.1 hcl _ hS ⟨hxU, by simpa [hP] using hneg⟩
  have := (hmem y hyU).1 hyΩ
  simp only [mem_preimage, mem_Iio, hP] at hyneg
  linarith

/-- The boundary of a one-dimensional `C^{2,α}` domain is finite. -/
theorem frontier_finite_one {hn : 0 < 1} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin 1))}
    (hΩ : IsC2AlphaDomain hn Ω α) : (frontier Ω).Finite := by
  have hcpt : IsCompact (frontier Ω) :=
    hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  refine hcpt.finite (isDiscrete_iff_forall_mem_exists_isOpen.2 fun x₀ hx₀ ↦ ?_)
  obtain ⟨U, V, Φ, Ψ, K, hU, hV, hx₀U, hΦUV, hΨVU, hL, hR, hΦ, hΨ, -, -, hmem⟩ :=
    ((isC2AlphaDomain_iff hn Ω α).1 hΩ).2.2.2 x₀ hx₀
  refine ⟨U, hU, Subset.antisymm (fun y ⟨hyU, hy⟩ ↦ ?_) ?_⟩
  · have h0 := chart_coord_eq_zero_of_mem_frontier hΩ.isOpen hU hΦ.continuousOn hmem hyU hy
    have h1 := chart_coord_eq_zero_of_mem_frontier hΩ.isOpen hU hΦ.continuousOn hmem hx₀U hx₀
    have hΦeq : Φ y = Φ x₀ := by
      ext j
      rw [Subsingleton.elim j ⟨0, hn⟩, h0, h1]
    rw [mem_singleton_iff, ← hL hyU, hΦeq, hL hx₀U]
  · rw [singleton_subset_iff]
    exact ⟨hx₀U, hx₀⟩

/-- In dimension one, a vector orthogonal to the inward unit normal at a boundary point of a
`C^{2,α}` domain vanishes. -/
theorem eq_zero_of_inner_inwardUnitNormal_one {hn : 0 < 1} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin 1))} (hΩ : IsC2AlphaDomain hn Ω α)
    {x v : EuclideanSpace ℝ (Fin 1)} (hx : x ∈ frontier Ω)
    (hv : ⟪v, inwardUnitNormal Ω x⟫_ℝ = 0) : v = 0 := by
  have hν := (ReactionDiffusionLib.ObliqueProblem.exists_ball_subset_of_isC2AlphaDomain hΩ hx).1
  set ν := inwardUnitNormal Ω x
  have hν0 : ν 0 ≠ 0 := by
    intro h
    have : ν = 0 := by
      ext j
      rw [Subsingleton.elim j 0, h]
      rfl
    rw [this, norm_zero] at hν
    exact zero_ne_one hν
  have hinner : ⟪v, ν⟫_ℝ = v 0 * ν 0 := by
    simp [PiLp.inner_apply, mul_comm]
  rw [hinner] at hv
  have hv0 : v 0 = 0 := (mul_eq_zero.1 hv).resolve_right hν0
  ext j
  rw [Subsingleton.elim j 0, hv0]
  rfl

/-- The divergence of a `C¹` field is continuous on an open set. -/
theorem continuousOn_fderivDivergence {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : IsOpen Ω) {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF_cd : ContDiffOn ℝ 1 F Ω) : ContinuousOn (fderivDivergence F) Ω := by
  have hj : ∀ j : Fin n,
      ContinuousOn (fun x ↦ fderiv ℝ (fun y ↦ F y j) x (EuclideanSpace.single j 1)) Ω := by
    intro j
    have h : ContDiffOn ℝ 1 (fun y ↦ F y j) Ω :=
      (EuclideanSpace.proj j : StrongDual ℝ (EuclideanSpace ℝ (Fin n))).contDiff.comp_contDiffOn
        hF_cd
    exact (h.continuousOn_fderiv_of_isOpen hΩo le_rfl).clm_apply continuousOn_const
  have heq : fderivDivergence F =
      fun x ↦ ∑ j : Fin n, fderiv ℝ (fun y ↦ F y j) x (EuclideanSpace.single j 1) :=
    funext fun x ↦ fderivDivergence_apply F x
  rw [heq]
  exact continuousOn_finsetSum _ fun j _ ↦ hj j

/-- The coordinate line `ℝ ≃ ℝ¹`, `t ↦ (t)`. -/
@[expose] noncomputable def lineEquiv : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans (EuclideanSpace.equiv (Fin 1) ℝ).symm

theorem lineEquiv_apply (t : ℝ) (j : Fin 1) : lineEquiv t j = t := rfl

theorem measurePreserving_lineEquiv : MeasurePreserving lineEquiv := by
  have h := (PiLp.volume_preserving_toLp (Fin 1)).comp
    (volume_preserving_funUnique (Fin 1) ℝ).symm
  convert h using 1
  funext t
  rfl

/-- **Divergence theorem with zero normal flux, `n = 1`.** On a one-dimensional `C^{2,α}`
domain, a field `F` continuous on `Ω̄`, `C¹` on `Ω`, with bounded divergence on `Ω` and
`⟪F, ν⟫ = 0` on `∂Ω` has integrable divergence with `∫_Ω div F = 0`. -/
theorem integral_fderivDivergence_eq_zero_of_flux_one {hn : 0 < 1} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin 1))} (hΩ : IsC2AlphaDomain hn Ω α)
    {F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    (hF_cont : ContinuousOn F (closure Ω)) (hF_cd : ContDiffOn ℝ 1 F Ω) {B : ℝ}
    (hdiv : ∀ x ∈ Ω, |fderivDivergence F x| ≤ B)
    (hflux : ∀ x ∈ frontier Ω, ⟪F x, inwardUnitNormal Ω x⟫_ℝ = 0) :
    IntegrableOn (fderivDivergence F) Ω ∧ ∫ x in Ω, fderivDivergence F x = 0 := by
  classical
  have hΩo : IsOpen Ω := hΩ.isOpen
  have hcpt : IsCompact (closure Ω) := hΩ.isCompact_closure
  -- integrability of the divergence
  have hdivI : IntegrableOn (fderivDivergence F) Ω := by
    refine IntegrableOn.of_bound hΩ.isBounded.measure_lt_top
      ((continuousOn_fderivDivergence hΩo hF_cd).aestronglyMeasurable hΩo.measurableSet) B ?_
    rw [ae_restrict_iff' hΩo.measurableSet]
    exact Eventually.of_forall fun x hx ↦ by rw [Real.norm_eq_abs]; exact hdiv x hx
  refine ⟨hdivI, ?_⟩
  -- the coordinate line
  set e := lineEquiv
  have hme : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  have hmp : MeasurePreserving e := measurePreserving_lineEquiv
  set S : Set ℝ := e ⁻¹' Ω with hS
  set K : Set ℝ := e ⁻¹' closure Ω with hK
  have hSo : IsOpen S := hΩo.preimage e.continuous
  have hKc : IsClosed K := isClosed_closure.preimage e.continuous
  have hKcpt : IsCompact K := e.toHomeomorph.isCompact_preimage.2 hcpt
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).1 hKcpt.isBounded
  rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at hR
  set a : ℝ := -R - 1
  set b : ℝ := R + 1
  have hab : a ≤ b := by
    have h0 : (0 : ℝ) ≤ R := by
      obtain ⟨x, hx⟩ := hΩ.nonempty
      have := hR (show e.symm x ∈ K by simpa [hK] using subset_closure hx)
      linarith [this.1, this.2]
    simp only [a, b]; linarith
  have haK : a ∉ K := fun h ↦ by have := (hR h).1; simp only [a] at this; linarith
  have hbK : b ∉ K := fun h ↦ by have := (hR h).2; simp only [b] at this; linarith
  -- `F = 0` on the boundary
  have hF0 : ∀ x ∈ frontier Ω, F x = 0 := fun x hx ↦
    eq_zero_of_inner_inwardUnitNormal_one hΩ hx (hflux x hx)
  -- the primitive
  set G : ℝ → ℝ := fun t ↦ if t ∈ K then F (e t) 0 else 0 with hG
  set g : ℝ → ℝ := S.indicator fun t ↦ fderivDivergence F (e t) with hg
  have hfront : frontier K ⊆ e ⁻¹' frontier Ω := by
    change frontier (e.toHomeomorph ⁻¹' closure Ω) ⊆ e.toHomeomorph ⁻¹' frontier Ω
    rw [← e.toHomeomorph.preimage_frontier]
    exact preimage_mono (frontier_closure_subset (s := Ω))
  have hGc : Continuous G := by
    rw [← continuousOn_univ]
    refine ContinuousOn.if (fun t ht ↦ ?_) ?_ continuousOn_const
    · have ht' : e t ∈ frontier Ω := hfront ht.2
      simp [hF0 _ ht']
    · have hKcl : closure {t | t ∈ K} = K := hKc.closure_eq
      rw [hKcl, univ_inter]
      have h1 : ContinuousOn (fun t ↦ F (e t)) K :=
        hF_cont.comp e.continuous.continuousOn fun t ht ↦ ht
      exact (EuclideanSpace.proj (0 : Fin 1) :
        StrongDual ℝ (EuclideanSpace ℝ (Fin 1))).continuous.comp_continuousOn h1
  have hGa : G a = 0 := by simp [hG, haK]
  have hGb : G b = 0 := by simp [hG, hbK]
  -- derivative off the finite set `e⁻¹' ∂Ω`
  have hcount : (e ⁻¹' frontier Ω).Countable :=
    (frontier_finite_one hΩ).countable.preimage e.injective
  have he1 : e 1 = EuclideanSpace.single (0 : Fin 1) 1 := by
    ext j
    rw [Subsingleton.elim j 0, lineEquiv_apply]
    simp
  have hderiv : ∀ t ∈ Ioo a b \ e ⁻¹' frontier Ω, HasDerivAt G (g t) t := by
    rintro t ⟨-, htf⟩
    by_cases htS : e t ∈ Ω
    · have hgt : g t = fderivDivergence F (e t) := indicator_of_mem (show t ∈ S from htS) _
      rw [hgt]
      have hnhds : Ω ∈ 𝓝 (e t) := hΩo.mem_nhds htS
      have hd0 : DifferentiableAt ℝ (fun y ↦ F y 0) (e t) := by
        have h : ContDiffOn ℝ 1 (fun y ↦ F y 0) Ω :=
          (EuclideanSpace.proj (0 : Fin 1) :
            StrongDual ℝ (EuclideanSpace ℝ (Fin 1))).contDiff.comp_contDiffOn hF_cd
        exact (h.contDiffAt hnhds).differentiableAt one_ne_zero
      have hcomp : HasDerivAt (fun s ↦ F (e s) 0)
          (fderiv ℝ (fun y ↦ F y 0) (e t) (e 1)) t :=
        hd0.hasFDerivAt.comp_hasDerivAt t e.hasFDerivAt.hasDerivAt
      have hval : fderiv ℝ (fun y ↦ F y 0) (e t) (e 1) = fderivDivergence F (e t) := by
        rw [fderivDivergence_apply, Fin.sum_univ_one, he1]
      rw [hval] at hcomp
      refine hcomp.congr_of_eventuallyEq ?_
      filter_upwards [hSo.mem_nhds (show t ∈ S from htS)] with s hs
      simp [hG, show s ∈ K from subset_closure hs]
    · have htK : t ∉ K := by
        intro htK
        exact htf (by rw [mem_preimage, hΩo.frontier_eq]; exact ⟨htK, htS⟩)
      have hgt : g t = 0 := indicator_of_notMem (show t ∉ S from htS) _
      rw [hgt]
      refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [hKc.isOpen_compl.mem_nhds htK] with s hs
      simp [hG, show s ∉ K from hs]
  -- integrability of `g`
  have hgI : Integrable g := by
    have h1 : IntegrableOn (fun t ↦ fderivDivergence F (e t)) S :=
      (hmp.integrableOn_comp_preimage hme).2 hdivI
    exact h1.integrable_indicator hSo.measurableSet
  have hFTC := integral_eq_of_hasDerivAt_off_countable_of_le G g hab hcount hGc.continuousOn
    hderiv hgI.intervalIntegrable
  rw [hGa, hGb, sub_zero] at hFTC
  -- back to `Ω`
  have hSab : S ⊆ Ioc a b := fun t ht ↦ by
    have := hR (show t ∈ K from subset_closure ht)
    exact ⟨by simp only [a]; linarith [this.1], by simp only [b]; linarith [this.2]⟩
  calc ∫ x in Ω, fderivDivergence F x
      = ∫ t in S, fderivDivergence F (e t) :=
        (hmp.setIntegral_preimage_emb hme (fderivDivergence F) Ω).symm
    _ = ∫ t, g t := (integral_indicator hSo.measurableSet).symm
    _ = ∫ t in Ioc a b, g t :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦
          indicator_of_notMem (fun h ↦ ht (hSab h)) _).symm
    _ = ∫ t in a..b, g t := (intervalIntegral.integral_of_le hab).symm
    _ = 0 := hFTC

/-- **Divergence theorem with zero normal flux, every `n ≥ 1`**: PaperLib's Gauss–Green theorem
for `n ≥ 2`, the fundamental theorem of calculus for `n = 1`. -/
theorem integral_fderivDivergence_eq_zero_of_flux_all {n : ℕ} {hn : 0 < n} {α : ℝ≥0}
    (hα₀ : 0 < α) (hα₁ : α < 1) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn Ω α) {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF_cont : ContinuousOn F (closure Ω)) (hF_cd : ContDiffOn ℝ 1 F Ω) {B : ℝ}
    (hdiv : ∀ x ∈ Ω, |fderivDivergence F x| ≤ B)
    (hflux : ∀ x ∈ frontier Ω, ⟪F x, inwardUnitNormal Ω x⟫_ℝ = 0) :
    IntegrableOn (fderivDivergence F) Ω ∧ ∫ x in Ω, fderivDivergence F x = 0 := by
  obtain rfl | hn2 : n = 1 ∨ 2 ≤ n := by omega
  · exact integral_fderivDivergence_eq_zero_of_flux_one hΩ hF_cont hF_cd hdiv hflux
  · exact Dockery.Proof.integral_fderivDivergence_eq_zero_of_flux hn2 hα₀ hα₁ hΩ hF_cont hF_cd
      hdiv hflux

section Green

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Green's formula with the Neumann condition** (integration by parts in joint paper,
Appendix A). Let `Ω` be a `C^{2,α}` domain (any `n ≥ 1`),
`u ∈ C²(Ω)` with `Δu` bounded on `Ω`, whose derivative extends to `Du` continuous on `Ω̄` with
`Du(x) ν(x) = 0` on `∂Ω` (`ν = -inwardUnitNormal`), and `g ∈ C¹(Ω)`, continuous on `Ω̄`, with
bounded derivative on `Ω`. Then `g Δu` and `⟪∇g, ∇u⟫` are integrable on `Ω` and
`∫_Ω g Δu = -∫_Ω ⟪∇g, ∇u⟫`. Same statement as `Dockery.Proof.integral_mul_laplacian_eq_neg_inner`
without `2 ≤ n`; same proof, with `integral_fderivDivergence_eq_zero_of_flux_all`. -/
theorem integral_mul_laplacian_eq_neg_inner_all {hn : 0 < n} {α : ℝ≥0}
    (hα₀ : 0 < α) (hα₁ : α < 1) {Ω : Set E} (hΩ : IsC2AlphaDomain hn Ω α) {u g : E → ℝ}
    (hu : ContDiffOn ℝ 2 u Ω) {Du : E → E →L[ℝ] ℝ} (hDu_cont : ContinuousOn Du (closure Ω))
    (hDu_eq : EqOn Du (fderiv ℝ u) Ω) (hDu_bdry : ∀ x ∈ frontier Ω, Du x (inwardUnitNormal Ω x) = 0)
    {B₁ : ℝ} (hΔu : ∀ x ∈ Ω, |Δ u x| ≤ B₁)
    (hg : ContDiffOn ℝ 1 g Ω) (hg_cont : ContinuousOn g (closure Ω)) {B₂ : ℝ}
    (hDg : ∀ x ∈ Ω, ‖fderiv ℝ g x‖ ≤ B₂) :
    IntegrableOn (fun x ↦ g x * Δ u x) Ω ∧ IntegrableOn (fun x ↦ ⟪∇ g x, ∇ u x⟫_ℝ) Ω ∧
      ∫ x in Ω, g x * Δ u x = -∫ x in Ω, ⟪∇ g x, ∇ u x⟫_ℝ := by
  have hΩo : IsOpen Ω := hΩ.isOpen
  have hcpt : IsCompact (closure Ω) := hΩ.isBounded.isCompact_closure
  have hfin : volume Ω < ⊤ := hΩ.isBounded.measure_lt_top
  -- the field `F = g • ∇u`, written with the extension of the gradient
  set G : E → E := fun x ↦ (toDual ℝ E).symm (Du x) with hG
  set F : E → E := fun x ↦ g x • G x with hF
  have hG_cont : ContinuousOn G (closure Ω) :=
    (toDual ℝ E).symm.continuous.comp_continuousOn hDu_cont
  have hG_eq : EqOn G (∇ u) Ω := fun x hx ↦ by
    simp only [hG, gradient, hDu_eq hx]
  have hgrad_cd : ContDiffOn ℝ 1 (∇ u) Ω := by
    have h1 : ContDiffOn ℝ 1 (fderiv ℝ u) Ω := hu.fderiv_of_isOpen hΩo (by norm_num)
    exact (toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn h1
  have hG_cd : ContDiffOn ℝ 1 G Ω := hgrad_cd.congr fun x hx ↦ hG_eq hx
  have hF_cd : ContDiffOn ℝ 1 F Ω := hg.smul hG_cd
  have hF_cont : ContinuousOn F (closure Ω) := hg_cont.smul hG_cont
  -- pointwise divergence
  have hdivF : ∀ x ∈ Ω, fderivDivergence F x = ⟪∇ g x, ∇ u x⟫_ℝ + g x * Δ u x := by
    intro x hx
    have hnhds : Ω ∈ nhds x := hΩo.mem_nhds hx
    have hFeq : F =ᶠ[nhds x] fun y ↦ g y • ∇ u y := by
      filter_upwards [hnhds] with y hy
      simp only [hF, hG_eq hy]
    have hgd : DifferentiableAt ℝ g x := (hg.contDiffAt hnhds).differentiableAt one_ne_zero
    have hud : DifferentiableAt ℝ (∇ u) x :=
      (hgrad_cd.contDiffAt hnhds).differentiableAt one_ne_zero
    have hcongr : fderivDivergence F x = fderivDivergence (fun y ↦ g y • ∇ u y) x := by
      simp only [fderivDivergence_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : (fun y ↦ F y j) =ᶠ[nhds x] fun y ↦ (g y • ∇ u y) j :=
        hFeq.mono fun y hy ↦ by simp only at hy ⊢; rw [hy]
      rw [hj.fderiv_eq]
    rw [hcongr, fderivDivergence_smul hgd hud,
      ← laplacian_eq_fderivDivergence_gradient (hu.contDiffAt hnhds)]
  -- bounds
  obtain ⟨Cg, hCg⟩ := hcpt.exists_bound_of_continuousOn hg_cont
  obtain ⟨CG, hCG⟩ := hcpt.exists_bound_of_continuousOn hG_cont
  have hgradg_norm : ∀ x ∈ Ω, ‖∇ g x‖ ≤ B₂ := fun x hx ↦ by
    rw [gradient, (toDual ℝ E).symm.norm_map]
    exact hDg x hx
  have hgradu_norm : ∀ x ∈ Ω, ‖∇ u x‖ ≤ CG := fun x hx ↦ by
    rw [← hG_eq hx]
    exact hCG x (subset_closure hx)
  have hinner_bd : ∀ x ∈ Ω, |⟪∇ g x, ∇ u x⟫_ℝ| ≤ B₂ * CG := fun x hx ↦
    (abs_real_inner_le_norm _ _).trans (mul_le_mul (hgradg_norm x hx) (hgradu_norm x hx)
      (norm_nonneg _) ((norm_nonneg _).trans (hgradg_norm x hx)))
  have hdiv_bd : ∀ x ∈ Ω, |fderivDivergence F x| ≤ B₂ * CG + Cg * B₁ := fun x hx ↦ by
    rw [hdivF x hx]
    refine (abs_add_le _ _).trans (add_le_add (hinner_bd x hx) ?_)
    rw [abs_mul]
    have hgx : |g x| ≤ Cg := by simpa using hCg x (subset_closure hx)
    exact mul_le_mul hgx (hΔu x hx) (abs_nonneg _) ((abs_nonneg _).trans hgx)
  have hflux : ∀ x ∈ frontier Ω, ⟪F x, inwardUnitNormal Ω x⟫_ℝ = 0 := fun x hx ↦ by
    simp only [hF, hG, real_inner_smul_left, toDual_symm_apply, hDu_bdry x hx, mul_zero]
  obtain ⟨hdivI, hdiv0⟩ :=
    integral_fderivDivergence_eq_zero_of_flux_all hα₀ hα₁ hΩ hF_cont hF_cd hdiv_bd hflux
  -- integrability of the inner product term
  have hgradg_cont : ContinuousOn (∇ g) Ω :=
    (toDual ℝ E).symm.continuous.comp_continuousOn
      (hg.continuousOn_fderiv_of_isOpen hΩo le_rfl)
  have hgradu_cont : ContinuousOn (∇ u) Ω := hgrad_cd.continuousOn
  have hinnerI : IntegrableOn (fun x ↦ ⟪∇ g x, ∇ u x⟫_ℝ) Ω := by
    refine IntegrableOn.of_bound hfin
      ((hgradg_cont.inner hgradu_cont).aestronglyMeasurable hΩo.measurableSet) (B₂ * CG) ?_
    rw [ae_restrict_iff' hΩo.measurableSet]
    exact Filter.Eventually.of_forall fun x hx ↦ by
      rw [Real.norm_eq_abs]; exact hinner_bd x hx
  have hEq : EqOn (fun x ↦ fderivDivergence F x - ⟪∇ g x, ∇ u x⟫_ℝ) (fun x ↦ g x * Δ u x) Ω :=
    fun x hx ↦ by simp only [hdivF x hx]; ring
  have hgΔI : IntegrableOn (fun x ↦ g x * Δ u x) Ω :=
    (hdivI.sub hinnerI).congr_fun hEq hΩo.measurableSet
  refine ⟨hgΔI, hinnerI, ?_⟩
  rw [← setIntegral_congr_fun hΩo.measurableSet hEq, integral_sub hdivI hinnerI, hdiv0, zero_sub]

end Green

end Dockery.Internal.N1
