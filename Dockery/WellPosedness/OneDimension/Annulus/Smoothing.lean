/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.WellPosedness.OneDimension.Interface
public import Dockery.WellPosedness.OneDimension.Annulus.Restrict
import Dockery.WellPosedness.OneDimension.Annulus.DriftMaxPrinciple

/-!
# Interior-in-time Neumann smoothing in dimension one, by the annulus lift

`Dockery.Internal.N1D.InteriorSmoothing 1`: for a `C^{2,α}` domain `Ω ⊆ ℝ¹`, `0 < δ ≤ α`, `T > 0`
and a PaperLib-Hölder `c` with `-c ≤ K`, there is `C_int(τ) ≥ 0`, chosen before the data, such
that every `z ∈ IsNeumannSlab 0 T Ω` solving `∂ₜz = Δz - c z + f` with PaperLib-Hölder `f` and
continuous `z(0)` agrees on `[0, T] × Ω̄` with some `u ∈ C^{2+δ,1+δ/2}(Ω̄ × [τ, T])`, `τ > 0`, with
`‖u(· + τ)‖ ≤ C_int(τ) (‖z(0)‖_{C⁰(Ω̄)} + ‖f‖_{C^{δ,δ/2}})`.

Proof (annulus lift). Choose `s` with `x₀ + s ≥ 1` on `Ω̄` and let `A ⊆ ℝ²` be the annulus over
`Ω` (`Dockery.Internal.ANN.annulus`, a `C^{2,α}` domain). With `ρ(y) = (‖y‖ - s) e₀`, the lift
`U(t, y) = z(t, ρ y)` is in `IsNeumannSlab 0 T A` and solves
`∂ₜU = ΔU + DU(β) - c̃ U + f̃`, `β(y) = -y/‖y‖²`, `c̃ = c ∘ ρ`, `f̃ = f ∘ ρ` (radial Laplacian).
PaperLib's interior smoothing theorem in dimension two (drift `b = -β`, smooth near `Ā`;
`c̃, f̃` Hölder with norms at most those of `c, f`) gives `C_int` (depending only on `Ω, s, δ, T,
c`) and, for each `f, z`, a solution `u` on `A`; the drift maximum principle identifies `U = u`
on `[0, T] × Ā`. Restricting `u` along the ray `ι(x) = (x₀ + s, 0)` gives the one-dimensional
solution and the bound, since `ρ ∘ ι = id` on `Ω̄`.

## Main statements

* `Dockery.Internal.ANN.interiorSmoothing_one`.
* `Dockery.Internal.ANN.interiorSmoothing_all'` (every dimension, via the N1D dispatcher).

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §1, (1.1) (regularity inputs A2/A3,
  case `n = 1`).
* O. A. Ladyženskaja, V. A. Solonnikov, N. N. Ural'ceva, *Linear and Quasi-linear Equations of
  Parabolic Type*, AMS, 1968, Ch. IV (Schauder estimates).
-/

public section

namespace Dockery.Internal.ANN

open Set Filter Topology TauCeti TauCeti.PDE TauCeti.ParabolicSpaceTime Dockery.Internal.Bridge
open scoped NNReal Laplacian InnerProductSpace Gradient

/-- **Interior-in-time Neumann smoothing in dimension one** (annulus lift). -/
theorem interiorSmoothing_one : Dockery.Internal.N1D.InteriorSmoothing 1 := by
  intro hn α hα₀ hα₁ Ω hΩ T δ hT hδ0 hδα c hcoef K hc
  obtain ⟨hΩo, hΩb, -, -⟩ := (isC2AlphaDomain_iff hn Ω α).1 hΩ
  obtain ⟨s, hs⟩ := exists_shift hΩb
  have hA : IsC2AlphaDomain two_pos (annulus Ω s) α := isC2AlphaDomain_annulus hα₁.le hΩ hs
  have hn2 : 2 ≤ 2 := le_rfl
  have hδ1 : δ < 1 := hδα.trans_lt (by exact_mod_cast hα₁)
  have hcH : MemParabolicHolder δ Ω T c := (isHolderRegularParabolicCoeffs_iff.1 hcoef).2
  have hcA := isHolderRegularParabolicCoeffs_lift (s := s) hT hδ1 hΩb hcH
  have hmain := parabolic_neumann_interior_smoothing
    (isSmoothNeumannDomain_neumannBundle hn2 hα₀ hα₁ hA) hδ0 (by exact_mod_cast hδα) hT
    (by rw [neumannBundle_interiorSet]; exact hcA)
  simp only [neumannBundle_interiorSet] at hmain
  obtain ⟨C_int, hC, hsol⟩ := hmain
  refine ⟨C_int, hC, fun f z hf hz heq hz0 ↦ ?_⟩
  have hu₀ : ContinuousOn (fun y ↦ z 0 (radialProj s y)) (closure (annulus Ω s)) :=
    hz0.comp (continuous_radialProj s).continuousOn fun y hy ↦ closure_annulus_subset hy
  obtain ⟨u, hureg, husol, hest⟩ := hsol (liftST s f) _ (memParabolicHolder_lift hT hf) hu₀
  -- the lifted solution and PaperLib's solution are in the Neumann class on the annulus
  have hU := isNeumannSlab_lift (a := 0) (b := T) hΩ hs hz
  have hw := IsNeumannSlab.of_paperLib hn2 hα₀ hα₁ hA husol
  obtain ⟨-, -, -, -, hop, -, hinit⟩ := isClassicalParabolicNeumannSolution_iff.1 husol
  simp only [neumannBundle_interiorSet] at hop hinit
  have hnorm : ∀ y ∈ annulus Ω s, 1 ≤ ‖y‖ := fun y hy ↦
    one_le_norm_of_mem_closure hs (subset_closure hy)
  have hliftc : ∀ (g : ParabolicSpaceTime (EuclideanSpace ℝ (Fin 1)) → ℝ) y t,
      liftST s g (ofCoords y t) = g (ofCoords (radialProj s y) t) := fun g y t ↦ by
    simp [liftST, liftMap]
  -- the two equations, with drift `β = liftDrift`
  have hUeq : ∀ t ∈ Ioo 0 T, ∀ y ∈ annulus Ω s,
      deriv (fun r ↦ z r (radialProj s y)) t =
        1 * Δ (fun y ↦ z t (radialProj s y)) y +
          fderiv ℝ (fun y ↦ z t (radialProj s y)) y (liftDrift y) +
          -liftST s c (ofCoords y t) * z t (radialProj s y) + liftST s f (ofCoords y t) := by
    intro t ht y hy
    have hy0 : y ≠ 0 := ne_zero_of_mem_closure hs (subset_closure hy)
    have hlap := laplacian_lift_add_drift hΩo (hz.2.2.1 t ht) hy0 hy
    rw [heq t ht _ hy, hliftc, hliftc, ← hlap]
    ring
  have hweq : ∀ t ∈ Ioo 0 T, ∀ y ∈ annulus Ω s,
      deriv (fun r ↦ u (ofCoords y r)) t =
        1 * Δ (fun y ↦ u (ofCoords y t)) y +
          fderiv ℝ (fun y ↦ u (ofCoords y t)) y (liftDrift y) +
          -liftST s c (ofCoords y t) * u (ofCoords y t) + liftST s f (ofCoords y t) := by
    intro t ht y hy
    have h := hop y hy t ⟨ht.1, ht.2.le⟩
    rw [parabolicNeumannOp_apply] at h
    simp only [parabolicTimeDeriv_apply, parabolicSpatialGrad_apply, space_ofCoords,
      time_ofCoords] at h
    rw [smoothDrift_eq (hnorm y hy), real_inner_comm, inner_gradient_left, map_neg] at h
    linarith
  -- identification on `[0, T] × Ā`
  have hid := eqOn_of_neumann_drift hA (exists_neumann_barrier hn2 hα₀ hα₁ hA) zero_le_one
    zero_le_one hU hw (K := K) (β := fun _ y ↦ liftDrift y)
    (c := fun t y ↦ -liftST s c (ofCoords y t)) (f := fun t y ↦ liftST s f (ofCoords y t))
    (fun t ht y hy ↦ by rw [hliftc]; exact hc t ht _ hy)
    (fun t ht y hy ↦ norm_liftDrift_le (hnorm y hy)) hUeq hweq
    (fun y hy ↦ (hinit y hy).symm)
  refine ⟨rayRestrict s u, memParabolicInteriorC21Holder_rayRestrict hs hureg,
    fun τ hτ ↦ ?_, fun t ht x hx ↦ ?_⟩
  · refine (parabolicC21HolderNorm_rayRestrict_le hs hureg hτ).trans ((hest τ hτ).trans ?_)
    exact mul_le_mul_of_nonneg_left (add_le_add
      (spatialC0Norm_lift_le hΩ.isCompact_closure hz0) (parabolicHolderNorm_lift_le hT hf))
      (hC τ hτ)
  · have h := hid t ht (rayEmb s x) (rayEmb_mem_closure hs hx)
    rw [radialProj_rayEmb_of_mem hs hx] at h
    rw [rayRestrict_ofCoords]
    exact h

/-- **Interior-in-time Neumann smoothing in every dimension** (N1D dispatcher with
`interiorSmoothing_one`). -/
theorem interiorSmoothing_all' (n : ℕ) : Dockery.Internal.N1D.InteriorSmoothing n :=
  Dockery.Internal.N1D.interiorSmoothing_all interiorSmoothing_one n

end Dockery.Internal.ANN
