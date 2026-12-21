/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Gradient calculus for real functions on an inner product space

Product, quotient and chain rules written for derivatives of the form `toDual ℝ E a`, so that the
gradient `a = ∇f(x)` can be read off as a vector. Used for the spatial gradients in `−ℋ'`
(cf. joint paper, §C.4).

## Main statements

* `Dockery.Proof.gradient_eq_of_hasFDerivAt`, `Dockery.Proof.hasFDerivAt_toDual_gradient`.
* `Dockery.Proof.HasFDerivAt.toDual_mul` and the other rules.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, Appendix C,
  §C.4.
-/

public section

namespace Dockery.Proof

open InnerProductSpace
open scoped Gradient RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f g : E → ℝ} {a b x : E}

theorem gradient_eq_of_hasFDerivAt (hf : HasFDerivAt f (toDual ℝ E a) x) : ∇ f x = a := by
  rw [gradient, hf.fderiv, LinearIsometryEquiv.symm_apply_apply]

theorem hasFDerivAt_toDual_gradient (hf : DifferentiableAt ℝ f x) :
    HasFDerivAt f (toDual ℝ E (∇ f x)) x := by
  rw [gradient, LinearIsometryEquiv.apply_symm_apply]
  exact hf.hasFDerivAt

theorem inner_gradient_eq_fderiv (f : E → ℝ) (x v : E) : ⟪∇ f x, v⟫ = fderiv ℝ f x v := by
  simp only [gradient, toDual_symm_apply]

theorem HasFDerivAt.toDual_add (hf : HasFDerivAt f (toDual ℝ E a) x)
    (hg : HasFDerivAt g (toDual ℝ E b) x) :
    HasFDerivAt (fun y ↦ f y + g y) (toDual ℝ E (a + b)) x :=
  (hf.add hg).congr_fderiv (by rw [map_add])

theorem HasFDerivAt.toDual_sub (hf : HasFDerivAt f (toDual ℝ E a) x)
    (hg : HasFDerivAt g (toDual ℝ E b) x) :
    HasFDerivAt (fun y ↦ f y - g y) (toDual ℝ E (a - b)) x :=
  (hf.sub hg).congr_fderiv (by rw [map_sub])

theorem HasFDerivAt.toDual_const_mul (hf : HasFDerivAt f (toDual ℝ E a) x) (c : ℝ) :
    HasFDerivAt (fun y ↦ c * f y) (toDual ℝ E (c • a)) x :=
  (hf.const_mul c).congr_fderiv (by ext ξ; simp [toDual_apply_apply])

theorem HasFDerivAt.toDual_mul (hf : HasFDerivAt f (toDual ℝ E a) x)
    (hg : HasFDerivAt g (toDual ℝ E b) x) :
    HasFDerivAt (fun y ↦ f y * g y) (toDual ℝ E (f x • b + g x • a)) x :=
  (hf.mul hg).congr_fderiv (by
    ext ξ; simp [toDual_apply_apply])

theorem HasFDerivAt.toDual_comp {φ : ℝ → ℝ} {φ' : ℝ} (hφ : HasDerivAt φ φ' (f x))
    (hf : HasFDerivAt f (toDual ℝ E a) x) :
    HasFDerivAt (fun y ↦ φ (f y)) (toDual ℝ E (φ' • a)) x :=
  (hφ.comp_hasFDerivAt x hf).congr_fderiv (by
    ext ξ; simp [toDual_apply_apply])

theorem HasFDerivAt.toDual_inv (hf : HasFDerivAt f (toDual ℝ E a) x) (hx : f x ≠ 0) :
    HasFDerivAt (fun y ↦ (f y)⁻¹) (toDual ℝ E ((-(f x ^ 2)⁻¹) • a)) x :=
  HasFDerivAt.toDual_comp (φ := fun r ↦ r⁻¹) (hasDerivAt_inv hx) hf

theorem HasFDerivAt.toDual_div (hf : HasFDerivAt f (toDual ℝ E a) x)
    (hg : HasFDerivAt g (toDual ℝ E b) x) (hx : g x ≠ 0) :
    HasFDerivAt (fun y ↦ f y / g y) (toDual ℝ E ((g x)⁻¹ • a - (f x / g x ^ 2) • b)) x := by
  refine (HasFDerivAt.toDual_mul hf (HasFDerivAt.toDual_inv hg hx)).congr_fderiv ?_
  congr 1
  rw [smul_smul, mul_neg, ← div_eq_mul_inv, neg_smul, add_comm, ← sub_eq_add_neg]

theorem HasFDerivAt.toDual_log (hf : HasFDerivAt f (toDual ℝ E a) x) (hx : f x ≠ 0) :
    HasFDerivAt (fun y ↦ Real.log (f y)) (toDual ℝ E ((f x)⁻¹ • a)) x :=
  HasFDerivAt.toDual_comp (φ := Real.log) (Real.hasDerivAt_log hx) hf

theorem HasFDerivAt.toDual_sum {ι : Type*} (s : Finset ι) {F : ι → E → ℝ} {A : ι → E}
    (hF : ∀ i ∈ s, HasFDerivAt (F i) (toDual ℝ E (A i)) x) :
    HasFDerivAt (fun y ↦ ∑ i ∈ s, F i y) (toDual ℝ E (∑ i ∈ s, A i)) x :=
  (HasFDerivAt.fun_sum hF).congr_fderiv (by rw [map_sum])

theorem hasFDerivAt_toDual_const (c : ℝ) (x : E) :
    HasFDerivAt (fun _ : E ↦ c) (toDual ℝ E 0) x :=
  (hasFDerivAt_const c x).congr_fderiv (by rw [map_zero])

end Dockery.Proof
