/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.NestedGroups.Composition.CoefficientPositivity

/-!
# The spatial weights of the nested-group functional along the normalized profile

Joint paper §3.1, with `min θ = 1/(1+T)`: `ω(x) = log((1+T)θ(x))`, `λᵢ = d₁/dᵢ`,
`wᵢ = 1/tᵢ = e^{r(1−λᵢ)}`, `F₁ = θ`, `Fᵢ = F(λᵢ)` (`i > 1`), `fᵢ = Fᵢ − Fᵢ₊₁`
(`F_{N+1} = 0`). Species are indexed by `Fin N` (Lean `0` = paper `1`); `d₁` is passed explicitly.

## Main statements

* `Dockery.Proof.omegaOf_mem`: `0 ≤ ω ≤ 0.56` under the normalization.
* `Dockery.Proof.thetaOf_omegaOf`: `θ = e^ω/(1+T)`.
* `Dockery.Proof.coefF_pos`: `fᵢ > 0` on `Ω̄`.
* `Dockery.Proof.continuousOn_weightW`, `Dockery.Proof.continuousOn_coefF`, `weightW_pos`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §3.1, (3.1.1)–(3.1.10).
-/

public section

namespace Dockery.Proof

open Set Filter Topology Dockery.Internal.ALG1

variable {n N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- `ω(x) = log((1 + T) θ(x))`. -/
@[expose] noncomputable def omegaOf (θ : E → ℝ) (x : E) : ℝ := Real.log ((1 + tConst) * θ x)

/-- `wᵢ = 1/tᵢ = e^{r(ω)(1 − λᵢ)}`, `λᵢ = d₁/dᵢ`. -/
@[expose] noncomputable def weightW (d₁ : ℝ) (d : Fin N → ℝ) (θ : E → ℝ) (i : Fin N) (x : E) :
    ℝ :=
  Real.exp (rOf (omegaOf θ x) * (1 - d₁ / d i))

/-- `F₁ = θ`, `Fₖ = F(λₖ)` for `1 < k ≤ N` (Lean `1 ≤ k < N`), `0` beyond. -/
@[expose] noncomputable def coefBigF (d₁ : ℝ) (d : Fin N → ℝ) (θ : E → ℝ) (k : ℕ) (x : E) :
    ℝ :=
  if k = 0 then θ x else if h : k < N then bigF (omegaOf θ x) (d₁ / d ⟨k, h⟩) else 0

/-- `fᵢ = Fᵢ − Fᵢ₊₁`. -/
@[expose] noncomputable def coefF (d₁ : ℝ) (d : Fin N → ℝ) (θ : E → ℝ) (i : Fin N) (x : E) :
    ℝ :=
  coefBigF d₁ d θ i x - coefBigF d₁ d θ (i + 1) x

theorem omegaOf_mem {θ : E → ℝ} {x : E}
    (hx : 20 / 33 ≤ θ x ∧ θ x ≤ Real.exp 0.56 * (20 / 33)) :
    0 ≤ omegaOf θ x ∧ omegaOf θ x ≤ 14 / 25 := by
  have hT : (1 + tConst) = 33 / 20 := by unfold tConst; norm_num
  have hpos : 0 < (1 + tConst) * θ x := by rw [hT]; nlinarith [hx.1]
  constructor
  · unfold omegaOf
    exact Real.log_nonneg (by rw [hT]; nlinarith [hx.1])
  · unfold omegaOf
    have : (1 + tConst) * θ x ≤ Real.exp (14 / 25) := by
      rw [hT]; have := hx.2; norm_num at this ⊢; nlinarith
    calc Real.log ((1 + tConst) * θ x) ≤ Real.log (Real.exp (14 / 25)) :=
          Real.log_le_log hpos this
      _ = 14 / 25 := Real.log_exp _

theorem thetaOf_omegaOf {θ : E → ℝ} {x : E} (hθ : 0 < θ x) :
    thetaOf (omegaOf θ x) = θ x := by
  have hT : 0 < 1 + tConst := by unfold tConst; norm_num
  unfold thetaOf omegaOf
  rw [Real.exp_log (mul_pos hT hθ)]
  field_simp

theorem weightW_pos (d₁ : ℝ) (d : Fin N → ℝ) (θ : E → ℝ) (i : Fin N) (x : E) :
    0 < weightW d₁ d θ i x := Real.exp_pos _

/-- `fᵢ > 0` at every point where `0 ≤ ω ≤ 0.56` (via ALG2/Glue `coeff_f_pos`). -/
theorem coefF_pos {d : Fin N → ℝ} (hN : 0 < N) (hd_pos : ∀ i, 0 < d i) (hd_mono : StrictMono d)
    {θ : E → ℝ} {x : E} (hθ : 0 < θ x) (hω : 0 ≤ omegaOf θ x ∧ omegaOf θ x ≤ 14 / 25)
    (i : Fin N) : 0 < coefF (d ⟨0, hN⟩) d θ i x := by
  set lam : ℕ → ℝ := fun k ↦ if h : k < N then d ⟨0, hN⟩ / d ⟨k, h⟩ else 0 with hlam
  have hlam_pos : ∀ k < N, 0 < lam k := fun k hk ↦ by
    simp only [hlam, hk, ↓reduceDIte]; exact div_pos (hd_pos _) (hd_pos _)
  have hlam_le : ∀ k < N, lam k ≤ 1 := fun k hk ↦ by
    simp only [hlam, hk, ↓reduceDIte]
    rw [div_le_one (hd_pos _)]
    exact hd_mono.monotone (Fin.mk_le_mk.2 (Nat.zero_le k))
  have hlam_anti : ∀ k, k + 1 < N → lam (k + 1) < lam k := fun k hk ↦ by
    simp only [hlam, hk, show k < N by omega, ↓reduceDIte]
    exact div_lt_div_of_pos_left (hd_pos _) (hd_pos _)
      (hd_mono (Fin.mk_lt_mk.2 (Nat.lt_succ_self k)))
  have h := Dockery.Internal.Glue.coeff_f_pos_weights hω.1 hω.2 (lam := lam)
    (F := fun k ↦ coefBigF (d ⟨0, hN⟩) d θ k x) hlam_pos hlam_le hlam_anti
    (by simp [coefBigF, thetaOf_omegaOf hθ])
    (fun k hk1 hkN ↦ by
      simp only [coefBigF, show k ≠ 0 by omega, hkN, hlam, ↓reduceIte, ↓reduceDIte])
    (by simp [coefBigF, show N ≠ 0 by omega]) i i.2
  simpa [coefF] using h

/-- `ω` is continuous on `Ω̄` when `θ > 0` is. -/
theorem continuousOn_omegaOf {s : Set E} {θ : E → ℝ} (hθ : ContinuousOn θ s)
    (hpos : ∀ x ∈ s, 0 < θ x) : ContinuousOn (omegaOf θ) s := by
  have hT : 0 < 1 + tConst := by unfold tConst; norm_num
  exact (continuousOn_const.mul hθ).log fun x hx ↦ (mul_pos hT (hpos x hx)).ne'

theorem continuousOn_weightW {s : Set E} {θ : E → ℝ} (hθ : ContinuousOn θ s)
    (hpos : ∀ x ∈ s, 0 < θ x) (hω : ∀ x ∈ s, 0 ≤ omegaOf θ x ∧ omegaOf θ x ≤ 14 / 25)
    (d₁ : ℝ) (d : Fin N → ℝ) (i : Fin N) : ContinuousOn (weightW d₁ d θ i) s := by
  have hr : ContinuousOn (fun x ↦ rOf (omegaOf θ x)) s := fun x hx ↦
    (hasDerivAt_rOf (by unfold tConst; linarith [(hω x hx).2])).continuousAt
      |>.comp_continuousWithinAt (continuousOn_omegaOf hθ hpos x hx)
  exact (hr.mul continuousOn_const).rexp

theorem continuousOn_coefBigF {s : Set E} {θ : E → ℝ} (hθ : ContinuousOn θ s)
    (hpos : ∀ x ∈ s, 0 < θ x) (hω : ∀ x ∈ s, 0 ≤ omegaOf θ x ∧ omegaOf θ x ≤ 14 / 25)
    {d : Fin N → ℝ} (hN : 0 < N) (hd_pos : ∀ i, 0 < d i) (k : ℕ) :
    ContinuousOn (coefBigF (d ⟨0, hN⟩) d θ k) s := by
  unfold coefBigF
  by_cases hk0 : k = 0
  · simpa [hk0] using hθ
  by_cases hkN : k < N
  · simp only [hk0, hkN, ↓reduceIte, ↓reduceDIte]
    have hl : 0 < d ⟨0, hN⟩ / d ⟨k, hkN⟩ := div_pos (hd_pos _) (hd_pos _)
    intro x hx
    have h1 := (hω x hx).1
    have h2 := (hω x hx).2
    exact (hasDerivAt_bigF_omega hl (by unfold tConst; linarith)
      (bigB_pos h1 h2 hl.le).ne').continuousAt.comp_continuousWithinAt
      (continuousOn_omegaOf hθ hpos x hx)
  · simp only [hk0, hkN, ↓reduceIte, ↓reduceDIte]
    exact continuousOn_const

theorem continuousOn_coefF {s : Set E} {θ : E → ℝ} (hθ : ContinuousOn θ s)
    (hpos : ∀ x ∈ s, 0 < θ x) (hω : ∀ x ∈ s, 0 ≤ omegaOf θ x ∧ omegaOf θ x ≤ 14 / 25)
    {d : Fin N → ℝ} (hN : 0 < N) (hd_pos : ∀ i, 0 < d i) (i : Fin N) :
    ContinuousOn (coefF (d ⟨0, hN⟩) d θ i) s :=
  (continuousOn_coefBigF hθ hpos hω hN hd_pos _).sub
    (continuousOn_coefBigF hθ hpos hω hN hd_pos _)

end Dockery.Proof
