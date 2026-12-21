/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.NestedGroups.Composition.DefinitionIdentification
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Glue: sign facts of the composition estimates for the concrete coefficients

The pointwise lemmas of `Dockery.Internal.ALG5` take sign facts as hypotheses (`f > 0`,
`D ≥ 0`, `z ≥ 0`, `d₀ ≥ 0`, `r ≥ 0`, `p ≥ 0`, `A > 0`, `1 − 2ηθ > 0`). Here they are proved
for the concrete coefficient functions (`ALG5.ff`, `ALG5.Df`, …) on the paper's range
`0 ≤ ω ≤ 0.56`, `0 ≤ λ ≤ 1`, without the computer step: `z = .545 − .4λ + .35s ∈ (0, 1)`
(`s = T − ω`) is affine in `λ` and `s`, and `A = (1 − z)D̄ > 0` follows from `D̄ > 0`. Only
`A₁ > 0` is taken from the interval computation at `η = 0.141` (input P9,
`a₁f_pos_of_lemma41`).

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §3.1, (3.3.5),
  (3.3.9)–(3.3.10), Lemma 3.3.3 and Appendix B.4.
-/

public section

namespace Dockery.Internal.Glue

open Set Dockery.Internal.ALG5

variable {ω l : ℝ}

lemma le_of_mem_range (hω : ω ∈ Icc (0 : ℝ) 0.56) : ω ≤ 14 / 25 := by
  have := hω.2; norm_num at this ⊢; linarith

/-- `f > 0`. -/
theorem ff_pos (hω : ω ∈ Icc (0 : ℝ) 0.56) (hl : 0 ≤ l) : 0 < ff ω l := by
  rw [ff_eq]; exact ALG1.smallF_pos hω.1 (le_of_mem_range hω) hl

/-- `D̄ > 0`. -/
theorem Dbarf_pos (hω : ω ∈ Icc (0 : ℝ) 0.56) (hl : 0 ≤ l) : 0 < Dbarf ω l := by
  rw [Dbarf_eq]; exact ALG1.dBar_pos hω.1 (le_of_mem_range hω) hl

/-- `D = ωD̄ ≥ 0`. -/
theorem Df_nonneg (hω : ω ∈ Icc (0 : ℝ) 0.56) (hl : 0 ≤ l) : 0 ≤ Df ω l :=
  mul_nonneg hω.1 (Dbarf_pos hω hl).le

/-- `r ≥ 0` (indeed `r ≥ ωs/(1 + s)`). -/
theorem rω_nonneg (hω : ω ∈ Icc (0 : ℝ) 0.56) : 0 ≤ rω ω := by
  rw [rω_eq]
  have h1 := le_of_mem_range hω
  have hs := ALG1.sOf_bounds hω.1 h1
  refine le_trans ?_ (ALG1.rOf_ge (lt_one_add_tConst' h1))
  have : 0 ≤ ω * ALG1.sOf ω := mul_nonneg hω.1 (by linarith)
  exact div_nonneg this (by linarith)
where
  lt_one_add_tConst' {ω : ℝ} (h1 : ω ≤ 14 / 25) : ω < 1 + ALG1.tConst := by
    unfold ALG1.tConst; linarith

/-- `s > 0` and `p = s/(1 + s) > 0`. -/
theorem pω_pos (hω : ω ∈ Icc (0 : ℝ) 0.56) : 0 < pω ω := by
  have := sω_pos hω
  unfold pω; positivity

/-- `z = .545 − .4λ + .35s > 0` (minimum `.1765` at `λ = 1`, `ω = .56`). -/
theorem zf_pos (hω : ω ∈ Icc (0 : ℝ) 0.56) (hl : l ≤ 1) : 0 < zf ω l := by
  have := hω.2
  unfold zf sω cT; norm_num at this ⊢; linarith

/-- `z < 1` (maximum `.7725` at `λ = 0`, `ω = 0`). -/
theorem zf_lt_one (hω : ω ∈ Icc (0 : ℝ) 0.56) (hl : 0 ≤ l) : zf ω l < 1 := by
  have := hω.1
  unfold zf sω cT; norm_num at this ⊢; linarith

/-- `σ = D/f ≥ 0`. -/
theorem σf_nonneg (hω : ω ∈ Icc (0 : ℝ) 0.56) (hl : 0 ≤ l) : 0 ≤ σf ω l :=
  div_nonneg (Df_nonneg hω hl) (ff_pos hω hl).le

/-- `d₀ = zσ ≥ 0`. -/
theorem d₀f_nonneg (hω : ω ∈ Icc (0 : ℝ) 0.56) (hl : l ∈ Icc (0 : ℝ) 1) : 0 ≤ d₀f ω l :=
  mul_nonneg (zf_pos hω hl.2).le (σf_nonneg hω hl.1)

/-- `c = p|1 − σ| ≥ 0`. -/
theorem cf_nonneg (hω : ω ∈ Icc (0 : ℝ) 0.56) : 0 ≤ cf ω l :=
  mul_nonneg (pω_pos hω).le (abs_nonneg _)

/-- `A = (1 − z)D̄ > 0` (no need of input P9). -/
theorem Af_pos (hω : ω ∈ Icc (0 : ℝ) 0.56) (hl : l ∈ Icc (0 : ℝ) 1) : 0 < Af ω l :=
  mul_pos (by linarith [zf_lt_one hω hl.1]) (Dbarf_pos hω hl.1)

/-- `B₀ = 1 − 2ηθ > 0` (`2ηθ ≤ .282 e/1.65 < .47`; also part of input P9). -/
theorem B₀f_pos (hω : ω ∈ Icc (0 : ℝ) 0.56) : 0 < B₀f ω := by
  have he : Real.exp ω ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith [hω.2])
  have h9 := Real.exp_one_lt_d9
  unfold B₀f θω cη cT
  rw [lt_sub_iff_add_lt, zero_add]
  have : 2 * 0.141 * (Real.exp ω / (1 + 0.65)) ≤ 2 * 0.141 * (Real.exp 1 / (1 + 0.65)) := by
    gcongr
  norm_num at this h9 ⊢
  linarith

/-- `A₁ = A − 2ηe^rC̄ > 0`: the first half of input P9. -/
theorem a₁f_pos_of_lemma41 (h : lemma41) (hω : ω ∈ Icc (0 : ℝ) 0.56)
    (hl : l ∈ Icc (0 : ℝ) 1) : 0 < A₁f ω l :=
  (h.1 ω hω l hl).1

/-- The same, from `Dockery.InputP9`. -/
theorem a₁f_pos_of_inputP9 (h : Dockery.InputP9) (hω : ω ∈ Icc (0 : ℝ) 0.56)
    (hl : l ∈ Icc (0 : ℝ) 1) : 0 < A₁f ω l :=
  a₁f_pos_of_lemma41 (lemma41_iff_inputP9.2 h) hω hl

end Dockery.Internal.Glue
