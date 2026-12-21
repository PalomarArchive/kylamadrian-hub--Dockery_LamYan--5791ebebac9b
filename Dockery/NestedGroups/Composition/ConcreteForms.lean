/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.NestedGroups.Composition.IntegralForms
public import Dockery.NestedGroups.Composition.WeightContinuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The integral bounds of the composition estimate for the concrete coefficients

The abstract integral forms (`gradientSplit_ge`, `omittedMass_ge`, `densityRemainder_ge`)
specialised to the coefficient functions of the joint paper's (B.1) (`T = .65`, here with
`η = .141`, `ω ∈ [0, .56]`), with every integrability hypothesis discharged by the continuity
of the coefficients in `λ`.

* `intervalIntegrable_phiIntegrand`: `λ ↦ (f/2) Φ_λ(y)` is interval integrable on `[0, 1]` for
  each fixed `y ≥ 0` (at `ω = 0`, `d₀ ≡ 0` and `Φ_λ(y) = -c²y`).
* `gradientSplit_ge_concrete`: `∑_k δ_k G(λ_k) |h|²` (`G = Î₂`, (3.3.9)) below the `z` part
  of the integral `I₂` of (3.3.7), with `G = Dockery.Internal.ALG5.Gf ω`.
* `omittedMass_ge_concrete`: Claim 3 of Lemma 3.3.2 with `K(L) = sup_{L ≤ λ ≤ 1} ωC̄²/(2A)`
  (`kSup`).
* `densityRemainder_ge_concrete`: the weight part of Claim 4, from `A₁ > 0` of `lemma41`.
* `oneSub_zf_mul_Df`: `(1 - z)D = ωA`, so the remainder `(1 - z)D/2 |W_λ|²` of the first
  integral is `ωA(1 - X)|W_λ|²/2 + ωAX|W_λ|²/2`.
* `lemma41_kSup`, `reduction_kSup`: the interval statement at `η = .141` (`ALG5.lemma41`,
  required at every `λ ∈ [L, 1]`) gives the endpoint condition with the supremum `K(L)` itself, and
  hence the bound `p + G(L) - K(L) - ℓ(L, M) - 2MB_* ≥ 10⁻⁴` for all `M ∈ [0, 1 - L]`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §3.3.3–§3.3.5 ((3.3.9)–(3.3.13), Lemma 3.3.2,
  Claims 3–4, Lemma 3.3.3), Appendix B.1, B.4.
-/

public section

namespace Dockery.Internal.ALG8

open Set MeasureTheory Real
open Dockery.Internal.ALG1 Dockery.Internal.ALG5

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {N : ℕ} {lam : ℕ → ℝ}

theorem ω_le {ω : ℝ} (hω : ω ∈ Icc (0 : ℝ) 0.56) : ω ≤ 14 / 25 := by
  have := hω.2; norm_num at this ⊢; linarith

theorem Df_nonneg {ω l : ℝ} (hω : ω ∈ Icc (0 : ℝ) 0.56) (hl : 0 ≤ l) : 0 ≤ Df ω l := by
  rw [Df, Dbarf_eq]
  exact mul_nonneg hω.1 (dBar_pos hω.1 (ω_le hω) hl).le

theorem continuous_Df (ω : ℝ) : Continuous fun l => Df ω l := by
  have := continuous_dBar ω
  simp only [Df, Dbarf_eq]
  fun_prop

theorem pω_nonneg {ω : ℝ} (hω : ω ∈ Icc (0 : ℝ) 0.56) : 0 ≤ pω ω := by
  have := sω_pos hω
  rw [pω]
  positivity

/-- `(1 - z)D = ωA` (`D = ωD̄`, `A = (1 - z)D̄`). -/
theorem oneSub_zf_mul_Df (ω l : ℝ) : (1 - zf ω l) * Df ω l = ω * Af ω l := by
  rw [Df, Af]; ring

/-- For each fixed `y ≥ 0`, `λ ↦ (f/2) Φ_λ(y)` is interval integrable on `[0, 1]`. -/
theorem intervalIntegrable_phiIntegrand {ω y : ℝ} (hω : ω ∈ Icc (0 : ℝ) 0.56) (hy : 0 ≤ y) :
    IntervalIntegrable (fun l => ff ω l / 2 * phi (cf ω l) (d₀f ω l) y) volume 0 1 := by
  refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
  have hsub : Icc (0 : ℝ) 1 ⊆ Ici 0 := Icc_subset_Ici_self
  have hσ := (continuousOn_σf hω).mono hsub
  have hf := (continuousOn_ff ω).mono hsub
  have hz := (continuous_zf ω).continuousOn (s := Icc 0 1)
  have hc : ContinuousOn (fun l => cf ω l) (Icc 0 1) := by
    simp only [cf]
    exact continuousOn_const.mul (continuousOn_const.sub hσ).abs
  have hd : ContinuousOn (fun l => d₀f ω l) (Icc 0 1) := by
    simp only [d₀f]; exact hz.mul hσ
  refine (hf.div_const 2).mul ?_
  rcases eq_or_lt_of_le hω.1 with h0 | h0
  · have e : ∀ l, d₀f ω l = 0 := fun l => by simp [d₀f, σf, Df, ← h0]
    simp only [e, phi_zero_left]
    exact ((hc.pow 2).neg).mul continuousOn_const
  · simp only [phi]
    refine hd.sub (ContinuousOn.div ((hd.add (hc.mul continuousOn_const)).pow 2)
      (hd.add continuousOn_const) fun l hl => ?_)
    have : 0 < d₀f ω l := by
      rw [d₀f, σf, Df, Dbarf_eq]
      have := dBar_pos hω.1 (ω_le hω) hl.1
      have := ff_pos hω hl.1
      have := zf_pos hω hl
      positivity
    linarith

/-- **The gain `G`** for the concrete coefficients: for `ω ∈ [0, .56]`,
`|h|² ∑_{k>1} δ_k G(λ_k) ≤ ∫₀¹ [zD/2 |W_λ|² + f/2 P_λ|q_λ|² + p(D - f)P_λ h·q_λ] dλ`. -/
theorem gradientSplit_ge_concrete {ω : ℝ} (hω : ω ∈ Icc (0 : ℝ) 0.56) (P : ℕ → ℝ)
    (q W : ℕ → E) (h : E)
    (hlam0 : lam 0 = 1) (hlamN : lam (N + 1) = 0) (hanti : ∀ i ≤ N, lam (i + 1) ≤ lam i)
    (hW : ∀ i ≤ N, W i = q i - h) (hP0 : P 0 = 0) (hmono : ∀ k < N, P k ≤ P (k + 1))
    (hle : ∀ k < N, P (k + 1) ≤ 1 - lam (k + 1)) :
    ‖h‖ ^ 2 * ∑ k ∈ Finset.range N, (P (k + 1) - P k) * Gf ω (lam (k + 1)) ≤
      ∫ l in (0 : ℝ)..1, (zf ω l * Df ω l / 2 * ‖stepFn N lam W l‖ ^ 2 +
        ff ω l / 2 * stepFn N lam P l * ‖stepFn N lam q l‖ ^ 2 +
        pω ω * (Df ω l - ff ω l) * stepFn N lam P l * inner ℝ h (stepFn N lam q l)) := by
  have hPnn : ∀ i ≤ N, 0 ≤ P i := by
    intro i hi
    induction i with
    | zero => rw [hP0]
    | succ j ih => exact (ih (by omega)).trans (hmono j (by omega))
  have hDc := continuous_Df ω
  have hzc := continuous_zf ω
  have := gradientSplit_ge (Dl := Df ω) (fl := ff ω) (z := zf ω) (p := pω ω) P q W h hlam0
    hlamN hanti hW (pω_nonneg hω) (fun l hl => ff_pos hω hl.1)
    (fun l hl => Df_nonneg hω hl.1) (fun l hl => (zf_pos hω hl).le) hP0 hmono hle
    (hDc.intervalIntegrable 0 1)
    (((continuousOn_ff ω).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc zero_le_one)
    ((by fun_prop : Continuous fun l => zf ω l * Df ω l).intervalIntegrable 0 1)
    (fun i hi => intervalIntegrable_phiIntegrand hω (hPnn i hi))
    (fun k hk => intervalIntegrable_gIntegrand hω
      (lam_mem_Icc hlam0 hlamN hanti (show k + 1 ≤ N + 1 by omega)))
  exact this

/-- **The omitted-mass cost** for the concrete coefficients, with
`K(L) = sup_{L ≤ λ ≤ 1} ωC̄²/(2A)`:
`∫₀¹ [ωA(1 - X)|W_λ|²/2 + C(1 - X) h·W_λ] ≥ -|h|² ∑_{k>1} δ_k K(λ_k)` (`C = ωC̄`, `X = U_i/U_N`,
`P_k = meanTau`). -/
theorem omittedMass_ge_concrete {ω : ℝ} (hω : ω ∈ Icc (0 : ℝ) 0.56) {m : ℕ → ℝ} (W : ℕ → E)
    (h : E) (hlam0 : lam 0 = 1) (hlamN : lam (N + 1) = 0)
    (hanti : ∀ i ≤ N, lam (i + 1) ≤ lam i) (hm : ∀ j ≤ N, 0 < m j) :
    -(‖h‖ ^ 2 * ∑ k ∈ Finset.range N, (meanTau lam m (k + 1) - meanTau lam m k) *
        kSup (fun l => ω * Cbarf ω l ^ 2 / (2 * Af ω l)) (lam (k + 1))) ≤
      ∫ l in (0 : ℝ)..1, (ω * Af ω l * (1 - stepFn N lam
          (fun i => cumMass m i / cumMass m N) l) * ‖stepFn N lam W l‖ ^ 2 / 2 +
        ω * Cbarf ω l * (1 - stepFn N lam (fun i => cumMass m i / cumMass m N) l) *
          inner ℝ h (stepFn N lam W l)) := by
  have hA := continuous_Af ω
  have hC := continuous_Cbarf ω
  exact omittedMass_ge (A := Af ω) (Cb := Cbarf ω)
    (K := fun j => kSup (fun l => ω * Cbarf ω l ^ 2 / (2 * Af ω l)) (lam j))
    W h hlam0 hlamN hanti hm hω.1
    (fun l hl => Af_pos hω hl)
    ((by fun_prop : Continuous fun l => ω * Af ω l).intervalIntegrable 0 1)
    ((by fun_prop : Continuous fun l => ω * Cbarf ω l).intervalIntegrable 0 1)
    (intervalIntegrable_costDensity hω)
    (fun k hk l hl => le_kSup (continuousOn_costDensity hω)
      (lam_mem_Icc hlam0 hlamN hanti (show k + 1 ≤ N + 1 by omega)).1 hl)

/-- **The remaining `W_λ` square** for the concrete coefficients, from `A₁ > 0` of `lemma41`: the
remaining `W_λ` square costs at most `(e^r - 1)² P² (∫₀¹ ωC̄²/(2A₁)) |h|²`. -/
theorem densityRemainder_ge_concrete (h41 : lemma41) {ω κ P : ℝ}
    (hω : ω ∈ Icc (0 : ℝ) 0.56) (X : ℕ → ℝ) (W : ℕ → E) (h : E)
    (hlam0 : lam 0 = 1) (hlamN : lam (N + 1) = 0) (hanti : ∀ i ≤ N, lam (i + 1) ≤ lam i)
    (hX0 : ∀ i ≤ N, 0 ≤ X i) (hX1 : ∀ i ≤ N, X i ≤ 1) (hκ0 : 0 ≤ κ)
    (hκ : κ ≤ (exp (rω ω) - 1) * P) :
    -((exp (rω ω) - 1) ^ 2 * P ^ 2 *
        (∫ l in (0 : ℝ)..1, ω * Cbarf ω l ^ 2 / (2 * A₁f ω l)) * ‖h‖ ^ 2) ≤
      ∫ l in (0 : ℝ)..1, ((ω * Af ω l * stepFn N lam X l / 2 -
          cη * exp (rω ω) * (ω * Cbarf ω l) * stepFn N lam X l) * ‖stepFn N lam W l‖ ^ 2 -
        ω * Cbarf ω l * stepFn N lam X l * κ * inner ℝ h (stepFn N lam W l)) := by
  have hA := continuous_Af ω
  have hC := continuous_Cbarf ω
  have hA₁ : ∀ l ∈ Icc (0 : ℝ) 1, 0 < A₁f ω l := fun l hl => (h41.1 ω hω l hl).1
  exact densityRemainder_ge (A := Af ω) (Cb := Cbarf ω) (η := cη) (r := rω ω) X W h hlam0
    hlamN hanti hω.1 hA₁ hX0 hX1 hκ0 hκ
    ((by fun_prop : Continuous fun l => ω * Af ω l).intervalIntegrable 0 1)
    ((by fun_prop : Continuous fun l => ω * Cbarf ω l).intervalIntegrable 0 1)
    (intervalIntegrable_costDensity₁ hA₁)

/-- `lemma41` (required at every `λ ∈ [L, 1]`) gives the endpoint condition with the supremum
`K(L) = sup_{L ≤ λ ≤ 1} ωC̄²/(2A)`. -/
theorem lemma41_kSup (h41 : lemma41) {ω L : ℝ} (hω : ω ∈ Icc (0 : ℝ) 0.56)
    (hL : L ∈ Icc (0 : ℝ) 1) :
    1 / 10000 ≤ pω ω + Gf ω L - kSup (fun l => ω * Cbarf ω l ^ 2 / (2 * Af ω l)) L -
      max (ℓ₀f ω L) (ℓ₁f ω L + 2 * (1 - L) * Bstf ω) := by
  have hK : kSup (fun l => ω * Cbarf ω l ^ 2 / (2 * Af ω l)) L ≤
      pω ω + Gf ω L - max (ℓ₀f ω L) (ℓ₁f ω L + 2 * (1 - L) * Bstf ω) - 1 / 10000 := by
    refine csSup_le ⟨_, mem_image_of_mem _ (right_mem_Icc.2 hL.2)⟩ ?_
    rintro _ ⟨l, hl, rfl⟩
    linarith [h41.2 ω hω L hL l hl]
  linarith

/-- **Reduction to two endpoints**, with the supremum `K(L)`: for `ω ∈ [0, .56]`,
`L ∈ [0, 1]` and `M ∈ [0, 1 - L]`, `p + G(L) - K(L) - ℓ(L, M) - 2MB_* ≥ 10⁻⁴`. -/
theorem reduction_kSup (h41 : lemma41) {ω L M : ℝ} (hω : ω ∈ Icc (0 : ℝ) 0.56)
    (hL : L ∈ Icc (0 : ℝ) 1) (hM : M ∈ Icc 0 (1 - L)) :
    1 / 10000 ≤ pω ω + Gf ω L - kSup (fun l => ω * Cbarf ω l ^ 2 / (2 * Af ω l)) L -
      ell (Hf ω L) (dRate ω L) (pω ω) L M - 2 * M * Bstf ω := by
  rw [dRate_eq hω hL.1]
  exact reduction_abstract (Hf_nonneg hω hL.1) hL.1 hL.2 (lemma41_kSup h41 hω hL) hM

end Dockery.Internal.ALG8
