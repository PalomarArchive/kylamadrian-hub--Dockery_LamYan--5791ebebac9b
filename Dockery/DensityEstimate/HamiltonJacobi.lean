/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The Hamilton–Jacobi function of Lemma 3.6.1 (§3.6 of the joint paper)

"For `ϱ > −1` and `τ ≥ 0`, let `ϱ̃ ∈ (−1, ∞)` solve `(1 + ϱ̃) e^{2τϱ̃} = 1 + ϱ`, and put
`Φ(ϱ, τ) = ϱ − ϱ̃ − τϱ̃(2 + ϱ̃)`. Then `Φ` is smooth, `Φ(ϱ, 0) = 0`, and
`(1 + ϱ)∂_ϱΦ − ϱ = −ϱ̃`, `∂_τΦ = ϱ̃²`, `0 ≤ Φ ≤ τϱ²`" (3.6.3).

We work in the logarithmic variables `s = log(1 + ϱ)` and `y = log(1 + ϱ̃)`: the defining
equation becomes `y + 2τ(e^y − 1) = s` (`hjEq τ y = s`), its solution is `hjY s τ`, and
`Φ = e^s − e^y − τ(e^{2y} − 1)` (`phiHJ`).

* `hjEq_hjY`, `hjY_eq_of`: existence and uniqueness of the solution for `τ ≥ 0`
  (strict monotonicity, intermediate value theorem).
* `phiHJ_bounds`: `τϱ̃² ≤ Φ ≤ τϱ²` (in particular `0 ≤ Φ ≤ τϱ²`, (3.6.3)). The proof uses the
  convexity of `exp` (`e^u ≥ 1 + u`) twice; it gives the same bounds as the variational (Hopf–Lax)
  formula after (3.6.3) in the paper.
* `exists_contDiffAt_hjY`: near every `(s₀, τ₀)` with `τ₀ ≥ 0` the solution agrees on
  `{τ ≥ 0}` with a `C¹` function (implicit function theorem), whence
  `contDiffAt_comp_hjY` and `continuousOn_comp_hjY` for compositions `x ↦ hjY (s x) (τ x)` with
  `τ ≥ 0`.
* `Phi`, `rhoTilde`: the paper's variables; `one_add_rhoTilde_mul_exp`, `Phi_eq`, `Phi_zero`
  record that they are the paper's `ϱ̃` and `Φ`.

The derivative identities of (3.6.3) are used in the form of the chain rule computation of
`Dockery.DensityEstimate.Integrated` (`(1 + ϱ)∂_ϱΦ − ϱ = −ϱ̃` and `∂_τΦ = ϱ̃²` appear there as
`∂_sΦ = e^s − e^y` and `∂_τΦ = (e^y − 1)²`).

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §3.6 (proof of Lemma 3.6.1, (3.6.3)).
-/

public section

namespace Dockery.Internal.L361

open Real Filter Topology Set

/-- The defining equation of the Hamilton–Jacobi function in the variable `y = log(1 + ϱ̃)`:
`hjEq τ y = y + 2τ(e^y − 1)` (equals `log(1 + ϱ̃) + 2τϱ̃`). -/
@[expose] noncomputable def hjEq (τ y : ℝ) : ℝ := y + 2 * τ * (exp y - 1)

theorem continuous_hjEq (τ : ℝ) : Continuous (hjEq τ) := by
  unfold hjEq; fun_prop

theorem hjEq_strictMono {τ : ℝ} (hτ : 0 ≤ τ) : StrictMono (hjEq τ) := by
  intro a b hab
  have h := exp_lt_exp.2 hab
  unfold hjEq
  nlinarith

theorem hjEq_exists {τ : ℝ} (hτ : 0 ≤ τ) (s : ℝ) : ∃ y, hjEq τ y = s := by
  have hc := continuous_hjEq τ
  rcases le_total 0 s with hs | hs
  · have h0 : hjEq τ 0 ≤ s := by simp [hjEq, hs]
    have h1 : s ≤ hjEq τ s := by
      have := one_le_exp hs
      unfold hjEq; nlinarith
    obtain ⟨y, -, hy⟩ := intermediate_value_Icc hs hc.continuousOn ⟨h0, h1⟩
    exact ⟨y, hy⟩
  · have h0 : s ≤ hjEq τ 0 := by simp [hjEq, hs]
    have h1 : hjEq τ s ≤ s := by
      have := exp_le_one_iff.2 hs
      unfold hjEq; nlinarith
    obtain ⟨y, -, hy⟩ := intermediate_value_Icc hs hc.continuousOn ⟨h1, h0⟩
    exact ⟨y, hy⟩

/-- The solution `y = log(1 + ϱ̃)` of `y + 2τ(e^y − 1) = s` (`τ ≥ 0`; unspecified otherwise). -/
@[expose] noncomputable def hjY (s τ : ℝ) : ℝ :=
  Classical.epsilon fun y ↦ hjEq τ y = s

theorem hjEq_hjY {s τ : ℝ} (hτ : 0 ≤ τ) : hjEq τ (hjY s τ) = s := by
  exact Classical.epsilon_spec (hjEq_exists hτ s)

theorem hjY_eq_of {s τ y : ℝ} (hτ : 0 ≤ τ) (hy : hjEq τ y = s) : hjY s τ = y :=
  (hjEq_strictMono hτ).injective ((hjEq_hjY hτ).trans hy.symm)

theorem hjY_zero (s : ℝ) : hjY s 0 = s := hjY_eq_of le_rfl (by simp [hjEq])

/-- `Φ` in the logarithmic variables: `Φ = e^s − e^y − τ(e^{2y} − 1)`, `y = hjY s τ`. -/
@[expose] noncomputable def phiHJ (s τ : ℝ) : ℝ :=
  exp s - exp (hjY s τ) - τ * (exp (hjY s τ) ^ 2 - 1)

/-- **The bounds of (3.6.3)**, in a sharper two-sided form: if `y + 2τ(e^y − 1) = s` and
`τ ≥ 0`, then `τ(e^y − 1)² ≤ e^s − e^y − τ(e^{2y} − 1) ≤ τ(e^s − 1)²`. -/
theorem phi_bounds_of {s τ y : ℝ} (hτ : 0 ≤ τ) (hy : hjEq τ y = s) :
    τ * (exp y - 1) ^ 2 ≤ exp s - exp y - τ * (exp y ^ 2 - 1) ∧
      exp s - exp y - τ * (exp y ^ 2 - 1) ≤ τ * (exp s - 1) ^ 2 := by
  unfold hjEq at hy
  set u := s - y with hu
  have hsu : s = y + u := by rw [hu]; ring
  have hu' : u = 2 * τ * (exp y - 1) := by rw [hu]; linarith
  have hes : exp s = exp y * exp u := by rw [hsu, exp_add]
  have hey : exp y = exp s * exp (-u) := by rw [hsu, exp_add, mul_assoc, ← exp_add]; simp
  have h1 : u + 1 ≤ exp u := add_one_le_exp u
  have h2 : -u + 1 ≤ exp (-u) := add_one_le_exp (-u)
  have hpy := exp_pos y
  have hps := exp_pos s
  constructor
  · -- `e^s − e^y ≥ e^y u = 2τ e^y (e^y − 1)`
    have : exp y * u ≤ exp s - exp y := by rw [hes]; nlinarith
    rw [hu'] at this
    nlinarith
  · -- `e^s − e^y ≤ e^s u`, and `2τ a(b − 1) − τ(b² − 1) ≤ τ(a − 1)²` as `(a − b)² ≥ 0`
    have : exp s - exp y ≤ exp s * u := by rw [hey]; nlinarith
    rw [hu'] at this
    nlinarith [mul_nonneg hτ (sq_nonneg (exp s - exp y))]

/-- `τϱ̃² ≤ Φ ≤ τϱ²` for `τ ≥ 0` (so `0 ≤ Φ ≤ τϱ²`, (3.6.3)). -/
theorem phiHJ_bounds (s : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    τ * (exp (hjY s τ) - 1) ^ 2 ≤ phiHJ s τ ∧ phiHJ s τ ≤ τ * (exp s - 1) ^ 2 :=
  phi_bounds_of hτ (hjEq_hjY hτ)

theorem phiHJ_nonneg (s : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) : 0 ≤ phiHJ s τ :=
  le_trans (mul_nonneg hτ (sq_nonneg _)) (phiHJ_bounds s hτ).1

/-! ### The paper's variables `ϱ`, `ϱ̃`, `Φ(ϱ, τ)` -/

/-- `ϱ̃(ϱ, τ) = e^{y} − 1`, `y = hjY (log(1 + ϱ)) τ`. -/
@[expose] noncomputable def rhoTilde (ρ τ : ℝ) : ℝ := exp (hjY (log (1 + ρ)) τ) - 1

/-- `Φ(ϱ, τ)` of the paper. -/
@[expose] noncomputable def Phi (ρ τ : ℝ) : ℝ := phiHJ (log (1 + ρ)) τ

theorem rhoTilde_gt {ρ τ : ℝ} : -1 < rhoTilde ρ τ := by
  unfold rhoTilde; linarith [exp_pos (hjY (log (1 + ρ)) τ)]

/-- `ϱ̃` solves `(1 + ϱ̃) e^{2τϱ̃} = 1 + ϱ`. -/
theorem one_add_rhoTilde_mul_exp {ρ τ : ℝ} (hρ : -1 < ρ) (hτ : 0 ≤ τ) :
    (1 + rhoTilde ρ τ) * exp (2 * τ * rhoTilde ρ τ) = 1 + ρ := by
  have h := hjEq_hjY (s := log (1 + ρ)) hτ
  unfold hjEq at h
  unfold rhoTilde
  rw [add_sub_cancel, ← exp_add, h, exp_log (by linarith)]

/-- `Φ(ϱ, τ) = ϱ − ϱ̃ − τϱ̃(2 + ϱ̃)`. -/
theorem Phi_eq {ρ τ : ℝ} (hρ : -1 < ρ) :
    Phi ρ τ = ρ - rhoTilde ρ τ - τ * rhoTilde ρ τ * (2 + rhoTilde ρ τ) := by
  unfold Phi phiHJ rhoTilde
  rw [exp_log (by linarith)]
  ring

/-- `Φ(ϱ, 0) = 0`. -/
theorem Phi_zero {ρ : ℝ} (hρ : -1 < ρ) : Phi ρ 0 = 0 := by
  unfold Phi phiHJ
  rw [hjY_zero, exp_log (by linarith)]
  ring

/-- `0 ≤ Φ(ϱ, τ) ≤ τϱ²` (3.6.3). -/
theorem Phi_bounds {ρ τ : ℝ} (hρ : -1 < ρ) (hτ : 0 ≤ τ) : 0 ≤ Phi ρ τ ∧ Phi ρ τ ≤ τ * ρ ^ 2 := by
  have h := phiHJ_bounds (log (1 + ρ)) hτ
  rw [exp_log (by linarith)] at h
  refine ⟨phiHJ_nonneg _ hτ, ?_⟩
  unfold Phi
  convert h.2 using 2
  ring

/-! ### Regularity (implicit function theorem) -/

/-- The implicit equation `F((s, τ), y) = y + 2τ(e^y − 1) − s`. -/
@[expose] noncomputable def hjF (q : (ℝ × ℝ) × ℝ) : ℝ := hjEq q.1.2 q.2 - q.1.1

theorem contDiff_hjF : ContDiff ℝ 1 hjF := by
  unfold hjF hjEq; fun_prop

/-- Near `(s₀, τ₀)` with `τ₀ ≥ 0`, `hjY` agrees on `{τ ≥ 0}` with a function that is `C¹` at
`(s₀, τ₀)`. -/
theorem exists_contDiffAt_hjY {s₀ τ₀ : ℝ} (hτ₀ : 0 ≤ τ₀) :
    ∃ ψ : ℝ × ℝ → ℝ, ContDiffAt ℝ 1 ψ (s₀, τ₀) ∧
      ∀ᶠ p in 𝓝 (s₀, τ₀), 0 ≤ p.2 → hjY p.1 p.2 = ψ p := by
  set y₀ := hjY s₀ τ₀
  set u : (ℝ × ℝ) × ℝ := ((s₀, τ₀), y₀) with hu
  have cdf : ContDiffAt ℝ 1 hjF u := contDiff_hjF.contDiffAt
  set c : ℝ := 1 + 2 * τ₀ * exp y₀ with hc
  have hc0 : c ≠ 0 := by have := exp_pos y₀; positivity
  -- the partial derivative in `y`
  have hg : HasDerivAt (fun y ↦ hjF ((s₀, τ₀), y)) c y₀ := by
    have : (fun y ↦ hjF ((s₀, τ₀), y)) = fun y ↦ y + 2 * τ₀ * (exp y - 1) - s₀ := by
      funext y; simp [hjF, hjEq]
    rw [this]
    have h1 := ((hasDerivAt_id y₀).add (((hasDerivAt_exp y₀).sub_const 1).const_mul
      (2 * τ₀))).sub_const s₀
    convert h1 using 1
    simp
  have hcomp : HasFDerivAt (fun y ↦ hjF ((s₀, τ₀), y))
      ((fderiv ℝ hjF u).comp (ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ)) y₀ :=
    (cdf.differentiableAt (by norm_num)).hasFDerivAt.comp y₀
      (hasFDerivAt_prodMk_right (s₀, τ₀) y₀)
  have heq : (fderiv ℝ hjF u).comp (ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ) =
      c • ContinuousLinearMap.id ℝ ℝ := by
    have := hcomp.unique hg.hasFDerivAt
    rw [this]
    ext; simp
  have if₂ : ((fderiv ℝ hjF u).comp (ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ)).IsInvertible := by
    rw [heq]
    refine ContinuousLinearMap.IsInvertible.of_inverse (g := c⁻¹ • ContinuousLinearMap.id ℝ ℝ)
      ?_ ?_ <;> ext <;> simp [hc0]
  set ψ := cdf.implicitFunction (by norm_num) if₂
  have hψc : ContDiffAt ℝ 1 ψ (s₀, τ₀) := cdf.contDiffAt_implicitFunction (by norm_num) if₂
  have hev := cdf.eventually_apply_implicitFunction (by norm_num) if₂
  have hfu : hjF u = 0 := by simp [hu, hjF, hjEq_hjY hτ₀, y₀]
  refine ⟨ψ, hψc, ?_⟩
  filter_upwards [hev] with p hp hp2
  rw [hfu] at hp
  simp only [hjF] at hp
  exact hjY_eq_of hp2 (by linarith)

/-- **The derivative identities of (3.6.3), along a path.** If `y + 2τ(e^y − 1) = s` near `x`
(the defining equation of `ϱ̃`), then `Φ = e^s − e^y − τ(e^{2y} − 1)` has derivative
`(e^s − e^y) s' + (e^y − 1)² τ'`, i.e. `∂_sΦ = e^s − e^y` (`(1 + ϱ)∂_ϱΦ − ϱ = −ϱ̃`) and
`∂_τΦ = (e^y − 1)² = ϱ̃²`. -/
theorem hasFDerivAt_phi_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s τ y : E → ℝ} {x : E} {s' τ' y' : E →L[ℝ] ℝ} (hs : HasFDerivAt s s' x)
    (hτ : HasFDerivAt τ τ' x) (hy : HasFDerivAt y y' x)
    (hid : ∀ᶠ z in 𝓝 x, hjEq (τ z) (y z) = s z) :
    HasFDerivAt (fun z ↦ exp (s z) - exp (y z) - τ z * (exp (y z) ^ 2 - 1))
      ((exp (s x) - exp (y x)) • s' + (exp (y x) - 1) ^ 2 • τ') x := by
  -- differentiate the defining equation
  have h1 : HasFDerivAt (fun z ↦ y z + 2 * (τ z * (exp (y z) - 1)))
      (y' + (2 : ℝ) • (τ x • (exp (y x) • y') + (exp (y x) - 1) • τ')) x :=
    hy.add ((hτ.mul (hy.exp.sub_const 1)).const_mul 2)
  have h1' : HasFDerivAt (fun z ↦ y z + 2 * (τ z * (exp (y z) - 1))) s' x := by
    refine hs.congr_of_eventuallyEq ?_
    filter_upwards [hid] with z hz
    rw [← hz, hjEq]; ring
  have hD := h1.unique h1'
  have h2 : HasFDerivAt (fun z ↦ exp (s z) - exp (y z) - τ z * (exp (y z) * exp (y z) - 1))
      (exp (s x) • s' - exp (y x) • y' -
        (τ x • (exp (y x) • (exp (y x) • y') + exp (y x) • (exp (y x) • y')) +
          (exp (y x) * exp (y x) - 1) • τ')) x :=
    (hs.exp.sub hy.exp).sub (hτ.mul ((hy.exp.mul hy.exp).sub_const 1))
  refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by simp only [sq])).congr_fderiv
    ?_
  ext1 v
  have hv := congrArg (fun L : E →L[ℝ] ℝ ↦ L v) hD
  simp only [add_apply, sub_apply,
    smul_apply, smul_eq_mul] at hv ⊢
  linear_combination (-exp (y x)) * hv

/-- `x ↦ hjY (s x) (τ x)` is `C¹` at `x₀` if `s`, `τ` are and `τ ≥ 0` near `x₀`. -/
theorem contDiffAt_comp_hjY {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s τ : E → ℝ} {x₀ : E} (hs : ContDiffAt ℝ 1 s x₀) (hτ : ContDiffAt ℝ 1 τ x₀)
    (hτ0 : ∀ᶠ x in 𝓝 x₀, 0 ≤ τ x) : ContDiffAt ℝ 1 (fun x ↦ hjY (s x) (τ x)) x₀ := by
  obtain ⟨ψ, hψ, hev⟩ := exists_contDiffAt_hjY (s₀ := s x₀) hτ0.self_of_nhds
  have hp : ContDiffAt ℝ 1 (fun x ↦ (s x, τ x)) x₀ := hs.prodMk hτ
  have hcomp : ContDiffAt ℝ 1 (fun x ↦ ψ (s x, τ x)) x₀ := hψ.comp x₀ hp
  have hev' : ∀ᶠ x in 𝓝 x₀, 0 ≤ (s x, τ x).2 → hjY (s x, τ x).1 (s x, τ x).2 = ψ (s x, τ x) :=
    hp.continuousAt.eventually hev
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [hev', hτ0] with x h1 h2
  exact h1 h2

/-- `x ↦ hjY (s x) (τ x)` is continuous on `K` if `s`, `τ` are and `τ ≥ 0` on `K`. -/
theorem continuousOn_comp_hjY {X : Type*} [TopologicalSpace X] {K : Set X} {s τ : X → ℝ}
    (hs : ContinuousOn s K) (hτ : ContinuousOn τ K) (hτ0 : ∀ x ∈ K, 0 ≤ τ x) :
    ContinuousOn (fun x ↦ hjY (s x) (τ x)) K := by
  intro x₀ hx₀
  obtain ⟨ψ, hψ, hev⟩ := exists_contDiffAt_hjY (s₀ := s x₀) (hτ0 x₀ hx₀)
  have hp : ContinuousWithinAt (fun x ↦ (s x, τ x)) K x₀ := (hs x₀ hx₀).prodMk (hτ x₀ hx₀)
  have hcomp : ContinuousWithinAt (fun x ↦ ψ (s x, τ x)) K x₀ :=
    hψ.continuousAt.comp_continuousWithinAt (g := ψ) (f := fun x ↦ (s x, τ x)) hp
  have hev' : ∀ᶠ x in 𝓝[K] x₀, 0 ≤ (s x, τ x).2 →
      hjY (s x, τ x).1 (s x, τ x).2 = ψ (s x, τ x) := hp.eventually hev
  refine hcomp.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [hev', self_mem_nhdsWithin] with x h1 h2
    exact h1 (hτ0 x h2)
  · exact (hev.self_of_nhds (hτ0 x₀ hx₀))

end Dockery.Internal.L361
