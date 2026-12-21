/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Frozen.Defs.IsPositiveSteadyState
public import Dockery.WellPosedness.SteadyState.Solver
import Mathlib.Topology.UniformSpace.Dini
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Existence of the positive solution of (1.2) by monotone iteration

Let `Ω ⊆ ℝⁿ` (`n ≥ 1`) be a connected `C^{2,α}` domain (`0 < α < 1`), `m ∈ C^α(Ω̄)` with `m > 0`
on `Ω̄`, and `d > 0`. Then (1.2), `d Δθ + θ (m − θ) = 0` in `Ω`, `∂_ν θ = 0` on `∂Ω`, has a
positive classical solution with `min_{Ω̄} m ≤ θ ≤ max_{Ω̄} m`.

Proof. Write `G(φ) = φ (m − φ) + μ φ` with `μ ≥ 2 max m + 1` large enough for the linear solver
`Dockery.Internal.A1.exists_neumann_solver`; `G` is increasing in `φ ∈ [min m, max m]`. Starting
from `θ₀ = max m`, let `θ_{k+1}` solve `d Δθ_{k+1} − μ θ_{k+1} = −G(θ_k)` with `∂_ν θ_{k+1} = 0`.
The comparison principle gives `min m ≤ θ_{k+1} ≤ θ_k ≤ max m`. The Schauder bound, the `C¹ → C^α`
transfer and the interpolation `‖Dθ‖ ≤ C_ε |θ|₀ + ε [D²θ]_α` (with `ε` chosen against the Schauder
constant) give a uniform bound `[D²θ_k]_α ≤ H̄`, hence a uniform Hölder bound for `θ_k` on `Ω̄`.
The decreasing limit `θ_∞` is then Hölder, the convergence is uniform (Dini), and the solution
`w` of `d Δw − μ w = −G(θ_∞)` satisfies `|θ_{k+1} − w| ≤ (3 max m + μ) sup |θ_k − θ_∞| / μ` by
comparison; hence `w = θ_∞` on `Ω̄`, and `w` solves (1.2).

## Main statements

* `Dockery.Internal.A1.exists_isPositiveSteadyState`

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, §1, (H5): problem (1.2), with `min m ≤ θ ≤ max m`
  when `m > 0`.
-/

public section

namespace Dockery.Internal.A1

open Set Filter Topology Metric TauCeti.PDE ReactionDiffusionLib.LamLou
open scoped InnerProductSpace NNReal

variable {n : ℕ}

/-- `u ∈ C(Ω̄) ∩ C²(Ω)` with a continuous gradient extension to `Ω̄` and zero outward normal
derivative on `∂Ω`. -/
def IsNeumannC2 (Ω : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    Prop :=
  ContinuousOn u (closure Ω) ∧ ContDiffOn ℝ 2 u Ω ∧
    ∃ Du : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ,
      ContinuousOn Du (closure Ω) ∧ EqOn Du (fderiv ℝ u) Ω ∧
        ∀ z ∈ frontier Ω, Du z (-inwardUnitNormal Ω z) = 0

theorem isNeumannC2_const (Ω : Set (EuclideanSpace ℝ (Fin n))) (k : ℝ) :
    IsNeumannC2 Ω (fun _ ↦ k) :=
  ⟨continuousOn_const, contDiffOn_const, 0, continuousOn_const, fun _ _ ↦ by simp,
    fun _ _ ↦ by simp⟩

/-- `Dockery.Internal.A1.le_add_of_neumann` for `IsNeumannC2` functions. -/
theorem IsNeumannC2.le_add {hn : 0 < n} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn Ω α) (hconn : IsPreconnected Ω) {d μ s : ℝ} (hd : 0 < d)
    (hμ : 0 < μ) {u v : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsNeumannC2 Ω u)
    (hv : IsNeumannC2 Ω v) (hL : ∀ x ∈ Ω, prin d v x - μ * v x - s ≤ prin d u x - μ * u x) :
    ∀ x ∈ closure Ω, u x ≤ v x + s / μ := by
  obtain ⟨huc, hu2, Du, hDuc, hDueq, hNu⟩ := hu
  obtain ⟨hvc, hv2, Dv, hDvc, hDveq, hNv⟩ := hv
  exact le_add_of_neumann hΩ hconn hd hμ huc hu2 hDuc hDueq hNu hvc hv2 hDvc hDveq hNv hL

/-- The nonlinearity of the iteration, `G(φ) = φ (m − φ) + μ φ`. -/
noncomputable def rhsG (m : EuclideanSpace ℝ (Fin n) → ℝ) (μ : ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  φ x * (m x - φ x) + μ * φ x

/-- `a ↦ a (m − a) + μ a` is increasing on `[min m, max m]` when `μ ≥ 2 max m + 1`. -/
theorem rhs_mono {a b mx mm M μ : ℝ} (hmm : 0 ≤ mm) (hm1 : mm ≤ mx) (hμ : 2 * M + 1 ≤ μ)
    (hab : a ≤ b) (hb : b ≤ M) : a * (mx - a) + μ * a ≤ b * (mx - b) + μ * b := by
  have h : b * (mx - b) + μ * b - (a * (mx - a) + μ * a) = (b - a) * (mx + μ - a - b) := by ring
  have h2 : 0 ≤ (b - a) * (mx + μ - a - b) :=
    mul_nonneg (by linarith) (by linarith)
  linarith

/-- Lipschitz bound of `a ↦ a (m − a) + μ a` on `[min m, max m]`. -/
theorem rhs_lip {a b mx mm M μ : ℝ} (hmm : 0 < mm) (hm1 : mm ≤ mx) (hm2 : mx ≤ M)
    (hμ : 0 ≤ μ) (ha : mm ≤ a ∧ a ≤ M) (hb : mm ≤ b ∧ b ≤ M) :
    |a * (mx - a) + μ * a - (b * (mx - b) + μ * b)| ≤ (3 * M + μ) * |a - b| := by
  have h : a * (mx - a) + μ * a - (b * (mx - b) + μ * b) = (a - b) * (mx + μ - a - b) := by ring
  rw [h, abs_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [abs_le]
  constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

/-- **Existence of the positive solution of (1.2)** with `min m ≤ θ ≤ max m` (all `n ≥ 1`). -/
theorem exists_isPositiveSteadyState (hn : 0 < n) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2AlphaDomain hn Ω α) (hconn : IsPreconnected Ω)
    {m : EuclideanSpace ℝ (Fin n) → ℝ} (hm : ∃ K : ℝ≥0, HolderOnWith K α m (closure Ω))
    (hmpos : ∀ x ∈ closure Ω, 0 < m x) {d : ℝ} (hd : 0 < d) :
    ∃ θ : EuclideanSpace ℝ (Fin n) → ℝ, IsPositiveSteadyState Ω m d θ ∧
      ∀ x ∈ closure Ω, (∃ y ∈ closure Ω, m y ≤ θ x) ∧ ∃ y ∈ closure Ω, θ x ≤ m y := by
  have hΩ' := (isC2AlphaDomain_iff hn Ω α).1 hΩ
  have hK : IsCompact (closure Ω) := hΩ'.2.1.isCompact_closure
  have hKne : (closure Ω).Nonempty := hΩ'.2.2.1.closure
  obtain ⟨Km', hKm'⟩ := hm
  have hmc : ContinuousOn m (closure Ω) := hKm'.continuousOn hα0
  obtain ⟨ymax, hymax, hmax⟩ := hK.exists_isMaxOn hKne hmc
  obtain ⟨ymin, hymin, hmin⟩ := hK.exists_isMinOn hKne hmc
  obtain ⟨M, hMdef⟩ : ∃ M, M = m ymax := ⟨_, rfl⟩
  obtain ⟨mm, hmmdef⟩ : ∃ mm, mm = m ymin := ⟨_, rfl⟩
  have hmm : 0 < mm := hmmdef ▸ hmpos ymin hymin
  have hmM : ∀ x ∈ closure Ω, mm ≤ m x ∧ m x ≤ M := fun x hx ↦
    ⟨hmmdef ▸ hmin hx, hMdef ▸ hmax hx⟩
  have hmmM : mm ≤ M := (hmM ymin hymin).1.trans (hmM ymin hymin).2
  have hM0 : 0 ≤ M := hmm.le.trans hmmM
  obtain ⟨Km, hKmdef⟩ : ∃ Km : ℝ, Km = Km' := ⟨_, rfl⟩
  have hKm0 : 0 ≤ Km := hKmdef ▸ Km'.coe_nonneg
  have hmH : HolderOnWith Km.toNNReal α m Ω := by
    rw [hKmdef, Real.toNNReal_coe]; exact hKm'.mono subset_closure
  have hmb : ∀ x ∈ Ω, |m x| ≤ M := fun x hx ↦ by
    have := hmM x (subset_closure hx); rw [abs_le]; constructor <;> linarith
  -- constants
  obtain ⟨μ₀, hsolver⟩ := exists_neumann_solver hn hα0 hα1 hΩ hd
  obtain ⟨μ, hμdef⟩ : ∃ μ : ℝ, μ = max μ₀ (2 * M + 1) := ⟨_, rfl⟩
  have hμ2 : 2 * M + 1 ≤ μ := hμdef ▸ le_max_right _ _
  have hμ : 0 < μ := by linarith
  obtain ⟨C, hC, hsolve⟩ := hsolver μ (hμdef ▸ le_max_left _ _)
  obtain ⟨CΩ, hCΩ, htransfer⟩ := exists_holderOnWith_of_bounds hn hα1.le hΩ
  obtain ⟨X, hXdef⟩ : ∃ X : ℝ, X = C * CΩ * (M + (2 * M + μ)) := ⟨_, rfl⟩
  have hX : 0 ≤ X := by
    have : 0 ≤ M + (2 * M + μ) := by linarith
    rw [hXdef]; positivity
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = 1 / (2 * (X + 1)) := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hεdef]; positivity
  have hXε : X * ε ≤ 1 / 2 := by
    rw [hεdef, show X * (1 / (2 * (X + 1))) = X / (2 * (X + 1)) by ring,
      div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨Cε, hCε, hinterp⟩ := exists_norm_fderiv_le_interp hn hα0 hΩ hε
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℝ,
      Q = C * (M * (2 * M + μ) + M * Km + CΩ * (M * (1 + Cε)) * (M + (2 * M + μ))) := ⟨_, rfl⟩
  have hQ : 0 ≤ Q := by
    rw [hQdef]
    have : 0 ≤ 2 * M + μ := by linarith
    positivity
  -- one step of the iteration
  have hstep : ∀ (φ : EuclideanSpace ℝ (Fin n) → ℝ) (H : ℝ≥0), ContDiffOn ℝ 2 φ Ω →
      (∀ x ∈ Ω, mm ≤ φ x ∧ φ x ≤ M) → HolderOnWith H α (iteratedFDeriv ℝ 2 φ) Ω →
      (H : ℝ) ≤ 2 * Q → ∃ (u : EuclideanSpace ℝ (Fin n) → ℝ) (H' : ℝ≥0), IsNeumannC2 Ω u ∧
        HolderOnWith H' α (iteratedFDeriv ℝ 2 u) Ω ∧ (H' : ℝ) ≤ 2 * Q ∧
        ∀ x ∈ Ω, prin d u x - μ * u x = -rhsG m μ φ x := by
    intro φ H hφ2 hφb hφH hH
    have hφa : ∀ x ∈ Ω, |φ x| ≤ M := fun x hx ↦ by
      rw [abs_le]; constructor <;> linarith [hφb x hx]
    have hD := hinterp hM0 hφ2 hφa hφH
    obtain ⟨Kφ, hKφdef⟩ : ∃ Kφ : ℝ, Kφ = CΩ * (M + (Cε * M + ε * H)) := ⟨_, rfl⟩
    have hKφ : 0 ≤ Kφ := by rw [hKφdef]; positivity
    have hφH' : HolderOnWith Kφ.toNNReal α φ Ω := hKφdef ▸
      htransfer hM0 (by positivity) (hφ2.of_le (by norm_num)) hφa hD
    obtain ⟨hfb, hfH⟩ := holderOnWith_rhs hM0 hKφ hKm0 hμ.le hφa hmb hφH' hmH
    obtain ⟨Mf, hMfdef⟩ : ∃ Mf : ℝ,
        Mf = M * (2 * M + μ) + (M * (Kφ + Km) + Kφ * (2 * M + μ)) := ⟨_, rfl⟩
    have hB : 0 ≤ 2 * M + μ := by linarith
    have hM1 : 0 ≤ M * (Kφ + Km) + Kφ * (2 * M + μ) := by positivity
    have hMf : 0 ≤ Mf := by rw [hMfdef]; positivity
    obtain ⟨u, Du, huc, hu2, hDuc, hDueq, hNu, huH, hueq⟩ :=
      hsolve (f := fun x ↦ φ x * (φ x - m x - μ)) (Mf := Mf) hMf
        (fun x hx ↦ (hfb x hx).trans (by rw [hMfdef]; linarith))
        (hfH.mono_const (Real.toNNReal_le_toNNReal (by rw [hMfdef]; linarith [mul_nonneg hM0 hB])))
    refine ⟨u, (C * Mf).toNNReal, ⟨huc, hu2, Du, hDuc, hDueq, hNu⟩, huH, ?_, fun x hx ↦ ?_⟩
    · rw [Real.coe_toNNReal _ (by positivity)]
      have hid : C * Mf = Q + X * ε * H := by
        rw [hMfdef, hKφdef, hQdef, hXdef]; ring
      have : X * ε * H ≤ 1 / 2 * (2 * Q) := mul_le_mul hXε hH H.coe_nonneg (by norm_num)
      linarith
    · rw [hueq x hx]; simp only [rhsG]; ring
  -- comparisons
  have hbd : ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, (∀ x ∈ Ω, mm ≤ φ x ∧ φ x ≤ M) →
      ∀ x ∈ Ω, μ * mm ≤ rhsG m μ φ x ∧ rhsG m μ φ x ≤ μ * M := by
    intro φ hφ x hx
    obtain ⟨h1, h2⟩ := hmM x (subset_closure hx)
    obtain ⟨h3, h4⟩ := hφ x hx
    have hlo := rhs_mono hmm.le h1 hμ2 h3 h4
    have hhi := rhs_mono hmm.le h1 hμ2 h4 le_rfl
    simp only [rhsG]
    constructor
    · nlinarith [mul_nonneg hmm.le (sub_nonneg.2 h1)]
    · nlinarith [mul_nonneg hM0 (sub_nonneg.2 h2)]
  have hupper : ∀ u φ : EuclideanSpace ℝ (Fin n) → ℝ, IsNeumannC2 Ω u →
      (∀ x ∈ Ω, mm ≤ φ x ∧ φ x ≤ M) → (∀ x ∈ Ω, prin d u x - μ * u x = -rhsG m μ φ x) →
      ∀ x ∈ closure Ω, mm ≤ u x ∧ u x ≤ M := by
    intro u φ hu hφ heq x hx
    constructor
    · have := (isNeumannC2_const Ω mm).le_add hΩ hconn hd hμ (s := 0) hu (fun y hy ↦ by
        rw [prin_const, heq y hy]; linarith [(hbd φ hφ y hy).1]) x hx
      simpa using this
    · have := hu.le_add hΩ hconn hd hμ (s := 0) (isNeumannC2_const Ω M) (fun y hy ↦ by
        rw [prin_const, heq y hy]; linarith [(hbd φ hφ y hy).2]) x hx
      simpa using this
  -- the iteration on pairs `(θ_{k+1}, θ_k)`
  let Inv : (EuclideanSpace ℝ (Fin n) → ℝ) × (EuclideanSpace ℝ (Fin n) → ℝ) → Prop := fun p ↦
    IsNeumannC2 Ω p.1 ∧
      (∃ H : ℝ≥0, HolderOnWith H α (iteratedFDeriv ℝ 2 p.1) Ω ∧ (H : ℝ) ≤ 2 * Q) ∧
      (∀ x ∈ closure Ω, mm ≤ p.1 x ∧ p.1 x ≤ M) ∧ (∀ x ∈ Ω, mm ≤ p.2 x ∧ p.2 x ≤ M) ∧
      (∀ x ∈ Ω, prin d p.1 x - μ * p.1 x = -rhsG m μ p.2 x) ∧
      ∀ x ∈ closure Ω, p.1 x ≤ p.2 x
  have hp0 : ∃ p, Inv p := by
    have hc2 : HolderOnWith 0 α
        (iteratedFDeriv ℝ 2 (fun _ : EuclideanSpace ℝ (Fin n) ↦ M)) Ω := by
      rw [iteratedFDeriv_const_of_ne (by norm_num)]
      exact HolderWith.const.holderOnWith Ω
    obtain ⟨u, H', hu, huH, hH', hueq⟩ := hstep (fun _ ↦ M) 0 contDiffOn_const
      (fun _ _ ↦ ⟨hmmM, le_rfl⟩) hc2 (by simpa using hQ)
    have hb := hupper u _ hu (fun _ _ ↦ ⟨hmmM, le_rfl⟩) hueq
    exact ⟨(u, fun _ ↦ M), hu, ⟨H', huH, hH'⟩, hb, fun _ _ ↦ ⟨hmmM, le_rfl⟩, hueq,
      fun x hx ↦ (hb x hx).2⟩
  have hnext : ∀ p : {p // Inv p}, ∃ q : {p // Inv p}, q.1.2 = p.1.1 := by
    rintro ⟨⟨φ, ψ⟩, hφ, ⟨H, hφH, hH⟩, hφb, hψb, hφeq, hφψ⟩
    have hφb' : ∀ x ∈ Ω, mm ≤ φ x ∧ φ x ≤ M := fun x hx ↦ hφb x (subset_closure hx)
    obtain ⟨u, H', hu, huH, hH', hueq⟩ := hstep φ H hφ.2.1 hφb' hφH hH
    have hb := hupper u φ hu hφb' hueq
    refine ⟨⟨(u, φ), hu, ⟨H', huH, hH'⟩, hb, hφb', hueq, fun x hx ↦ ?_⟩, rfl⟩
    have := hu.le_add hΩ hconn hd hμ (s := 0) hφ (fun y hy ↦ by
      rw [hueq y hy, hφeq y hy]
      have := rhs_mono hmm.le (hmM y (subset_closure hy)).1 hμ2
        (hφψ y (subset_closure hy)) (hψb y hy).2
      simp only [rhsG]; linarith) x hx
    simpa using this
  obtain ⟨p0, hp0⟩ := hp0
  choose F hF using hnext
  let seq : ℕ → {p // Inv p} := fun k ↦ F^[k] ⟨p0, hp0⟩
  let θ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k ↦ (seq k).1.1
  have hsucc : ∀ k, (seq (k + 1)).1.2 = θ k := fun k ↦ by
    simp only [seq, θ, Function.iterate_succ_apply']
    exact hF _
  have hInv : ∀ k, Inv ((seq k).1) := fun k ↦ (seq k).2
  have hθN : ∀ k, IsNeumannC2 Ω (θ k) := fun k ↦ (hInv k).1
  have hθb : ∀ k, ∀ x ∈ closure Ω, mm ≤ θ k x ∧ θ k x ≤ M := fun k ↦ (hInv k).2.2.1
  have hθanti : ∀ k, ∀ x ∈ closure Ω, θ (k + 1) x ≤ θ k x := fun k x hx ↦ by
    have := (hInv (k + 1)).2.2.2.2.2 x hx
    rwa [hsucc k] at this
  have hθeq : ∀ k, ∀ x ∈ Ω, prin d (θ (k + 1)) x - μ * θ (k + 1) x = -rhsG m μ (θ k) x :=
    fun k x hx ↦ by
      have := (hInv (k + 1)).2.2.2.2.1 x hx
      rwa [hsucc k] at this
  -- uniform Hölder bound
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = CΩ * (M + (Cε * M + ε * (2 * Q))) := ⟨_, rfl⟩
  have hL : 0 ≤ L := by rw [hLdef]; positivity
  have hθH : ∀ k, HolderOnWith L.toNNReal α (θ k) (closure Ω) := by
    intro k
    obtain ⟨H, hH, hHQ⟩ := (hInv k).2.1
    have hθa : ∀ x ∈ Ω, |θ k x| ≤ M := fun x hx ↦ by
      have := hθb k x (subset_closure hx); rw [abs_le]; constructor <;> linarith
    have hD : ∀ x ∈ Ω, ‖fderiv ℝ (θ k) x‖ ≤ Cε * M + ε * (2 * Q) := fun x hx ↦
      (hinterp hM0 (hθN k).2.1 hθa hH x hx).trans (by gcongr)
    have := htransfer hM0 (by positivity) ((hθN k).2.1.of_le (by norm_num)) hθa hD
    rw [← hLdef] at this
    exact holderOnWith_closure_of_continuousOn hα0 (hθN k).1 this
  -- the limit
  let θi : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ⨅ k, θ k x
  have hanti : ∀ x ∈ closure Ω, Antitone fun k ↦ θ k x := fun x hx ↦
    antitone_nat_of_succ_le fun k ↦ hθanti k x hx
  have hbdd : ∀ x ∈ closure Ω, BddBelow (range fun k ↦ θ k x) := fun x hx ↦
    ⟨mm, by rintro _ ⟨k, rfl⟩; exact (hθb k x hx).1⟩
  have hlim : ∀ x ∈ closure Ω, Tendsto (fun k ↦ θ k x) atTop (𝓝 (θi x)) := fun x hx ↦
    tendsto_atTop_ciInf (hanti x hx) (hbdd x hx)
  have hθib : ∀ x ∈ closure Ω, mm ≤ θi x ∧ θi x ≤ M := fun x hx ↦
    ⟨le_ciInf fun k ↦ (hθb k x hx).1, (ciInf_le (hbdd x hx) 0).trans (hθb 0 x hx).2⟩
  have hθiH : HolderOnWith L.toNNReal α θi (closure Ω) :=
    HolderOnWith.of_dist_le fun x hx y hy ↦
      le_of_tendsto' ((hlim x hx).dist (hlim y hy)) fun k ↦ (hθH k).dist_le hx hy
  have hθic : ContinuousOn θi (closure Ω) := hθiH.continuousOn hα0
  have hunif : TendstoUniformlyOn θ θi atTop (closure Ω) :=
    Antitone.tendstoUniformlyOn_of_forall_tendsto hK (fun k ↦ (hθN k).1) hanti hθic hlim
  -- the solution `w` of the linear problem with right-hand side `−G(θ_∞)`
  have hθia : ∀ x ∈ Ω, |θi x| ≤ M := fun x hx ↦ by
    have := hθib x (subset_closure hx); rw [abs_le]; constructor <;> linarith
  obtain ⟨hfb, hfH⟩ := holderOnWith_rhs hM0 hL hKm0 hμ.le hθia hmb (hθiH.mono subset_closure) hmH
  have hB : 0 ≤ 2 * M + μ := by linarith
  have hM1 : 0 ≤ M * (L + Km) + L * (2 * M + μ) := by positivity
  obtain ⟨w, Dw, hwc, hw2, hDwc, hDweq, hNw, -, hweq⟩ :=
    hsolve (f := fun x ↦ θi x * (θi x - m x - μ))
      (Mf := M * (2 * M + μ) + (M * (L + Km) + L * (2 * M + μ))) (by positivity)
      (fun x hx ↦ (hfb x hx).trans (by linarith))
      (hfH.mono_const (Real.toNNReal_le_toNNReal (by linarith [mul_nonneg hM0 hB])))
  have hwN : IsNeumannC2 Ω w := ⟨hwc, hw2, Dw, hDwc, hDweq, hNw⟩
  -- comparison of `θ_{k+1}` with `w`
  have hcmp : ∀ k, ∀ s : ℝ, 0 ≤ s → (∀ x ∈ closure Ω, |θ k x - θi x| ≤ s) →
      ∀ x ∈ closure Ω, θ (k + 1) x ≤ w x + (3 * M + μ) * s / μ ∧
        w x ≤ θ (k + 1) x + (3 * M + μ) * s / μ := by
    intro k s hs hks x hx
    have hG : ∀ y ∈ Ω, |rhsG m μ (θ k) y - rhsG m μ θi y| ≤ (3 * M + μ) * s := fun y hy ↦ by
      have hy' := subset_closure hy
      have := rhs_lip hmm (hmM y hy').1 (hmM y hy').2 hμ.le (hθb k y hy') (hθib y hy')
      exact this.trans (mul_le_mul_of_nonneg_left (hks y hy') (by linarith))
    constructor
    · refine (hθN (k + 1)).le_add hΩ hconn hd hμ hwN (fun y hy ↦ ?_) x hx
      rw [hθeq k y hy, hweq y hy]
      have := (abs_le.1 (hG y hy)).2
      simp only [rhsG] at this ⊢; linarith
    · refine hwN.le_add hΩ hconn hd hμ (hθN (k + 1)) (fun y hy ↦ ?_) x hx
      rw [hθeq k y hy, hweq y hy]
      have := (abs_le.1 (hG y hy)).1
      simp only [rhsG] at this ⊢; linarith
  have hθiw : ∀ x ∈ closure Ω, θi x = w x := by
    intro x hx
    have key : ∀ η : ℝ, 0 < η → θi x ≤ w x + η ∧ w x ≤ θi x + η := by
      intro η hη
      have hLg : 0 < 3 * M + μ := by linarith
      set e : ℝ := η * μ / (μ + (3 * M + μ)) with he
      have hepos : 0 < e := by positivity
      have hsum : e + (3 * M + μ) * e / μ = η := by
        rw [he]; field_simp
      obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hunif e hepos)
      have hks : ∀ y ∈ closure Ω, |θ N y - θi y| ≤ e := fun y hy ↦ by
        have := hN N le_rfl y hy
        rw [dist_comm, Real.dist_eq] at this
        exact this.le
      obtain ⟨h1, h2⟩ := hcmp N e hepos.le hks x hx
      have h3 : θi x ≤ θ (N + 1) x := ciInf_le (hbdd x hx) _
      have h4 := hθanti N x hx
      have h5 := (abs_le.1 (hks x hx)).2
      have h6 : 0 ≤ (3 * M + μ) * e / μ := by positivity
      constructor <;> linarith
    exact le_antisymm (le_of_forall_pos_le_add fun η hη ↦ (key η hη).1)
      (le_of_forall_pos_le_add fun η hη ↦ (key η hη).2)
  -- `w` solves (1.2)
  refine ⟨w, ⟨⟨hw2, hwc, Dw, hDwc, hDweq, fun x hx ↦ ?_, fun z hz ↦ ?_⟩, fun x hx ↦ ?_⟩,
    fun x hx ↦ ⟨⟨ymin, hymin, ?_⟩, ymax, hymax, ?_⟩⟩
  · rw [nonDivergenceOp_eq_add]
    beta_reduce
    have h := hweq x hx
    rw [hθiw x (subset_closure hx)] at h
    simp only [prin] at h
    linear_combination (-1 : ℝ) * h
  · simpa using hNw z hz
  · rw [← hθiw x hx]; exact hmm.trans_le (hθib x hx).1
  · rw [← hθiw x hx, ← hmmdef]; exact (hθib x hx).1
  · rw [← hθiw x hx, ← hMdef]; exact (hθib x hx).2

end Dockery.Internal.A1
