/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Palomar.DockeryLamYan.Definitions
import Palomar.DockeryLamYan.Bridge
import Dockery.Frozen.Theorems.thm2_1_i
import Dockery.Frozen.Theorems.thmA_ii
import Dockery.Frozen.Theorems.thmB
import Dockery.Frozen.Theorems.thmC1d

/-!
# Palomar Solution: Theorems A, B and C of Yan and Lam

Proofs of the four statements of `Palomar.DockeryLamYan.Challenge`. The definitions come from
`Palomar.DockeryLamYan.Definitions`, whose definition block is byte-identical to the Challenge's;
`Palomar.DockeryLamYan.Bridge` rewrites them to the library's definitions, and each theorem is
then the sealed frozen theorem of the same content: `Dockery.thm2_1_i` (A(i)),
`Dockery.thmA_ii` (A(ii)), `Dockery.thmB` (B) and `Dockery.thmC1d` (C).
-/

public section

namespace DockeryLamYan

open Set Filter Topology
open scoped NNReal Laplacian

/-- **Theorem A(i)** (§1.1; oscillation of the resource). "Assume (H) and `m > 0`.
Then (S) holds provided … (i) `max m ≤ (7/4) min m`."
Standing assumptions (H) as binders; `max m ≤ (7/4) min m` as `4 m(x) ≤ 7 m(y)` on `Ω̄`;
`θ = θ_{d₁}` (the positive steady state (1.2)) is asserted to exist. -/
theorem theorem_A_i {n : ℕ} (hn : 0 < n) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2AlphaDomain hn Ω α)
    (hΩc : IsConnected Ω) {m : EuclideanSpace ℝ (Fin n) → ℝ}
    (hm : ∃ K : ℝ≥0, HolderOnWith K α m (closure Ω)) (hm_nc : ∃ x ∈ Ω, ∃ y ∈ Ω, m x ≠ m y)
    {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ} (hd_pos : ∀ i, 0 < d i) (hd_mono : StrictMono d)
    {u₀ : Fin N → EuclideanSpace ℝ (Fin n) → ℝ} (hu₀_cont : ∀ i, ContinuousOn (u₀ i) (closure Ω))
    (hu₀_nonneg : ∀ i, ∀ x ∈ closure Ω, 0 ≤ u₀ i x) (hu₀_ne : ∀ i, ∃ x ∈ closure Ω, u₀ i x ≠ 0)
    {u : Fin N → ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsClassicalSolution Ω m d u₀ u)
    (hm_pos : ∀ x ∈ closure Ω, 0 < m x)
    (hCm : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, 4 * m x ≤ 7 * m y) :
    ∃ θ : EuclideanSpace ℝ (Fin n) → ℝ,
      IsPositiveSteadyState Ω m (d ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hN⟩) θ ∧
        ExclusionLimit Ω ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hN⟩ u θ := by
  rw [isC2AlphaDomain_eq] at hΩ
  rw [isClassicalSolution_eq] at hu
  rw [isPositiveSteadyState_eq, exclusionLimit_eq]
  exact Dockery.thm2_1_i hn hα₀ hα₁ hΩ hΩc hm hm_nc hN hd_pos hd_mono hu₀_cont hu₀_nonneg hu₀_ne hu
    hm_pos hCm

/-- **Theorem A(ii)** (§1.1; oscillation of the resource). "Assume (H) and `m > 0`. …
(ii) If `max m ≤ 2 min m`, then (S) holds for any set of diffusion rates `d₁ < ⋯ < d_N` such
that `d_N/d₁ ≤ 20.9`."
`max m ≤ 2 min m` as `m(x) ≤ 2 m(y)` on `Ω̄`; `d_N/d₁ ≤ 20.9` as `d_N ≤ 20.9 d₁`; `θ = θ_{d₁}`
(the positive steady state (1.2)) is asserted to exist. -/
theorem theorem_A_ii {n : ℕ} (hn : 0 < n) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2AlphaDomain hn Ω α)
    (hΩc : IsConnected Ω) {m : EuclideanSpace ℝ (Fin n) → ℝ}
    (hm : ∃ K : ℝ≥0, HolderOnWith K α m (closure Ω)) (hm_nc : ∃ x ∈ Ω, ∃ y ∈ Ω, m x ≠ m y)
    {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ} (hd_pos : ∀ i, 0 < d i) (hd_mono : StrictMono d)
    {u₀ : Fin N → EuclideanSpace ℝ (Fin n) → ℝ} (hu₀_cont : ∀ i, ContinuousOn (u₀ i) (closure Ω))
    (hu₀_nonneg : ∀ i, ∀ x ∈ closure Ω, 0 ≤ u₀ i x) (hu₀_ne : ∀ i, ∃ x ∈ closure Ω, u₀ i x ≠ 0)
    {u : Fin N → ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsClassicalSolution Ω m d u₀ u)
    (hm_pos : ∀ x ∈ closure Ω, 0 < m x)
    (hCm : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, m x ≤ 2 * m y)
    (hd209 : d ⟨N - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hN) Nat.one_pos⟩ ≤
      20.9 * d ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hN⟩) :
    ∃ θ : EuclideanSpace ℝ (Fin n) → ℝ,
      IsPositiveSteadyState Ω m (d ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hN⟩) θ ∧
        ExclusionLimit Ω ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hN⟩ u θ := by
  rw [isC2AlphaDomain_eq] at hΩ
  rw [isClassicalSolution_eq] at hu
  rw [isPositiveSteadyState_eq, exclusionLimit_eq]
  exact Dockery.thmA_ii hn hα₀ hα₁ hΩ hΩc hm hm_nc hN hd_pos hd_mono hu₀_cont hu₀_nonneg hu₀_ne hu
    hm_pos hCm hd209

/-- **Theorem B** (§1.1; sign-changing `m`). "Assume (H). Given the diffusion rates
`d₁ < ⋯ < d_N`, let `θ = θ_{d₁}` be the steady state (1.2) of the slowest species, and put
`Θ = log(max θ / min θ)` and `M = max(m/θ)`. If `Θ ≤ 0.56` and `(M − 1)Θ < 1.128` (1.3), then
(S) holds. `m` may change sign."
(S): `u₁ → θ` and `uᵢ → 0` (`i ≥ 2`) uniformly on `Ω̄`. `M`, `Θ` as upper bounds:
`m(x) ≤ M θ(x)` and `θ(x) ≤ e^Θ θ(y)` for `x, y ∈ Ω̄` (`θ > 0` on `Ω̄`). -/
theorem theorem_B {n : ℕ} (hn : 0 < n) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2AlphaDomain hn Ω α)
    (hΩc : IsConnected Ω) {m : EuclideanSpace ℝ (Fin n) → ℝ}
    (hm : ∃ K : ℝ≥0, HolderOnWith K α m (closure Ω)) (hm_nc : ∃ x ∈ Ω, ∃ y ∈ Ω, m x ≠ m y)
    {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ} (hd_pos : ∀ i, 0 < d i) (hd_mono : StrictMono d)
    {u₀ : Fin N → EuclideanSpace ℝ (Fin n) → ℝ} (hu₀_cont : ∀ i, ContinuousOn (u₀ i) (closure Ω))
    (hu₀_nonneg : ∀ i, ∀ x ∈ closure Ω, 0 ≤ u₀ i x) (hu₀_ne : ∀ i, ∃ x ∈ closure Ω, u₀ i x ≠ 0)
    {u : Fin N → ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsClassicalSolution Ω m d u₀ u)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hθ : IsPositiveSteadyState Ω m (d ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hN⟩) θ)
    {M Θ : ℝ} (hM : ∀ x ∈ closure Ω, m x ≤ M * θ x)
    (hΘ : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, θ x ≤ Real.exp Θ * θ y)
    (h13a : Θ ≤ 0.56) (h13b : (M - 1) * Θ < 1.128) :
    ExclusionLimit Ω ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hN⟩ u θ := by
  rw [isC2AlphaDomain_eq] at hΩ
  rw [isClassicalSolution_eq] at hu
  rw [isPositiveSteadyState_eq] at hθ
  rw [exclusionLimit_eq]
  exact Dockery.thmB hn hα₀ hα₁ hΩ hΩc hm hm_nc hN hd_pos hd_mono hu₀_cont hu₀_nonneg hu₀_ne hu hθ
    hM hΘ h13a h13b

/-- **Theorem C** (§1.1; one space dimension). "Assume (H) with `Ω ⊂ ℝ` a bounded open
interval and `m ≥ 0`, and let `θ = θ_{d₁}` be the steady state (1.2) of the slowest species.
Then (S) holds provided `log(max θ / min θ) ≤ 0.56`. No bound on `max(m/θ)` is needed."
`n = 1` (`hn₁`); `m ≥ 0` on `Ω̄`; `log(max θ / min θ) ≤ 0.56` as `θ(x) ≤ e^{0.56} θ(y)` for
`x, y ∈ Ω̄` (`θ > 0` on `Ω̄`). (S): `u₁ → θ` and `uᵢ → 0` (`i ≥ 2`) uniformly on `Ω̄`. -/
theorem theorem_C {n : ℕ} (hn : 0 < n) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2AlphaDomain hn Ω α)
    (hΩc : IsConnected Ω) {m : EuclideanSpace ℝ (Fin n) → ℝ}
    (hm : ∃ K : ℝ≥0, HolderOnWith K α m (closure Ω)) (hm_nc : ∃ x ∈ Ω, ∃ y ∈ Ω, m x ≠ m y)
    {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ} (hd_pos : ∀ i, 0 < d i) (hd_mono : StrictMono d)
    {u₀ : Fin N → EuclideanSpace ℝ (Fin n) → ℝ} (hu₀_cont : ∀ i, ContinuousOn (u₀ i) (closure Ω))
    (hu₀_nonneg : ∀ i, ∀ x ∈ closure Ω, 0 ≤ u₀ i x) (hu₀_ne : ∀ i, ∃ x ∈ closure Ω, u₀ i x ≠ 0)
    {u : Fin N → ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsClassicalSolution Ω m d u₀ u)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hθ : IsPositiveSteadyState Ω m (d ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hN⟩) θ)
    (hn₁ : n = 1) (hm_nonneg : ∀ x ∈ closure Ω, 0 ≤ m x)
    (hC : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, θ x ≤ Real.exp 0.56 * θ y) :
    ExclusionLimit Ω ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hN⟩ u θ := by
  rw [isC2AlphaDomain_eq] at hΩ
  rw [isClassicalSolution_eq] at hu
  rw [isPositiveSteadyState_eq] at hθ
  rw [exclusionLimit_eq]
  exact Dockery.thmC1d hn hα₀ hα₁ hΩ hΩc hm hm_nc hN hd_pos hd_mono hu₀_cont hu₀_nonneg hu₀_ne hu hθ
    hn₁ hm_nonneg hC

end DockeryLamYan

end
