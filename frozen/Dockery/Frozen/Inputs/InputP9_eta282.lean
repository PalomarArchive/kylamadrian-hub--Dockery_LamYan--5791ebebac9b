/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Frozen declaration `Dockery.InputP9_eta282`

Frozen 2026-12-19, after approval by the author and an independent statement audit. Do not
edit; a defect needs an author ruling and a versioned successor.

Numerical input: the frozen `Dockery.InputP9` with the reserve `η = 0.141` replaced by
`η = 0.282 = 141/500` and nothing else changed. It is proved in this repository by a
certificate checked by reflection.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, Lemma 3.3.3 (its two forms of `Δ` agree by
  Appendix B.1).
-/

@[expose] public section

namespace Dockery

open Set

/-- **Input P9 at `η = 0.282`** (joint paper, Lemma 3.3.3, in the form of its
Appendix B.1). On `0 ≤ ω ≤ 0.56`, `0 ≤ λ ≤ 1`, `A₁, B₀ > 0`; for the same range of `ω` and all
`0 ≤ L ≤ 1`, `p + G(L) − K(L) − max{ℓ₀, ℓ₁ + 2(1 − L) B_*} ≥ 10⁻⁴`.
Definitions: `T = .65`, `s = T − ω`, `r = ω − log((1+T)/(1+s))`, `p = s/(1+s)`,
`b = r/ω`, `θ = e^ω/(1+T)`, `x = λω`, `J_j(x) = ∫₀¹ v^j (s + ωv) e^{xv} dv`,
`B = 1 + s + x J₀(x)`, `H = e^{rλ} B/(1+s)`, `D̄ = e^{rλ}(bB + J₀ + xJ₁)/(1+s)`, `D = ω D̄`,
`f = H/(1+λ)² + λD/(1+λ)`, `V = p + (1+λ) ω J₀/((1+s) B)`, `C̄ = b e^{rλ}/(1+s)`,
`z = .545 − .4λ + .35s`, `σ = D/f`, `d₀ = zσ`, `c = p|1 − σ|`, `η = .282` (was `.141`),
`G(L) = ½ ∫₀^L f[(1−c)² d₀²/(d₀+1−L)² − c²] dλ`, `A = (1 − z) D̄`,
`K(L) = sup_{L≤λ≤1} ω C̄²/(2A)`, `A₁ = A − 2η e^r C̄`, `B₀ = 1 − 2ηθ`,
`μ = max{|p − (1−e^{−r})/(1+s)|, |p − (e^r−1)/(1+s)|}`,
`B_* = μ²/(2B₀) + (e^r − 1)² ∫₀¹ ω C̄²/(2A₁) dλ`,
`ℓ₀ = H(L)(2p + L V(L))²/(2(1+L))`, `ℓ₁ = H(L) L (2p + V(L))²/(2(1+L))`. -/
def InputP9_eta282 : Prop :=
  let T : ℝ := 0.65
  let η : ℝ := 0.282
  let s : ℝ → ℝ := fun ω ↦ T - ω
  let r : ℝ → ℝ := fun ω ↦ ω - Real.log ((1 + T) / (1 + s ω))
  let p : ℝ → ℝ := fun ω ↦ s ω / (1 + s ω)
  let b : ℝ → ℝ := fun ω ↦ if ω = 0 then T / (1 + T) else r ω / ω
  let θ : ℝ → ℝ := fun ω ↦ Real.exp ω / (1 + T)
  let J : ℕ → ℝ → ℝ → ℝ := fun j ω x ↦
    ∫ v in (0 : ℝ)..1, v ^ j * (s ω + ω * v) * Real.exp (x * v)
  let B : ℝ → ℝ → ℝ := fun ω l ↦ 1 + s ω + l * ω * J 0 ω (l * ω)
  let H : ℝ → ℝ → ℝ := fun ω l ↦ Real.exp (r ω * l) * B ω l / (1 + s ω)
  let Dbar : ℝ → ℝ → ℝ := fun ω l ↦ Real.exp (r ω * l) / (1 + s ω) *
    (b ω * B ω l + J 0 ω (l * ω) + l * ω * J 1 ω (l * ω))
  let D : ℝ → ℝ → ℝ := fun ω l ↦ ω * Dbar ω l
  let f : ℝ → ℝ → ℝ := fun ω l ↦ H ω l / (1 + l) ^ 2 + l * D ω l / (1 + l)
  let V : ℝ → ℝ → ℝ := fun ω l ↦ p ω + (1 + l) * ω * J 0 ω (l * ω) / ((1 + s ω) * B ω l)
  let Cbar : ℝ → ℝ → ℝ := fun ω l ↦ b ω * Real.exp (r ω * l) / (1 + s ω)
  let z : ℝ → ℝ → ℝ := fun ω l ↦ 0.545 - 0.4 * l + 0.35 * s ω
  let σ : ℝ → ℝ → ℝ := fun ω l ↦ D ω l / f ω l
  let d₀ : ℝ → ℝ → ℝ := fun ω l ↦ z ω l * σ ω l
  let c : ℝ → ℝ → ℝ := fun ω l ↦ p ω * |1 - σ ω l|
  let G : ℝ → ℝ → ℝ := fun ω L ↦ (1 / 2) * ∫ l in (0 : ℝ)..L,
    f ω l * ((1 - c ω l) ^ 2 * d₀ ω l ^ 2 / (d₀ ω l + 1 - L) ^ 2 - c ω l ^ 2)
  let A : ℝ → ℝ → ℝ := fun ω l ↦ (1 - z ω l) * Dbar ω l
  let A₁ : ℝ → ℝ → ℝ := fun ω l ↦ A ω l - 2 * η * Real.exp (r ω) * Cbar ω l
  let B₀ : ℝ → ℝ := fun ω ↦ 1 - 2 * η * θ ω
  let μ : ℝ → ℝ := fun ω ↦ max |p ω - (1 - Real.exp (-r ω)) / (1 + s ω)|
    |p ω - (Real.exp (r ω) - 1) / (1 + s ω)|
  let Bst : ℝ → ℝ := fun ω ↦ μ ω ^ 2 / (2 * B₀ ω) +
    (Real.exp (r ω) - 1) ^ 2 * ∫ l in (0 : ℝ)..1, ω * Cbar ω l ^ 2 / (2 * A₁ ω l)
  let ℓ₀ : ℝ → ℝ → ℝ := fun ω L ↦ H ω L * (2 * p ω + L * V ω L) ^ 2 / (2 * (1 + L))
  let ℓ₁ : ℝ → ℝ → ℝ := fun ω L ↦ H ω L * L * (2 * p ω + V ω L) ^ 2 / (2 * (1 + L))
  (∀ ω ∈ Icc (0 : ℝ) 0.56, ∀ l ∈ Icc (0 : ℝ) 1, 0 < A₁ ω l ∧ 0 < B₀ ω) ∧
    ∀ ω ∈ Icc (0 : ℝ) 0.56, ∀ L ∈ Icc (0 : ℝ) 1, ∀ l ∈ Icc L 1,
      1 / 10000 ≤ p ω + G ω L - ω * Cbar ω l ^ 2 / (2 * A ω l) -
        max (ℓ₀ ω L) (ℓ₁ ω L + 2 * (1 - L) * Bst ω)

end Dockery
