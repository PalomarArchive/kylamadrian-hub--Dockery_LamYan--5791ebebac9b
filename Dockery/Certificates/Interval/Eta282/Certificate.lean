/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Certificates.Interval.Eta282.Strips1
public import Dockery.Certificates.Interval.Eta282.Strips2
public import Dockery.Certificates.Interval.Eta282.Strips3
public import Dockery.Certificates.Interval.Eta282.Strips4
public import Dockery.Certificates.Interval.Eta282.Strips5
public import Dockery.Certificates.Interval.Eta282.Strips6
public import Dockery.Certificates.Interval.Eta282.Assembly

/-!
# Lemma 3.3.3 (`η = 0.282`, input `InputP9_eta282`) by a kernel-checked interval certificate

`grid` lists 203 strips `(w0, w1, n)`: `ω ∈ [w0, w1]/2³⁰` with `n` uniform `λ`-cells (6000
`(ω, λ)`-cells in total, at most 128 per strip); it is the reviewed grid `grid_rec_5e-4.json`
(sha256 `e3e2cd39f87a6da6…`). Each strip is checked by kernel evaluation in
`Dockery.Certificates.Interval.Eta282.Strips1`–`Strips6` (`decide +kernel`, natural-number
arithmetic; no compiled evaluation, no axioms beyond the standard ones).
`Dockery.Proof.inputP9_eta282_holds` proves the frozen statement `Dockery.InputP9_eta282` from them
via `grid_sound2`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, Lemma 3.3.3 and
  Appendix B (B.3–B.4).
-/

@[expose] public section

namespace Dockery.Internal.P9K2

open Dockery.Internal.P9K (chain)

/-- The certificate grid. -/
def grid : List (ℕ × ℕ × ℕ) :=
  grid1 ++ grid2 ++ grid3 ++ grid4 ++ grid5 ++ grid6

theorem chain_grid : chain 0 grid = true := by decide +kernel

theorem all_append {l1 l2 : List (ℕ × ℕ × ℕ)}
    (h1 : ∀ c ∈ l1, strip c.1 c.2.1 c.2.2 = true)
    (h2 : ∀ c ∈ l2, strip c.1 c.2.1 c.2.2 = true) :
    ∀ c ∈ l1 ++ l2, strip c.1 c.2.1 c.2.2 = true := fun c hc =>
  (List.mem_append.1 hc).elim (h1 c) (h2 c)

theorem all_grid : ∀ c ∈ grid, strip c.1 c.2.1 c.2.2 = true :=
  all_append (all_append (all_append (all_append (all_append all_grid1 all_grid2) all_grid3)
    all_grid4) all_grid5) all_grid6

end Dockery.Internal.P9K2

namespace Dockery.Proof

/-- **Lemma 3.3.3, `η = 0.282` (input `InputP9_eta282`)**, proved by the kernel-checked
certificate. -/
theorem inputP9_eta282_holds : Dockery.InputP9_eta282 :=
  Internal.P9K2.lemma41e_iff.1
    (Internal.P9K2.grid_sound2 Internal.P9K2.chain_grid Internal.P9K2.all_grid)

end Dockery.Proof
