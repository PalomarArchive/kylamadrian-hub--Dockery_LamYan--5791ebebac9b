# Dockery_LamYan

[![build](https://github.com/kylamadrian-hub/Dockery_LamYan/actions/workflows/build.yml/badge.svg)](https://github.com/kylamadrian-hub/Dockery_LamYan/actions/workflows/build.yml)

A Lean 4 formalization of the main results of

> An Yan and King-Yeung Lam, *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
> manuscript, version of 21 December 2026.

The paper studies `N ≥ 2` populations `u₁, …, u_N ≥ 0` that share a resource `m(x)` in a bounded
`C^{2+α}` domain `Ω ⊂ ℝⁿ` and differ only in their diffusion rates `d₁ < d₂ < ⋯ < d_N`:

```
∂ₜuᵢ = dᵢ Δuᵢ + (m − S) uᵢ  in Ω × (0, ∞),   ∂_ν uᵢ = 0  on ∂Ω × (0, ∞),   S = u₁ + ⋯ + u_N.
```

Under the standing assumptions (H), the slowest species alone has a positive steady state `θ`
(`d₁ Δθ + θ(m − θ) = 0`, Neumann boundary condition). Each theorem gives a sufficient condition
for **(S), selection of the slowest species**: for every nonnegative, nonzero continuous initial
datum, `u₁(·, t) → θ` and `uᵢ(·, t) → 0` (`i ≥ 2`) uniformly on `Ω̄` as `t → ∞`.

| Paper | Condition for (S) | Lean statement (frozen) | State |
|---|---|---|---|
| Theorem A(i) | `m > 0`, `max m ≤ (7/4) min m` | `Dockery.thm2_1_i` | proved, sealed |
| Theorem A(ii) | `m > 0`, `max m ≤ 2 min m`, `d_N/d₁ ≤ 20.9` | `Dockery.thmA_ii` | proved, sealed |
| Theorem B | `Θ ≤ 0.56` and `(M − 1)Θ < 1.128`, where `Θ = log(max θ/min θ)`, `M = max(m/θ)`; `m` may change sign | `Dockery.thmB` | proved, sealed |
| Theorem C | `n = 1`, `m ≥ 0`, `log(max θ/min θ) ≤ 0.56` | `Dockery.thmC1d` | proved, sealed |

## Dependency graph

Arrows point from a result to the results that use it. Blue: computer-assisted steps, checked by
the Lean kernel (proof by reflection). Numbers refer to the manuscript version of
21 December 2026.

```mermaid
flowchart BT
  classDef thm fill:#a5d6a7,stroke:#1b5e20,color:#000,font-weight:bold
  classDef lem fill:#e8f5e9,stroke:#2e7d32,color:#000
  classDef comp fill:#bbdefb,stroke:#0d47a1,color:#000
  classDef base fill:#eeeeee,stroke:#757575,color:#000

  H["Standing facts under (H): steady state (1.2) and min m ≤ θ ≤ max m,<br/>solutions of (1.1), compactness of translates, maximum principles"]:::base
  L333["Lemma 3.3.3<br/>interval certificate, η = 0.282"]:::comp
  S33["§3.1–3.3: nested-group functional,<br/>dissipation identity, composition inequality"]:::lem
  L361["Lemma 3.6.1 (§3.6)<br/>density inequality, every M"]:::lem
  C362["Corollary 3.6.2<br/>constant reserve"]:::lem
  L35["Lemmas 3.5.1–3.5.2<br/>density inequality on an interval"]:::lem
  P341["Proposition 3.4.1<br/>reduction to the density inequality"]:::lem
  CONV["Convergence: LaSalle invariance,<br/>exclusion of the faster species"]:::lem
  M41["Lemmas 4.1.1–4.1.2, 4.5.2<br/>tilted moments and decay"]:::lem
  L461["Lemma 4.6.1<br/>Bernstein bounds"]:::comp
  L451["Lemma 4.5.1<br/>variance correction"]:::lem
  L431["Lemma 4.3.1<br/>mixture functional and dissipation"]:::lem
  L441["Lemma 4.4.1<br/>density inequality, variable reserve"]:::lem
  L471["Lemma 4.7.1<br/>integrability"]:::lem

  B["Theorem B"]:::thm
  C["Theorem C (n = 1)"]:::thm
  Ai["Theorem A(i)"]:::thm
  Aii["Theorem A(ii)"]:::thm

  L333 --> S33
  S33 --> P341
  H --> P341
  CONV --> P341
  L361 --> C362
  C362 --> B
  P341 --> B
  L35 --> C
  P341 --> C
  B --> Ai
  H --> Ai
  M41 --> L451
  L461 --> L451
  L451 --> L471
  L431 --> L471
  L361 --> L441
  L441 --> L471
  L471 --> Aii
  CONV --> Aii
  H --> Aii
```

## Status

- **Proved, with no cited input and only the standard axioms** `propext`, `Classical.choice`,
  `Quot.sound`: Theorems A(i) (`Dockery.Proof.thm2_1_i_final`), A(ii)
  (`Dockery.Proof.thmA_ii_final`) and B (`Dockery.Proof.thmB_final`), in every dimension `n ≥ 1`,
  and Theorem C (`Dockery.Proof.thmC1d_final`). The well-posedness facts used along the way (the
  scalar steady state, compactness of time translates, the strong maximum principle, positivity
  and bounds of solutions) are proved in Lean here.
- **The computer step** of the paper (Lemma 3.3.3, the interval computation at `η = 0.282`) is
  the frozen proposition `Dockery.InputP9_eta282`, proved in Lean by reflection: a Boolean
  checker with a soundness theorem, evaluated by the Lean kernel (`decide +kernel`)
  (`Dockery.Proof.inputP9_eta282_holds`,
  `Dockery/Certificates/Interval/Eta282/Certificate.lean`). Theorem C is proved from it and the one-dimensional density estimate (Lemmas 3.5.1–3.5.2); Theorem B from it and
  the density estimate of Lemma 3.6.1 (Corollary 3.6.2).
- **The second computer step** (Lemma 4.6.1, the Bernstein bounds for Theorem A(ii)) is proved
  in Lean by reflection as well: a verified two-variable Bernstein checker with de Casteljau
  subdivision (`Dockery/Certificates/Bernstein`) run by the kernel on the four polynomials of
  Appendix D (`Dockery/Certificates/Bernstein/Polys.lean`).
  `Dockery/Certificates/Bernstein/scripts/verify_bernstein.py` repeats the computation in exact
  rational arithmetic outside Lean.
- **Theorem A(ii)** follows Section 4 (exponential-mixture functional, `Dockery/Mixture`), with
  Lemma 3.6.1 (`Dockery/DensityEstimate`) in the form of Lemma 4.4.1.
- **Sealing.** A proved theorem's frozen file has the body `by exact Dockery.Proof.…_final …`,
  set after an independent audit with a fresh build and a kernel replay. `Seal/Check.lean` also
  checks that each proved theorem has exactly the frozen type (`rfl`).
- **Classical solutions.** The theorems apply to every classical solution `u` of the system;
  the global existence of such solutions is classical and is not part of their statements. The
  frozen propositions `Dockery.InputA2` (existence) and `Dockery.InputP9` (the interval
  inequality at `η = 0.141`) are not used by the four theorems and are not proved in Lean; some
  auxiliary library lemmas take them as hypotheses.

Numbers of sections, lemmas and equations refer to the manuscript version of 21 December 2026.

## Trust surface

What a reader has to check is the statements, not the proofs:

- `frozen/Dockery/Frozen/Defs/` (10 definitions), `frozen/Dockery/Frozen/Inputs/` (8
  propositions, each either proved here or unused by the theorems) and
  `frozen/Dockery/Frozen/Theorems/` (4 theorems), one declaration per file, approved by
  K.-Y. Lam after an independent statement audit. Docstrings quote the manuscript where it states
  the object; objects auxiliary to the formal proof are described without citation.
  `frozen/frozen-manifest.json` records the SHA-256 of every file;
  `python3 scripts/check_frozen.py` checks them.
- The vendored definitions they use (`vendor/`, see the READMEs there): `IsC2AlphaDomain`
  (PaperLib) and `IsObliqueClassicalSolution` (ReactionDiffusionLib).

Everything under `Dockery/` (namespaces `Dockery.Proof`, `Dockery.Internal.*`) is proof code
checked by Lean. Its namespaces are working names of the development; its module paths are
sorted by topic (see Layout).

## Palomar entry

`Palomar/DockeryLamYan/` is a Comparator Challenge/Solution pair for the
[Palomar registry](https://github.com/PalomarRegistry/PalomarSubmission), with
`comparator.json` and `formalization.yaml`:

- `Challenge.lean` states the four theorems (`DockeryLamYan.theorem_A_i`, `theorem_A_ii`,
  `theorem_B`, `theorem_C`) with copies of the ten definitions they use, in the namespace
  `DockeryLamYan`, importing only Mathlib.
- `Definitions.lean` contains the same definitions, byte for byte; the Solution imports it.
- `Bridge.lean` proves that each copy equals the definition used by the frozen statements.
- `Solution.lean` proves the four statements from the sealed frozen theorems.

`python3 scripts/check_palomar_entry.py` checks that the definitions of `Challenge.lean` and
`Definitions.lean` agree and that the Challenge and Solution state the same theorems. The
comparison itself:

```sh
lake build Palomar.DockeryLamYan.Challenge Palomar.DockeryLamYan.Solution
lake comparator --config Palomar/DockeryLamYan/comparator.json
```

`lake comparator` needs its sandbox (bubblewrap, Linux); CI runs it with Lean's kernel and the
independent kernels con-ron and nanoda.

## Building

Lean `v4.36.0` (see `lean-toolchain`), Mathlib `v4.36.0` (`fc4f59e5`), Tau Ceti `d91980bd`.

```sh
lake exe cache get          # Mathlib build cache
lake build                  # libraries DockeryFrozen and Dockery (+ vendored modules)
lake build Seal Audit       # type check against the frozen statements; axiom audit
python3 scripts/check_frozen.py
```

`lake build Audit` prints `[propext, Classical.choice, Quot.sound]` for each of the four sealed
frozen theorems and the four proved theorems they are sealed with.

## Layout

- `frozen/` — frozen statements and manifest (library `DockeryFrozen`; the theorems are the
  non-default library `DockeryFrozenTheorems`).
- `Dockery/` — proofs (library `Dockery`), by topic:
  - `WellPosedness/` — the scalar steady state (`SteadyState/`), solutions of the system:
    bounds, positivity, regularity (`Solutions/`), compactness of time translates
    (`Compactness/`), maximum principles (`MaxPrinciple/`), Neumann bridges and the divergence
    theorem (`Neumann/`), dimension one and the annulus lift (`OneDimension/`);
  - `NestedGroups/` — Section 3: weights, composition estimate, dissipation identity, entropy,
    reduction and assembly of Theorem B;
  - `DensityEstimate/` — the density estimates (Lemma 3.6.1 with its Hamilton–Jacobi function, truncation weight);
  - `Mixture/` — Section 4: tilted moments, the `s`-integral entropy, variance correction,
    dissipation, Lemma 4.4.1;
  - `Convergence/` — LaSalle, limit and exclusion arguments;
  - `Certificates/` — the kernel-checked computer steps: `Interval/` (Lemma 3.3.3) and
    `Bernstein/` (Lemma 4.6.1);
  - the end points `Final/Providers.lean` (Theorem A(i)), `ThmC/Theorem.lean` (Theorem C),
    `Work/MIX/ThmAii.lean` (Theorem A(ii)) and `Work/THMB/Final.lean` (Theorem B), imported by
    the sealed frozen theorems and kept at their paths.
- `Seal/`, `Audit/` — seal check and axiom audit (non-default libraries).
- `Palomar/DockeryLamYan/` — the Palomar entry (non-default library `Palomar`; see above).
- `vendor/ReactionDiffusionLib/`, `vendor/PaperLib/` — unchanged copies of the modules used from
  [ReactionDiffusionLib](https://github.com/kylamadrian-hub/ReactionDiffusionLib) and from PaperLib
  ([google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers)).

## How this was made

The mathematics (statements and proofs) is K.-Y. Lam's and A. Yan's, from the manuscript cited
above; results of the vendored libraries come from the sources cited there. The formalization in
Lean was carried out with the assistance of Claude (Anthropic) under the supervision of
King-Yeung (Adrian) Lam, who approved every frozen statement; Lean checks the proofs. Where the
Lean proofs take a different route from the manuscript, this concerns the formal argument only.

## Licence

The Lean code is released under the Apache License 2.0 (`LICENSE`). The vendored PaperLib
modules are Apache-2.0 (`vendor/PaperLib/LICENSE`). The manuscript itself is not part of this
repository and is not covered by this licence; docstrings quote short passages of it for the
statement audit.
