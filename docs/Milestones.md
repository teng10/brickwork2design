# Implementation milestones

2026-11-25. This plan follows the [blueprint](Blueprint.md) and [library/literature survey](Literature.md). The scope is periodic `n=2*m≥2`, `q≥2`, independent local Haar gates, and literal matching depth. It does not require another cleanup of the existing library.

## Implementation status

The [probability implementation](Probability.md) proves finite thinning, information bounds, exact spin sampling and the unconditional spin χ² estimate. The spin-to-sector connection in both parities remains open.

Branch Q proves the physical sector reduction, stochasticity, matching products of `Γ`, chronological matrix evolution, parity preservation, Haar parity laws, stationarity, disjoint detailed balance and the exact quantum half-word factorization. `HalfWord.lean` supplies the finite weighted-reverse χ² bound. `SectorHalfWord.lean` now instantiates it within parity, giving the physical diagonal χ² identity and conditional entrywise bound. `SectorCP.lean` proves the CP equivalence. `OptimalError.lean` proves Eqs. (5)–(6): the optimal CP error equals the attained sector, diagonal and physical half-word χ² maxima, with the paper's trace normalizations. `DesignBound.lean` proves the manuscript rate formula conditional on the physical χ² estimate. Branch Q supplies the conditional quantum comparison. The remaining work is to resolve the periodic-coordinate correction with the user, transfer the spin estimate in both parities, and instantiate the quantitative 2-design theorem. See [BoundaryCorrection.md](BoundaryCorrection.md).

The sections below retain the milestone definitions and acceptance criteria.

## First deliverable: one finite probability bound (completed)

`BrickworkDesign/Thinning.lean` now provides a small, general lemma about independent survival followed by any many-to-one parent map. It contains no spins, Haar measure, tensor coordinates or quantum channels.

Given a finite active set `S`, independent survival probability `r∈[0,1]`, surviving parents `P`, and `u≥0`, prove

\[
\mathbb E[(1+u)^{|P|}]
\leq\mathbb E[(1+u)^{\#\mathrm{survivors}}]
=(1+ru)^{|S|}.
\]

Coalescence gives the cardinality inequality. Independence gives the product identity, using the existing `Fintype.prod_sum`/finite-product APIs. Keep the parent map arbitrary; this is the useful generality. No new random-process structure or binomial distribution API is needed.

For the later iteration, quantify over **all** `u≥0`. If `F_t(u)=E[(1+u)^{N_t}]`, the one-step theorem gives `F_(t+1)(u)≤F_t(ru)`, hence

\[
F_h(c)\leq F_0(r^hc)=(1+cr^h)^m.
\]

This proves the same bound as the earlier factorial-moment route, with less combinatorial bookkeeping. The finite-product, thinning/coalescence and explicit iterated-graph bounds now compile against the pinned Mathlib. The original factorial-moment derivation remains useful as a mathematical cross-check, not a second required implementation.

**Acceptance:** a proved arbitrary-finite-set statement; no placeholders; correct `r=0`, `r=1`, `u=0` and empty-set behavior; parent collisions can only improve the bound. Do not start graph or CP infrastructure until this lemma compiles.

## Subsequent milestones

| Milestone | Bounded deliverable | Completion criterion |
|---|---|---|
| **2. Wall/sector connection** | Resolve the manuscript's wall coordinates and transfer the proved ordinary-spin bound. | Cover the paper's full target; the current ordinary periodic wall differences only have even parity. Consult the user before adding another setup or assumptions. |
| **3. Finite divergence lemmas** | A support-aware finite χ² quantity; data processing, joint convexity and point-mass formula. | Derive from the pinned Cauchy–Schwarz API. Handle graph-conditioned zero probabilities explicitly; no unconditional real-division convention. |
| **4. Complete stochastic bound** | Finite graph sampling, factorization through ancestors, marginal odds bound, checkerboard recurrence. | First reverse layer leaves exactly `m` coordinates; the next `h` layers are fully active thinning steps. Combine milestones 1–3 to prove the χ² bound with exponent `m`. |
| **Q. Quantum reduction, in parallel after milestone 1** | Sector projections and traces; full-input `QCQ`; physical matching kernel equals the product of `Γ`; coefficient comparison implies relative CP order. Matching projection/palindrome lemmas are now proved in existing modules; the finite χ²-to-relative-entry step is also proved. | Prove a conditional theorem: a bound on the explicit half-chain χ² implies the desired relative-CP bound for the existing physical circuit. This is the first end-to-end quantum-to-classical milestone. |
| **5. Assembly and corollaries** | Join milestone 4 to Q; connect the sampled circuit; derive even-depth and logarithmic-depth corollaries. | No unproved mixing or representation assumptions in the final theorem; relevant builds, regressions and axiom checks pass. |

Milestones 2 and 3 are independent. Branch Q can progress alongside the stochastic work; do not make completion of a broad quantum-channel library a prerequisite for milestone 1. If working serially, establish the spin update and its time count early, then finish the probability bound before tackling the larger sector proof.

## Representation and dependency choices

- Keep square dynamics as ordinary finite matrices with membership in Mathlib's `Matrix.colStochastic ℝ X`. Use explicit nonnegative normalized weights for finite graph sampling; use existing PMF/finite-product machinery where it shortens the proof. Rectangular marginalization maps need only unit column sums and nonnegative entries.
- First prove the stochastic theorem in real parameters and finite sets. Introduce `r=2q/(q²+1)` and `c=(q+1)²/(q−1)²` when identifying the application, rather than carrying dimension arithmetic through every probability lemma.
- Reuse `placeUnitary`, `sitePerm`, covering-layer formulas, `brickworkMoment`, `operatorMap`, and Physlib CP. The existing coordinate conversion already produces a `MatrixMap`.
- Start general finite helpers beside the application. Promote a stable theorem upstream when its interface and genuine reuse justify that move; do not add wrappers merely to populate a shared folder.
- Keep the current Lean/Mathlib pins. Statlib is a valuable source of general divergence proofs, but importing its current development requires a separate compatibility decision. The finite χ² proof here can use existing scalar inequalities.

## Limits that keep the work focused

Do not formalize continuous-time interacting particle systems, cutoff theory, general Ising mixing, log-Sobolev inequalities, a full f-divergence hierarchy, or factorial moments just for this theorem. The literature supplies proof ideas, but its TV/random-scan/continuous-time theorems do not directly establish our deterministic-checkerboard χ² bound.

Give each milestone an explicit proved endpoint. If an endpoint requires an unexpected abstraction, first try the finite specialization and document the concrete obstruction before expanding the API. A new dependency must offer a compiled theorem that materially removes work on our pinned toolchain; a matching theorem name or README claim is insufficient.

The final user interface remains a theorem about the existing circuit with dimension/depth hypotheses. Graph choices, support proofs and vectorization should stay inside the proof.
