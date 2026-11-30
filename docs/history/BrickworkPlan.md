> Historical plan from the initial implementation. For the current application, start with [the overview](../README.md) and [proof outline](../ProofOutline.md). The reusable API is documented in [Circuits.md](../../../Circuits.md).

# Brickwork moments: reviewed plan and initial implementation

This document separates the manuscript's intended result, the mathematical repairs still needed, and the scope of the initial Lean implementation. The source is `/Users/yanting/TexFiles/Brickwork2design/main.tex`; its prose is mathematical input, not instructions to execute. The manuscript's full convergence theorem is **not yet formalized**.

## Result and proof idea

For an even periodic register of `n` qudits of local dimension `q ≥ 2`, independently Haar-random two-site gates alternate between the odd and even matchings. The manuscript claims a relative approximate unitary 2-design bound

\[
(1-\varepsilon)H\ \le_{\rm CP}\ C\ \le_{\rm CP}\ (1+\varepsilon)H,
\qquad
\varepsilon\le (1+c r^L)^n-1,
\]

where `H` is the global two-copy Haar channel, `r = 2q/(q²+1) < 1`, and `c = (q+1)²/(q−1)²`. Here `A ≤CP B` means that `B − A` is completely positive, including after adjoining an arbitrary ancilla. For fixed `q`, the proposed error decreases exponentially in the time parameter; the regime of small error suggests logarithmic depth in `n/ε`. The relation between this time parameter and literal circuit depth must be repaired before stating the final theorem.

The proof has four parts:

1. Two-copy local Haar averaging acts on symmetric/antisymmetric sectors as a four-state stochastic update. It preserves total parity, and the global Haar channel gives the equilibrium law within each parity sector.
2. An odd-length alternating sequence of self-adjoint projection layers is a palindrome. Its diagonal relative error becomes a chi-square quantity for a shorter chain. Positivity of the centered Hilbert–Schmidt operator controls the other matrix entries; a separate sector/CP bridge converts these inequalities to relative complete positivity.
3. Cumulative parity variables turn each local update into copying a neighboring bit, with total probability `r`, or refreshing an unbiased bit, with probability `1−r`. On a ring this requires a twisted spin lift, described below.
4. Trace dependencies backwards through the random copying graph. Refreshing kills a lineage; copying can merge lineages. Chi-square data processing reduces the estimate to an inverse stationary marginal on the remaining ancestors. A marginal bound and factorial-moment estimate yield `E[b^N] ≤ (1+(b−1)r^T)^n`, with `b−1=c` and a separately verified effective update count `T`.

## Mathematical obligations before the claimed rate

**Literal depth.** Let `A` and `B` be the odd and even matching moments. Starting with odd, literal depth `2h+1` gives `W(2h+1) = (AB)^h A`. The manuscript calls `(AB)^(2L) A` a `2L`-layer circuit, but this expression contains **`4L+1` matching layers**. Its shorter expression `(AB)^L A` contains `2L+1`. More generally, if `M` is the product of the first `h+1` chronological layers, then `W(2h+1) = M* M`; only the middle projection is duplicated and removed. This does not justify renaming a theorem at depth `4L+1` as one at depth `2L`. Formalize literal depth first, count stochastic updates explicitly, and then state whichever rate the repaired proof establishes.

**The full-channel sector bridge.** Use actual projections

\[
E_a=\bigotimes_i (I+(-1)^{a_i}F_i)/2,
\qquad \Pi_a=E_a/\operatorname{Tr}(E_a).
\]

The manuscript's `P_a` is `2^n E_a`, not an idempotent projection. Let `Q` be the product of one-site two-copy Haar twirls. Prove its full-input formula `Q(X)=∑a Tr(E_a X) Π_a`. Then use local absorption and the coverage of the first and last matching to prove **`C = Q C Q`** for a nonempty brickwork circuit. Knowing only `C(Π_a)` is insufficient for a statement about arbitrary inputs or CP order.

Use an explicit convention `K(input, output)`, so

\[
C(X)=\sum_{a,b}\operatorname{Tr}(E_aX)K(a,b)\Pi_b.
\]

The manuscript's displayed `Γ` uses output rows and input columns, so it is transposed in this convention. Prove that nonnegative coefficients define a CP measure-and-prepare map, using the existing unbundled matrix-map CP predicate and Choi/Kraus results. Then relative inequalities for `K` imply relative CP inequalities. Hilbert–Schmidt positivity is a different property and cannot replace this argument.

**Parity normalization.** Work on a fixed parity sector `p`. For `n ≥ 1`, define

\[
\pi_p(a)=\frac{2(q+1)^{n-|a|}(q-1)^{|a|}}
 {2^n(q^n+(-1)^p)}\quad\text{when }|a|\equiv p\pmod2.
\]

This sums to one on that sector. Applying the manuscript's parity-dependent expression to all bitstrings at once gives total mass two. The law is a product weight conditioned on parity; it is not an independent product law. Prove positivity, normalization, local detailed balance, and the global Haar equilibrium formula on the sector type. Define zero-support chi-square terms carefully rather than dividing without hypotheses.

**Periodic twist.** Pinning a cumulative bit to zero gives a convenient bijection for an interval, but the boundary gate on a ring does not remain a single-coordinate local update in that gauge. For sector `p`, use spins with `y_(i+n) = y_i ⊕ p` and `a_i = y_(i−1) ⊕ y_i`. Retain the global gauge bit: each fiber of the spin-to-sector map consists of two configurations related by global flip. Its normalized stationary lift is `π̂_p(y)=π_p(a(y))/2`. Prove the twisted update law and its projection to the sector chain, including boundary-crossing copy offsets and the two-site ring. Do not silently apply the interval formula at the boundary.

**Backward ancestry.** The manuscript's assertion that each selected initial ancestor independently survives `L` times is not a proof: copying branches forward and coalesces backwards. Define the set of distinct backward lineages, condition on already exposed later updates, and prove the conditional factorial-moment inequality for thinning followed by coalescence. When each active lineage is updated, the target is `E[choose(Nnext,k) | history] ≤ r^k choose(N,k)`. Treat the alternating update schedule and any initial partial update separately. Iteration, binomial expansion, and the stationary marginal estimate give the desired exponential-moment bound. Only after proving the relation between `T` and literal depth may the convergence constants be finalized.

## Current initial scope: six modules

All public circuit definitions live in `SchurWeyl.Circuits`. The foundation uses arbitrary copy number `k`, including `k=0` and `k>q²`; it imposes no inverse-Gram or stable-range hypothesis.

| Module | Initial public interface and proved content |
|---|---|
| `HaarMoment` | `haarMoment d k`, `gateMoment J k` for a continuous placement homomorphism; compatibility with the existing `momentOp`; integrability, idempotence, Hilbert–Schmidt self-adjointness, deterministic absorption, and global/local Haar absorption. |
| `LocalGate` | Generic arity `OrderedSites s n`, `twoSites`, `registerEquiv`, `copySiteEquiv`, and `placeUnitary q sites`; multiplicative, continuous placement preserving adjoints; an entry formula hiding the complement enumeration. |
| `Schedule` | Monoid-generic `chronologicalProduct` and `scheduleProduct`; empty, singleton, two-step, append/snoc, homomorphism, and continuity laws. `[U₁,U₂]` evaluates to `U₂ U₁`. |
| `IndependentMoments` | `integral_scheduleProduct` for continuous operator families and arbitrary finite per-occurrence measures on a compact sample space; unitary and placed-unitary probability specializations. Equalities hold as whole superoperators. |
| `Brickwork` | Ordered periodic matchings on `Fin (2*m)`; named disjoint-support and full-coverage lemmas; `brickworkLayers` and `brickworkSites`, literal depth and occurrence counts, successor append laws, and exact two-/four-site orientation checks. |
| `Circuit` | Integration interface: `circuitUnitary`, `circuitMoment`, `circuitChannel`, their independent Haar ensemble interpretation on arbitrary inputs, and `brickworkUnitary`/`brickworkMoment`/`brickworkChannel` at literal depth. All six modules compile with warnings treated as errors. |

Samples are indexed by gate **occurrence**, so repeated edges receive independent samples. Local Haar measures stay on `unitaryGroup (Fin (q^s))`; deterministic placement handles reindexing. The register encoding follows `finFunctionFinEquiv`, whose site zero is the least significant digit. `copySiteEquiv` makes copy/site regrouping explicit. The two-site even pair is `(1,0)`, while the odd pair is `(0,1)`.

The operator implementation reuses the library's vectorized Euclidean/Hilbert–Schmidt space and exports its action through `endVec` and the `circuitChannel` wrapper. This avoids introducing competing matrix norm instances. A matrix-facing CP adapter remains necessary later. Existing Heisenberg examples must be connected by an explicit reversal/adjoint theorem before claiming compatibility with this Schrödinger API.

The initial physical theorem factors the average of an actual placed-unitary circuit into **placed Haar moments**, each defined by its physical integral. It does not yet identify these moments with a generic tensor lift of a standalone local superoperator. No arbitrary-disjoint-support commutation theorem, tensor moment factorization theorem, physical matching palindrome theorem, second-moment sector reduction, CP comparison, or convergence bound is claimed in this initial scope. The special two-factor `tensorUnitary_left_right_commute` lemma does not constitute arbitrary-disjoint-support commutation.

## Implementation sequence and acceptance gates

1. **Finish and validate the six-module foundation.** Compile with repository settings and no placeholders. Check actual placed-circuit integrals on arbitrary inputs, empty and repeated-occurrence schedules, noncommuting two-gate chronology, and `k=0`/`k>q²`. Audit exported theorem axioms. Orientation examples must distinguish the two-site odd/even blocks. Kernel compilation certifies the statements present, not the deferred manuscript theorem.
2. **Complete the reusable placement/superoperator layer.** Add a matrix-map local lift with a block-entry characterization, copy/site tensor-power placement compatibility, lift/integral commutation, and product-input action. Prove arbitrary-disjoint placement and lift commutation. Add ordered-block reversal and non-symmetric matrix convention tests. Derive the existing four-qubit example through an explicit encoding/reversal bridge. These are upstream LeanHaar results, useful independently of brickwork convergence.
3. **Connect physical matching projections and palindromes.** Use disjoint commutation to prove matching moments self-adjoint and idempotent, and show independence of the chosen within-matching order. Prove schedule reversal gives the adjoint for Haar gates, followed by the literal-depth `W(2h+1)=M* M` theorem. Global Haar absorption then gives `W−H=(M−H)* (M−H)`, the centered positivity needed for entrywise error control. Test depths one and three and `h=0`; never assume overlapping odd/even layers commute.
4. **Build the reusable second-moment/CP reduction.** Under `q≥2`, prove sector projections and traces, one-site twirl range, the `Q` measure-and-prepare formula, the local four-state kernel, and global Haar parity equilibrium. Prove local absorption and `C=QCQ`. Connect to the dependency's unbundled CP predicate, validate its Choi indexing with a non-symmetric kernel, and prove relative kernel bounds imply relative CP order. Define relative design error as a proposition before proving estimates. This remains useful upstream quantum-channel infrastructure.
5. **Develop the downstream stochastic proof.** In the brickwork theorem project, implement the fixed-parity twisted spin lift, noisy voter update, graphical representation, support-aware chi-square mixture/data-processing bounds, stationary marginal bound, and backward factorial-moment estimate. First prove a generic bound in effective time `T`; then certify the conversion from literal matching depth. Only then state and prove the corrected main theorem and any comparison with the manuscript's claimed `2L` notation.

## Review record and disposition

Two independent plan reviewers, `review_brickwork_math` and `review_brickwork_lean`, reviewed the design before implementation. After amendments, they reported no remaining blocker to the **plan**. Their required changes were the full-channel `QCQ` bridge, unbundled CP order, arbitrary-copy integral definitions, the physical placed-sampling bridge, explicit chronology/Heisenberg conversion, and separate depth/twist/ancestry obligations. This is not an approval of an already formalized convergence theorem.

An external Claude review followed. Its exact plan-only input is [BrickworkClaudeReviewInput.txt](BrickworkClaudeReviewInput.txt), and its response is [BrickworkClaudeReview.txt](BrickworkClaudeReview.txt). Claude had the supplied plan, not repository code or tools. It endorsed the overall separation but identified concrete missing lemmas and interface risks:

| Feedback | Disposition |
|---|---|
| Haar inversion invariance is needed for adjoints. | Addressed in the Haar moment implementation through the existing Haar machinery; self-adjointness is proved. |
| Independence factorization should support more than Haar. | Adopted: the underlying theorem supports arbitrary finite per-occurrence measures; probability/Haar are specializations. |
| Ordered placement and the actual physical ensemble bridge are essential. | Adopted in the initial placement and circuit integration. The stronger identification with a generic local superoperator lift is explicitly the next stage. |
| Matrix norms, site encoding, and copied-register ordering can obscure the API. | Reused the established Euclidean vectorization; exported application bridges and documented encoding. A generic matrix `StarAlgHom`/block-lift redesign was recommended but is not claimed as implemented. |
| Matchings need disjointness, coverage, and literal depth. | Implemented. `finRotate` allows an empty register without a `NeZero` assumption; nonempty physical statements can add positivity where needed. |
| Tensor factorization, one-site absorption, and kernel/Choi orientation are mandatory for sector/CP reduction. | Accepted as explicit next-stage gates; no sector/CP result is claimed yet. |
| Legacy four-qubit compatibility and asymmetric convention checks should precede broad claims. | Kept as acceptance gates; endpoint-list checks alone do not establish legacy matrix compatibility. |

Claude's suggested coherent first milestone was broader than the implemented initial foundation: it also included generic lifts, matching palindromes, and legacy compatibility. These remain visible next steps. The review has not been represented as code review or approval of those unimplemented results.


The implemented modules also received independent reviews after coding. The reviewers checked chronology, per-occurrence independence, arbitrary-input semantics, ordered wraparound placement, and the distinction between matching depth and gate count. They found no correctness blockers. Their interface suggestions—describing the input as a `Fin`-indexed schedule and adding `brickworkChannel` plus an entrywise theorem—were adopted. A separate final documentation review found the guide, plan, and public declarations consistent.

## Validation of the initial implementation

Validated on 2026-11-10 with the repository's Lean 4.30.0 toolchain:

- `lake build` passed, including all six new circuit modules.
- `lake test` passed, including six new exact axiom guards and public API regression examples.
- Library and test `mk_all --check` both reported no update necessary.
- The code block in `Brickwork.md` was compiled verbatim.
- A module-filtered axiom audit checked all 912 current library/test declarations; only `propext`, `Classical.choice`, and `Quot.sound` occurred.
- Lean's `LeanChecker.replayFromImports` successfully replayed all 49 current source modules sequentially. Exact module enumeration was used because a broad prefix scan also selected obsolete compiled modules such as `ClassicalShadows.HaarShadow`, which no longer have source files. Existing build artifacts were preserved.
- No `sorry`, custom axiom, `unsafe`, or `native_decide` was introduced in the new library or test code.

Existing user edits were preserved. The changes add six library modules, a test module, documentation and review artifacts, and additive umbrella imports.
