# Definition audit, 2026-11-30

Method: `ApplicationCleanupGuide.md` from LeanHaar. Start from what the open-chain
theorem needs, list the operations a from-scratch outline of the proof uses, and
check each definition against that list and against its actual consumers. Use
counts come from a script over `BrickworkDesign/` and `test/`. Nothing was
changed. The periodic chain's files are kept by decision of 2026-11-30, so its
definitions are listed but not proposed for removal.

## What the proof outline needs

- The circuit: the matchings, the open layers and the circuit moment.
- The sector projectors `E_a` and the coefficient matrix `Λ` (Lemma 1 to Eq. (6)).
- χ² divergence (Lemma 4 to Lemma 8).
- The change of variables `a ↔ y` and the pinned law `π̂` and layers `Λ̂` (Lemma 5).
- The copy/refresh law, the random graph of copy choices and its surviving
  ancestors (Lemmas 6 to 9).

## Public definitions

| Definition | Module | Uses in statements / proofs | Verdict |
|---|---|---|---|
| `ringPairs` | `Circuit/Brickwork` | 17 / 46 | Keep. The matching geometry; both chains use it. |
| `brickworkSchedule` | `Circuit/Brickwork` | 7 / 18 | Keep, technically needed: the generic circuit theorems in `Error/` take a schedule. |
| `brickworkMoment` | `Circuit/Brickwork` | 64 / 69 | Keep. The periodic circuit. |
| `openLayer` | `Circuit/OpenBrickwork` | 8 / 9 | Keep. The open layers. |
| `openBrickworkSchedule` | `Circuit/OpenBrickwork` | 1 / 13 | Keep, technically needed for the same reason as `brickworkSchedule`. |
| `openBrickworkMoment` | `Circuit/OpenBrickwork` | 23 / 50 | Keep. The open circuit in the main theorem. |
| `twoCopySector` | `Circuit/TwoCopySectors` | 131 / 111 | Keep. The manuscript's `E_a = P_a / 2^n`. |
| `twoCopySectorKernel` | `Circuit/SectorReduction` | 175 / 143 | Keep. The manuscript's `Λ`. |
| `pinnedBits` | `Parity/OpenCoordinates` | 18 / 20 | Keep, design preference: inlining `y_i ⊕ y_{i+1}` would lengthen 18 statements. |
| `pinnedSpins` | `Spin/OpenSpin` | 16 / 72 | Keep. The coordinates `y_0, ..., y_n` with pinned ends. |
| `openSpinWeight` | `Spin/OpenSpin` | 21 / 34 | Keep. The manuscript's `π̂`. |
| `openSpinLayer` | `Spin/OpenSpin` | 11 / 26 | Keep. One layer of the manuscript's `Λ̂`. |
| `spinEdgeWeight` | `Spin/SpinUpdate` | 19 / 26 | Keep, design preference: a two-line `if`, but it names the Gibbs edge weight in both chains. |
| `copyRefresh` | `Spin/SpinUpdate` | 12 / 18 | Keep. The law of Lemma 5. |
| `copyChoiceWeight` | `Spin/SpinSampling` | 7 / 19 | Keep. The copy-choice weights; both chains sample with it. |
| `chiSquared` | `Probability/ChiSquared` | 38 / 35 | Keep. No χ² divergence in Mathlib. |
| `ancestorStep` | `Probability/Ancestors` | 4 / 4 | Keep. One thinning-and-parent round. |
| `ancestors` | `Probability/Ancestors` | 6 / 13 | Candidate 3. |
| `layerAncestors` | `Probability/Checkerboard` | 10 / 9 | Keep. Ancestry through a partial layer, which the proof uses. |
| `copyStep` | `Probability/CopyProcess` | 0 / 8 | Candidate 2. |
| `copyProcess` | `Probability/CopyProcess` | 7 / 4 | Candidate 1. |
| `partialCopyStep` | `Probability/PartialCopy` | 7 / 10 | Keep. The sampled partial layer. |
| `bipartiteSpinWeight` | `Spin/SpinWeight` | 28 / 14 | Periodic chain; kept. |
| `spinLayer` | `Spin/SpinStationary` | 15 / 6 | Periodic chain; kept. |
| `sampleSpinLayer` | `Spin/SpinSampling` | 4 / 7 | Periodic chain; kept. |

## Candidates

### 1. `copyProcess`: remove (not needed)

The fully active copy process. Its only consumer is
`chiSquared_copyProcess_le` in `Probability/RandomMap`, which nothing uses; both
chains run on `partialCopyStep`. Removing it also removes
`copyProcess_eqOn_ancestors`, `copyProcess_restrict`,
`chiSquared_copyProcess_le` and the test `copyProcess_reverse_order`. No
periodic-chain declaration depends on it.

### 2. `copyStep`: inline into `partialCopyStep` (design preference)

No theorem statement mentions `copyStep`; it exists to define `copyProcess` and
`partialCopyStep`. After candidate 1 it has one definitional consumer.

```lean
-- before
def copyStep ... : I → Bool :=
  fun i => if retain i (g i) then input (parent g i) else fresh i
def partialCopyStep ... : I → Bool :=
  fun i => if i ∈ A then copyStep retain parent g fresh input i else input i

-- after
def partialCopyStep ... : I → Bool :=
  fun i => if i ∈ A then (if retain i (g i) then input (parent g i) else fresh i)
    else input i
```

The proofs in `Spin/OpenSpin` and `Spin/SpinSampling` that unfold `copyStep`
would unfold `partialCopyStep` instead. With candidates 1 and 2,
`Probability/CopyProcess.lean` would be empty and could be removed; it is generic
probability, not periodic-chain code.

### 3. `ancestors`: replace by a direct proof (needs a trial)

`ancestors` is the fully active ancestor recursion. The proof uses it only as an
intermediate: `Checkerboard` shows that the fold of `layerAncestors` equals
`ancestors` after the first reverse layer (`layerAncestors_fold_eq`,
`ancestors_subset_active`, `checkerboard_ancestors_eq`), and `CheckerboardPGF`
then applies `ancestors_pgf_le`. An induction directly on the fold, using the
one-step bound `ancestorStep_pgf_le` at each layer, would prove
`checkerboard_ancestors_pgf_le` without `ancestors` and its four equivalence and
bound theorems. This changes a proof route, so it should be tried on
`checkerboard_ancestors_pgf_le` before the interface changes.

## Private definitions

There are 20, all local scaffolding: index restriction and gluing in
`Circuit/GateSectors` (`restrictPair`, `gluePair`, `offFactor`), the Boolean
characters in `Circuit/TwoCopySectors`, `sectorProjection` in
`Circuit/SectorReduction`, `cumParity` in `Parity/OpenCoordinates`, and the
pinned chain's sampler in `Spin/OpenSpin` (`localWeight`, `openRetain`,
`openParent`, `openFreshWeight`, `openSampleWeight`, `openStep`).

The pinned chain's private sampler does the same job as the ring's public
`sampleSpinLayer` in `Spin/SpinSampling`. A shared sampler for a chain with given
neighbours would serve both. That is a refactor of both spin models, not a
removal, and is left for a separate decision.

## Conventions worth a separate decision

`twoCopySectorKernel` is complex valued, so most statements take `.re`, and
realness is a separate theorem (`twoCopySectorKernel_circuitMoment_eq_re`). The
complex form is natural for the inner-product definition and for
`twoCopySectorKernel_adjoint` on arbitrary superoperators. A real-valued kernel
for circuits would remove the `.re` conversions but needs both forms or a
conversion theorem. Not proposed now.

## Outcome

On 2026-11-30 the user chose all three candidates and set the rule: keep the
definitions the manuscript needs, remove the intermediate ones that only simplify
the Lean. Applying that rule added three more: the two gate-list schedules
(the manuscript defines `Φ^(L)` as the composition of its layer moments) and
`spinEdgeWeight` (the manuscript writes `π` with powers of `q + 1` and `q - 1`).
`ancestorStep` was folded into `layerAncestors`, the step of the manuscript's
`A_G`.

| Commit | Change |
|---|---|
| `169a64d` | Removed `copyProcess` and its theorems; folded `copyStep` into `partialCopyStep`; deleted `CopyProcess.lean`. |
| `e154ecc` | Inlined `spinEdgeWeight`; its positivity lemma is now `edge_weight_pos`. |
| `8f60264` | Proved `checkerboard_ancestors_pgf_le` on the fold of `layerAncestors`; removed `ancestors`, `ancestorStep` and five supporting theorems; deleted `Ancestors.lean`. |
| `a7e0b5d` | Defined `brickworkMoment` and `openBrickworkMoment` as products of layer moments; removed both schedules; added `brickworkMoment_eq_circuitMoment`, `openBrickworkMoment_eq_circuitMoment` and `brickworkMoment_adjoint`. |

Result: 34 modules and 18 public definitions (from 36 and 25). The remaining
definitions and their manuscript objects: `ringPairs`, `openLayer` (the layers),
`brickworkMoment`, `openBrickworkMoment` (`Φ^(L)`), `twoCopySector` (`E_a`),
`twoCopySectorKernel` (`Λ`), `chiSquared`, `pinnedSpins`, `pinnedBits` (the
change of variables), `openSpinWeight` (`π̂`), `openSpinLayer` (one layer of
`Λ̂`), `copyRefresh` (Lemma 5), `copyChoiceWeight` (the law of the copy graph
`G`), `partialCopyStep` (`Λ̂_G` given the graph and fresh bits),
`layerAncestors` (one step of `A_G`), and the periodic chain's
`bipartiteSpinWeight`, `spinLayer`, `sampleSpinLayer`, kept with its files.

Statements that changed: `copyRefresh_eq_spinConditional`,
`copyRefresh_detailedBalance` and `sum_spinWeight_mul_copyRefresh` write the edge
weight inline; `integral_vecActOn_brickwork`, `brickworkChannel_entry`,
`integral_vecActOn_openBrickwork` and `openBrickworkMoment_adjoint` write the gate
list inline. Every other surviving public statement, including both main
theorems, is textually unchanged (script comparison against `a64b00b`).
Checked with lake build, lake test, mk_all --check and the axiom guards; the
docs were checked by script for removed names, cited names and links.
