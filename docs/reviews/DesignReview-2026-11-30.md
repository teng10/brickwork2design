# Design review, 2026-11-30

Scope: the 36 modules of `BrickworkDesign` at commit `ae8d93d`, after the open chain
was completed. The question is whether the proof is organized well and what can be
removed. Numbers come from scripts over the source (line counts, imports, and uses of
each public declaration in other modules and tests). No Lean code was changed.

## How the proof is organized

The proof has three stages, and they match the manuscript:

1. Circuit to sector kernel. `TwoCopySectors`, `SectorKernel`, `SectorReduction`,
   `HaarSectors`, `GateSectors`, `CircuitStochastic` and `SectorDynamics` turn a circuit
   moment into a column-stochastic matrix on bitstrings (Lemmas 1 to 3).
   `SectorHalfWord`, `SectorCP`, `OptimalError` and `OpenSectors` turn CP order into
   χ² bounds on the half-word (Eqs. (5), (6), Lemma 4).
2. Change of variables. `OpenCoordinates` maps the kernel to cumulative parities and
   proves Lemma 5.
3. Spin chain mixing. A generic probability library (`ChiSquared`, `RandomMap`,
   `FiniteProcess`, `InformationRetention`, `BooleanMarginal`, `Thinning`, `Ancestors`,
   `Checkerboard`, `CheckerboardPGF`, `CopyProcess`, `PartialCopy`, `PartialMixing`)
   gives Lemmas 6 to 9, and `OpenSpin` applies it to the pinned chain.

That structure is sound. The size comes from carrying two chains and from code that
the finished proof no longer uses.

| Measure | Value |
|---|---|
| Modules | 36 |
| Lines | 7,536 |
| Public declarations | 227 (25 definitions) |
| Public declarations used nowhere (no other module, no test) | 35 |
| Public declarations used only by tests | 9 |

## Findings

### 1. The periodic chain's spin model is not connected to anything

`SpinWeight`, `SpinStationary`, `SpinSampling` and `SpinMixing` (about 600 lines,
definitions `bipartiteSpinWeight`, `spinLayer`, `sampleSpinLayer`) prove
`spinLayers_chiSquared_le` for an abstract ring. Nothing uses that theorem: the
periodic chain's conditional bound in `DesignBound` does not need it, and it covers
only the even parity sector. `OpenSpin` reuses three things from this group:
`copyChoiceWeight`, `copyRefresh` and `spinEdgeWeight`.

If the periodic chain is not going to be finished, these four modules can go.
`copyChoiceWeight` would move into `SpinUpdate` or `OpenSpin`. If it is going to be
finished, the model still needs the odd-parity lift from `BoundaryCorrection.md`.

### 2. Two sets of endpoint theorems over one set of engines

Eqs. (5) and (6), Lemma 4 and the CP comparison are now proved once, by ten generic
theorems in `SectorHalfWord`, `SectorCP` and `OptimalError`. Each chain then has its
own copy of 13 or 14 endpoint statements: `brickworkMoment_*` and
`openBrickworkMoment_*`. Of the 14 open-chain endpoints, 8 are used nowhere, and 5 of
the periodic ones are used only by tests.

Per chain, the manuscript needs only Eq. (5) (`*_optimal_error_eq`), Eq. (6)
(`*_optimal_error_eq_diagonal`) and the final bound. The intermediate statements
(`*_cp_of_entrywise`, `*_entrywise_of_cp`, `*_cp_iff_entrywise`,
`*_relative_error_eq_trace`, `*_diagonal_error_eq_normalized_trace`,
`*_cp_iff_chiSquared_le`, `*_chiSquared_max_isLeast`, `*_diagonal_eq_chiSquared`,
`*_entrywise_le_of_chiSquared`) could be stated once, generically.

### 3. `GateSectors` subsumes older sector code

`GateSectors` proves Lemma 1 for any family of disjoint two-site gates and composes
sector matrices for any schedule. It makes these redundant:

- `MatchingSectors` (119 lines), whose two theorems cover only full matchings and are
  used only by tests;
- the periodic-chain composition code in `SectorReduction`
  (`sectorProjection_brickwork`, `brickworkMoment_sectorKernel_succ`,
  `brickworkMoment_adjoint_sectorKernel_succ`, `brickworkMoment_sectorKernel_halfWord`),
  which `OpenSectors` already avoids by a sandwich argument.

### 4. The two circuits repeat their algebra

`Brickwork` and `OpenBrickwork` define their schedules differently (`Fin (depth * m)`
against a flattened list) and each proves the palindrome and the centered square on
its own. `OpenBrickwork` contains a generic private lemma (`prod_ofFn_mul_star_self`)
that would prove both. Of `Brickwork`'s 15 declarations, 5 are used nowhere
(`ringPairs_two_mul`, `circuitMoment_ringPairs`, `brickworkMoment_two`,
`brickworkMoment_odd`, `brickworkMoment_sub_haarMoment`).

### 5. Dead helpers in the probability library

Unused: `boolean_marginal_pos`, `layerAncestors_subset_compl`,
`layerAncestors_univ_card`, `copyProcess_restrict`, `chiSquared_copyProcess_le`,
`spinLayer_mem_colStochastic`, `sum_spinWeight_mul_copyRefresh`,
`bernoulli_parent_pgf_le`, `pgf_iterate_le`. The full-copy `copyProcess` is used only
by the unused `chiSquared_copyProcess_le`; the proof runs on `partialCopyStep`.

Two unused sector theorems state manuscript lemmas and are worth keeping for the
correspondence: `twoCopySectorKernel_detailedBalance_of_disjoint` (Lemmas 2 and 3)
and `integral_vecActOn_openBrickwork` (the physical ensemble).

### 6. A flat folder hides the three stages

All 36 modules sit in one folder, and names like `Thinning`, `RandomMap` or
`HalfWord` do not say which stage they belong to. Subfolders for the stages
(for example `Circuit/`, `Sectors/`, `Bounds/`, `Probability/`, `Spin/`) would make the
structure readable without renaming theorems.

### 7. Smaller points

- `OpenSpin` is the largest module (727 lines, 28 private declarations, a separate
  proof for `m = 1`). It works; it could be split into the pinned law and the mixing
  proof if it grows.
- `twoCopySectorKernel_gate_pinned` and `exists_pinnedBits` carry a `0 < m` hypothesis
  that the statement does not need.

## Rough effect of the options

| Change | Modules | Lines | Public declarations |
|---|---|---|---|
| Drop the ring spin model (finding 1) | -4 | about -600 | about -25 |
| One generic set of intermediate endpoints (finding 2) | 0 | about -250 | about -18 |
| Replace `MatchingSectors` and old composition code by `GateSectors` (finding 3) | -1 | about -200 | about -8 |
| Share the circuit algebra (finding 4) | 0 | about -80 | about -5 |
| Remove dead helpers (finding 5) | 0 | about -150 | about -10 |
| Subfolders (finding 6) | 0 | 0 | 0 |

Together this would take the library to about 31 modules, 6,300 lines and 160 public
declarations, with no change to the main theorems. The estimates are from file sizes,
not from a trial.
