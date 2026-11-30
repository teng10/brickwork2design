# Brickwork project module map

2026-11-29. This map treats brickwork as its own project. The package currently proves the finite-probability and ordinary-spin mixing part of the 2-design argument. The physical half-word χ²-to-CP implication and the exact optimal-error equalities in Eqs. (5)–(6) are also proved; the quantitative mixing premise remains open.

## Project boundary

```mermaid
flowchart TD
  subgraph External[External libraries]
    ML["Mathlib: finite sums, inequalities, matrices"]
    LH["LeanHaar: generic gates, moments and layer evaluation"]
    PL["Physlib: complete positivity and Choi matrices"]
  end
  subgraph BW[Brickwork project]
    P["PROVED: ancestry and information bounds"]
    S["PROVED: exact spin dynamics and mixing"]
    W["PLANNED: wall/parity projection and mixing transfer"]
    Q["PROVED: full-input sectors and complex adjoint"]
    K["PROVED: stochastic coefficients, local Γ and Haar parity law"]
    G["PROVED: matching products, parity and stationary laws"]
    H["PROVED: finite half-word chi-square to relative entries"]
    B["PROVED: physical half-word chi-square identity and entrywise bound"]
    CP["PROVED: optimal error = diagonal maximum = half-word chi-square maximum"]
    R["PROVED: conditional assembly of the manuscript rate"]
    T["TARGET: brickwork approximate 2-design"]
    P --> S
    S -.-> W
    Q --> K
    K --> G
    G -.-> W
    H --> B
    G --> B
    Q --> B
    B --> CP
    W -.-> T
    CP --> R
    R -.-> T
  end
  ML --> P
  ML --> S
  ML --> H
  LH --> Q
  PL --> CP
```

Arrows point from prerequisites to consumers. Solid arrows connect implemented components; dashed arrows are planned connections. This diagram groups mathematical responsibilities, not individual imports. The future boxes are proof obligations, not commitments to one new file per box.

**The application now depends on Mathlib and LeanHaar.** The probability and spin modules still import only each other and Mathlib. The application owns the periodic protocol and sector results consumed by `SectorHalfWord`. Lake uses the local LeanHaar checkout at `../..`; extraction requires replacing that path with a pinned LeanHaar release. `SectorCP` uses the inherited Physlib dependency for its Choi-matrix proof. Shared circuit machinery stays upstream, avoiding duplicate Haar measures, moments, or circuit definitions.

## What the completed theorem says

[`SpinMixing`](../BrickworkDesign/SpinMixing.lean) proves `SchurWeyl.BrickworkDesign.spinLayers_chiSquared_le`. On spins indexed by `Bool × J`, let `m = card J`, let `q > 1`, and set

\[
r=\frac{2q}{q^2+1},\qquad c=\left(\frac{q+1}{q-1}\right)^2.
\]

For the actual matrix product `K` of **`h+1` alternating spin layers**, every initial configuration `x` satisfies

\[
\chi^2(K\delta_x\Vert\pi)\le (1+c r^h)^m-1.
\]

Here `π` is the normalized positive Gibbs weight. A permutation of `J` specifies the second matching; its cyclic instance has ordinary periodicity. The theorem allows arbitrary such permutations, including a single cell. It internally proves sampling, stationarity, support, and ancestry conditions; callers provide only the model parameters and `q > 1`.

`lastPhase` names the checkerboard updated **last**. Matrices use output rows and input columns. The spin result counts `h+1` layers; the proved quantum half-word identity uses physical depth `2h+1`. Transferring the spin rate to its physical χ² hypothesis is still unproved.

## How the proof works

1. **Expose the randomness.** Each updated spin refreshes a fair bit with probability `1-r`, or copies either effective neighbor with probability `r/2` each. The sampler is proved equal to the concrete transition matrix.
2. **Trace the surviving inputs backward.** Refresh kills a lineage; copying follows a parent; lineages can merge. For a fixed sampled graph, the output depends on the initial configuration only through its distinct surviving ancestors `S`.
3. **Bound the information they retain.** Data processing and mixtures reduce χ² to inverse probabilities of the retained marginal. Coordinate-flip odds bounded by `c` give `π_S(x|S)⁻¹ ≤ (1+c)^|S|`. The reference spins need not be independent.
4. **Bound the surviving count.** One reverse checkerboard layer leaves exactly the untouched half, of size `m`. Each of the next `h` layers thins every current lineage independently before coalescence. A generating-function estimate gives `E[(1+c)^|S|] ≤ (1+c*r^h)^m`.
5. **Assemble the actual process.** Gibbs stationarity and the exact finite-sample/matrix-product identity discharge the general probability theorem's assumptions. Subtracting one yields the displayed χ² bound.

The finite sums explicitly represent all random choices. There is no new probability-space, kernel, or process structure to learn.

## Current module imports

This is the exact internal import graph: **30 modules and 34 internal arrows**. `A → B` means `B` directly imports `A`; external Mathlib, LeanHaar and Physlib imports are omitted. Every box below is implemented.

```mermaid
flowchart TD
  Ancestors["Ancestors"]
  BooleanMarginal["BooleanMarginal"]
  Brickwork["Brickwork"]
  Checkerboard["Checkerboard"]
  CheckerboardPGF["CheckerboardPGF"]
  ChiSquared["ChiSquared"]
  CircuitStochastic["CircuitStochastic"]
  CopyProcess["CopyProcess"]
  DesignBound["DesignBound"]
  FiniteProcess["FiniteProcess"]
  HaarSectors["HaarSectors"]
  HalfWord["HalfWord"]
  InformationRetention["InformationRetention"]
  MatchingSectors["MatchingSectors"]
  OptimalError["OptimalError"]
  PartialCopy["PartialCopy"]
  PartialMixing["PartialMixing"]
  RandomMap["RandomMap"]
  SectorCP["SectorCP"]
  SectorDynamics["SectorDynamics"]
  SectorHalfWord["SectorHalfWord"]
  SectorKernel["SectorKernel"]
  SectorReduction["SectorReduction"]
  SpinMixing["SpinMixing"]
  SpinSampling["SpinSampling"]
  SpinStationary["SpinStationary"]
  SpinUpdate["SpinUpdate"]
  SpinWeight["SpinWeight"]
  Thinning["Thinning"]
  TwoCopySectors["TwoCopySectors"]
  Thinning --> Ancestors
  Ancestors --> Checkerboard
  Checkerboard --> CheckerboardPGF
  SectorReduction --> CircuitStochastic
  Ancestors --> CopyProcess
  SectorCP --> DesignBound
  SectorReduction --> HaarSectors
  ChiSquared --> HalfWord
  ChiSquared --> InformationRetention
  BooleanMarginal --> InformationRetention
  HaarSectors --> MatchingSectors
  SectorCP --> OptimalError
  CopyProcess --> PartialCopy
  Checkerboard --> PartialCopy
  CheckerboardPGF --> PartialMixing
  PartialCopy --> PartialMixing
  RandomMap --> PartialMixing
  InformationRetention --> RandomMap
  CopyProcess --> RandomMap
  SectorHalfWord --> SectorCP
  CircuitStochastic --> SectorDynamics
  HaarSectors --> SectorDynamics
  HalfWord --> SectorHalfWord
  SectorDynamics --> SectorHalfWord
  TwoCopySectors --> SectorReduction
  SectorKernel --> SectorReduction
  Brickwork --> SectorReduction
  SpinSampling --> SpinMixing
  PartialMixing --> SpinMixing
  FiniteProcess --> SpinMixing
  SpinStationary --> SpinSampling
  PartialCopy --> SpinSampling
  SpinWeight --> SpinStationary
  SpinUpdate --> SpinWeight
```

An import is a file dependency, not a claim that every theorem in that file is used by the endpoint. In particular, `RandomMap` also exposes a fully active update theorem, a reusable sibling of the checkerboard result.

## What each module provides

| Module | Role | Main usable result |
|---|---|---|
| [Brickwork](../BrickworkDesign/Brickwork.lean) | Periodic matching equivalence, literal-depth schedule and moment. | `ringPairs`, `brickworkSchedule`, `brickworkMoment` |
| [TwoCopySectors](../BrickworkDesign/TwoCopySectors.lean) | Orthogonal two-copy sectors and their traces. | `twoCopySector` |
| [SectorKernel](../BrickworkDesign/SectorKernel.lean) | Weighted orthogonal-family compression. | Coefficient composition and adjoint laws |
| [SectorReduction](../BrickworkDesign/SectorReduction.lean) | Arbitrary-input circuit and Haar reduction. | `twoCopySectorKernel`, `brickworkMoment_sector_reduction` |
| [CircuitStochastic](../BrickworkDesign/CircuitStochastic.lean) | Physical coefficient reality, positivity and normalization. | Circuit stochasticity |
| [HaarSectors](../BrickworkDesign/HaarSectors.lean) | Global Haar parity weights and local two-site kernel. | `k2_moment` specializations |
| [MatchingSectors](../BrickworkDesign/MatchingSectors.lean) | Factorization over each complete matching. | Chronological sector evolution |
| [SectorDynamics](../BrickworkDesign/SectorDynamics.lean) | Parity preservation and Haar equilibrium. | Stationarity and disjoint-layer detailed balance |
| [Thinning](../BrickworkDesign/Thinning.lean) | Finite independent retention; parent collisions only reduce counts. | `independent_retention_pgf_prod` |
| [Ancestors](../BrickworkDesign/Ancestors.lean) | Iterate actual sampled parent graphs and bound surviving ancestors. | `ancestors_pgf_le` |
| [Checkerboard](../BrickworkDesign/Checkerboard.lean) | Convert alternating partial ancestry into fully active ancestry after the first layer. | `checkerboard_ancestors_eq` |
| [CheckerboardPGF](../BrickworkDesign/CheckerboardPGF.lean) | Bound the generating function for the alternating graph process. | `checkerboard_ancestors_pgf_le` |
| [HalfWord](../BrickworkDesign/HalfWord.lean) | Weighted Cauchy–Schwarz, diagonal χ² identity, and relative entries of `R*K`. | `weighted_reverse_mul_diagonal`, `abs_weighted_reverse_mul_div_sub_one_le` |
| [SectorCP](../BrickworkDesign/SectorCP.lean) | Relative sector entries are equivalent to the actual CP bounds; combines the physical half-word bridge. | `brickworkMoment_cp_iff_entrywise`, `brickworkMoment_cp_of_chiSquared` |
| [OptimalError](../BrickworkDesign/OptimalError.lean) | Exact optimal error, attained diagonal and half-word χ² maxima, and the paper's trace normalizations. | `brickworkMoment_optimal_error_eq_diagonal`, `brickworkMoment_cp_iff_chiSquared_le` |
| [DesignBound](../BrickworkDesign/DesignBound.lean) | Physical half-word mixing with exponent `m` implies the manuscript's CP bound with exponent `2*m`. | `brickworkMoment_cp_bound_of_halfWord_mixing` |
| [SectorHalfWord](../BrickworkDesign/SectorHalfWord.lean) | Physical diagonal χ² identity and conditional all-entry error bound; parity handling is internal. | `brickworkMoment_diagonal_eq_chiSquared`, `brickworkMoment_entrywise_le_of_chiSquared` |
| [ChiSquared](../BrickworkDesign/ChiSquared.lean) | Finite χ², support-aware data processing, and mixtures. | `chiSquared_dataProcessing`, `chiSquared_mixture` |
| [BooleanMarginal](../BrickworkDesign/BooleanMarginal.lean) | Bound correlated Boolean marginals using coordinate-flip odds. | `inv_boolean_marginal_le` |
| [InformationRetention](../BrickworkDesign/InformationRetention.lean) | Turn retained-coordinate marginal bounds into an averaged reconstruction bound. | `chiSquared_boolean_reconstruction_le` |
| [CopyProcess](../BrickworkDesign/CopyProcess.lean) | Evaluate copying/refreshing on a fixed graph; prove ancestor dependence. | `copyProcess_eqOn_ancestors` |
| [RandomMap](../BrickworkDesign/RandomMap.lean) | Construct reconstruction kernels from graph dependence; also prove general fully active mixing. | `chiSquared_random_map_le`, `chiSquared_copyProcess_le` |
| [PartialCopy](../BrickworkDesign/PartialCopy.lean) | Evaluate partial updates and prove their dependence on partial ancestors. | `partialCopy_fold_eqOn` |
| [PartialMixing](../BrickworkDesign/PartialMixing.lean) | General checkerboard mixing, assuming averaged stationarity and flip-odds bounds. | `chiSquared_partialCopyProcess_le` |
| [SpinUpdate](../BrickworkDesign/SpinUpdate.lean) | Identify copying/refreshing with the two-edge Gibbs conditional. | `copyRefresh_eq_spinConditional` |
| [SpinWeight](../BrickworkDesign/SpinWeight.lean) | Positive two-matching Gibbs weights and the explicit flip-odds constant. | `bipartiteSpinWeight_normalized_flip_le` |
| [SpinStationary](../BrickworkDesign/SpinStationary.lean) | Concrete matrix layers, detailed balance, stationarity, and Mathlib stochastic-matrix membership. | `spinLayer_stationary`, `spinLayer_mem_colStochastic` |
| [SpinSampling](../BrickworkDesign/SpinSampling.lean) | Exact equality between graph/fair-bit sampling and the spin kernel. | `sampleSpinLayer_law` |
| [FiniteProcess](../BrickworkDesign/FiniteProcess.lean) | Independent finite time composition equals matrix multiplication and preserves stationarity. | `finite_graph_noise_kernel`, `finite_graph_noise_stationary` |
| [SpinMixing](../BrickworkDesign/SpinMixing.lean) | Instantiate the general theory and discharge all intermediate conditions. | `spinLayers_chiSquared_le` |

There are **18 public definitions** across these files: 13 in the probability/spin API, three in the brickwork protocol, and two in the sector interface. Most declarations are lemmas. `copyProcess` remains useful beyond brickwork: its general theorem permits arbitrary parents without the checkerboard bipartition. The [probability guide](Probability.md) lists the definition budget and the reusable interfaces.

## Sector interface within the application

`BrickworkDesign.TwoCopySectors` constructs exactly `E_a = P_a / 2^n` in the existing register representation and proves the tensor entries, trace formula, Hermiticity, orthogonal idempotence and completeness. No second tensor carrier is introduced.

`BrickworkDesign.SectorReduction` supplies:

- `twoCopySectorKernel_mul_trace`: undo the normalized input sector; the common positive factor cancels in the paper's trace ratio.
- `haarMoment_sector_reduction`: the same arbitrary-input expansion for global Haar on any positive register.
- `brickworkMoment_sector_reduction`: the paper's full-input formula for every positive matching depth and arbitrary input operator.
- `twoCopySectorKernel_adjoint`: `K(T†) a b = Tr(E_a)/Tr(E_b) * conj(K(T) b a)`, for arbitrary superoperators.
- `brickworkMoment_sectorKernel_halfWord`: the actual odd-depth coefficient matrix equals `K(M†) * K(M)`.

The sector interface has two public definitions: `twoCopySector` and `twoCopySectorKernel`. `SectorKernel` contains theorem-only Hilbert-space helpers; the projection used in the reduction is private. `CircuitStochastic` proves that actual circuit coefficients are real and column-stochastic, including empty and overlapping schedules, and removes conjugation from the physical adjoint formula. `HaarSectors` identifies global Haar with the trace-weight law normalized within each parity and derives the exact local four-state `Γ`. These additions are theorem-only. Sector PSD is also available in `TwoCopySectors`. `MatchingSectors` proves each full matching is the product of these local coefficients, and `brickworkMoment_sectorKernel_succ` gives chronological sector-matrix evolution. `SectorDynamics` proves circuit parity preservation, parity-law stationarity and detailed balance for disjoint schedules. All additions are theorem-only. The application now consumes these results in `SectorHalfWord`, without new definitions. Its diagonal identity and all-entry bound use each input's separately normalized Haar column, with zero mass across parity.

## Remaining proof obligations

| Missing component | Required connection |
|---|---|
| Periodic wall/parity projection | Resolve the spin-to-sector connection faithfully to `main.tex`. Ordinary periodic wall differences have even parity; the odd-sector argument remains unresolved. Consult the user before adding a different setup or assumptions. |
| Physical mixing estimate | `SectorHalfWord` has completed the parity-restricted half-word connection. Supply its χ² hypothesis by transferring the spin estimate in both parity sectors. |
| Discharge the mixing premise | `DesignBound` proves the main CP formula conditional on the physical χ² rate. Supply that rate through the spin-to-sector transfer, then derive the depth corollaries. |

The paper's full quantum target remains unchanged. The current spin theorem is an intermediate result; it does not by itself settle both parity sectors. Follow [the user guide](../guidefromuser.md) before adding any new setup. The [blueprint](Blueprint.md) and [proof outline](ProofOutline.md) describe the remaining mathematics.

## Entry points and ownership

- To use the proved endpoint: `import BrickworkDesign.SpinMixing`.
- To use the finite half-word bridge: `import BrickworkDesign.HalfWord`.
- To use the physical circuit χ² bridge: `import BrickworkDesign.SectorHalfWord`.
- To turn that χ² estimate into CP order: `import BrickworkDesign.SectorCP`.
- To characterize the exact optimal error and diagonal/χ² maxima: `import BrickworkDesign.OptimalError`.
- To assemble the manuscript rate from a physical mixing estimate: `import BrickworkDesign.DesignBound`.
- To use the general probability theory: import `BrickworkDesign.RandomMap` or `BrickworkDesign.PartialMixing`.
- To import everything: `import BrickworkDesign`.
- To inspect API examples and guards: [Probability tests](../test/BrickworkDesignTest/Probability.lean).

The project owns its sources, tests, docs, reviews, and Lake configuration under `applications/brickwork/`. Import paths use `BrickworkDesign.*`; probability and spin theorem names remain under `SchurWeyl.BrickworkDesign`, while the migrated circuit/sector declarations retain `SchurWeyl.Circuits`. Its own build can later move to a separate repository. The original manuscript remains at `/Users/yanting/TexFiles/Brickwork2design/main.tex`; review packets preserve the exact manuscript/source snapshots they assessed.
