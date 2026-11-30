# Module map

The library has 36 modules in five folders of `BrickworkDesign/`, one folder
per group below. Folders depend on each other in one direction: `Circuit/` and
`Probability/` are the foundations, `Spin/` uses `Probability/`, `Parity/` uses
`Circuit/` and `Spin/`, and `Error/` uses the other four. The open-chain theorem is
`openBrickworkMoment_cp_bound` in
[OpenDesignBound](../BrickworkDesign/Error/OpenDesignBound.lean), proved with no extra
hypotheses. The periodic chain has only the conditional
`brickworkMoment_cp_bound_of_halfWord_mixing` in
[DesignBound](../BrickworkDesign/Error/DesignBound.lean). Lemma and equation numbers
refer to the manuscript `main.tex`.

## Where to start reading

1. [OpenDesignBound](../BrickworkDesign/Error/OpenDesignBound.lean) is 57 lines and shows the whole proof at the top level.
   `openHalfWord_chiSquared_le` rewrites the half-word χ² with
   `chiSquared_openHalfWord_eq` and bounds it by `openSpinLayers_chiSquared_le`.
   `openBrickworkMoment_cp_bound` passes that bound to
   `openBrickworkMoment_cp_of_chiSquared` and weakens the exponent `m` to `n = 2m`.
2. For the quantum side, read [TwoCopySectors](../BrickworkDesign/Circuit/TwoCopySectors.lean), [SectorReduction](../BrickworkDesign/Circuit/SectorReduction.lean),
   [GateSectors](../BrickworkDesign/Circuit/GateSectors.lean) and [SectorDynamics](../BrickworkDesign/Circuit/SectorDynamics.lean), then [OpenSectors](../BrickworkDesign/Error/OpenSectors.lean). Apart from the
   sector expansion, every theorem in `OpenSectors` specializes a generic circuit
   theorem of `SectorHalfWord`, `SectorCP` or `OptimalError`, which the periodic
   chain also uses.
3. For the classical side, read [OpenCoordinates](../BrickworkDesign/Parity/OpenCoordinates.lean), then [OpenSpin](../BrickworkDesign/Spin/OpenSpin.lean). The mixing
   proof in `OpenSpin` applies `chiSquared_partialCopyProcess_le` from
   [PartialMixing](../BrickworkDesign/Probability/PartialMixing.lean), which assembles the probability modules;
   the case `m = 1` is proved directly.
4. [OpenChain.lean](../test/BrickworkDesignTest/OpenChain.lean) checks that the
   open-chain endpoints use only `propext`, `Classical.choice` and `Quot.sound`.

## Conventions

- Moments use LeanHaar's Heisenberg convention: `vecActOn U` is `O ↦ U† O U`.
  `circuitMoment`, `brickworkMoment` and `openBrickworkMoment` are products of
  layer moments with the first physical layer leftmost.
- Depth counts single matching layers, so the manuscript's `U^(L)` has depth
  `2L+1`. The odd-depth palindrome is `B(2h+1) = B(h+1) * B(h+1)†`
  (`brickworkMoment_mul_adjoint_self`, `openBrickworkMoment_mul_adjoint_self`).
  The chronological half-word is `(brickworkMoment q 2 m (h+1)).adjoint`, or the
  same with `openBrickworkMoment`. Its sector columns evolve an input sector
  forward in physical time.
- Sites and layers count from `0`. The manuscript's pair `(i, i+1)` is the Lean
  pair `(i-1, i)`, and Lean layer `0` is the manuscript's odd (unshifted) layer.
  The periodic shifted layer contains the wrap pair `(2m-1, 0)`; the open one
  leaves sites `0` and `2m-1` idle.
- Bitstrings are `Fin n → Bool`, with `true` for the factor `I - F`.
  `twoCopySectorKernel q T a b = Tr(E_a T(Π_b))`, so rows are outputs and columns
  inputs. The spin matrices use the same order.
- In the open chain's pinned coordinates, `k : Fin (2 * m - 1)` stands for
  `y_{k+1}`, and the ends `y_0 = 0` and `y_{2m} = p` are fixed.
- The circuit and sector modules use the namespace `SchurWeyl.Circuits`; all
  other modules use `SchurWeyl.BrickworkDesign`.

## Import graph

An arrow `A --> B` means that `B` imports `A`. The graph lists all 48 imports
between the 36 modules; update it from the `import` lines when they change.

```mermaid
flowchart TD
  subgraph circuitGroup["Circuit/ (circuit and sectors)"]
    Brickwork
    OpenBrickwork
    TwoCopySectors
    SectorKernel
    SectorReduction
    HaarSectors
    MatchingSectors
    GateSectors
    SectorDynamics
    CircuitStochastic
  end
  subgraph errorGroup["Error/ (error and CP order)"]
    HalfWord
    SectorHalfWord
    SectorCP
    OptimalError
    OpenSectors
    DesignBound
    OpenDesignBound
  end
  subgraph parityGroup["Parity/ (cumulative parities)"]
    OpenCoordinates
  end
  subgraph probabilityGroup["Probability/"]
    ChiSquared
    RandomMap
    FiniteProcess
    InformationRetention
    BooleanMarginal
    Thinning
    CopyProcess
    PartialCopy
    Ancestors
    Checkerboard
    CheckerboardPGF
    PartialMixing
  end
  subgraph spinGroup["Spin/ (spin model)"]
    SpinWeight
    SpinUpdate
    SpinStationary
    SpinSampling
    SpinMixing
    OpenSpin
  end
  Brickwork --> OpenBrickwork
  Brickwork --> SectorReduction
  TwoCopySectors --> SectorReduction
  SectorKernel --> SectorReduction
  SectorReduction --> HaarSectors
  HaarSectors --> MatchingSectors
  HaarSectors --> GateSectors
  HaarSectors --> SectorDynamics
  CircuitStochastic --> SectorDynamics
  SectorReduction --> CircuitStochastic
  ChiSquared --> HalfWord
  SectorDynamics --> SectorHalfWord
  HalfWord --> SectorHalfWord
  SectorHalfWord --> SectorCP
  SectorCP --> OptimalError
  OpenBrickwork --> OpenSectors
  GateSectors --> OpenSectors
  OptimalError --> OpenSectors
  SectorCP --> DesignBound
  OpenSectors --> OpenDesignBound
  OpenCoordinates --> OpenDesignBound
  OpenBrickwork --> OpenCoordinates
  GateSectors --> OpenCoordinates
  SectorDynamics --> OpenCoordinates
  OpenSpin --> OpenCoordinates
  InformationRetention --> RandomMap
  CopyProcess --> RandomMap
  ChiSquared --> InformationRetention
  BooleanMarginal --> InformationRetention
  SpinUpdate --> SpinWeight
  SpinWeight --> SpinStationary
  SpinStationary --> SpinSampling
  PartialCopy --> SpinSampling
  Ancestors --> CopyProcess
  CopyProcess --> PartialCopy
  Checkerboard --> PartialCopy
  RandomMap --> PartialMixing
  PartialCopy --> PartialMixing
  CheckerboardPGF --> PartialMixing
  Thinning --> Ancestors
  Ancestors --> Checkerboard
  Checkerboard --> CheckerboardPGF
  FiniteProcess --> SpinMixing
  SpinSampling --> SpinMixing
  PartialMixing --> SpinMixing
  FiniteProcess --> OpenSpin
  SpinSampling --> OpenSpin
  PartialMixing --> OpenSpin
```

LeanHaar enters through `Brickwork` (`LeanHaar.Circuits.Layer`), `TwoCopySectors`
(`LeanHaar.Circuits.SitePermutation`, `LeanHaar.TensorPower.Swap`) and
`HaarSectors` (`LeanHaar.Moments.k2Moment`). Physlib enters only through
`SectorCP` (`QuantumInfo.Channels.Dual`). All other external imports are Mathlib.
The probability and spin modules import no circuit module, and `OpenCoordinates`
is the only module that imports both. No module imports `OpenDesignBound`,
`DesignBound`, `SpinMixing` or `MatchingSectors`; the root file
`BrickworkDesign.lean` imports all 36.

## What each module proves

### Circuit and sectors (`Circuit/`)

| Module | What it proves | Main declarations |
|---|---|---|
| [Brickwork](../BrickworkDesign/Circuit/Brickwork.lean) | The periodic chain on `2m` sites: its matchings, schedule and moment, the layer product, the odd-depth word `(odd * even)^h * odd` and the palindrome. | `ringPairs`, `brickworkMoment`, `brickworkMoment_layers`, `brickworkMoment_odd`, `brickworkMoment_mul_adjoint_self` |
| [OpenBrickwork](../BrickworkDesign/Circuit/OpenBrickwork.lean) | The open chain, with layers that are prefixes of the periodic matchings: its moment, adjoint and palindrome. | `openLayer`, `openBrickworkMoment`, `openLayer_pairwise_disjoint`, `openBrickworkMoment_adjoint`, `openBrickworkMoment_mul_adjoint_self` |
| [TwoCopySectors](../BrickworkDesign/Circuit/TwoCopySectors.lean) | The sector projectors `E_a = P_a / 2^n`: traces, orthogonal idempotence, completeness, positivity, and the expansion of site permutations in sectors. | `twoCopySector`, `trace_twoCopySector`, `twoCopySector_mul`, `sum_twoCopySector`, `sitePerm_eq_sum_twoCopySector` |
| [SectorKernel](../BrickworkDesign/Circuit/SectorKernel.lean) | Rank-one algebra for a weighted orthogonal family: compression, composition and adjoint of coefficients. | `sector_expansion_of_compressed`, `weighted_sector_inner_mul`, `weighted_sector_inner_adjoint` |
| [SectorReduction](../BrickworkDesign/Circuit/SectorReduction.lean) | The sector coefficient matrix, the full-input sector expansion of the periodic circuit and of global Haar, the adjoint formula, and the half-word factorization of sector matrices. | `twoCopySectorKernel`, `brickworkMoment_sector_reduction`, `haarMoment_sector_reduction`, `twoCopySectorKernel_adjoint`, `brickworkMoment_sectorKernel_halfWord` |
| [CircuitStochastic](../BrickworkDesign/Circuit/CircuitStochastic.lean) | The sector coefficients of any local-Haar circuit are real, nonnegative and column stochastic. | `twoCopySectorKernel_circuitMoment_eq_re`, `twoCopySectorKernel_circuitMoment_mem_colStochastic`, `twoCopySectorKernel_circuitMoment_adjoint` |
| [HaarSectors](../BrickworkDesign/Circuit/HaarSectors.lean) | The Haar column is the parity law `π`, normalized within the input parity. The two-site Haar matrix is the `Γ` of Lemma 1. | `twoCopySectorKernel_haarMoment_eq_parityWeight`, `twoCopySectorKernel_haar_two_sites` |
| [MatchingSectors](../BrickworkDesign/Circuit/MatchingSectors.lean) | A full matching acts as the product of `Γ` over its pairs, for both periodic matchings. | `twoCopySectorKernel_circuitMoment_matching`, `twoCopySectorKernel_ringPairs` |
| [GateSectors](../BrickworkDesign/Circuit/GateSectors.lean) | Lemma 1 for any family of disjoint two-site gates, covering or not: `Γ` on each pair and the identity on idle sites. The sector matrix of any schedule of two-site gates is the product of its gates' matrices. | `twoCopySectorKernel_circuitMoment_disjoint`, `twoCopySectorKernel_mul_of_mem_span`, `circuitMoment_twoCopySector_mem_span`, `twoCopySectorKernel_circuitMoment_eq_prod` |
| [SectorDynamics](../BrickworkDesign/Circuit/SectorDynamics.lean) | Circuits preserve sector parity, the parity laws are stationary for every circuit, and disjoint layers satisfy detailed balance (Lemmas 2 and 3). | `twoCopySectorKernel_circuitMoment_eq_zero_of_parity_ne`, `twoCopySectorKernel_circuitMoment_stationary_parity`, `twoCopySectorKernel_detailedBalance_of_disjoint` |

### Error and CP order (`Error/`)

| Module | What it proves | Main declarations |
|---|---|---|
| [HalfWord](../BrickworkDesign/Error/HalfWord.lean) | Finite matrix algebra. For the weighted reverse `R` of `K`, a diagonal entry of `R * K` is a column χ², and column χ² bounds control every relative entry. Support-restricted variants handle one parity. | `weighted_reverse_mul_diagonal`, `abs_weighted_reverse_mul_div_sub_one_le`, `abs_weighted_reverse_mul_div_sub_one_le_of_support` |
| [SectorHalfWord](../BrickworkDesign/Error/SectorHalfWord.lean) | Lemma 4 and the resulting all-entry bound, for any superoperator whose sector matrix is `K(W) K(W†)` with `W†` a physical circuit, then for the periodic chain. | `twoCopySectorKernel_diagonal_eq_chiSquared_of_halfWord`, `twoCopySectorKernel_entrywise_le_of_halfWord`, `brickworkMoment_diagonal_eq_chiSquared`, `brickworkMoment_entrywise_le_of_chiSquared` |
| [SectorCP](../BrickworkDesign/Error/SectorCP.lean) | Entrywise relative sector bounds are equivalent to the two CP inequalities. The forward direction uses a positive Choi matrix for measure-and-prepare expansions. | `isCompletelyPositive_of_posSemidef_expansion`, `circuitMoment_cp_of_entrywise`, `twoCopySectorKernel_entrywise_of_cp`, `brickworkMoment_cp_iff_entrywise`, `brickworkMoment_cp_of_chiSquared` |
| [OptimalError](../BrickworkDesign/Error/OptimalError.lean) | Eqs. (5) and (6): the optimal CP error is the attained maximum relative sector error and, at odd depth, also the maximum diagonal error and the maximum half-word χ². Proved for general circuits, then for the periodic chain. | `circuitMoment_optimal_error_isLeast`, `circuitMoment_optimal_error_eq_diagonal_of_halfWord`, `brickworkMoment_optimal_error_eq`, `brickworkMoment_optimal_error_eq_diagonal`, `brickworkMoment_cp_iff_chiSquared_le` |
| [OpenSectors](../BrickworkDesign/Error/OpenSectors.lean) | The open chain's sector expansion at odd depth, and its cases of the `SectorHalfWord`, `SectorCP` and `OptimalError` theorems. | `openBrickworkMoment_sector_reduction`, `openBrickworkMoment_diagonal_eq_chiSquared`, `openBrickworkMoment_cp_of_chiSquared`, `openBrickworkMoment_optimal_error_eq`, `openBrickworkMoment_optimal_error_eq_diagonal` |
| [DesignBound](../BrickworkDesign/Error/DesignBound.lean) | The periodic main bound, assuming the half-word χ² bound `(1 + c r^L)^m - 1` for every input bitstring. | `brickworkMoment_cp_bound_of_halfWord_mixing` |
| [OpenDesignBound](../BrickworkDesign/Error/OpenDesignBound.lean) | The open chain's half-word χ² bound with exponent `m`, and the main theorem with exponent `n = 2m`. | `openHalfWord_chiSquared_le`, `openBrickworkMoment_cp_bound` |

### Cumulative parities (`Parity/`)

| Module | What it proves | Main declarations |
|---|---|---|
| [OpenCoordinates](../BrickworkDesign/Parity/OpenCoordinates.lean) | The cumulative parities `y`, through their inverse `pinnedBits` (`a_i = y_i ⊕ y_{i+1}`). Lemma 5: a gate on `(k, k+1)` updates only `y_{k+1}`. An open layer acts as `openSpinLayer`, the half-word as their product, and the Haar column as the pinned law, so the half-word χ² equals the pinned chain's χ². | `pinnedBits`, `exists_pinnedBits`, `twoCopySectorKernel_gate_pinned`, `twoCopySectorKernel_openLayer_pinned`, `twoCopySectorKernel_openHalfWord_pinned`, `twoCopySectorKernel_haarMoment_pinned`, `chiSquared_openHalfWord_eq` |

### Probability (`Probability/`)

| Module | What it proves | Main declarations |
|---|---|---|
| [ChiSquared](../BrickworkDesign/Probability/ChiSquared.lean) | Finite χ² with explicit support hypotheses, data processing (Lemma 6) and joint convexity. | `chiSquared`, `chiSquared_dataProcessing`, `chiSquared_mixture` |
| [BooleanMarginal](../BrickworkDesign/Probability/BooleanMarginal.lean) | Flip odds bounded by `c` give `1/π_S(z) ≤ (1+c)^\|S\|` for every marginal (Lemma 8). | `inv_boolean_marginal_le` |
| [InformationRetention](../BrickworkDesign/Probability/InformationRetention.lean) | The bound of Lemma 7 averaged over graphs, for any finite observation of the input, and its Boolean form in terms of `E[(1+c)^\|S\|]`. | `chiSquared_random_reconstruction_le`, `chiSquared_observation_bound`, `chiSquared_boolean_reconstruction_le` |
| [RandomMap](../BrickworkDesign/Probability/RandomMap.lean) | Builds the reconstruction kernels from a random map that depends only on a coordinate set, and bounds fully active copy processes. | `chiSquared_random_map_le`, `chiSquared_copyProcess_le` |
| [Thinning](../BrickworkDesign/Probability/Thinning.lean) | Generating functions for independent retention, followed by any parent map. | `independent_retention_pgf_prod`, `independent_parent_pgf_le`, `bernoulli_parent_pgf_le`, `pgf_iterate_le` |
| [FiniteProcess](../BrickworkDesign/Probability/FiniteProcess.lean) | Independent finite random maps compose to the matrix product of their kernels and preserve a common stationary law. | `finite_random_maps_kernel`, `finite_graph_noise_kernel`, `finite_random_maps_stationary`, `finite_graph_noise_stationary` |
| [CopyProcess](../BrickworkDesign/Probability/CopyProcess.lean) | A copy/refresh process on a fixed graph depends on the input only through the surviving ancestors. | `copyStep`, `copyProcess`, `copyProcess_eqOn_ancestors`, `copyProcess_restrict` |
| [PartialCopy](../BrickworkDesign/Probability/PartialCopy.lean) | The same dependence statement for partial layers. | `partialCopyStep`, `partialCopy_fold_eqOn` |
| [Ancestors](../BrickworkDesign/Probability/Ancestors.lean) | Generating-function bound for sampled ancestor graphs, with site retention probabilities at most `r`. | `ancestorStep`, `ancestors`, `ancestors_pgf_le` |
| [Checkerboard](../BrickworkDesign/Probability/Checkerboard.lean) | After the first reverse layer of an alternating schedule, exactly the untouched half survives and every later round is fully active. | `layerAncestors`, `layerAncestors_univ_card`, `checkerboard_ancestors_eq` |
| [CheckerboardPGF](../BrickworkDesign/Probability/CheckerboardPGF.lean) | Lemma 9 for the checkerboard graph: `E[(1+c)^\|S\|] ≤ (1 + c r^h)^m`, where `m` is the size of the untouched half. | `checkerboard_ancestors_pgf_le` |
| [PartialMixing](../BrickworkDesign/Probability/PartialMixing.lean) | χ² bound `(1 + c r^h)^m - 1` for a stationary checkerboard copy/refresh process with `h+1` layers and retention at most `r`. | `chiSquared_partialCopyProcess_le` |

### Spin model (`Spin/`)

| Module | What it proves | Main declarations |
|---|---|---|
| [SpinUpdate](../BrickworkDesign/Spin/SpinUpdate.lean) | The copy/refresh rule is the two-edge Gibbs conditional. | `spinEdgeWeight`, `copyRefresh`, `copyRefresh_eq_spinConditional`, `copyRefresh_detailedBalance` |
| [SpinWeight](../BrickworkDesign/Spin/SpinWeight.lean) | Gibbs weights for two perfect matchings on `Bool × J`, with flip odds at most `((q+1)/(q-1))^2`. | `bipartiteSpinWeight`, `bipartiteSpinWeight_flip_le`, `bipartiteSpinWeight_normalized_flip_le` |
| [SpinStationary](../BrickworkDesign/Spin/SpinStationary.lean) | Checkerboard spin layers: detailed balance, stationarity and column stochasticity. | `spinLayer`, `spinLayer_detailedBalance`, `spinLayer_stationary`, `spinLayer_mem_colStochastic` |
| [SpinSampling](../BrickworkDesign/Spin/SpinSampling.lean) | Sampling copy choices and fair bits gives exactly the spin layer. | `copyChoiceWeight`, `sampleSpinLayer`, `sampleSpinLayer_law`, `sampleSpinLayer_eq_partialCopyStep` |
| [SpinMixing](../BrickworkDesign/Spin/SpinMixing.lean) | The `PartialMixing` bound for `h+1` alternating layers `spinLayer`, with exponent `card J`. No module connects it to the circuit. | `spinLayers_chiSquared_le` |
| [OpenSpin](../BrickworkDesign/Spin/OpenSpin.lean) | The pinned chain `y_0 = 0, y_{2m} = p`: the pinned law `π̂` (`openSpinWeight`), the open layers `Λ̂` (`openSpinLayer`) and their stationarity. Lemmas 6 to 9 applied to this chain give the mixing bound with exponent `m`. A coordinate next to a pinned end retains its ancestry with probability `r/2`, which the `≤ r` hypotheses of `Ancestors` and `PartialMixing` allow. | `pinnedSpins`, `openSpinWeight`, `openSpinLayer`, `openSpinWeight_flip_le`, `openSpinLayer_stationary`, `openSpinLayers_chiSquared_le` |

## Periodic chain

`brickworkMoment_cp_bound_of_halfWord_mixing` takes the half-word χ² bound as a
hypothesis. The step from that bound to the CP inequalities uses the same generic
theorems as the open chain. The manuscript's pinned coordinates fail at the wrap
gate `(n, 1)`, so `OpenCoordinates` has no periodic counterpart.
`spinLayers_chiSquared_le` holds for any two-matching spin model, the ring
included, but no module connects it to the circuit, and it reaches only the even
parity sector. [BoundaryCorrection.md](BoundaryCorrection.md) describes the
obstruction.
