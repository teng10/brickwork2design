# Probability API

The probability modules prove χ² mixing bounds for finite copy/refresh
processes. They live in the namespace `SchurWeyl.BrickworkDesign`, import only
Mathlib and one another, and mention no circuits. Two spin models use them: the
ring model of `SpinMixing` and the pinned chain of `OpenSpin`. Only the pinned
chain is connected to the circuit, through
[OpenCoordinates](../BrickworkDesign/Parity/OpenCoordinates.lean).

## Generic modules

| Modules | Main results |
|---|---|
| `Thinning` | `independent_retention_pgf_prod`: for independent samples, the generating function of the number of retained sites is a product over sites. Any parent map applied afterwards can only lower the count (`independent_parent_pgf_le`). |
| `Checkerboard`, `CheckerboardPGF` | `layerAncestors` is the reverse ancestry through one partial layer; folding it over the layers gives the ancestor set `A_G`. `layerAncestors_univ`: the first reverse layer leaves exactly the untouched half. `layerAncestors_pgf_le`: a layer acting only on active coordinates, each keeping its ancestry with probability at most `r`, multiplies the expectation of `(1+u)^#ancestors` by at most `1 + r u` per coordinate. Parents may depend on the whole sample and may collide. `checkerboard_ancestors_pgf_le` iterates this over the remaining `h` layers and gives `(1+c r^h)^m`, where `m` is the size of the untouched half. |
| `ChiSquared` | `chiSquared`, `chiSquared_dataProcessing` for rectangular stochastic maps, `chiSquared_mixture` (joint convexity), `chiSquared_pointMass`. Zero reference entries are handled by explicit domination hypotheses. |
| `BooleanMarginal` | `inv_boolean_marginal_le`: if flipping one coordinate in `s` changes a Boolean probability weight by a factor at most `c`, every marginal on `s` has inverse mass at most `(1+c)^card s`. No independence is assumed. |
| `PartialCopy` | `partialCopyStep` and `partialCopy_fold_eqOn`: the output of a sampled partial layer depends on the input only through the surviving ancestors. |
| `InformationRetention`, `RandomMap` | `chiSquared_random_map_le`: a finite random map that depends only on a sampled set `S g`, with a stationary reference of flip odds at most `c`, has χ² error at most `E[(1+c)^card (S g)] - 1`. |
| `PartialMixing` | `chiSquared_partialCopyProcess_le`: a stationary checkerboard copy process with `h+1` layers has χ² error at most `(1+c r^h)^m - 1`. |
| `FiniteProcess` | `finite_random_maps_kernel` and `finite_graph_noise_kernel`: independently sampled maps compose to the matrix product of their one-step kernels, the first list entry acting last. `finite_random_maps_stationary` and `finite_graph_noise_stationary` preserve a stationary weight. |

The retention hypothesis of `layerAncestors_pgf_le`,
`checkerboard_ancestors_pgf_le` and `chiSquared_partialCopyProcess_le` is an
inequality, `∑ x, w i x * (if retain i x then 1 else 0) ≤ r`, so sites may
retain with different probabilities. The pinned chain needs this because a
coordinate next to a pinned end retains with probability `r/2`.

The manuscript's Lemmas 6 to 9 are `chiSquared_dataProcessing`, the
graph-averaged form of Lemma 7 in `chiSquared_observation_bound`,
`inv_boolean_marginal_le` and `checkerboard_ancestors_pgf_le`. The last one has
exponent `m = n/2` where Lemma 9 states `n`.

## The ring model

`SpinUpdate`, `SpinWeight`, `SpinStationary`, `SpinSampling` and `SpinMixing`
put spins on `Bool × J` for a finite type `J`, with the second matching given by
a permutation `σ`. A cyclic `σ` gives the periodic ring.

- `copyRefresh` is the two-neighbor Gibbs conditional for edge weights `q ± 1`
  (`copyRefresh_eq_spinConditional`). `copyChoiceWeight` samples a refresh with
  probability `1 - ρ` or either neighbor with probability `ρ/2`.
- `bipartiteSpinWeight` is positive with flip ratio at most `((q+1)/(q-1))^2`
  (`bipartiteSpinWeight_flip_le`). Each `spinLayer` preserves its normalized law
  (`spinLayer_stationary`) and lies in `Matrix.colStochastic`
  (`spinLayer_mem_colStochastic`).
- `sampleSpinLayer_law` identifies the finite sampler with `spinLayer`.

`spinLayers_chiSquared_le` takes real `q > 1` and bounds the χ² error of the
product of `h+1` alternating layers by `(1 + c r^h)^card J - 1`, with
`r = 2q/(q^2+1)` and `c = ((q+1)/(q-1))^2`. `lastPhase` names the leftmost
factor, which acts last. Neighbor differences around the ring have even parity,
so this model can reach only the even sector, and no theorem connects it to
`brickworkMoment` ([BoundaryCorrection](BoundaryCorrection.md)).

## The pinned chain

`OpenSpin` is the open chain in the manuscript's cumulative-parity coordinates.
The free coordinates `y_1, ..., y_{2m-1}` are indexed by `Fin (2 * m - 1)`, and
`pinnedSpins` adds the ends `y_0 = 0` and `y_{2m} = p`. It reuses
`copyRefresh` and `copyChoiceWeight`.

- `openSpinWeight` is the unnormalized law `π̂`, a product of edge weights
  `q + 1` (equal neighbors) or `q - 1` (unequal) over the `2m` edges. `openSpinWeight_pos` and `openSpinWeight_flip_le` give
  positivity and flip ratio at most `((q+1)/(q-1))^2`.
- `openSpinLayer` is one layer `Λ̂`: coordinates of one parity copy a neighbor
  or refresh. It has unit column sums (`sum_openSpinLayer`), satisfies detailed
  balance for `π̂` (`openSpinLayer_detailedBalance`) and preserves the
  normalized law (`openSpinLayer_stationary`).
- `openSpinLayers_chiSquared_le` bounds the χ² error of `h+1` alternating layers
  by `(1 + c r^h)^m - 1`. Its proof goes through
  `chiSquared_partialCopyProcess_le` with retention at most `r`; the case
  `m = 1`, a single coordinate between two pinned ends, is handled directly.

`chiSquared_openHalfWord_eq` (OpenCoordinates) identifies this χ² with the
physical half-word χ², and `openHalfWord_chiSquared_le` (OpenDesignBound) is the
resulting circuit bound.

## Definitions

The generic modules define `chiSquared`, `layerAncestors` and
`partialCopyStep`. The ring
model adds `copyRefresh`, `copyChoiceWeight`,
`bipartiteSpinWeight`, `spinLayer` and `sampleSpinLayer`; the pinned chain adds
`pinnedSpins`, `openSpinWeight` and `openSpinLayer`. Normalization is division
by the finite total weight, with no separate law or kernel structure.

[Probability.lean](../test/BrickworkDesignTest/Probability.lean) and
[OpenChain.lean](../test/BrickworkDesignTest/OpenChain.lean) hold concrete
checks and axiom guards.
