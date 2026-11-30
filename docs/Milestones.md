# Milestones

Each milestone ends in a proved Lean statement. For the open chain, whose even
layer ends at the gate `(n-2, n-1)`, every milestone is proved except the depth
corollaries of milestone 5. The periodic chain, whose even layer includes the
wrap gate `(n, 1)`, still lacks milestone 2, so its final theorem keeps the
half-word χ² bound as a hypothesis.

| Milestone | Deliverable | Status |
|---|---|---|
| 1. Finite thinning | Independent retention with probability at most `r`, followed by any parent map, gives `E[(1+u)^#ancestors] ≤ (1+ru)^#active`; iterating gives `(1+c r^h)^m`. | Done: `ancestorStep_pgf_le` (one round, retention at most `r`), `ancestors_pgf_le`, `checkerboard_ancestors_pgf_le`. |
| 2. Spin coordinates for the sector chain | Write the physical sector chain of one parity as a copy/refresh spin chain. | Open chain done: `pinnedBits`, Lemma 5 as `twoCopySectorKernel_gate_pinned`, and `chiSquared_openHalfWord_eq`. Periodic chain open. |
| 3. Finite χ² | A support-aware finite χ², data processing, joint convexity, point-mass formula, Boolean marginal bound. | Done: `chiSquared`, `chiSquared_dataProcessing`, `chiSquared_mixture`, `chiSquared_pointMass`, `inv_boolean_marginal_le`. |
| 4. Spin mixing | χ² bound `(1+c r^h)^m - 1` for `h+1` alternating layers, with sampling, stationarity and ancestry proved internally. | Done for the ring model (`spinLayers_chiSquared_le`) and the pinned chain (`openSpinLayers_chiSquared_le`). |
| Q. Quantum reduction | Lemma 1, the sector matrix of a circuit as a product of gate matrices, Eqs. (5) and (6), the half-word χ² identity (Lemma 4), and the CP comparison. | Done for both chains: `twoCopySectorKernel_circuitMoment_disjoint`, `twoCopySectorKernel_circuitMoment_eq_prod`, `brickworkMoment_optimal_error_eq`, `brickworkMoment_cp_of_chiSquared` and their `openBrickworkMoment_` counterparts. |
| 5. Assembly | The manuscript's CP bound with exponent `n` at depth `2L+1`, with no extra hypotheses. | Open chain done: `openBrickworkMoment_cp_bound`. Periodic chain conditional: `brickworkMoment_cp_bound_of_halfWord_mixing`. The even-depth and logarithmic-depth corollaries are not formalized. |

## What remains for the periodic chain

1. Coordinates that cover the wrap gate in both parities. In the manuscript's
   pinned coordinates the wrap gate changes three interior coordinates
   (`periodic_pinned_cumulative_counterexample` in the
   [boundary tests](../test/BrickworkDesignTest/PeriodicBoundary.lean)). The
   proposed fix, a two-to-one parity lift, is in
   [BoundaryCorrection](BoundaryCorrection.md) and awaits the user's decision.
2. A mixing bound for the chain in those coordinates. `spinLayers_chiSquared_le`
   covers two matchings of plain copies, a ring when the second matching is
   cyclic. Neighbor differences around such a ring have even total parity
   (`ordinary_periodic_walls_even`), so it can reach only the even sector, and
   no theorem connects it to `brickworkMoment`.
3. The resulting half-word bound with exponent `m` is the hypothesis of
   `brickworkMoment_cp_bound_of_halfWord_mixing`, which already weakens it to
   the manuscript's exponent `n`.

## Scope limits

- [guidefromuser.md](../guidefromuser.md) applies: a new structure, hypothesis
  or restriction of the manuscript's result needs the user's approval first.
- Kernels are ordinary `Matrix` values in output-row, input-column order, with
  membership in `Matrix.colStochastic` where stochasticity is needed. The
  generic probability lemmas take real `r` and `c`; the spin modules
  instantiate `r = 2q/(q^2+1)` and `c = ((q+1)/(q-1))^2`.
- Statlib is not a dependency. The finite χ² proofs use Mathlib's finite
  Cauchy-Schwarz inequality.
- Continuous-time particle systems, cutoff theory, log-Sobolev inequalities,
  general f-divergences and factorial moments stay out of scope.
