# Periodic boundary correction

This is a proposal for completing the periodic chain. It awaits the user's
decision under [guidefromuser.md](../guidefromuser.md), and none of it is
implemented. It changes one auxiliary step of the manuscript's proof; the
circuit, the constants `r` and `c` and the main bound stay as they are.

For the periodic chain, `brickworkMoment_cp_bound_of_halfWord_mixing`
([DesignBound](../BrickworkDesign/Error/DesignBound.lean)) assumes a χ² bound for every
input column of the chronological half-word, the trace dual of the local
`(L + 1)`-layer product, against the Haar column. The proposal below would prove that hypothesis.

Sites below use the manuscript's numbering `1, ..., n` with `n = 2m`. Lean site
`j` is manuscript site `j + 1`, so the wrap pair `(2m-1, 0)` of `ringPairs m 1`
is the manuscript's gate `(n, 1)`. Lean layer `0` is the manuscript's odd layer.
Sector kernels have output rows and input columns.

## Why the open chain needs no correction

In [OpenCoordinates](../BrickworkDesign/Parity/OpenCoordinates.lean), `pinnedBits m p`
is a bijection from the free coordinates `y_1, ..., y_{n-1}` onto the bitstrings
of parity `p` (`pinnedBits_injective`, `parity_pinnedBits`, `exists_pinnedBits`).
Every open-chain gate sits on Lean sites `(k, k+1)` with `k + 1 ≤ n - 1`, so it
updates the single free coordinate `y_{k+1}` (`twoCopySectorKernel_gate_pinned`).
The pinned coordinates are exact, and `chiSquared_openHalfWord_eq` transfers
`openSpinLayers_chiSquared_le` to the circuit with equality.

## Obstruction for the periodic chain

For four qubits, the manuscript's even layer, which contains the wrap gate
`(4, 1)`, sends `0000` to `1001` with probability `9/100`. In the pinned
coordinates `y_0, ..., y_4` this is `00000 → 01110`: three interior coordinates
change, so Lemma 5 fails at the wrap gate.
`periodic_pinned_cumulative_counterexample` in the
[boundary tests](../test/BrickworkDesignTest/PeriodicBoundary.lean) checks the
coefficient and both coordinate strings.

The ring theorem `spinLayers_chiSquared_le` does not fill the gap. Neighbor
differences around a ring of plain copies have even total parity
(`ordinary_periodic_walls_even`), so it can describe at most the even sector, and
no theorem connects it to the periodic circuit channel. Neither fact contradicts the
manuscript's main theorem.

## Proposed correction

Fix the parity `p` of the input sector. Use free spins `y_0, ..., y_{n-1}` and
the wall map

```
(d_p y)_i = y_{i-1} ⊕ y_i           for 1 ≤ i < n,
(d_p y)_n = y_{n-1} ⊕ y_0 ⊕ p.
```

This is the boundary relation `y_n = y_0 ⊕ p`. Every bitstring of parity `p` has
exactly two lifts, which differ by flipping every spin. The lifted stationary
law is

```
π̃_p(y) = π_p(d_p y) / 2  ∝  ∏_i w_q((d_p y)_i),   w_q(0) = q + 1,  w_q(1) = q - 1,
```

with `w_q(0) = q + 1` and `w_q(1) = q - 1`. A gate on `(i, i+1)` updates `y_i` by
`copyRefresh` from its two neighbors, and the wrap gate `(n, 1)` updates `y_0`.
Across the cut between `y_{n-1}` and `y_0`, a copied value is complemented
exactly when `p = 1`. The choice probabilities stay `1 - r`, `r/2`, `r/2`
(`copyChoiceWeight`), and no boundary parameter enters beyond the sector parity
`p`.

In the example above, the transition `0000 → 1001` lifts to free spins
`0000 → 1000`, changing only `y_0`. Pinning the output back to `y_0 = 0` flips all
four spins to `0111`, with `y_4 = y_0 ⊕ p = 0`: the nonlocal change
`00000 → 01110`.

## Changes to the TeX proof

1. Replace the pinned bijection `y_0 = 0` by the two-to-one lift `d_p`, or track
   the global flips in pinned coordinates. Telescoping the wall differences
   forces `y_n = y_0 ⊕ p`.
2. State the update at the cut with parity-adjusted neighbors: for `p = 1`, a
   copy across the cut is complemented, with the same probabilities.
3. Transfer the χ² estimate through `d_p` by data processing (Lemma 6) in place
   of a bijective identification.

## Proof obligations after approval

The work mirrors the open chain's `OpenCoordinates` and `OpenSpin`.

1. Coordinates. Prove that `d_p` is two-to-one onto parity `p`, and Lemma 5 in
   lifted coordinates for every gate, including the wrap gate and the two-site
   ring: the gate's sector kernel at `(d_p y', d_p y)` is the sum of the lifted
   kernel over both lifts of the output. Assemble layers with
   `twoCopySectorKernel_ringPairs` and the half-word with
   `brickworkMoment_dual_sectorKernel_succ`, and show that the Haar column is
   the pushforward of `π̃_p`, as `twoCopySectorKernel_haarMoment_pinned` does
   for the open chain.
2. Mixing. Prove stationarity of `π̃_p` under the lifted layers. A single spin
   flip changes two edge factors, so the flip constant `c = ((q+1)/(q-1))^2` is
   unchanged. `chiSquared_partialCopyProcess_le` is stated for plain copies
   (`partialCopyStep`), so the complemented copy needs its own dependence lemma.
   `chiSquared_random_map_le` accepts any finite random map that depends only on
   a sampled set, and `checkerboard_ancestors_pgf_le` bounds that set's
   generating function by `(1 + c r^h)^m`. The public copy-process API stays as
   it is.
3. Transfer. Push the lifted bound through `d_p` with `chiSquared_dataProcessing`.
   This gives the hypothesis of `brickworkMoment_cp_bound_of_halfWord_mixing` in
   both parities with exponent `m`, and that theorem yields the relative CP
   bound with exponent `m = n/2`.

The final theorem would keep the hypotheses of `openBrickworkMoment_cp_bound`,
`2 ≤ q` and `0 < m`. The lift, the support checks and the sampled graph stay
inside the proof.
