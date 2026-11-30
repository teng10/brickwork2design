# Proof outline

This document walks through the proof in `main.tex` step by step and names the Lean
declaration that proves each step. The open chain is proved in full. The periodic
chain follows the same route up to Lemma 5, which fails at its wrap gate. The
[README](../README.md) fixes the conventions: Heisenberg moments, `true` for the
factor `I - F`, and output-row/input-column sector matrices. Module names are given
in parentheses.

## The theorem

`main.tex` states that the brickwork circuit `Φ^(L) = (Φ_odd ∘ Φ_even)^L ∘ Φ_odd` on
`n` qudits satisfies

```
(1 - ε) Φ_H ⪯_CP Φ^(L) ⪯_CP (1 + ε) Φ_H,   ε ≤ (1 + c r^L)^n - 1,
r = 2q / (q^2 + 1),   c = (q + 1)^2 / (q - 1)^2.
```

`openBrickworkMoment_cp_bound` (OpenDesignBound) proves this for the open chain, for
every `q ≥ 2`, `m ≥ 1` and `L`, with `n = 2m`. It asserts that `C - (1 - ε) H` and
`(1 + ε) H - C` are completely positive, where `C` and `H` are the Physlib matrix
maps of `openBrickworkMoment q 2 m (2L+1)` and of the global Haar moment
`∫ U, vecActOn U ∂haarProb (q^n)`. `integral_vecActOn_openBrickwork` identifies
`openBrickworkMoment` with the average over independent Haar gates at every gate
occurrence. The test suite checks that the theorem uses only `propext`,
`Classical.choice` and `Quot.sound`.

## Deviations from main.tex

- Orientation. `vecActOn U` is `O ↦ U† O U`, the convention of Eq. (1); the
  appendix writes `U ρ U†`. `openBrickworkMoment q k m d` is the product of the `d`
  layer moments with the first physical layer leftmost (`openBrickworkMoment_layers`),
  and so is its sector matrix. The manuscript's `Λ` multiplies in the opposite order.
  The odd-depth palindrome `W(2h+1) = W(h+1) * W(h+1)†`, with
  `W(d) = openBrickworkMoment q 2 m d`, is self-adjoint, so the theorem reads the same
  in both orders. The manuscript's half-word is chronological: it is the sector
  matrix of `(openBrickworkMoment q 2 m (h+1)).adjoint`, whose column `a` is the
  sector law after `h+1` layers started from `a`.
- Depth. Lean depth counts single matching layers. The main-text theorem has `2L+1`
  layers and rate `r^L`, and the Lean theorem states exactly that. The appendix
  theorem writes `Φ^(2L)` with the same bound; in the proof of Lemma 4 that circuit is
  `(Λ_odd Λ_even)^(2L) Λ_odd`, which has `4L+1` layers. No Lean declaration states the
  appendix form. The main-text sketch treats even `L` and defers odd `L` to the
  appendix. The Lean half-word has `h+1` layers for either parity of `h`.
- Exponent. The mixing bound is proved with exponent `m = n/2`
  (`openSpinLayers_chiSquared_le`, `openHalfWord_chiSquared_le`).
  `openBrickworkMoment_cp_bound` weakens it to the manuscript's `n` in its last step.
- Division by zero. `chiSquared μ ν = ∑ x, μ x ^ 2 / ν x - 1` (ChiSquared) uses
  Lean's `x / 0 = 0`. The physical χ² sums over all bitstrings with the Haar column
  as reference. Off the input parity both the reference and the half-word column
  vanish, so those terms are `0 / 0 = 0`. Eq. (5) in Lean maximizes only over the
  pairs `(a, b)` with positive Haar entry, which are the equal-parity pairs
  (`twoCopySectorKernel_haarMoment_re_ne_zero_iff`). On the other pairs the ratio in
  `main.tex` is `0/0`, and both channels have coefficient zero there.
- The wrap gate. On the open chain every gate `(i, i+1)` with `1 ≤ i ≤ n-1` changes
  only `y_i`, which is Lemma 5. The closed chain's gate `(n, 1)` can change many
  cumulative parities at once: for `q = 2` and `n = 4` the even matching sends `0000`
  to `1001` with probability `9/100`, and the cumulative parities go from `00000` to
  `01110` (`periodic_pinned_cumulative_counterexample` in
  `test/BrickworkDesignTest/PeriodicBoundary.lean`). The periodic proof stops there.
- Notation. `twoCopySector q a` is the projector `E_a = P_a / 2^n`. Lean sites run
  from `0`, so the manuscript's pair `(i, i+1)` is the Lean pair `(i-1, i)`.
  Eq. (3), the test over pairs of PSD operators, is not formalized and the proof does
  not use it.

## The open chain

### 1. Circuit and palindrome

`main.tex` l.116-122 and the first identity in the proof of Lemma 4 (OpenBrickwork).

- `openLayer m t` is the full matching `(0,1), ..., (2m-2, 2m-1)` for even `t` and
  `(1,2), ..., (2m-3, 2m-2)` for odd `t`; the odd layers leave the end sites idle.
  `openBrickworkMoment` is the product of the layer moments
  `circuitMoment q k (openLayer m t)`, first layer leftmost, as in main.tex.
  `openBrickworkMoment_eq_circuitMoment` writes it as the LeanHaar `circuitMoment` of
  the single circuit that lists every gate occurrence layer by layer; the generic
  circuit theorems below apply through it.
- `openLayer_pairwise_disjoint` makes each layer moment self-adjoint and idempotent
  (LeanHaar's `circuitMoment_adjoint_of_disjoint` and
  `circuitMoment_mul_self_of_disjoint`), which is the manuscript's `Λ_odd^2 = Λ_odd`.
- `openBrickworkMoment_mul_adjoint_self`: `W(h+1) * W(h+1)† = W(2h+1)`.
- `openBrickworkMoment_sub_haarMoment`: `W(2h+1) - H = (W(h+1) - H)(W(h+1) - H)†`.

### 2. Sector projectors and the sector matrix

`main.tex` l.364-398 (TwoCopySectors, SectorReduction; the open-chain expansion is in OpenSectors).

- `twoCopySector_mul` (`P_a P_b = 2^n δ_ab P_a`), `twoCopySector_mul_swap`
  (`P_a F^⊗n = (-1)^|a| P_a`), `trace_twoCopySector`
  (`Tr P_a = q^n (q+1)^(n-|a|) (q-1)^|a|`), `sum_twoCopySector` and
  `twoCopySector_posSemidef`.
- `twoCopySectorKernel q T a b = Tr(E_a T(Π_b))` with `Π_b = E_b / Tr E_b`. When
  `T(Π_b) = ∑_a Λ_ab Π_a`, this is the manuscript's `Λ_ab`. Below, `K_C` and `K_H`
  are the real parts of the sector matrices of the circuit and of the Haar moment.
- `openBrickworkMoment_sector_reduction`: at depth `2h+1`, every operator `X`
  satisfies `C(X) = ∑_{a,b} K(a,b) Tr(E_b X) Π_a`. `main.tex` uses only the action
  on the `Π_b`. The CP statement needs this full-input formula, which holds because
  the circuit starts and ends with the full matching.

### 3. Lemma 1

GateSectors, HaarSectors, CircuitStochastic, SectorDynamics; the open-chain
statements are in OpenSectors.

- `twoCopySectorKernel_haar_two_sites` is the local matrix `Γ`.
- `twoCopySectorKernel_circuitMoment_disjoint`: a family of disjoint gates, covering
  or not, acts by `Γ` on each ordered pair and by the identity on idle sites. This
  covers the open even layer.
- `twoCopySectorKernel_circuitMoment_eq_prod`: the sector matrix of any schedule of
  two-site gates is the product of its gates' matrices (through
  `twoCopySectorKernel_mul_of_mem_span`).
- `twoCopySectorKernel_circuitMoment_mem_colStochastic`: column stochastic.
- `twoCopySectorKernel_circuitMoment_eq_zero_of_parity_ne`: parity is conserved.
- `twoCopySectorKernel_haarMoment_eq_parityWeight`: the Haar column is
  `π(a) = Tr(P_a) / ∑_{c same parity} Tr(P_c)` on the input's parity and zero
  elsewhere. `twoCopySectorKernel_haarMoment` gives the explicit form
  `2 Tr(E_a) / (q^n (q^n + (-1)^|a|))`.
- `openBrickworkMoment_diagonal_error_eq_normalized_trace`: the last identity of
  Lemma 1 in absolute form,
  `|Tr(Π_a C(Π_a)) / Tr(Π_a H(Π_a)) - 1| = |K_C(a,a) / K_H(a,a) - 1|`.

### 4. Lemmas 2 and 3

`twoCopySectorKernel_circuitMoment_stationary_parity` proves that `π` is stationary
for every circuit, and `twoCopySectorKernel_detailedBalance_of_disjoint` proves
detailed balance for every disjoint family, partial layers included (SectorDynamics).
The open-chain proof uses neither: step 6 relies on the adjoint identity, and the
pinned chain has its own `openSpinLayer_detailedBalance` and
`openSpinLayer_stationary`.

### 5. CP order and Eq. (5)

SectorCP, OptimalError, OpenSectors.

- `openBrickworkMoment_cp_iff_entrywise`: the two CP inequalities hold exactly when
  `|K_C(a,b) - K_H(a,b)| ≤ ε K_H(a,b)` for all `a, b`. One direction uses
  `isCompletelyPositive_of_posSemidef_expansion` on the full-input formula of step 2
  (through `circuitMoment_cp_of_entrywise`). The other tests each CP difference on a
  sector (`twoCopySectorKernel_entrywise_of_cp`).
- Eq. (5): `openBrickworkMoment_optimal_error_isLeast` and
  `openBrickworkMoment_optimal_error_eq` show that the least admissible `ε` is the
  attained maximum of `|K_C - K_H| / K_H` over the pairs with `K_H > 0`.
  `openBrickworkMoment_relative_error_eq_trace` rewrites each ratio as
  `|Tr(P_a (C - H)(P_b))| / Tr(P_a H(P_b))`.

### 6. Eq. (6) and Lemma 4

- `openBrickworkMoment_optimal_error_eq_diagonal`: the optimal error equals the
  maximum diagonal error `|K_C(a,a) / K_H(a,a) - 1|` and the maximum half-word χ²,
  and the diagonal maximum is attained.
- `openBrickworkMoment_diagonal_eq_chiSquared` is Lemma 4:
  `K_C(a,a) / K_H(a,a) - 1` is the χ² divergence of column `a` of the chronological
  half-word from the Haar column `a`.
- `openBrickworkMoment_entrywise_le_of_chiSquared`: a uniform column bound `ε` gives
  every entry bound. With step 5 this is `openBrickworkMoment_cp_of_chiSquared`.

`main.tex` restricts to `a = b` because the channel is self-adjoint, and it derives
`Λ_ax = (π(a)/π(x)) Λ_xa` from detailed balance of each half layer. Lean factors
`K(W(2h+1)) = K(W(h+1)) K(W(h+1)†)` and uses the Hilbert-Schmidt adjoint identity
`twoCopySectorKernel_circuitMoment_adjoint`,
`K(W†)(a,b) = (Tr E_a / Tr E_b) K(W)(b,a)`, so the half-word need not be reversible.
Off-diagonal entries follow by weighted Cauchy-Schwarz. These steps are generic
engines shared with the periodic chain: `twoCopySectorKernel_diagonal_eq_chiSquared_of_halfWord`
and `twoCopySectorKernel_entrywise_le_of_halfWord` (SectorHalfWord) on top of
`weighted_reverse_mul_diagonal_of_support` and
`abs_weighted_reverse_mul_div_sub_one_le_of_support` (HalfWord), and the generic CP
and optimal-error theorems of SectorCP and OptimalError.

### 7. Change of variables

`main.tex` l.709-725 (OpenSpin, OpenCoordinates). With Lean sites from `0` the
cumulative parities are `y_j = a_0 ⊕ ... ⊕ a_{j-1}` for `j = 0, ..., 2m`. Fix the
parity `p` of `a`. Then `y_0 = false` and `y_{2m} = p` are pinned, and the free
coordinates `y_1, ..., y_{2m-1}` are indexed by `k : Fin (2m-1)`, with `k` standing
for `y_{k+1}`. `pinnedSpins m p y` lists all `2m+1` coordinates.

`pinnedBits m p y` is the inverse map `a_i = y_i ⊕ y_{i+1}`. `pinnedBits_injective`,
`parity_pinnedBits` and `exists_pinnedBits` together give the manuscript's bijection,
one parity sector at a time.

### 8. Lemma 5 and the pinned chain

- `twoCopySectorKernel_gate_pinned` is Lemma 5: a Haar gate on the Lean sites
  `(k, k+1)` leaves every free coordinate except `y_{k+1}` unchanged, and the new
  `y_{k+1}` has law `copyRefresh r y_k y_{k+2}` (SpinUpdate). That is a fresh fair
  bit with probability `1 - r` and a copy of each neighbor with probability `r/2`.
  A neighbor may be a pinned end.
- `twoCopySectorKernel_openLayer_pinned`: open layer `t` acts as
  `openSpinLayer r m p t.bodd`, which updates the coordinates `k` with
  `k.bodd = t.bodd`. This is the manuscript's `Λ̂` per layer.
- `twoCopySectorKernel_openHalfWord_pinned`: the chronological half-word is the
  product of `h+1` alternating open layers, last physical layer leftmost.
- `twoCopySectorKernel_haarMoment_pinned`: the Haar column is `π̂`, the normalized
  `openSpinWeight`, which weighs each of the `2m` edges by `q + 1` when its two
  coordinates agree and `q - 1` otherwise.
- `chiSquared_openHalfWord_eq`: the physical half-word χ² equals the χ² of the
  pinned chain from `π̂`.
- Facts about the pinned chain: `openSpinWeight_pos`, `sum_openSpinLayer`,
  `openSpinLayer_detailedBalance`, `openSpinLayer_stationary`, and
  `openSpinWeight_flip_le` (flipping one free coordinate changes `π̂` by a factor at
  most `c`).

### 9. Graph decomposition and Lemmas 6 to 9

`openSpinLayers_chiSquared_le` (OpenSpin): `h+1` alternating open layers bring every
point mass within χ² divergence `(1 + c r^h)^m - 1` of `π̂`. Its proof applies
`chiSquared_partialCopyProcess_le` (PartialMixing) to an exact sampler of an open
layer, kept private in OpenSpin. The case `m = 1`, where every free coordinate is
updated by the same layer, is proved directly. The steps of `main.tex` map as follows.

- `Λ̂ = ∑_G p(G) Λ̂_G`: each layer samples independent per-coordinate choices
  (refresh, copy left, copy right) and then fresh bits. `finite_random_maps_kernel`
  (FiniteProcess) identifies the sampled composition with the matrix product, and
  `finite_random_maps_stationary` carries `openSpinLayer_stationary` to the whole
  composition.
- Joint convexity (`chiSquared_mixture`) replaces the Cauchy-Schwarz chain that
  follows Lemma 5, as a note in `main.tex` proposes.
- Lemma 6: `chiSquared_dataProcessing`, with a support hypothesis where `main.tex`
  assumes nonzero entries.
- Lemma 7: the output depends on the input only through the ancestors
  (`partialCopy_fold_eqOn` in PartialCopy, with the ancestor sets computed by
  `layerAncestors` in Checkerboard). `chiSquared_observation_bound` and
  `chiSquared_random_reconstruction_le` (InformationRetention) bound each graph's
  divergence by `1 / π̂_{A_G}(z) - 1` through `chiSquared_pointMass`.
  `chiSquared_random_map_le` (RandomMap) assembles these for random maps.
- Lemma 8: `inv_boolean_marginal_le` (BooleanMarginal) turns flip odds at most `c`
  into `1 / π̂_{A_G}(z) ≤ (1 + c)^|A_G| = b^|A_G|`, with the odds supplied by
  `openSpinWeight_flip_le`. `chiSquared_boolean_reconstruction_le` combines Lemmas 7
  and 8.
- Lemma 9: `checkerboard_ancestors_pgf_le` (CheckerboardPGF) proves
  `E[(1 + c)^|A_G|] ≤ (1 + c r^h)^m`. `main.tex` bounds binomial moments of `|A_G|`,
  and a comment in it marks that step as not adequately justified. Lean uses a
  generating-function recursion over the fold of `layerAncestors`. The first
  reverse layer leaves exactly the untouched coordinates (`layerAncestors_univ`),
  at most `m` of them. In each of the remaining `h` layers every lineage is
  updated (`layerAncestors_subset_compl`), survives independently with
  probability at most `r`, and then parents may coalesce. `layerAncestors_pgf_le`
  (CheckerboardPGF, with Thinning) bounds one such layer by a factor `1 + r u`
  per coordinate in `E[(1 + u)^|A|]`, and the induction over the layers iterates
  it. In the open chain a coordinate next to a pinned end copies that end
  with probability `r/2` and keeps no ancestry, so the hypotheses only ask for
  retention probability at most `r`.

### 10. Assembly

`main.tex` l.1037-1104 (OpenDesignBound).

- `openHalfWord_chiSquared_le`: every half-word column has χ² at most
  `(1 + c r^L)^m - 1`. It writes the input as `pinnedBits m p x`
  (`exists_pinnedBits`), passes to the pinned chain with `chiSquared_openHalfWord_eq`,
  and applies `openSpinLayers_chiSquared_le` with `h = L`, in both parity sectors.
- `openBrickworkMoment_cp_bound` feeds this bound to
  `openBrickworkMoment_cp_of_chiSquared` and weakens the exponent from `m` to `2m`.

## The periodic chain

Steps 1 to 6 are proved for the periodic chain through the same generic engines
(Brickwork, MatchingSectors, SectorReduction, SectorHalfWord, SectorCP, OptimalError):

- `ringPairs` and `brickworkMoment` define the circuit; the shifted matching contains
  the wrap pair `(2m-1, 0)`. `brickworkMoment` is the product of the matching-layer
  moments, and `brickworkMoment_eq_circuitMoment` writes it as one circuit of gate
  occurrences. `integral_vecActOn_brickwork`
  is the physical ensemble, `brickworkMoment_odd` is the word `(odd · even)^h · odd`,
  and `brickworkMoment_mul_adjoint_self` and `brickworkMoment_sub_haarMoment` are the
  palindrome identities.
- `brickworkMoment_sector_reduction` holds at every positive depth.
  `twoCopySectorKernel_ringPairs` is Lemma 1 for both matchings, and
  `brickworkMoment_sectorKernel_halfWord` is the half-word factorization of the
  sector matrix.
- `brickworkMoment_cp_iff_entrywise`, `brickworkMoment_optimal_error_eq` (Eq. (5)),
  `brickworkMoment_optimal_error_eq_diagonal` (Eq. (6)),
  `brickworkMoment_diagonal_eq_chiSquared` (Lemma 4) and
  `brickworkMoment_cp_of_chiSquared`.
- `brickworkMoment_cp_bound_of_halfWord_mixing` (DesignBound) proves the manuscript's
  bound assuming that every column of the half-word
  `(brickworkMoment q 2 m (L+1)).adjoint` has χ² at most `(1 + c r^L)^m - 1`.

The proof stops at step 8: in the pinned coordinates of step 7, the wrap gate breaks
Lemma 5. `spinLayers_chiSquared_le` (SpinMixing) proves the mixing bound, with
exponent half the number of spins, for alternating copy/refresh layers on spins with
ordinary periodic boundary (`bipartiteSpinWeight`, `spinLayer`). No theorem relates
that chain to the circuit's sector matrix. Its wall differences `y_{i-1} ⊕ y_i` always
have even total parity (`ordinary_periodic_walls_even` in the same test file), so at
most it could cover the even sector. [BoundaryCorrection.md](BoundaryCorrection.md)
describes a proposed parity-dependent lift that is not implemented.
