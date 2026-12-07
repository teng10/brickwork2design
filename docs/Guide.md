# Guide

A short map of the formalization: the final theorem, how its proof follows `main.tex`,
the definitions it rests on, the differences from `main.tex`, and where each file sits.
Sites are numbered `0, …, 2m-1` (the manuscript uses `1, …, n`, with `n = 2m`). Moments
use LeanHaar's Heisenberg convention `O ↦ U† O U`, with the first physical layer as the
leftmost factor.

The open-chain bound is proved twice. `Paper/` follows the proof of `main.tex` step by
step; it is the main proof and the subject of this guide. `Error/OpenDesignBound.lean`
proves the same bound with a generating function for the ancestor process, and
[MinimalBlueprint.pdf](MinimalBlueprint.pdf) gives that second proof in two pages.

## Final theorem

[`openBrickworkMoment_optimal_error_le`](../BrickworkDesign/Paper/OpenChain.lean), for the
open chain:

```lean
theorem openBrickworkMoment_optimal_error_le {q m : ℕ} (hq : 2 ≤ q) (hm : 0 < m) (L : ℕ) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp 2 ((haarProb (q ^ 2)).map (localGate q block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth =>
        (List.ofFn fun g => Φ (openLayer m t g)).prod).prod
    let C := circuit (2 * L + 1)
    let H := momentOp 2 (haarProb (q ^ (2 * m)))
    sInf {ε : ℝ |
      MatrixMap.IsCompletelyPositive (C - ((1 - ε : ℝ) : ℂ) • H) ∧
      MatrixMap.IsCompletelyPositive (((1 + ε : ℝ) : ℂ) • H - C)} ≤
      (1 + ((q : ℝ) + 1) ^ 2 / ((q : ℝ) - 1) ^ 2 *
        (2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) ^ L) ^ m - 1
```

This is the main-text Theorem of `main.tex` (l.145-154), with the relative error of
l.106-111. Lemma 9 (l.1187) and the final bound (l.1309) of the appendix state the weaker
exponent `n`. In words: for `2L+1` layers of independent two-qudit Haar gates on `n = 2m`
qudits, the least `ε` with `(1-ε) Φ_H ⪯_CP Φ ⪯_CP (1+ε) Φ_H` is at most
`(1 + c r^L)^(n/2) - 1`, with `r = 2q/(q²+1)` and `c = (q+1)²/(q-1)²`. `C` and `H` are
the two-copy moments of the circuit and of global Haar, as Physlib `MatrixMap`s on
matrices. The definitions to check are LeanHaar's `ringPairs`, `openLayer`, `momentOp`,
`localGate` and `haarProb`, and Physlib's `MatrixMap.IsCompletelyPositive`.

Lean's `sInf` of an empty set is `0`, so the statement alone would also hold if no `ε`
worked. [`openBrickworkMoment_optimal_error_isLeast`](../BrickworkDesign/Error/OpenSectors.lean)
rules this out: the set has a least element, so the sandwich holds at the optimal error,
and at every larger `ε` because `Φ_H` is completely positive.
[`openBrickworkMoment_cp_bound`](../BrickworkDesign/Error/OpenDesignBound.lean) states the
sandwich at `ε = (1 + c r^L)^(n/2) - 1` directly. It is the generating-function proof and
does not use `Paper/`.

Related results:

- `openBrickworkMoment_optimal_error_eq` and
  `openBrickworkMoment_optimal_error_eq_diagonal`: Eqs. (4) and (5).
- `brickworkMoment_cp_bound_of_halfWord_mixing`: the periodic chain, with the
  half-word χ² bound as a hypothesis.

## How the proof goes

The steps of `openBrickworkMoment_optimal_error_le`, in the order of `main.tex`:

1. Eq. (5): the optimal error is the largest absolute diagonal deviation
   `|Λ_aa/π(a) - 1|` (`openBrickworkMoment_optimal_error_eq_diagonal`). It rests on the
   sector expansion of the circuit (`openBrickworkMoment_sector_reduction`), the Haar
   column of Lemma 1 (`twoCopySectorKernel_haarMoment_eq_parityWeight`), the CP
   comparison in both directions (`twoCopySectorKernel_entrywise_of_cp`,
   `isCompletelyPositive_of_posSemidef_expansion`) and the palindrome
   `circuit (2L+1) = circuit (L+1) * (circuit (L+1)).dual`
   (`openBrickworkMoment_mul_dual_self`).
2. Lemma 4: each diagonal deviation is the χ² divergence of a half-word column from the
   Haar column (`openBrickworkMoment_diagonal_eq_chiSquared`).
3. Change of variables and Lemma 5: in cumulative parities the half-word is the pinned
   spin chain, one layer at a time (`exists_pinnedBits`,
   `twoCopySectorKernel_openLayer_pinned`, `chiSquared_openHalfWord_eq`). Lemma 5 is
   proved from Lemma 1 for disjoint gates (`twoCopySectorKernel_haar_two_sites`,
   `twoCopySectorKernel_prod_momentOp_disjoint`). The deviation is nonnegative by
   Lemma 4's middle expression, summed over the parity class of `a`
   (`chiSquared_eq_sum_sq`, `openSpinLayers_chiSquared_nonneg`), so the absolute value
   in Eq. (5) can be dropped.
4. Random graph and fresh bits: the chain is the average over copy graphs `G` of the
   fixed-graph kernels `Λ̂_G` (`openSpinLayers_eq_sum_graphKernel`), the pinned law is
   stationary (`openSpinLayer_stationary`), and joint convexity of χ²
   (`chiSquared_mixture`) moves the average over `G` outside.
5. Lemmas 7 and 8 for each graph: the χ² term of `G` is at most `(1+c)^|A_G| - 1`
   (`chiSquared_graphKernel_le`, `inv_boolean_marginal_le`, `openSpinWeight_flip_le`),
   collected in `openSpinLayers_chiSquared_le_sum_ancestors`.
6. Lemma 9: `E_G[(1+c)^|A_G|] ≤ (1 + c r^L)^(n/2)` by counting subsets of ancestors
   (`graph_pow_ancestors_le`, `graph_choose_ancestors_le`, `graph_subset_ancestors_le`,
   with the in-flow bound `openParent_inflow_le`; `card_le_of_bodd_eq` bounds the number
   of sites that can hold ancestors by `n/2`), giving
   `openSpinLayers_chiSquared_le_of_graphs`.
7. Assembly: `openBrickworkMoment_optimal_error_le`.

Results of `main.tex` (commit `49e99c3`) and their Lean statements:

| `main.tex` | Lean | Note |
|---|---|---|
| Theorem, l.145-154 | `openBrickworkMoment_optimal_error_le` | same exponent `n/2` |
| Eq. (4), l.122-126; appendix l.461-502 | `openBrickworkMoment_sector_reduction`, `twoCopySectorKernel_entrywise_of_cp`, `isCompletelyPositive_of_posSemidef_expansion`, `openBrickworkMoment_optimal_error_eq`, `openBrickworkMoment_optimal_error_isLeast` | pairs with a positive Haar entry; both directions of the CP comparison |
| Eq. (5), l.128-131; appendix l.504-507 | `openBrickworkMoment_optimal_error_eq_diagonal` | also gives the χ² form and that the maximum is attained |
| Lemma 1, l.516-549 | `twoCopySectorKernel_haar_two_sites`, `twoCopySectorKernel_haarMoment_eq_parityWeight`, `twoCopySectorKernel_prod_momentOp_disjoint` | `Γ`, the law `π`, products over disjoint gates |
| Lemma 2, l.664-669 | `twoCopySectorKernel_prod_momentOp_mul_haarMoment`, `twoCopySectorKernel_prod_momentOp_stationary_parity` | not used by the final theorem |
| Lemma 3, l.723-729 | `twoCopySectorKernel_detailedBalance_of_disjoint`; in `y`-coordinates `openSpinLayer_detailedBalance` | the final theorem uses only the `y`-coordinate version, for stationarity |
| Lemma 4, l.758-768 | `openBrickworkMoment_diagonal_eq_chiSquared`, `chiSquared_eq_sum_sq`, `openSpinLayers_chiSquared_nonneg` | every `L`; sums over the parity class of `a` |
| change of variables, l.884-900 | `pinnedSpins`, `pinnedBits`, `exists_pinnedBits`, `twoCopySectorKernel_haarMoment_pinned`, `chiSquared_openHalfWord_eq` | `y_n = p` is a parameter |
| Lemma 5, l.902-915 | `twoCopySectorKernel_openLayer_pinned` | whole layers; the gate version `twoCopySectorKernel_gate_pinned` is not used |
| random graph, l.977-1013 | `openSpinLayers_eq_sum_graphKernel`, `openSpinLayer_stationary`, `chiSquared_mixture` | joint convexity (blue remark, l.1003-1013); the Cauchy–Schwarz chain (l.992-1001) divides by zero, see Errors |
| Lemma 6, l.1017-1024 | `chiSquared_dataProcessing` | support condition instead of nonzero entries, which Lemma 7 needs; see Gaps |
| `A_G` and `R_G`, l.1036-1057 | `graphAncestors`, `graphOutput_congr` | `R_G` is the marginal on ancestor patterns, formed in the proof of Lemma 7 |
| Lemma 7, l.1075-1086 | `chiSquared_graphKernel_le` | every graph, any law of the fresh bits |
| Lemma 8, l.1132-1140 | `inv_boolean_marginal_le`, `openSpinWeight_flip_le` | |
| Lemma 9, l.1184-1189 | `graph_pow_ancestors_le`, `graph_choose_ancestors_le`, `graph_subset_ancestors_le`, `openParent_inflow_le`, `card_le_of_bodd_eq` | exponent `n/2`; the subset step is proved |
| Putting everything together, l.1243-1312 | `openSpinLayers_chiSquared_le_sum_ancestors`, `openSpinLayers_chiSquared_le_of_graphs`, `openBrickworkMoment_optimal_error_le` | exponent `n/2` where l.1309 has `n`; `≤` where the text has `=` |

## Definitions

Line numbers refer to `main.tex` at commit `49e99c3` of the Brickwork2design TeX
repository.

| Lean | `main.tex` | Meaning |
|---|---|---|
| `ringPairs m t` | `U_odd`, `U_even`: l.135-139; pairs `(2j-1, 2j)`, `(2j, 2j+1)`, `(n, 1)`: l.699-707 | gate `g` of layer `t` acts on sites `(2g + t%2, 2g + 1 + t%2)` mod `2m` |
| `openLayer m t` | open chain, last even gate `(n-2, n-1)`: l.138 | the gates of layer `t`: all `m` pairs for even `t`, the first `m - 1` for odd `t` |
| Local open-layer channel product | `Φ^(L) = (Φ_odd ∘ Φ_even)^L ∘ Φ_odd`: l.141; moment channel: l.100-102 | product of the `d` layer moments, `d = 2L+1`; layer `t` is the product of the gate moments `Φ (openLayer m t g)` |
| `twoCopySector q a` | `P_a`: l.122, l.427; notation table l.332 | `E_a = P_a / 2^n = ⊗_i ((I + (-1)^{a_i} F) / 2)` |
| `twoCopySectorKernel q T a b` | `Λ`: l.172, l.531 (`Λ_ij` is the probability of `j → i`); `Φ(Π_a) = Σ_b Λ_ba Π_b`: l.628 | `Tr(E_a T(Π_b))` with `Π_b = E_b / Tr E_b`; rows are outputs |
| `chiSquared μ ν` | `χ²(Λ e_a ‖ π)`: l.192; notation table l.337 | `Σ_x μ(x)² / ν(x) - 1`, with `x / 0 = 0` |
| `pinnedSpins m p y` | `y_0 = 0`, `y_i = a_1 + … + a_i mod 2`: l.202-205, l.888-891 | `(0, y_1, …, y_{n-1}, p)` |
| `pinnedBits m p y` | the bijection `a ↔ y^(a)`: l.207, l.893 | `a_i = y_i ⊕ y_{i+1}` (the manuscript's `a_{i+1}`); on strings of parity `p` it inverts the change of variables |
| `openSpinWeight q m p y` | `π̂(y) = π(a)`: l.209, l.899; `π`: l.174-179, l.546 | `∏_j (q + 1 if y_j = y_{j+1}, else q - 1)`, unnormalized |
| `copyRefresh ρ l r b` | Lemma 5: l.902-915 (sketch l.211-220) | `(1-ρ)/2 + ρ/2·[b = l] + ρ/2·[b = r]` |
| `openSpinLayer ρ m p phase` | `Λ̂_{y^(a), y^(b)} = Λ_ab`: l.208, l.898, for one layer | coordinates `k` with `k` odd iff `phase` update by `copyRefresh ρ y_k y_{k+2}`; the rest stay |
| `copyChoiceWeight ρ` | one factor of `p(G)` (l.224, l.982); choice probabilities: l.213-220, l.906-914 | refresh `1 - ρ`, copy left `ρ/2`, copy right `ρ/2` |
| `openRetain`, `openParent`, `openFreshWeight`, `openSampleWeight`, `openStep` | the copy-then-fresh-bit sampling of one layer: l.221, l.979 | one coordinate's copy choice and fresh bit; a copy of a pinned end retains nothing and takes the pinned value; `openStep` applies one sampled layer to the free coordinates `k` with `k` odd iff `phase` |
| `openClass m lastPhase t` | the coordinates a layer updates: l.211 | free coordinates of the parity that layer `t` of the half-word updates, counted back from the last layer |
| `partialCopyStep A retain parent g fresh x` | `Λ̂_G` given the fresh bits: l.224-226, l.982-984 | active `i`: copy `x (parent i)` if retained, else `fresh i`; others keep `x i` |
| `graphOutput`, `graphKernel` | `Λ̂_G`: l.226, l.984 | the output of a fixed graph with given fresh bits, and its kernel when only the fresh bits are random |
| `layerAncestors A retain parent g S` | ancestors `A_G`: l.242, l.1038 | one layer of `A_G`: `(S \ A) ∪ parent(retained part of S ∩ A)` |
| `graphAncestors` | `A_G`: l.242, l.1038 | `layerAncestors` folded over the layers, from the whole output back to the input |
| Local periodic-layer channel product | the same, periodic layers: l.141, l.704-707 | the same with the full periodic layers |
| `bipartiteSpinWeight`, `spinLayer`, `sampleSpinLayer` | the same objects for the periodic chain; compare the closed-chain section, l.1315-1389 | ring versions of `π̂`, `Λ̂` and the sampler |

The final theorem depends on every definition above except the last row. The local
periodic-layer product enters only at depth 1: its one layer is the full matching, which
is also the first open layer, and `openBrickworkMoment_sector_reduction` uses it as an
idempotent to expand the circuit in sectors. The generating-function theorem uses a
subset of the same definitions.

LeanHaar supplies `momentOp`, `localGate`, `haarProb`, `ringPairs` and
`openLayer`. Channel products are local bindings in the theorem statements. The moment of the gate on
sites `block` is `Φ block = momentOp k ((haarProb (q ^ 2)).map (localGate q block))`,
and a circuit with gates `sites` has moment `(List.ofFn fun i => Φ (sites i)).prod`.
Physlib supplies `MatrixMap`, its trace dual `MatrixMap.dual` and
`MatrixMap.IsCompletelyPositive`.

The sector projector is defined directly as the tensor product
`E_a = ⊗ᵢ ((I + (-1)^(aᵢ) F) / 2)`, reindexed from site coordinates to register
coordinates. Its trace, orthogonality and swap identities follow from the local
projectors. LeanHaar's `layerPerm_eq_sitePiProd` factors gate copy permutations
over sites; the two-copy spectral expansion is proved here. For arbitrary input
matrices, the covering-layer Weingarten formula expresses the output in the sector
span; full-matching coefficients specialize the disjoint-gate result.
Vectorization uses LeanHaar's `matrixVec`, and Gram matrices use local bindings
of Mathlib's `Matrix.gram`.

## Differences from main.tex

Checked on 2026-12-07 against `main.tex` at `91d0003`. Lines 1-1389 are the same as at
`49e99c3`, the commit cited in the rest of this guide; `91d0003` only rewrites the
Applications section.

Each difference is one of four kinds:

- **Error**: a statement of `main.tex` is false, or a step of its proof does not follow
  as written. Lean proves a corrected version.
- **Gap**: the claim of `main.tex` is true, but the text gives no proof, only a citation
  or a reason that is not enough, or it leaves a choice open. Lean supplies the proof or
  makes the choice.
- **Same argument**: the argument of `main.tex` is sound, and Lean carries it out in
  another form. Lean could follow the text literally; no result depends on the choice.
- **Not formalized**: Lean neither proves nor corrects this part of `main.tex`.

| `main.tex` | Kind | In short |
|---|---|---|
| Eq. (4), l.124-126, l.461-502 | Error | `0/0` pairs of opposite parity; one direction only; positivity in place of CP |
| Lemma 4, l.758-768, l.829-833 | Error | the centered sum and the χ² term are off by exactly 1: the sums run over all strings, where `π` sums to 2 |
| Appendix Cauchy–Schwarz chain, l.992-1001 | Error | divides by `π̂_G`, which can vanish; the inequality it aims at is joint convexity, which holds |
| Lemma 9, l.1184-1215 | Error | the bound holds (Lean proves it with exponent `n/2`), but the proof treats dependent ancestries as independent, and its sums give `binom(n, k)`, not `binom(n/2, k)` |
| Putting everything together, l.1243-1312 | Error | l.1302 is false as an equality |
| Sector expansion, l.122, l.476 | Gap | the reason given, that the gates are local, also covers one gate, where the expansion fails |
| Eq. (5), l.128-131, l.504-507 | Gap | the moment is asserted to be positive semidefinite (l.128), and the restriction to `a = b` is cited (l.504); neither is proved |
| Pinned ends, l.977-984, l.1036-1057 | Gap | copies of `y_0` and `y_n` are not specified |
| Data processing in Lemma 7, l.1095-1100 | Gap | needs the χ² data processing inequality where `R_G π̂` vanishes; Lemma 6 (l.1017-1024) proves it only without zeros |
| Reversal in Lemmas 3 and 4, l.723-826 | Same argument | Lean reverses channels with the trace dual; the text reverses sector matrices with detailed balance |
| Lemma 5, l.902-975 | Same argument | Lean applies it to a whole layer at once |
| `R_G`, l.1036-1057 | Same argument | marginal on ancestor patterns, not on zero-padded strings |
| Eq. (3), l.113-118 | Not formalized | claimed equivalent to the CP order, but for a general ensemble it gives only positivity; `0/0` terms |
| Periodic chain, l.704-707, l.1271, l.1309 | Not formalized | the appendix applies Lemma 5 at the wrap gate `(n, 1)`, where it fails (l.1321); Lean's periodic bound assumes the half-word χ² bound |

None of these errors makes the main-text Theorem (l.145-154) false. Lean proves it as
stated, for the open chain with the exponent `n/2`. The appendix states the weaker
exponent `n`, and neither its proof nor Lean's proves the bound for the periodic chain;
see the next subsection.

### Scope of the theorem

- Exponent. The main-text Theorem (l.148) has the exponent `n/2`, as Lean does.
  Lemma 9 (l.1187) and l.1309 state the weaker exponent `n`, as does the appendix
  Theorem (l.343-363), which is commented out.
- Optimal error. Lean bounds the least admissible `ε`; see the final theorem for the
  `sInf` convention.
- Boundary. The main-text Theorem is stated for the open chain (l.146). The appendix
  also puts the wrap gate `(n, 1)` in the even layer for periodic boundary conditions
  (l.704-707), and its final bound (l.1309) names no boundary, but its proof applies
  Lemma 5 (l.1271), which fails at the wrap gate; the closed-chain section says so
  (l.1321). Lean proves the bound only for the open chain; the periodic
  `brickworkMoment_cp_bound_of_halfWord_mixing` assumes the half-word χ² bound.
- Wrap gate. The pinned coordinates are exact for the open chain only. On the closed
  chain the gate `(n, 1)` breaks them: for `q = 2`, `n = 4` the even layer, which
  contains it, sends `0000` to `1001` with probability `9/100` (`1/10` from the wrap
  gate times `9/10` from the gate `(2, 3)`) and changes `y_1`, `y_2` and `y_3` at once.
  This is why the periodic proof is conditional.
  [BoundaryCorrection.md](BoundaryCorrection.md) proposes a fix. The closed-chain
  section of `main.tex` (l.1315-1389) adds a coordinate `h_0` with `h_i = h_0 ⊕ y_i`
  and an update rule for it at the wrap gate (l.1352-1383); its final bound (l.1389)
  is still empty. Lean's ring model (`spinLayers_chiSquared_le`) is not connected to
  the periodic circuit channel.
- Eq. (3) (l.113-118), the test over pairs of PSD operators, is not formalized; the
  proof does not need it. As written it tests only system operators. For a general
  ensemble that gives positivity of the two differences, not complete positivity. For
  the open-chain circuit and global Haar, which have the sector expansion, positivity
  already gives complete positivity: the proof of `twoCopySectorKernel_entrywise_of_cp`
  uses only positivity on sectors. Its ratio also has `0/0` terms.

### Errors

Each of these fails as written. Eq. (4), Lemma 4 and l.1302 are false statements; the
Cauchy–Schwarz chain and Lemma 9 prove true bounds by steps that do not hold. Lean
proves the corrected statements, and the true bounds by other steps.

- **Eq. (4)** (l.124-126, l.463) maximizes over all `a, b`, including the `0/0` pairs of
  opposite parity. `openBrickworkMoment_optimal_error_eq` keeps the pairs with a
  positive Haar entry. The appendix argument (l.467-502) shows one direction only, its
  argument for `M_ab` gives positivity rather than complete positivity, and l.492 swaps
  `a` and `b`; Lean proves both directions.
- **Lemma 4** (l.758-768; proof l.829-833 and l.875-878; sketch l.191-192). `π` is
  normalized within each parity class (l.177), so over all `2^n` strings it sums to 2
  and `Σ_x π(x) = 1` (l.831) is false. With `x` over all strings, the centered sum and
  the χ² term exceed `Λ_aa/π(a) - 1` by exactly 1 for every `n`: the strings of the other
  parity add `Σ π(x) = 1`. For `n = 4`, `q = 2`, `L = 0`, `a = 0000` the two sides are
  `34/25` and `9/25`. The sums must run over the strings with the parity of `a`. Lean
  compares with the Haar column, which is `π` on that class and `0` elsewhere.
- **The appendix's Cauchy–Schwarz chain** (l.992-1001) divides by `π̂_G`, which can
  vanish. Lean uses joint convexity (`chiSquared_mixture`), as the main-text sketch does
  (l.235-240) and the blue remark (l.1003-1013) suggests.
- **Lemma 9.** The exponent is `n/2` (l.1187 has `n`). The bound
  `P(S ⊆ A_G) ≤ r^(|S| L)` (l.1199) is true, but l.1199 only multiplies one factor `r`
  per element of `S`: the ancestries of different sites are dependent, and a site's
  value can pass into either neighbor. `graph_subset_ancestors_le` proves it from an
  in-flow bound, which `openParent_inflow_le` supplies for the open chain (each site is
  the parent of a retained copy with total probability at most `r`), by induction over
  the reverse layers with an injective choice of children. The ancestors lie on the
  even `y`-indices, `n/2 - 1` sites, not on the odd ones (l.1200). The sums at
  l.1204-1207 run over all `S ⊂ [n]`, so l.1207 gives `binom(n, k) r^(kL)` and the
  equality at l.1208 does not follow; over the even free indices the sum is
  `binom(n/2 - 1, k) r^(kL) ≤ binom(n/2, k) r^(kL)`. At l.1214-1215 the relations are
  in the wrong order.
- **Putting everything together** (l.1243-1312). l.1302, `ε = E_G[b^|A_G|] - 1`, is
  false as an equality: for `n = 4`, `q = 2`, `L = 0`, `ε = 25/9` while the right side
  is `9`. l.1292 needs `≤`. l.1253 drops the maximum over `a` and the absolute value.
  The maximum is harmless because the bound that follows holds for every `a`. The
  absolute value is harmless because each deviation is nonnegative
  (`openSpinLayers_chiSquared_nonneg`), which the text should say. l.1256 should say
  `2L+1` layers. At l.995 and l.1259 the numerator should be `(Λ̃_xa)²`.

### Gaps

Each of these claims is true but not proved in `main.tex`, or is a choice it leaves
open. Lean proves it or makes the choice.

- **Sector expansion** (l.122, l.476). `main.tex` writes
  `Φ(X) = Σ_ab c_ab Tr(P_b X) P_a` "because our circuits are composed of haar random
  two qudits gates" (l.476). That reason also covers a single gate, where the
  expansion fails: for one gate on sites 1, 2 of four sites, `Φ(I ⊗ Y) = I ⊗ Y` for
  every operator `Y` on the two copies of sites 3 and 4, and `Y = |0000⟩⟨0000|` puts
  the output outside the span of the `P_a`. The brickwork circuit has the expansion
  because its first and last layers, the full matching, touch every site. Lean proves
  it that way (`openBrickworkMoment_sector_reduction`) and then uses it as the appendix
  does. Lemma 1 and Lemma 5 for one gate hold as stated; only this expansion needs the
  covering layers.
- **Eq. (5)** (l.128-131, l.504-507). `main.tex` asserts that the brickwork moment is
  positive semidefinite (l.128; l.504 only assumes it) and cites the literature for the
  restriction to `a = b` that follows. Lean proves both
  (`openBrickworkMoment_optimal_error_eq_diagonal`): the circuit factors as `C = W W*`
  (`openBrickworkMoment_mul_dual_self`), so no off-diagonal deviation exceeds the
  largest diagonal one, by weighted Cauchy–Schwarz
  (`abs_weighted_reverse_mul_div_sub_one_le_of_support`).
- **Pinned ends.** Lean's graph has a copy choice at every coordinate of every layer;
  choices at coordinates that a layer does not update are ignored. Copying a pinned end
  (`y_0 = 0` or `y_n = p`) retains nothing and forces the fresh bit to the pinned value
  (`openRetain`, `openFreshWeight`), so it adds no ancestor. `main.tex` (l.977-984,
  l.1036-1057) does not say how such copies enter `A_G`.
- **Data processing in Lemma 7** (l.1095-1100). Lemma 7 applies the χ² data processing
  inequality with reference `R_G π̂`, which vanishes off the padded strings. The paper
  proves that inequality only as Lemma 6 (l.1017-1024), which assumes `ν(x) ≠ 0` and
  `(Kν)(x) ≠ 0`, and Lemma 7 does not cite it. `chiSquared_dataProcessing` and
  `chiSquared_mixture` assume `ν x = 0 → μ x = 0` instead.

### Same argument in another form

The argument of `main.tex` works here, and Lean carries it out in another form.

- **Reversal in Lemmas 3 and 4** (l.723-826; the sums at l.829-833 are under Errors).
  Both proofs write the circuit as a half-word followed by its reversal and turn the
  reversal into a weighted transpose. `main.tex` does this with sector matrices, Lean
  with the channels themselves:

  | Step | `main.tex` | Lean |
  |---|---|---|
  | One layer | `Λ_odd` and `Λ_even` satisfy detailed balance (Lemma 3) | each layer equals its trace dual (`dual_prod_momentOp_of_disjoint`) |
  | Products | `π(v) Λ_uv = π(u) Λ^rev_vu` | the dual of a product is the reversed product (`openBrickworkMoment_dual`) |
  | Factorization | `Λ_odd² = Λ_odd` for even `L`, `Λ_even² = Λ_even` for odd `L`, so `Λ^(L) = Λ̃^rev Λ̃` | layers are idempotent, so `C = W W*` with `W*` the half-word `Λ̃` (`openBrickworkMoment_mul_dual_self`) |
  | Lemma 4 | `Λ^(L)_aa/π(a) = Σ_x (Λ̃_xa)²/π(x)` | the trace-dual law (`twoCopySectorKernel_dual`), then the same sum (`weighted_reverse_mul_diagonal_of_support`) |

  The trace-dual law turns "the layer equals its dual" into detailed balance, and Lean
  proves Lemma 3 this way (`twoCopySectorKernel_detailedBalance_of_disjoint`), not from
  single-gate detailed balance and commuting gates as l.731-750 does. The channel form
  was already in place for the generating-function proof, and it needs no case split
  on the parity of `L`. Lemmas 2 and 3 in physical coordinates are used only by tests;
  detailed balance enters the final theorem only in `y`-coordinates
  (`openSpinLayer_detailedBalance`), for stationarity.
- **Lemma 5** is applied to whole layers (`twoCopySectorKernel_openLayer_pinned`). The
  single-gate statement `twoCopySectorKernel_gate_pinned` is proved but not used.
- **`R_G`.** Lemma 7 (`chiSquared_graphKernel_le`) takes `R_G` to be the marginal on
  ancestor patterns `A_G → Bool`, not on zero-padded strings; the padding only turns a
  pattern back into an input. `graphOutput_congr` (a graph's output depends only on its
  input at the ancestors) gives `Λ̂_G = Λ̂_G R_G`.

### Conventions

- Order. Lean is Heisenberg with the first physical layer on the left, as in l.101 and
  l.141. The notation table (l.325) writes `U (·) U†`; for the palindrome `Φ^(L)` this
  changes nothing. The half-word is the trace dual of the local `(L+1)`-layer product.
- Sectors. `twoCopySector` is `E_a = P_a / 2^n`, a projector; `main.tex` calls `P_a` a
  projector although `P_a² = 2^n P_a` (l.438). The ratios of Eq. (4) are unchanged
  (`openBrickworkMoment_relative_error_eq_trace`).
- Coordinates. Lean pins `y_0 = 0` and `y_n = p` (`pinnedSpins`) and works in one
  parity at a time. The free coordinates `y_1, …, y_{n-1}` are indexed by
  `Fin (2m - 1)`: index `k` is `y_{k+1}`.

### Slips

Typos and local errors found in the comparison; Lean has no counterpart.

- l.322: `γ = q²/(q²+1)`; l.557 has the correct `q/(q²+1)`.
- l.811: "If `L` is even" should say odd.
- Proof of Lemma 5: l.931 should have `y'_i` and `(a'_i, a'_{i+1})`; l.942, l.955 and
  l.966 have `y_i` for `y'_i`; l.966 also has `(1,0)` for `(0,1)`; parentheses are
  unbalanced at l.945, l.947, l.969 and l.971.
- l.990: `π̂_{y_a}` should be `π̂`.
- l.979-999, l.1038, l.1056 and l.1089-1092: `Λ̂^(L)` should be the half-word `Λ̃`;
  `Λ̂^(L/2)` at l.1079 and l.1098-1099 is right only for even `L`.
- Hats are missing at l.1056 and l.1178.
- Proof of Lemma 7 (l.1103-1107): the point mass `R_G e_{y^(a)}` sits at `(z^(a), 0)`,
  not at `y^(a)`.
- Proof of Lemma 8 (l.1165): `θ^{|D|}` is undefined, and the step needs the flip of an
  arbitrary subset `D ⊆ A_G`; the sum runs over `{0,1}^{n-|A_G|}` while l.1043 uses
  `{0,1}^{n-1}`.
- l.685: `ν` stands for `μ`, and `Γ_{00,11}` is read in the row convention.
- l.735-750 (proof of Lemma 3): `∏_{i=0}^{n/2}` has one factor too many, and the chains
  start at the 0-based gate `(0,1)` but end at the 1-based `(n-1,n)`.
- l.693: the "two other states" include `u` itself.
- l.266: `ȳ^i` (defined at l.263) is written `y^{(i)}`, which clashes with `y^{(a)}`.
- l.512: "2 qubit gates" where the gates act on two qudits (l.518).
- l.788 (proof of Lemma 4): `(Λ^(2))_{k_1,k_2}` should be `(Λ^(2))_{k_2,k_1}`, as at
  l.789; l.770 uses `q` for the number of factors.
- l.1401 and l.1407 (Applications, new in `91d0003`): solving
  `(1 + c r^L)^{n/2} - 1 ≤ ε` gives `c r^L ≤ (1+ε)^{2/n} - 1`, not `(1+ε)^{n/2} - 1`.
  The next bound, `(2/n) ln(1+ε)`, is the one for `2/n`, so the depth that follows is
  unaffected.

## Module map

Start at `Paper/OpenChain.lean` and follow its imports. The folders depend on each other
in one direction:

```mermaid
flowchart LR
  Circuit --> Error
  Circuit --> Parity
  Probability --> Spin
  Spin --> Parity
  Parity --> Error
  Probability --> Error
  Error --> Paper
  Parity --> Paper
  Probability --> Paper
```

`Paper/`: the proof of `main.tex`

| Module | Content |
|---|---|
| [RandomGraph](../BrickworkDesign/Paper/RandomGraph.lean) | `graphKernel` (`Λ̂_G`), `graphAncestors` (`A_G`), Lemma 7, the subset step and both displays of Lemma 9 |
| [OpenChain](../BrickworkDesign/Paper/OpenChain.lean) | `openClass`, the graph decomposition of the pinned chain, nonnegativity of the deviation, the in-flow bound, the per-graph bound from joint convexity and Lemmas 7 and 8 (`openSpinLayers_chiSquared_le_sum_ancestors`), Lemma 9 (`openSpinLayers_chiSquared_le_of_graphs`), the final theorem |

`Circuit/`: circuits and two-copy sectors

| Module | Content |
|---|---|
| [Brickwork](../BrickworkDesign/Circuit/Brickwork.lean) | Periodic half-word and centered-error identities; uses `ringPairs` from LeanHaar and local channel products |
| [OpenBrickwork](../BrickworkDesign/Circuit/OpenBrickwork.lean) | Uses LeanHaar's `openLayer`; proves the local channel product's palindrome and trace dual |
| [TwoCopySectors](../BrickworkDesign/Circuit/TwoCopySectors.lean) | `twoCopySector`: traces, orthogonality, completeness |
| [SectorKernel](../BrickworkDesign/Circuit/SectorKernel.lean) | rank-one algebra for weighted orthogonal families |
| [SectorReduction](../BrickworkDesign/Circuit/SectorReduction.lean) | `twoCopySectorKernel`, full-input sector expansion, trace-dual formula |
| [HaarSectors](../BrickworkDesign/Circuit/HaarSectors.lean) | Haar column = parity law `π`; two-site Haar = `Γ` |
| [GateSectors](../BrickworkDesign/Circuit/GateSectors.lean) | Lemma 1 for any disjoint gates; sector matrices compose |
| [MatchingSectors](../BrickworkDesign/Circuit/MatchingSectors.lean) | Lemma 1 for full matchings; used only by tests |
| [CircuitStochastic](../BrickworkDesign/Circuit/CircuitStochastic.lean) | circuit kernels are real, nonnegative, column stochastic |
| [SectorDynamics](../BrickworkDesign/Circuit/SectorDynamics.lean) | parity preservation, stationarity, detailed balance (Lemmas 2, 3) |

`Error/`: CP error

| Module | Content |
|---|---|
| [HalfWord](../BrickworkDesign/Error/HalfWord.lean) | matrix form of Lemma 4: diagonal of `R K` is a column χ² |
| [SectorHalfWord](../BrickworkDesign/Error/SectorHalfWord.lean) | Lemma 4 for circuits; entrywise bound from χ² |
| [SectorCP](../BrickworkDesign/Error/SectorCP.lean) | entrywise sector bounds ⇔ the two CP inequalities |
| [OptimalError](../BrickworkDesign/Error/OptimalError.lean) | Eqs. (4) and (5) for general circuits and the periodic chain |
| [OpenSectors](../BrickworkDesign/Error/OpenSectors.lean) | the same results for the open chain |
| [DesignBound](../BrickworkDesign/Error/DesignBound.lean) | periodic main bound, conditional on the χ² bound |
| [OpenDesignBound](../BrickworkDesign/Error/OpenDesignBound.lean) | the generating-function proof of the open-chain bound, `openBrickworkMoment_cp_bound` |

`Parity/`: change of variables

| Module | Content |
|---|---|
| [OpenCoordinates](../BrickworkDesign/Parity/OpenCoordinates.lean) | `pinnedBits`, Lemma 5, half-word and Haar column in `y`-coordinates, χ² transfer |

`Spin/`: spin chains

| Module | Content |
|---|---|
| [SpinUpdate](../BrickworkDesign/Spin/SpinUpdate.lean) | `copyRefresh` is the Gibbs conditional of two edges |
| [OpenSpin](../BrickworkDesign/Spin/OpenSpin.lean) | `pinnedSpins`, `openSpinWeight`, `openSpinLayer`, detailed balance and stationarity, the flip bound of Lemma 8, the exact sampler of an open layer, and the mixing bound of the generating-function proof |
| [SpinWeight](../BrickworkDesign/Spin/SpinWeight.lean), [SpinStationary](../BrickworkDesign/Spin/SpinStationary.lean), [SpinSampling](../BrickworkDesign/Spin/SpinSampling.lean), [SpinMixing](../BrickworkDesign/Spin/SpinMixing.lean) | the periodic ring model (`copyChoiceWeight` lives in SpinSampling) |

`Probability/`: generic finite probability

| Module | Content |
|---|---|
| [ChiSquared](../BrickworkDesign/Probability/ChiSquared.lean) | `chiSquared`, data processing (Lemma 6), convexity |
| [InformationRetention](../BrickworkDesign/Probability/InformationRetention.lean) | Lemma 7 averaged over graphs (generating-function proof) |
| [BooleanMarginal](../BrickworkDesign/Probability/BooleanMarginal.lean) | Lemma 8: `1/π_S(z) ≤ (1+c)^{\|S\|}` |
| [RandomMap](../BrickworkDesign/Probability/RandomMap.lean) | χ² bound for a random map that depends on a sampled set (generating-function proof) |
| [FiniteProcess](../BrickworkDesign/Probability/FiniteProcess.lean) | sampled maps compose to kernel products; stationarity |
| [Thinning](../BrickworkDesign/Probability/Thinning.lean) | generating functions for independent retention (generating-function proof) |
| [Checkerboard](../BrickworkDesign/Probability/Checkerboard.lean) | `layerAncestors` and the first reverse layer |
| [CheckerboardPGF](../BrickworkDesign/Probability/CheckerboardPGF.lean) | Lemma 9 by generating functions: `E[(1+c)^{\|A_G\|}] ≤ (1 + c r^h)^m` |
| [PartialCopy](../BrickworkDesign/Probability/PartialCopy.lean) | `partialCopyStep`; output depends only on surviving ancestors |
| [PartialMixing](../BrickworkDesign/Probability/PartialMixing.lean) | normalized sample weights; χ² bound for an alternating copy/refresh process (generating-function proof) |
