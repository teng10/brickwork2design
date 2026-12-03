# Guide

A short map of the formalization: the final theorem, the definitions it rests on,
and where each file sits. Sites are numbered `0, …, 2m-1` (the manuscript uses
`1, …, n`, with `n = 2m`). Moments use LeanHaar's Heisenberg convention
`O ↦ U† O U`, with the first physical layer as the leftmost factor.
[MinimalBlueprint.pdf](MinimalBlueprint.pdf) gives the whole proof in two pages.

## Final theorem

[`openBrickworkMoment_cp_bound`](../BrickworkDesign/Error/OpenDesignBound.lean), for the open chain:

```lean
theorem openBrickworkMoment_cp_bound {q m : ℕ} (hq : 2 ≤ q) (hm : 0 < m) (L : ℕ) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp 2 ((haarProb (q ^ 2)).map (localGate q block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth =>
        (List.ofFn fun g => Φ (openLayer m t g)).prod).prod
    let ε := (1 + ((q : ℝ) + 1) ^ 2 / ((q : ℝ) - 1) ^ 2 *
      (2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) ^ L) ^ m - 1
    let C := circuit (2 * L + 1)
    let H := momentOp 2 (haarProb (q ^ (2 * m)))
    MatrixMap.IsCompletelyPositive (C - ((1 - ε : ℝ) : ℂ) • H) ∧
      MatrixMap.IsCompletelyPositive (((1 + ε : ℝ) : ℂ) • H - C)
```

This is the main-text Theorem of `main.tex` (l.143-152), with the relative error
of l.104-109; the appendix Theorem (l.340-358) states the weaker exponent `n`. In
words: `2L+1` layers of independent two-qudit Haar gates on `n = 2m` qudits satisfy
`(1-ε) Φ_H ⪯_CP Φ ⪯_CP (1+ε) Φ_H` with `ε = (1 + c r^L)^(n/2) - 1`,
`r = 2q/(q²+1)`, `c = (q+1)²/(q-1)²`. `C` and `H` are the two-copy moments of the circuit and of global Haar, as Physlib
`MatrixMap`s on matrices. The definitions to check are `ringPairs`, `openLayer`,
LeanHaar's `momentOp`, `localGate` and `haarProb`, and
Physlib's `MatrixMap.IsCompletelyPositive`.

[`openHalfWord_chiSquared_le`](../BrickworkDesign/Error/OpenDesignBound.lean) is the
half-word estimate behind it, with the same exponent `m = n/2`:

```lean
theorem openHalfWord_chiSquared_le {q m : ℕ} (hq : 2 ≤ q) (hm : 0 < m) (L : ℕ)
    (a : Fin (2 * m) → Bool) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp 2 ((haarProb (q ^ 2)).map (localGate q block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth =>
        (List.ofFn fun g => Φ (openLayer m t g)).prod).prod
    chiSquared
      (fun x => (twoCopySectorKernel q (circuit (L + 1)).dual x a).re)
      (fun x => (twoCopySectorKernel q (momentOp 2 (haarProb (q ^ (2 * m)))) x a).re) ≤
        (1 + ((q : ℝ) + 1) ^ 2 / ((q : ℝ) - 1) ^ 2 *
          (2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) ^ L) ^ m - 1
```

`.dual` is Physlib's trace dual `MatrixMap.dual`. In the palindrome
`B(2L+1) = B(L+1) B(L+1).dual` it is the moment of the last `L+1` layers, and its
sector columns evolve an input sector forward in physical time. Each column is
compared in χ² with the Haar column, in both parity sectors.

Related results:

- `openBrickworkMoment_optimal_error_eq` and
  `openBrickworkMoment_optimal_error_eq_diagonal`: Eqs. (4) and (5).
- `brickworkMoment_cp_bound_of_halfWord_mixing`: the periodic chain, with the
  half-word χ² bound as a hypothesis.

## Definitions

Line numbers refer to `main.tex` at commit `ad694a9` of the Brickwork2design TeX
repository.

| Lean | `main.tex` | Meaning |
|---|---|---|
| `ringPairs m t` | `U_odd`, `U_even`: l.133-137; pairs `(2j-1, 2j)`, `(2j, 2j+1)`, `(n, 1)`: l.653-661 | gate `g` of layer `t` acts on sites `(2g + t%2, 2g + 1 + t%2)` mod `2m` |
| `openLayer m t` | open chain, last even gate `(n-2, n-1)`: l.136 | the gates of layer `t`: all `m` pairs for even `t`, the first `m - 1` for odd `t` |
| Local open-layer channel product | `Φ^(L) = (Φ_odd ∘ Φ_even)^L ∘ Φ_odd`: l.139; moment channel: l.98-100 | product of the `d` layer moments, `d = 2L+1`; layer `t` is the product of the gate moments `Φ (openLayer m t g)` |
| Local periodic-layer channel product | the same, periodic layers: l.139, l.658-661 | the same with the full periodic layers |
| `twoCopySector q a` | `P_a`: l.120, l.419; notation table l.330 | `E_a = P_a / 2^n = ⊗_i ((I + (-1)^{a_i} F) / 2)` |
| `twoCopySectorKernel q T a b` | `Λ`: l.170; `Φ(Π_a) = Σ_b Λ_ba Π_b`: l.582 (Lemma 1, l.470) | `Tr(E_a T(Π_b))` with `Π_b = E_b / Tr E_b`; rows are outputs |
| `chiSquared μ ν` | `χ²(Λ e_a ‖ π)`: l.193; notation table l.335 | `Σ_x μ(x)² / ν(x) - 1` |
| `pinnedSpins m p y` | `y_0 = 0`, `y_i = a_1 + … + a_i mod 2`: l.200-202, l.777-780 | `(0, y_1, …, y_{n-1}, p)` |
| `pinnedBits m p y` | the bijection `a ↔ y^(a)`: l.205, l.782 | `a_i = y_i ⊕ y_{i+1}`, the inverse change of variables |
| `openSpinWeight q m p y` | `π̂(y) = π(a)`: l.207, l.788; `π`: l.172-177, l.500 | `∏_j (q + 1 if y_j = y_{j+1}, else q - 1)`, unnormalized |
| `copyRefresh ρ l r b` | Lemma 5: l.791-804 (sketch l.209-218) | `(1-ρ)/2 + ρ/2·[b = l] + ρ/2·[b = r]` |
| `openSpinLayer ρ m p phase` | `Λ̂_{y_a, y_b} = Λ_ab`: l.206, l.787, for one layer | coordinates `k` with `k` odd iff `phase` update by `copyRefresh ρ y_k y_{k+2}`; the rest stay |
| `copyChoiceWeight ρ` | `p(G)`: l.219-223, l.868-872 | refresh `1 - ρ`, copy left `ρ/2`, copy right `ρ/2` |
| `partialCopyStep A retain parent g fresh x` | `Λ̂_G` given the fresh bits: l.222-224, l.871-873 | active `i`: copy `x (parent i)` if retained, else `fresh i`; others keep `x i` |
| `layerAncestors A retain parent g S` | ancestors `A_G`: l.240, l.927 | one layer of `A_G`: `(S \ A) ∪ parent(retained part of S ∩ A)` |
| `bipartiteSpinWeight`, `spinLayer`, `sampleSpinLayer` | the same objects for the periodic chain; compare the closed-chain section, l.1175-1184 | ring versions of `π̂`, `Λ̂` and the sampler |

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

## How the proof goes

1. The sector matrix of the circuit is a product of local `Γ`s (Lemma 1):
   `twoCopySectorKernel_prod_momentOp_disjoint`.
2. CP error = largest half-word χ² (Eqs. (4), (5), Lemma 4):
   `openBrickworkMoment_cp_of_chiSquared`.
3. In cumulative parities the half-word is the pinned spin chain (Lemma 5):
   `twoCopySectorKernel_gate_pinned`, `chiSquared_openHalfWord_eq`.
4. The pinned chain mixes (Lemmas 6 to 9): `openSpinLayers_chiSquared_le`.
5. Assembly: `openHalfWord_chiSquared_le`, then `openBrickworkMoment_cp_bound`.

Results of `main.tex` (commit `ad694a9`) and their Lean statements:

| `main.tex` | Lean | Note |
|---|---|---|
| Theorem, l.143-152 | `openBrickworkMoment_cp_bound` | same exponent `n/2` |
| appendix Theorem, l.340-358 | `openBrickworkMoment_cp_bound`; `brickworkMoment_cp_bound_of_halfWord_mixing` | Lean's exponent `n/2` is stronger than the appendix's `n`; the periodic chain assumes the half-word χ² bound |
| Eq. (4), l.122-124 | `openBrickworkMoment_optimal_error_eq`, `openBrickworkMoment_optimal_error_isLeast` | pairs with a positive Haar entry |
| Eq. (5), l.127-129 | `openBrickworkMoment_optimal_error_eq_diagonal` | proved from the half-word factorization |
| Lemma 1, l.470-503 | `twoCopySectorKernel_haar_two_sites`, `twoCopySectorKernel_prod_momentOp_disjoint`, `twoCopySectorKernel_prod_momentOp_eq_zero_of_parity_ne` | `Γ`, products over disjoint gates, parity |
| Lemma 2, l.618-623 | `twoCopySectorKernel_prod_momentOp_mul_haarMoment`; detailed balance: `twoCopySectorKernel_detailedBalance_of_disjoint` | not used by the final theorem |
| Lemma 3, l.677-683 | `twoCopySectorKernel_detailedBalance_of_disjoint` | not used by the final theorem |
| Lemma 4, l.712-718 | `openBrickworkMoment_diagonal_eq_chiSquared` | every odd depth |
| Lemma 5, l.791-804 | `twoCopySectorKernel_gate_pinned`, `chiSquared_openHalfWord_eq` | |
| Lemma 6, l.906-913 | `chiSquared_dataProcessing` | support condition instead of nonzero entries |
| Lemma 7, l.964-970 | `chiSquared_random_reconstruction_le` | averaged over graphs |
| Lemma 8, l.995-1001 | `inv_boolean_marginal_le`, `openSpinWeight_flip_le` | |
| Lemma 9, l.1045-1050 | `checkerboard_ancestors_pgf_le` | exponent `m = n/2` |
| l.1103-1172 | `openSpinLayers_chiSquared_le`, `openHalfWord_chiSquared_le` | the appendix concludes exponent `n` (l.1169) |

## Differences from main.tex

Checked against `main.tex` at `ad694a9` on 2026-12-02.

Statement:

- Exponent. `openBrickworkMoment_cp_bound` has the exponent `n/2` of the main-text
  Theorem (l.146). The appendix Theorem (l.351), Lemma 9 (l.1048) and l.1169 state
  the weaker exponent `n`.
- Depth and odd `L`. Lean proves the bound at depth `2L+1` for every `L`. The
  appendix proves it only through Lemma 4 for `Λ^(2L)` (`4L+1` layers, l.712-718,
  l.1116), with rate `r^L`; the odd case that the main text defers (l.187) does not
  appear. For `4L+1` layers Lean gives `r^(2L)`. The appendix counts one odd plus
  one even layer as a layer (l.663-674), so "L layers" in l.342 means `2L+1`.
- Boundary. The appendix Theorem names no boundary and its even layer contains the
  wrap gate `(n, 1)` (l.658-661), but its proof uses Lemma 5, which fails there.
  Lean proves the bound only for the open chain; the periodic
  `brickworkMoment_cp_bound_of_halfWord_mixing` assumes the half-word χ² bound.
- Zero division. Eq. (4) (l.122-124) maximizes over all `a, b`, including the
  `0/0` pairs of opposite parity. `openBrickworkMoment_optimal_error_eq` keeps the
  pairs with a positive Haar entry and shows the maximum is the least admissible
  CP error. `chiSquared` uses `x / 0 = 0`.
- Eq. (3) (l.111-116), the test over pairs of PSD operators, is not formalized; the
  proof does not need it.

Proof:

- Sector reduction. `main.tex` reduces to the sector basis because the gates are
  local (l.120, l.416; the citation at l.453 is still a TODO). Locality alone is
  not enough: an untouched site breaks the expansion. Lean proves
  `openBrickworkMoment_sector_reduction` from the first and last layers being full
  matchings.
- Diagonal reduction and Lemma 4. `main.tex` restricts Eq. (4) to `a = b` because
  the moment is positive semidefinite (l.126) and proves Lemma 4 by detailed
  balance (l.737-750). Lean uses the factorization `openBrickworkMoment_mul_dual_self`,
  the trace-dual law `twoCopySectorKernel_dual` and weighted Cauchy–Schwarz, for
  every `L`. Lemmas 2 and 3 are proved but the final theorem does not use them.
- Lemma 7 is proved by data processing from a point mass on the ancestor marginal,
  without the zero-padded `R_G`, and only averaged over graphs.
- Lemma 9 is proved one reverse layer at a time with generating functions:
  `E[(1+c)^|A_G|] ≤ (1 + c r^h)^m` for `h+1` layers. It does not use the subset
  count of l.1060-1069, which `main.tex` marks as unjustified (l.1078-1099). This
  is where the exponent `m = n/2` comes from.
- Pinned ends. Lean samples each coordinate's copy choice and fresh bit together.
  Copying a pinned end (`y_0 = 0` or `y_n = p`) adds no ancestor. `main.tex`
  (l.866-873, l.927) does not say how such copies enter `A_G`.
- Support conditions. Lemma 6 (`chiSquared_dataProcessing`) and the convexity step
  (`chiSquared_mixture`, l.892-902) assume `ν x = 0 → μ x = 0` instead of the
  nonzero entries of l.912; `main.tex` divides by `π̂_G`, which can vanish.

Conventions:

- Order. Lean is Heisenberg with the first physical layer on the left, as in l.99
  and l.139. The notation table (l.323) and l.371 still write `U (·) U†`; for the
  palindrome `Φ^(L)` this changes nothing. The half-word is the trace dual of the local `(h+1)`-layer product; for even `h` it is the palindrome that
  `main.tex` uses.
- Sectors. `twoCopySector` is `E_a = P_a / 2^n`, a projector; `main.tex` calls
  `P_a` a projector although `P_a² = 2^n P_a` (l.430). The ratios of Eq. (4) are
  unchanged (`openBrickworkMoment_relative_error_eq_trace`).
- Reference law. `main.tex` normalizes `π` within each parity (l.172-177), so it
  sums to 2, and `Σ_x π(x) = 1` (l.759) and the centered χ² (l.193, l.765) hold
  only for `x` of the parity of `a`. Lean compares with the Haar column, which is
  `π` on that parity and `0` elsewhere.
- Coordinates. `main.tex` uses `y_1, …, y_n` with `y_n` the total parity
  (l.200-205). Lean pins `y_0 = 0` and `y_n = p` (`pinnedSpins`) and works in one
  parity at a time.
- Wrap gate. The pinned coordinates are exact for the open chain only. On the
  closed chain the gate `(n, 1)` breaks them (`0000 → 1001` with probability
  `9/100` for `q = 2`, `n = 4`), which is why the periodic proof is conditional.
  [BoundaryCorrection.md](BoundaryCorrection.md) proposes a fix. The new
  closed-chain section of `main.tex` (l.1175-1184) starts the same idea,
  `h_i = h_0 ⊕ y_i`, and stops at the gate `(n, 1)`. Lean's ring model
  (`spinLayers_chiSquared_le`) is not connected to the periodic circuit channel.

Slips in `main.tex` found in the comparison (no Lean counterpart):

- l.320: `γ = q²/(q²+1)`; l.158 has the correct `q/(q²+1)`.
- l.884, l.1119: `e_x` should be `e_a`.
- l.1113, l.1151-1152, l.1161-1162: `=` should be `≤`.
- l.639: `ν` stands for `μ`, and `Γ_{00,11}` is read in the row convention.
- l.689-704 (proof of Lemma 3): the index ranges are off by one.
- l.734-747: `w_{2L}` is declared but not used.
- l.820, l.831, l.844: `y_i` should be `y'_i`; l.855: the second case should be
  `(0,1)`; l.879: `π̂_{y_a}` should be `π̂`.
- l.236-237, l.945, l.1039: missing hats.
- l.1026: `θ^{|D|}` is undefined, and the sum runs over `{0,1}^{n-|A_G|}` while
  l.932 uses `{0,1}^{n-1}`.
- l.369, l.466: "qubits" where the rest of the paper uses qudits.
- l.645: the "two other states" include `u` itself.
- l.261, l.264: `ȳ^i` is written `y^{(i)}`, which clashes with `y^{(a)}`.

## Module map

Start at `Error/OpenDesignBound.lean` and follow its imports. The folders depend
on each other in one direction:

```mermaid
flowchart LR
  Circuit --> Error
  Circuit --> Parity
  Probability --> Spin
  Spin --> Parity
  Parity --> Error
  Probability --> Error
```

`Circuit/`: circuits and two-copy sectors

| Module | Content |
|---|---|
| [Brickwork](../BrickworkDesign/Circuit/Brickwork.lean) | Periodic half-word and centered-error identities; uses `ringPairs` from LeanHaar and local channel products |
| [OpenBrickwork](../BrickworkDesign/Circuit/OpenBrickwork.lean) | Uses LeanHaar’s `openLayer`; proves the local channel product’s palindrome and trace dual |
| [TwoCopySectors](../BrickworkDesign/Circuit/TwoCopySectors.lean) | `twoCopySector`: traces, orthogonality, completeness |
| [SectorKernel](../BrickworkDesign/Circuit/SectorKernel.lean) | rank-one algebra for weighted orthogonal families |
| [SectorReduction](../BrickworkDesign/Circuit/SectorReduction.lean) | `twoCopySectorKernel`, full-input sector expansion, trace-dual formula |
| [HaarSectors](../BrickworkDesign/Circuit/HaarSectors.lean) | Haar column = parity law `π`; two-site Haar = `Γ` |
| [GateSectors](../BrickworkDesign/Circuit/GateSectors.lean) | Lemma 1 for any disjoint gates; sector matrices compose |
| [MatchingSectors](../BrickworkDesign/Circuit/MatchingSectors.lean) | Lemma 1 for full matchings; used only by tests |
| [CircuitStochastic](../BrickworkDesign/Circuit/CircuitStochastic.lean) | circuit kernels are real, nonnegative, column stochastic |
| [SectorDynamics](../BrickworkDesign/Circuit/SectorDynamics.lean) | parity preservation, stationarity, detailed balance (Lemmas 2, 3) |

`Error/`: CP error and the main theorems

| Module | Content |
|---|---|
| [HalfWord](../BrickworkDesign/Error/HalfWord.lean) | matrix form of Lemma 4: diagonal of `R K` is a column χ² |
| [SectorHalfWord](../BrickworkDesign/Error/SectorHalfWord.lean) | Lemma 4 for circuits; entrywise bound from χ² |
| [SectorCP](../BrickworkDesign/Error/SectorCP.lean) | entrywise sector bounds ⇔ the two CP inequalities |
| [OptimalError](../BrickworkDesign/Error/OptimalError.lean) | Eqs. (4) and (5) for general circuits and the periodic chain |
| [OpenSectors](../BrickworkDesign/Error/OpenSectors.lean) | the same results for the open chain |
| [DesignBound](../BrickworkDesign/Error/DesignBound.lean) | periodic main bound, conditional on the χ² bound |
| [OpenDesignBound](../BrickworkDesign/Error/OpenDesignBound.lean) | the final theorem |

`Parity/`: change of variables

| Module | Content |
|---|---|
| [OpenCoordinates](../BrickworkDesign/Parity/OpenCoordinates.lean) | `pinnedBits`, Lemma 5, half-word and Haar column in `y`-coordinates, χ² transfer |

`Spin/`: spin chains

| Module | Content |
|---|---|
| [SpinUpdate](../BrickworkDesign/Spin/SpinUpdate.lean) | `copyRefresh` is the Gibbs conditional of two edges |
| [OpenSpin](../BrickworkDesign/Spin/OpenSpin.lean) | `pinnedSpins`, `openSpinWeight`, `openSpinLayer`, mixing bound |
| [SpinWeight](../BrickworkDesign/Spin/SpinWeight.lean), [SpinStationary](../BrickworkDesign/Spin/SpinStationary.lean), [SpinSampling](../BrickworkDesign/Spin/SpinSampling.lean), [SpinMixing](../BrickworkDesign/Spin/SpinMixing.lean) | the periodic ring model (`copyChoiceWeight` lives in SpinSampling) |

`Probability/`: generic finite probability

| Module | Content |
|---|---|
| [ChiSquared](../BrickworkDesign/Probability/ChiSquared.lean) | `chiSquared`, data processing (Lemma 6), convexity |
| [InformationRetention](../BrickworkDesign/Probability/InformationRetention.lean) | Lemma 7 averaged over graphs |
| [BooleanMarginal](../BrickworkDesign/Probability/BooleanMarginal.lean) | Lemma 8: `1/π_S(z) ≤ (1+c)^{\|S\|}` |
| [RandomMap](../BrickworkDesign/Probability/RandomMap.lean) | χ² bound for a random map that depends on a sampled set |
| [FiniteProcess](../BrickworkDesign/Probability/FiniteProcess.lean) | sampled maps compose to kernel products; stationarity |
| [Thinning](../BrickworkDesign/Probability/Thinning.lean) | generating functions for independent retention |
| [Checkerboard](../BrickworkDesign/Probability/Checkerboard.lean) | `layerAncestors` and the first reverse layer |
| [CheckerboardPGF](../BrickworkDesign/Probability/CheckerboardPGF.lean) | Lemma 9: `E[(1+c)^{\|A_G\|}] ≤ (1 + c r^h)^m` |
| [PartialCopy](../BrickworkDesign/Probability/PartialCopy.lean) | `partialCopyStep`; output depends only on surviving ancestors |
| [PartialMixing](../BrickworkDesign/Probability/PartialMixing.lean) | χ² bound for an alternating copy/refresh process |
