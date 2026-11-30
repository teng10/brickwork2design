# Guide

A short map of the formalization: the final theorem, the definitions it rests on,
and where each file sits. Sites are numbered `0, …, 2m-1` (the manuscript uses
`1, …, n`, with `n = 2m`). Moments use LeanHaar's Heisenberg convention
`O ↦ U† O U`, with the first physical layer as the leftmost factor.

## Final theorem

[`openBrickworkMoment_cp_bound`](../BrickworkDesign/Error/OpenDesignBound.lean), for the open chain:

```lean
theorem openBrickworkMoment_cp_bound {q m : ℕ} (hq : 2 ≤ q) (hm : 0 < m) (L : ℕ) :
    let ε := (1 + ((q : ℝ) + 1) ^ 2 / ((q : ℝ) - 1) ^ 2 *
      (2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) ^ L) ^ (2 * m) - 1
    let C := (toEndMatrix (q ^ (2 * m)) 2).conj
      (endVec.symm.conj (openBrickworkMoment q 2 m (2 * L + 1)).toLinearMap)
    let H := (toEndMatrix (q ^ (2 * m)) 2).conj
      (endVec.symm.conj (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ (2 * m))).toLinearMap)
    MatrixMap.IsCompletelyPositive (C - ((1 - ε : ℝ) : ℂ) • H) ∧
      MatrixMap.IsCompletelyPositive (((1 + ε : ℝ) : ℂ) • H - C)
```

In words: `2L+1` layers of independent two-qudit Haar gates on `n = 2m` qudits
satisfy `(1-ε) Φ_H ⪯_CP Φ ⪯_CP (1+ε) Φ_H` with `ε = (1 + c r^L)^n - 1`,
`r = 2q/(q²+1)`, `c = (q+1)²/(q-1)²`. `C` and `H` are the two-copy moments of
the circuit and of global Haar, turned into maps on matrices.

Related results:

- `openHalfWord_chiSquared_le`: the half-word χ² bound with the sharper exponent `m`.
- `openBrickworkMoment_optimal_error_eq` and `openBrickworkMoment_optimal_error_eq_diagonal`: Eqs. (5) and (6).
- `brickworkMoment_cp_bound_of_halfWord_mixing`: the periodic chain, with the
  half-word χ² bound as a hypothesis.

## Definitions

| Lean | Manuscript | Meaning |
|---|---|---|
| `ringPairs m t` | layer pairs | gate `g` acts on sites `(2g + t%2, 2g + 1 + t%2)` mod `2m` |
| `openLayer m t` | `U_odd`, `U_even` (open chain) | the gates of layer `t`: all `m` pairs for even `t`, the first `m - 1` for odd `t` (no wrap pair) |
| `openBrickworkMoment q k m d` | `Φ^(L)`, `d = 2L+1` | product of the `d` layer moments `circuitMoment q k (openLayer m t)` |
| `brickworkMoment q k m d` | `Φ^(L)` (closed chain) | the same with the full periodic layers |
| `twoCopySector q a` | `E_a = P_a / 2^n` | `⊗_i (I + (-1)^{a_i} F) / 2` |
| `twoCopySectorKernel q T a b` | `Λ_ab` | `Tr(E_a T(Π_b))` with `Π_b = E_b / Tr E_b`; rows are outputs |
| `chiSquared μ ν` | `χ²(μ‖ν)` | `Σ_x μ(x)² / ν(x) - 1` |
| `pinnedSpins m p y` | `y_0, …, y_n` | `(0, y_1, …, y_{n-1}, p)` |
| `pinnedBits m p y` | `a` from `y` | `a_i = y_i ⊕ y_{i+1}`, the inverse change of variables |
| `openSpinWeight q m p y` | `π̂` (unnormalized) | `∏_j (q + 1 if y_j = y_{j+1}, else q - 1)` |
| `copyRefresh ρ l r b` | Lemma 5 law | `(1-ρ)/2 + ρ/2·[b = l] + ρ/2·[b = r]` |
| `openSpinLayer ρ m p phase` | one layer of `Λ̂` | coordinates `k` with `k` odd iff `phase` update by `copyRefresh ρ y_k y_{k+2}`; the rest stay |
| `copyChoiceWeight ρ` | law of the graph `G` | refresh `1 - ρ`, copy left `ρ/2`, copy right `ρ/2` |
| `partialCopyStep A retain parent g fresh x` | `Λ̂_G` given fresh bits | active `i`: copy `x (parent i)` if retained, else `fresh i`; others keep `x i` |
| `layerAncestors A retain parent g S` | one step of `A_G` | `(S \ A) ∪ parent(retained part of S ∩ A)` |
| `bipartiteSpinWeight`, `spinLayer`, `sampleSpinLayer` | periodic chain | the ring versions of `π̂`, `Λ̂` and the sampler |

LeanHaar supplies `circuitMoment`, `vecActOn`, `haarProb`, `endVec` and `toEndMatrix`.

## How the proof goes

1. The sector matrix of the circuit is a product of local `Γ`s (Lemma 1):
   `twoCopySectorKernel_circuitMoment_disjoint`.
2. CP error = largest half-word χ² (Eqs. (5), (6), Lemma 4):
   `openBrickworkMoment_cp_of_chiSquared`.
3. In cumulative parities the half-word is the pinned spin chain (Lemma 5):
   `twoCopySectorKernel_gate_pinned`, `chiSquared_openHalfWord_eq`.
4. The pinned chain mixes (Lemmas 6 to 9): `openSpinLayers_chiSquared_le`.
5. Assembly: `openHalfWord_chiSquared_le`, then `openBrickworkMoment_cp_bound`.

## Differences from main.tex

- Order. The Lean moment multiplies layers with the first physical layer on the
  left. The odd-depth circuit is a palindrome, so the theorem is the same in
  either order. The manuscript's half-word is `(openBrickworkMoment q 2 m (h+1)).adjoint`.
- Depth. Lean counts single layers: depth `2L+1` with rate `r^L`, as in the main
  text. The appendix's `Φ^(2L)` (with `4L+1` layers) is not stated in Lean.
- Exponent. The mixing bound is proved with exponent `m = n/2` and weakened to
  `n` only in the final theorem.
- Zero division. `chiSquared` uses `x / 0 = 0`; terms off the input parity are
  `0/0 = 0`. Eq. (5) maximizes only over pairs with a positive Haar entry, where
  the manuscript's ratio is defined.
- Wrap gate. The pinned coordinates are exact for the open chain only. On the
  closed chain the gate `(n, 1)` breaks them (`0000 → 1001` with probability
  `9/100` for `q = 2`, `n = 4`), which is why the periodic proof is conditional.
  [BoundaryCorrection.md](BoundaryCorrection.md) proposes a fix.
- Eq. (3), the test over pairs of PSD operators, is not formalized; the proof
  does not need it.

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
| [Brickwork](../BrickworkDesign/Circuit/Brickwork.lean) | `ringPairs`, `brickworkMoment`, palindrome `B(h+1) B(h+1)† = B(2h+1)` |
| [OpenBrickwork](../BrickworkDesign/Circuit/OpenBrickwork.lean) | `openLayer`, `openBrickworkMoment`, its palindrome and adjoint |
| [TwoCopySectors](../BrickworkDesign/Circuit/TwoCopySectors.lean) | `twoCopySector`: traces, orthogonality, completeness |
| [SectorKernel](../BrickworkDesign/Circuit/SectorKernel.lean) | rank-one algebra for weighted orthogonal families |
| [SectorReduction](../BrickworkDesign/Circuit/SectorReduction.lean) | `twoCopySectorKernel`, full-input sector expansion, adjoint formula |
| [HaarSectors](../BrickworkDesign/Circuit/HaarSectors.lean) | Haar column = parity law `π`; two-site Haar = `Γ` |
| [GateSectors](../BrickworkDesign/Circuit/GateSectors.lean) | Lemma 1 for any disjoint gates; sector matrices compose |
| [MatchingSectors](../BrickworkDesign/Circuit/MatchingSectors.lean) | Lemma 1 for full matchings (periodic chain) |
| [CircuitStochastic](../BrickworkDesign/Circuit/CircuitStochastic.lean) | circuit kernels are real, nonnegative, column stochastic |
| [SectorDynamics](../BrickworkDesign/Circuit/SectorDynamics.lean) | parity preservation, stationarity, detailed balance (Lemmas 2, 3) |

`Error/`: CP error and the main theorems

| Module | Content |
|---|---|
| [HalfWord](../BrickworkDesign/Error/HalfWord.lean) | matrix form of Lemma 4: diagonal of `R K` is a column χ² |
| [SectorHalfWord](../BrickworkDesign/Error/SectorHalfWord.lean) | Lemma 4 for circuits; entrywise bound from χ² |
| [SectorCP](../BrickworkDesign/Error/SectorCP.lean) | entrywise sector bounds ⇔ the two CP inequalities |
| [OptimalError](../BrickworkDesign/Error/OptimalError.lean) | Eqs. (5) and (6) for general circuits and the periodic chain |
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
