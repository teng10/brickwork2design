# Blueprint

The definitions of the formalization and the chain of results behind the main
theorem. The [proof outline](ProofOutline.md) matches each step to `main.tex` and
lists the deviations from it; the [README](../README.md) fixes the conventions.

## Main theorem

`openBrickworkMoment_cp_bound` (OpenDesignBound): for `q ≥ 2`, `m ≥ 1` and every
`L`, the open brickwork circuit of `2L+1` layers of independent two-site Haar gates on
`n = 2m` qudits satisfies `(1 - ε) Φ_H ⪯_CP Φ ⪯_CP (1 + ε) Φ_H` with
`ε = (1 + c r^L)^n - 1`, `r = 2q/(q^2+1)`, `c = (q+1)^2/(q-1)^2`.

For the periodic chain, `brickworkMoment_cp_bound_of_halfWord_mixing` (DesignBound)
proves the same bound from the hypothesis that every half-word column has χ² at most
`(1 + c r^L)^m - 1`. Nothing proves that hypothesis yet.

## Definitions

From LeanHaar:

| Lean | Meaning |
|---|---|
| `vecActOn U` | `O ↦ U† O U` on vectorized operators (Heisenberg picture) |
| `haarProb d` | Haar probability measure on the `d × d` unitaries |
| `localGate q sites U` | a gate `U` placed on the given sites, identity elsewhere |
| `circuitMoment q k sites` | product of the gates' average `vecActOn`, first gate leftmost |
| `endVec`, `toEndMatrix` | vectorization of operators and their matrices |

Main definitions in this repository:

| Lean | Module | Manuscript |
|---|---|---|
| `openLayer`, `openBrickworkSchedule`, `openBrickworkMoment` | OpenBrickwork | open circuit, `Φ^(L)` at depth `2L+1` |
| `ringPairs`, `brickworkSchedule`, `brickworkMoment` | Brickwork | closed circuit with the wrap gate `(n, 1)` |
| `twoCopySector q a` | TwoCopySectors | `E_a = P_a / 2^n` |
| `twoCopySectorKernel q T` | SectorReduction | `Λ`, entries `Tr(E_a T(Π_b))` |
| `chiSquared μ ν` | ChiSquared | `∑ μ²/ν - 1` |
| `pinnedSpins`, `pinnedBits` | OpenSpin, OpenCoordinates | cumulative parities `y` and the inverse map `y ↦ a` |
| `spinEdgeWeight`, `copyRefresh` | SpinUpdate | edge weight `q ± 1`; the Lemma 5 update |
| `openSpinWeight`, `openSpinLayer` | OpenSpin | `π̂` before normalization; `Λ̂` for one layer |
| `partialCopyStep`, `layerAncestors`, `ancestors` | PartialCopy, Checkerboard, Ancestors | one layer of the graph `G`; the ancestor set `A_G` |
| `bipartiteSpinWeight`, `spinLayer` | SpinWeight, SpinStationary | periodic spin ring, not linked to the circuit |

## Dependency chain

Solid arrows are proved implications. The dotted arrow is the missing link of the
periodic chain.

```mermaid
flowchart TD
  PAL["openBrickworkMoment_mul_adjoint_self<br/>palindrome"]
  RED["openBrickworkMoment_sector_reduction<br/>full-input sector formula"]
  ENG["SectorHalfWord, SectorCP, OptimalError<br/>generic engines"]
  CP["openBrickworkMoment_cp_of_chiSquared<br/>CP bound from half-word χ²"]
  L1["twoCopySectorKernel_circuitMoment_disjoint<br/>Lemma 1"]
  L5["twoCopySectorKernel_gate_pinned<br/>Lemma 5"]
  PIN["chiSquared_openHalfWord_eq<br/>half-word in pinned coordinates"]
  PROB["generic probability modules<br/>Lemmas 6 to 9"]
  PM["chiSquared_partialCopyProcess_le"]
  SPIN["openSpinLayers_chiSquared_le<br/>pinned chain mixing"]
  HW["openHalfWord_chiSquared_le"]
  T["openBrickworkMoment_cp_bound"]
  PCP["brickworkMoment_cp_of_chiSquared"]
  PT["brickworkMoment_cp_bound_of_halfWord_mixing<br/>periodic, conditional"]
  RING["spinLayers_chiSquared_le<br/>periodic spin ring"]
  PAL --> CP
  RED --> CP
  ENG --> CP
  L1 --> L5
  L5 --> PIN
  PROB --> PM
  PM --> SPIN
  PIN --> HW
  SPIN --> HW
  CP --> T
  HW --> T
  ENG --> PCP
  PCP --> PT
  PM --> RING
  RING -.-> PT
```

The chain in words:

1. Writing `W(d)` for the moment at depth `d`, the odd-depth circuit is a
   palindrome, `W(2L+1) = W(L+1) W(L+1)†`, and its sector matrix acts on every input
   `X` through the coefficients `Tr(E_b X)`.
2. Lemma 1 gives the sector matrix of each layer as a product of the local `Γ`, and
   the Haar column is the parity law `π`.
3. The generic engines turn the palindrome and the full-input formula into
   Eqs. (5) and (6), Lemma 4 and the CP comparison: a uniform χ² bound on the
   columns of the chronological half-word `W(L+1)†` gives the CP bound.
4. In cumulative parities a gate updates one coordinate by copy or refresh
   (Lemma 5), so the half-word becomes the pinned spin chain and `π` becomes `π̂`.
5. The probability modules prove the χ² bound for the pinned chain with exponent
   `m` (Lemmas 6 to 9), and the main theorem weakens it to `n`.

For the periodic chain, steps 1 to 3 are proved and step 4 fails at the wrap gate;
see the proof outline and [BoundaryCorrection.md](BoundaryCorrection.md).
