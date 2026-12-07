# Brickwork approximate 2-designs

A Lean 4 formalization of the open-chain brickwork relative 2-design theorem.
On `n = 2m` qudits with `m > 0` and local dimension `q ≥ 2`, an open-chain circuit
of `2L+1` layers of independent two-qudit Haar gates satisfies

```
(1 - ε) Φ_Haar ⪯_CP Φ ⪯_CP (1 + ε) Φ_Haar,   ε ≤ (1 + c r^L)^(n/2) - 1,
r = 2q / (q^2 + 1),   c = (q + 1)^2 / (q - 1)^2.
```

The mathematical source is the manuscript `main.tex` of the Brickwork2design TeX
project. [guidefromuser.md](guidefromuser.md) asks for a formalization faithful
to it: no new structures, hypotheses or restrictions without consulting the user.

## Status

The manuscript's theorem is proved for the open chain, with no extra hypotheses
and only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`), in two
ways:

- `openBrickworkMoment_optimal_error_le` in [Paper/OpenChain](BrickworkDesign/Paper/OpenChain.lean)
  follows the proof of `main.tex` step by step: Eq. (5), Lemma 4, the
  cumulative-parity coordinates and Lemma 5, the random graph with fresh bits and
  joint convexity, Lemmas 7 and 8 for each graph, and Lemma 9 by counting subsets of
  ancestors. It bounds the optimal relative error.
- `openBrickworkMoment_cp_bound` in [OpenDesignBound](BrickworkDesign/Error/OpenDesignBound.lean)
  states the CP sandwich at the bound and proves Lemma 9 with a generating function
  for the ancestor process instead.

Both use Lemma 1 for any family of disjoint two-site gates
([GateSectors](BrickworkDesign/Circuit/GateSectors.lean)), the sector reduction and
the CP comparison ([OpenSectors](BrickworkDesign/Error/OpenSectors.lean)), and Lemma 5
([OpenCoordinates](BrickworkDesign/Parity/OpenCoordinates.lean)). The
[Guide](docs/Guide.md) maps each step to `main.tex` and lists where the manuscript
needs corrections.

The exponent is `n/2`, as in the main-text theorem of `main.tex`; the appendix's
Lemma 9 and final bound (l.1309) state the weaker exponent `n`.

For the periodic chain, `brickworkMoment_cp_bound_of_halfWord_mixing` in
[DesignBound](BrickworkDesign/Error/DesignBound.lean) still assumes the half-word χ²
bound. The manuscript's pinned coordinates fail at the wrap gate `(n, 1)`, and
the abstract ring theorem `spinLayers_chiSquared_le` reaches only the even
parity sector ([BoundaryCorrection](docs/BoundaryCorrection.md)).

## Conventions

- Moments are Physlib `MatrixMap`s and follow LeanHaar's Heisenberg convention
  `O ↦ U† O U`. A gate on sites `block` has moment
  `momentOp k ((haarProb (q ^ 2)).map (localGate q block))`, and a layer is the
  product of its gate moments. The circuit channel is bound locally as the product
  of the layer moments, with the first physical layer on the left. Odd-depth palindromes
  equal their own trace dual, so the main theorem does not depend on this choice.
- The chronological half-word is the trace dual (`MatrixMap.dual`) of the local
  `(L + 1)`-layer product: its sector columns evolve an input sector forward in
  physical time.
- Bitstrings are `Fin n → Bool`, with `true` for the factor `I - F`.
  `twoCopySectorKernel q T a b = Tr(E_a T(Π_b))`: rows are outputs, columns inputs.
- Depth counts single matching layers. The manuscript's `U^(L)` has `2L+1`.

## Build

`lakefile.toml` pins LeanHaar to commit `832bd03` of
[teng10/Lean-Haar](https://github.com/teng10/Lean-Haar), on its `main` branch;
Lake fetches it with the other dependencies. In this directory:

```bash
lake exe cache get
lake build
lake test
```

The toolchain is Lean and Mathlib `v4.35.0`. Physlib comes through LeanHaar.
To move to a newer LeanHaar, change `rev` in `lakefile.toml` and run
`lake update LeanHaar`.

## Layout

| Folder | Modules |
|---|---|
| `Paper/` (the proof of `main.tex`) | `RandomGraph`, `OpenChain` |
| `Circuit/` (circuit and sectors) | `Brickwork`, `OpenBrickwork`, `TwoCopySectors`, `SectorKernel`, `SectorReduction`, `HaarSectors`, `MatchingSectors`, `GateSectors`, `SectorDynamics`, `CircuitStochastic` |
| `Error/` (error and CP order) | `HalfWord`, `SectorHalfWord`, `SectorCP`, `OptimalError`, `OpenSectors`, `DesignBound`, `OpenDesignBound` |
| `Parity/` (cumulative parities) | `OpenCoordinates` |
| `Probability/` | `ChiSquared`, `RandomMap`, `FiniteProcess`, `InformationRetention`, `BooleanMarginal`, `Thinning`, `PartialCopy`, `Checkerboard`, `CheckerboardPGF`, `PartialMixing` |
| `Spin/` (spin model) | `SpinUpdate`, `SpinWeight`, `SpinStationary`, `SpinSampling`, `SpinMixing`, `OpenSpin` |

Tests in `test/BrickworkDesignTest` check numeric anchors computed from the
manuscript (for example `9/100`, `9/136`, `25/9`, `64/225`) and guard the axioms
of the public endpoints.

## Documentation

- [Guide](docs/Guide.md): the final theorem, its proof step by step against
  `main.tex`, the definitions, the differences from `main.tex` and a map of the
  folders.
- [Blueprint](blueprint/src/content.tex) ([PDF](blueprint/print/print.pdf)): the proof of
  `openBrickworkMoment_optimal_error_le` along `main.tex`, one node per definition or
  result, each linked to its Lean names, with a dependency graph in the web version.
  Build it with [leanblueprint](https://github.com/PatrickMassot/leanblueprint):
  `leanblueprint web` writes `blueprint/web/index.html` and `leanblueprint pdf` the PDF.
- [Minimal blueprint](docs/MinimalBlueprint.tex) ([PDF](docs/MinimalBlueprint.pdf)):
  the generating-function proof in two pages, each step with its Lean names.
- [BoundaryCorrection](docs/BoundaryCorrection.md): the open proposal for
  finishing the periodic chain.

## Contributors

Developed by [Yanting Teng](https://github.com/teng10), with contributions from
**[Claude (Anthropic)](https://github.com/claude)** and
**[Codex (OpenAI)](https://github.com/codex)**. Both AI assistants contributed to
Lean proof development, code review, and documentation.
