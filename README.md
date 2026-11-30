# Brickwork approximate 2-designs

A Lean 4 formalization of the brickwork relative 2-design theorem. On `n = 2m`
qudits of local dimension `q`, a brickwork circuit of `2L+1` layers of independent
two-qudit Haar gates satisfies

```
(1 - ε) Φ_Haar ⪯_CP Φ ⪯_CP (1 + ε) Φ_Haar,   ε ≤ (1 + c r^L)^n - 1,
r = 2q / (q^2 + 1),   c = (q + 1)^2 / (q - 1)^2.
```

The mathematical source is the manuscript `main.tex` of the Brickwork2design TeX
project. [guidefromuser.md](guidefromuser.md) asks for a formalization faithful
to it: no new structures, hypotheses or restrictions without consulting the user.

## Status

The manuscript's theorem is proved for the open chain, with no extra hypotheses
and only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`):
`openBrickworkMoment_cp_bound` in [OpenDesignBound](BrickworkDesign/Error/OpenDesignBound.lean).
The proof follows the manuscript:

- Lemma 1 for any family of disjoint two-site gates, covering or not
  ([GateSectors](BrickworkDesign/Circuit/GateSectors.lean)), the Haar parity law `π`,
  parity preservation, stationarity and detailed balance;
- Eqs. (5) and (6), the half-word χ² identity (Lemma 4) and the CP comparison,
  for both chains, through one shared proof
  ([OpenSectors](BrickworkDesign/Error/OpenSectors.lean) for the open chain);
- the cumulative-parity coordinates and Lemma 5 (`twoCopySectorKernel_gate_pinned`
  in [OpenCoordinates](BrickworkDesign/Parity/OpenCoordinates.lean));
- Lemmas 6 to 9 for the pinned chain `y_0 = 0, y_n = p`
  (`openSpinLayers_chiSquared_le` in [OpenSpin](BrickworkDesign/Spin/OpenSpin.lean)).

The bound comes with the natural exponent `m = n/2` (`openHalfWord_chiSquared_le`)
and is then weakened to the manuscript's exponent `n`.

For the periodic chain, `brickworkMoment_cp_bound_of_halfWord_mixing` in
[DesignBound](BrickworkDesign/Error/DesignBound.lean) still assumes the half-word χ²
bound. The manuscript's pinned coordinates fail at the wrap gate `(n, 1)`, and
the abstract ring theorem `spinLayers_chiSquared_le` reaches only the even
parity sector ([BoundaryCorrection](docs/BoundaryCorrection.md)).

## Conventions

- Moments follow LeanHaar's Heisenberg convention `O ↦ U† O U`.
  `brickworkMoment q k m d` is the product of the `d` layer moments with the first
  physical layer on the left. Odd-depth palindromes are self-adjoint, so the main
  theorem does not depend on this choice.
- The chronological half-word is `(brickworkMoment q 2 m (L + 1)).adjoint`: its
  sector columns evolve an input sector forward in physical time.
- Bitstrings are `Fin n → Bool`, with `true` for the factor `I - F`.
  `twoCopySectorKernel q T a b = Tr(E_a T(Π_b))`: rows are outputs, columns inputs.
- Depth counts single matching layers. The manuscript's `U^(L)` has `2L+1`.

## Build

`lakefile.toml` pins LeanHaar to a pushed commit of
[teng10/Lean-Haar](https://github.com/teng10/Lean-Haar), and Lake fetches it
with the other dependencies. In this directory:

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
| `Circuit/` (circuit and sectors) | `Brickwork`, `OpenBrickwork`, `TwoCopySectors`, `SectorKernel`, `SectorReduction`, `HaarSectors`, `MatchingSectors`, `GateSectors`, `SectorDynamics`, `CircuitStochastic` |
| `Error/` (error and CP order) | `HalfWord`, `SectorHalfWord`, `SectorCP`, `OptimalError`, `OpenSectors`, `DesignBound`, `OpenDesignBound` |
| `Parity/` (cumulative parities) | `OpenCoordinates` |
| `Probability/` | `ChiSquared`, `RandomMap`, `FiniteProcess`, `InformationRetention`, `BooleanMarginal`, `Thinning`, `PartialCopy`, `Checkerboard`, `CheckerboardPGF`, `PartialMixing` |
| `Spin/` (spin model) | `SpinUpdate`, `SpinWeight`, `SpinStationary`, `SpinSampling`, `SpinMixing`, `OpenSpin` |

Tests in `test/BrickworkDesignTest` check numeric anchors computed from the
manuscript (for example `9/100`, `9/136`, `25/9`, `64/225`) and guard the axioms
of the public endpoints.

## Documentation

- [Guide](docs/Guide.md): the final theorem, the definitions and a map of the folders.
- [Module map](docs/ModuleMap.md) and [proof outline](docs/ProofOutline.md).
- [Probability API](docs/Probability.md), [blueprint](docs/Blueprint.md),
  [milestones](docs/Milestones.md), [literature](docs/Literature.md).
- [Minimal TeX blueprint](docs/MinimalBlueprint.tex) ([PDF](docs/MinimalBlueprint.pdf)).
- [Boundary correction for the periodic chain](docs/BoundaryCorrection.md).
- Reviews are in [docs/reviews](docs/reviews); earlier plans and the dated
  progress log are in [docs/history](docs/history).
