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
and only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`):
`openBrickworkMoment_cp_bound` in [OpenDesignBound](BrickworkDesign/Error/OpenDesignBound.lean).
The proof follows the manuscript:

- Lemma 1 for any family of disjoint two-site gates, covering or not
  ([GateSectors](BrickworkDesign/Circuit/GateSectors.lean)), the Haar parity law `π`,
  parity preservation, stationarity and detailed balance;
- Eqs. (4) and (5), the half-word χ² identity (Lemma 4) and the CP comparison,
  for both chains, through one shared proof
  ([OpenSectors](BrickworkDesign/Error/OpenSectors.lean) for the open chain);
- the cumulative-parity coordinates and Lemma 5 (`twoCopySectorKernel_gate_pinned`
  in [OpenCoordinates](BrickworkDesign/Parity/OpenCoordinates.lean));
- Lemmas 6 to 9 for the pinned chain `y_0 = 0, y_n = p`
  (`openSpinLayers_chiSquared_le` in [OpenSpin](BrickworkDesign/Spin/OpenSpin.lean)).

The exponent is `n/2`, as in the main-text theorem of `main.tex`; the appendix
theorem states the weaker exponent `n`.

For the periodic chain, `brickworkMoment_cp_bound_of_halfWord_mixing` in
[DesignBound](BrickworkDesign/Error/DesignBound.lean) still assumes the half-word χ²
bound. The manuscript's pinned coordinates fail at the wrap gate `(n, 1)`, and
the abstract ring theorem `spinLayers_chiSquared_le` reaches only the even
parity sector ([BoundaryCorrection](docs/BoundaryCorrection.md)).

## Conventions

- Moments are Physlib `MatrixMap`s and follow LeanHaar's Heisenberg convention
  `O ↦ U† O U`. A gate on sites `block` has moment
  `momentOp k ((haarProb (q ^ 2)).map (localGate q block))`, and a layer is the
  product of its gate moments. `brickworkMoment q k m d` is the product of the `d`
  layer moments with the first physical layer on the left. Odd-depth palindromes
  equal their own trace dual, so the main theorem does not depend on this choice.
- The chronological half-word is `(brickworkMoment q 2 m (L + 1)).dual`, the trace
  dual `MatrixMap.dual`: its sector columns evolve an input sector forward in
  physical time.
- Bitstrings are `Fin n → Bool`, with `true` for the factor `I - F`.
  `twoCopySectorKernel q T a b = Tr(E_a T(Π_b))`: rows are outputs, columns inputs.
- Depth counts single matching layers. The manuscript's `U^(L)` has `2L+1`.

## Build

`lakefile.toml` pins LeanHaar to commit `0b77245` of
[teng10/Lean-Haar](https://github.com/teng10/Lean-Haar). On this branch that
commit is local and not yet pushed, so a fresh clone cannot fetch it; push
LeanHaar before publishing the branch. Once it is pushed, Lake fetches it with
the other dependencies. In this directory:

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
| `Circuit/` (circuit and sectors) | `Brickwork`, `OpenBrickwork`, `SitePermutation`, `TwoCopySectors`, `SectorKernel`, `SectorReduction`, `HaarSectors`, `MatchingSectors`, `GateSectors`, `SectorDynamics`, `CircuitStochastic` |
| `Error/` (error and CP order) | `HalfWord`, `SectorHalfWord`, `SectorCP`, `OptimalError`, `OpenSectors`, `DesignBound`, `OpenDesignBound` |
| `Parity/` (cumulative parities) | `OpenCoordinates` |
| `Probability/` | `ChiSquared`, `RandomMap`, `FiniteProcess`, `InformationRetention`, `BooleanMarginal`, `Thinning`, `PartialCopy`, `Checkerboard`, `CheckerboardPGF`, `PartialMixing` |
| `Spin/` (spin model) | `SpinUpdate`, `SpinWeight`, `SpinStationary`, `SpinSampling`, `SpinMixing`, `OpenSpin` |

Tests in `test/BrickworkDesignTest` check numeric anchors computed from the
manuscript (for example `9/100`, `9/136`, `25/9`, `64/225`) and guard the axioms
of the public endpoints.

## Documentation

- [Guide](docs/Guide.md): the final theorem, the definitions, the differences
  from `main.tex` and a map of the folders.
- [Minimal blueprint](docs/MinimalBlueprint.tex) ([PDF](docs/MinimalBlueprint.pdf)):
  the proof in two pages, each step with its Lean names.
- [BoundaryCorrection](docs/BoundaryCorrection.md): the open proposal for
  finishing the periodic chain.
