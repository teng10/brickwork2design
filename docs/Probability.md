# Probability implementation

2026-11-19. The source for the mathematical plan is `/Users/yanting/TexFiles/Brickwork2design/main.tex`, read in full (1110 lines), not the old notes folder. The code below proves the **unconditional χ² mixing bound for alternating ordinary spin layers**, together with its reusable finite probability lemmas. The wall/parity identification and quantum design theorem remain separate application work.

All code is in [`BrickworkDesign`](../BrickworkDesign), under `SchurWeyl.BrickworkDesign`. The probability and spin modules retain their existing Lean/Mathlib pins and have no quantum imports, distribution structure or kernel structure. The application now also contains `SectorHalfWord`, which depends on LeanHaar through the containing checkout; the finite probability modules remain usable independently.

## What is proved

| Modules | Main usable endpoint |
|---|---|
| `Thinning`, `Ancestors` | `ancestors_pgf_le`: the explicit sum over independent graph samples is bounded by `(1+c*r^h)^S.card`. Parents may depend on the whole sample and collide. No recurrence hypothesis is assumed. |
| `Checkerboard`, `CheckerboardPGF` | `checkerboard_ancestors_eq`: one reverse layer leaves exactly the untouched half; the next `h` alternating partial updates equal `h` fully active thinning rounds. `layerAncestors_univ_card` supplies the initial count `m`. |
| `HalfWord` | `weighted_reverse_mul_diagonal` and `abs_weighted_reverse_mul_div_sub_one_le`: the finite half-word χ²/relative-entry bridge, with no new definitions. |
| `ChiSquared` | Rectangular stochastic data processing, joint mixtures, point-mass formula and support preservation. Zero reference entries are handled through explicit domination hypotheses. |
| `BooleanMarginal` | `inv_boolean_marginal_le`: coordinate-flip odds bounded by `c` imply inverse marginal mass at most `(1+c)^S.card`, without independence of the reference spins. |
| `CopyProcess`, `PartialCopy` | `copyProcess_eqOn_ancestors`: a fixed graph's output depends only on its distinct surviving ancestors, with arbitrary fresh bits. |
| `InformationRetention`, `RandomMap` | `chiSquared_copyProcess_le`: the actual finite, fully active copy/refresh process has error at most `(1+c*r^h)^card I-1`, **assuming its averaged law preserves the reference**. Reconstruction kernels and the ancestry PGF are proved internally. |
| `SpinUpdate`, `SpinWeight`, `SpinStationary` | The copy/refresh rule is exactly the two-edge Gibbs conditional. The degree-two spin weight is positive with flip ratio at most `((q+1)/(q-1))²`. Both checkerboard updates preserve its normalized law and belong to Mathlib's `Matrix.colStochastic`. |
| `SpinSampling`, `FiniteProcess` | The finite independent graph/fair-bit sampler equals the full `spinLayer` kernel. Independent time composition equals ordinary matrix multiplication and preserves stationarity. |
| `PartialMixing`, `SpinMixing` | `spinLayers_chiSquared_le`: **the concrete matrix product of `h+1` alternating layers** has χ² error at most `(1+c*r^h)^card J-1`. All sampling, stationarity, support, ancestry and rate hypotheses are discharged internally for `q>1`. |

The spin model uses two copies of any finite type `J` and a permutation for the second matching. A cyclic permutation gives ordinary periodicity; a single cell (`n=2`) has two copy choices reading the same neighbor. The theorems take real `q>1`; the application can specialize to integer `q≥2`. No boundary-twist or copy-offset parameter remains.

`HalfWord.lean` adds the next algebraic bridge. For a positive normalized reference `π`, normalized columns of `K`, and `R a b = π a / π b * K b a`, it proves that `(R*K) a a / π a - 1` is the column χ² expression. If every column has χ² at most `ε`, every relative entry of `R*K` differs from one by at most `ε`. The proof uses centered weighted Cauchy–Schwarz. The physical complex adjoint/sector identity is now proved upstream in `LeanHaar.Circuits.SectorReduction`; `CircuitStochastic` now establishes realness and stochasticity, while `HaarSectors` identifies the parity-normalized Haar weights. `SectorDynamics` proves parity preservation and stationarity. `SectorHalfWord` now performs that restriction internally and proves the physical χ² identity and conditional all-entry bound. The support-aware variants in `HalfWord` allow zero reference weights outside the chosen parity. No reversibility of `K` is assumed.

## Definition budget and reuse

There are **13 public definitions**, each naming an object actually used in a proof:

- `chiSquared`: the finite divergence formula absent from the pinned Mathlib.
- `ancestorStep`, `ancestors`, `layerAncestors`: one-step, iterated, and partial-update ancestry.
- `copyStep`, `copyProcess`, `partialCopyStep`: evaluation of full and partial updates on spins.
- `spinEdgeWeight`, `copyRefresh`, `bipartiteSpinWeight`, `spinLayer`: the interaction, local update, global weight, and checkerboard kernel.
- `copyChoiceWeight`, `sampleSpinLayer`: the independent refresh/left/right choices and their actual update map.

Everything else is a theorem or a private proof helper. In particular, normalization is ordinary division by the finite total weight; no second probability-law carrier is introduced. Mathlib supplies finite product factorization, finite-set image cardinality, weighted Cauchy–Schwarz, and the stochastic-matrix API.

Import `SpinMixing` for the unconditional spin-chain result. It takes only `q>1`, a finite cell type, matching permutation, last-updated checkerboard, `h`, and the initial configuration. `lastPhase` names the leftmost matrix factor, which acts last; there are `h+1` layers. The explicit matrix return type of `spinLayer` ensures genuine matrix multiplication. Import `RandomMap` or `PartialMixing` for the more general probabilistic statements. The regression file [`Probability.lean`](../test/BrickworkDesignTest/Probability.lean) contains concrete calls and axiom guards.

## Exact remaining work

1. Resolve the wall/sector identification faithfully to `main.tex`. Ordinary periodic spin differences have even parity, so the current result alone does not supply the odd sector. The paper's full target remains unchanged; consult the user before introducing a different setup or additional assumptions.
2. Supply the quantitative physical χ² hypothesis of `brickworkMoment_cp_of_chiSquared` in `SectorCP` (namespace `SchurWeyl.BrickworkDesign`). The parity-restricted half-word argument and CP comparison are now proved. The [periodic-coordinate correction](BoundaryCorrection.md) and spin-to-sector transfer remain pending; the ordinary spin theorem is unchanged.

The unconditional spin result holds for the displayed two-matching model with any second-matching permutation; its cyclic instance is the ordinary periodic spin model. The wall-chain identification and final unitary-design theorem are not claimed by this result. The first reverse layer contributes no retention factor: the exponent is `r^h` for `h+1` spin layers, and the size exponent is `m=card J`.

## Verification and review

The records below describe the original implementation. The user-requested simplification removes its twist/offset API; current validation is recorded in the [project README](../README.md). Historical review files are preserved verbatim.

Three agents independently checked modules they did not author, then cross-checked one another's findings. No material correctness disagreement remains. One API improvement was accepted: positivity of the starting Boolean mass is now derived from normalization and flip odds, rather than required from callers. Review also caught and corrected an API hazard: a curried function can select pointwise multiplication in Lean. `spinLayer` now returns `Matrix` explicitly, and regressions check matrix multiplication and the empty-product Kronecker identity. Reviewers confirmed the assembled spin theorem has no unproved sampling or stationarity assumptions.

Strict module builds and independent edge proofs cover empty sets, `r=0/1`, `h=0`, collisions, noncommuting parent order, singular references, and the single-cell update. See [ImplementationReview.md](reviews/ImplementationReview.md) for the final validation record. Claude Fable subsequently reviewed the full implementation and current manuscript: **accepted with nonblocking comments**. Two independent agents verified its findings; see [the review and dispositions](reviews/FableImplementationReview.md), including corrections to its depth/reversibility interpretation. Fable performed source review, not compilation.
