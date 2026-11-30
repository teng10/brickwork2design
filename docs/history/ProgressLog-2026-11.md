# Brickwork approximate 2-designs

A standalone Lean project for the periodic brickwork 2-design argument. The finite probability theory, ordinary-spin χ² mixing theorem, and finite half-word relative-entry bound are proved. Matching projections, the exact circuit palindrome, concrete sectors, full-input reduction and the complex adjoint coefficient identity are proved in this application using LeanHaar's generic circuit interface. Real stochasticity, the local four-state `Γ` and global Haar parity law are also proved. The full-matching product of `Γ`, chronological sector-matrix evolution, circuit parity preservation and parity-law stationarity are also proved. The physical half-word χ² identity and conditional entrywise error bound are now proved. The optimal-error equalities in Eqs. (5)–(6), including the attained maximum of physical half-word χ² divergences, are proved. `DesignBound` supplies the final rate assembly conditional on the physical mixing estimate. The quantitative spin-to-sector transfer remains open; its periodic boundary correction awaits user approval.

Start with the **[project module map](docs/ModuleMap.md)**: it explains every module, shows the exact import graph, and separates completed mathematics from the remaining bridges.

Follow [guidefromuser.md](guidefromuser.md): the formalization must be faithful to `main.tex`; consult the user before adding structures, conditions, or changing the setup.

## Contents

```text
BrickworkDesign/          30 protocol, sector, probability and quantum-bridge modules
BrickworkDesign.lean      library umbrella
test/                    regression proofs and axiom guards
docs/                    blueprint, proof outline, milestones, literature
docs/reviews/            exact review packets and dispositions
docs/history/            earlier plans and reviews
lakefile.toml            independent build and test configuration
lake-manifest.json       locked dependency versions
lean-toolchain           Lean version
```

## Build and use

From this folder, run `lake exe cache get` on a fresh checkout, then `lake build` and `lake test`. From the containing repository, use `lake -d applications/brickwork build` and `lake -d applications/brickwork test`. The parent LeanHaar build is separate; CI checks both projects.

```lean
import BrickworkDesign.SpinMixing

#check SchurWeyl.BrickworkDesign.spinLayers_chiSquared_le
```

Use `BrickworkDesign.RandomMap` or `BrickworkDesign.PartialMixing` for the general probability results, and `BrickworkDesign.HalfWord` to turn column χ² bounds into relative entries of a weighted-reverse product. See the [regression examples](test/BrickworkDesignTest/Probability.lean).

The probability and spin modules still import only Mathlib and each other. `SectorHalfWord` uses the application-owned sector results, built on LeanHaar's circuit interface. Lake now uses the containing LeanHaar checkout through `path = "../.."`; extracting the application requires replacing that path with a pinned LeanHaar release containing these results. Generic placement, Haar moments and covering-layer evaluation stay upstream; periodic geometry and two-copy sector analysis live here. Existing dependency revisions are preserved; LeanHaar's pinned dependencies are inherited. `SectorCP` uses Physlib's Choi-matrix characterization of complete positivity. `OptimalError` proves that the least admissible CP error equals the attained finite maximum in Eq. (5), using Mathlib's order API. No dependency versions changed.

## Mathematical documentation

- [Minimal TeX blueprint](docs/MinimalBlueprint.tex) ([PDF](docs/MinimalBlueprint.pdf)): two pages from the 2-design goal through sector coefficients and Haar equilibrium to the proved spin bound; proved and missing steps are marked.
- [Module map and proof explanation](docs/ModuleMap.md).
- [Probability implementation and API](docs/Probability.md).
- [Blueprint](docs/Blueprint.md), [detailed proof outline](docs/ProofOutline.md), and [implementation milestones](docs/Milestones.md).
- [Literature and library survey](docs/Literature.md).
- [Historical Fable implementation review and independently checked dispositions](docs/reviews/FableImplementationReview.md).

The mathematical source is `/Users/yanting/TexFiles/Brickwork2design/main.tex`. The original manuscript stays in its TeX project; the archived review inputs contain the exact snapshots reviewed. The [LeanHaar circuit guide](../../docs/Circuits.md) documents the external circuit foundation in this containing checkout.

## Relocation record

2026-11-20: the 17 modules, regression file, and all 16 application documents were consolidated here. Imports changed from `LeanHaar.Applications.BrickworkDesign.*` to `BrickworkDesign.*`; public theorem names remain `SchurWeyl.BrickworkDesign.*`. The proof bodies are unchanged. The seven existing regression examples now have descriptive theorem names so the standalone test axiom audit checks their proofs. Root `import LeanHaar` no longer includes this separate application; use the imports above.

Historical reviews and source manifests remain unchanged, including their original paths, relative links, and hashes. Historical relative links describe the old layout; use the current module map for navigation. They refer to the pre-relocation snapshots. The new module map describes the current layout. Local validation passed after relocation:

- Standalone `lake build` and `lake test`; parent LeanHaar build and tests.
- Library/test import-umbrella checks for both projects.
- Axiom audit of all 161 application declarations and 13 test declarations (seven named regressions plus generated helpers), allowing only `propext`, `Classical.choice`, and `Quot.sound`.
- Bundled kernel replay of the application modules and final named regression proofs.
- Two independent reviews of the source-preserving move, exact module graph, package isolation, and CI configuration; their findings were independently cross-checked.

The containing repository's PR workflow now has a separate brickwork job. Its build, test, umbrella, axiom-audit, and kernel-check commands are configured; a hosted CI run was not started here.

## Simplification requested by the user

2026-11-20: removed the boundary-twist parameter from the spin weight, dynamics, sampler, and mixing theorem, and removed the associated XOR-offset arguments from the copy-process API. Plain copying is now the only copy operation. Public declaration names and the mixing bound are retained, with fewer arguments.

The cyclic instance has ordinary periodicity. Its wall differences have even parity; the wall identification and the odd-sector argument remain unresolved. This does not narrow the paper's full theorem, which remains the target. Any proposed extra setup or assumptions require consultation under the user guide.

The archived Fable reviews describe the earlier API and remain unchanged. Validation of the simplified code passed:

- Standalone `lake build`, `lake test`, and both import-umbrella checks.
- Axiom audit of all 161 library and 13 test declarations, allowing only `propext`, `Classical.choice`, and `Quot.sound`.
- Bundled kernel replay of `BrickworkDesign` and `BrickworkDesignTest`.
- Independent cross-review of the core and spin code, plus a separate review of the documentation, regression mathematics, and review findings. No material disagreement remains.
- One-page blueprint compiled and visually checked; all 10 archived review/history files remain byte-identical.

No definitions, structures, or hypotheses were added. At that stage the project had 17 modules and 13 public definitions.


## Projection and half-word progress

2026-11-20: added theorem-only steps toward the quantum reduction:

- LeanHaar's existing circuit API now proves disjoint-layer idempotence, circuit/Haar absorption, the exact odd-depth word, and its half-word and centered factorizations. The half-word has `h+1` layers; its adjoint times itself has `2h+1` layers.
- `HalfWord.lean` proves the finite diagonal χ² identity and uniform relative-entry bound for `R * K`, where `R a b = π a / π b * K b a`. No reversibility or stationarity assumption on `K` is needed for these algebraic theorems.
- The application still depends only on Mathlib and has 13 public definitions. This increment adds no definitions, structures, dependencies, or restrictions to the paper's target.

The physical sector representation, identification of the quantum adjoint with the weighted reverse, CP comparison, and periodic wall/parity bridge remain open. The matrix theorem alone is not a quantum design theorem.

Validation passed:

- Standalone `lake build`, `lake test`, and both library/test import-umbrella checks.
- Fresh upstream builds of `LeanHaar.Circuits.Brickwork` and `LeanHaarTest.Circuits`.
- Axiom audit of all 174 application and 14 test declarations, plus 128 declarations in the three changed upstream circuit modules and their regression module. Only `propext`, `Classical.choice`, and `Quot.sound` occur.
- Bundled kernel replay of the full application/test libraries and the four changed upstream source/test modules.
- A nonuniform stationary, nonreversible kernel regression checks weighted-reverse orientation and a negative relative entry; circuit regressions cover partial-layer idempotence beyond the stable range and both half-word parities.
- Independent code reviews and cross-checks of their findings, with no material disagreement. The two-page blueprint was compiled and visually checked.

This validation targets the application and affected upstream circuit modules; it is not a full parent-repository build. Archived reviews and dependency pins remain unchanged.

## Sector reduction and adjoint progress

2026-11-20: `LeanHaar.Circuits.TwoCopySectors` defines exactly the paper's genuine projections `E_a = P_a / 2^n`, with tensor entries, trace formula, Hermiticity, orthogonality and completeness. `SectorReduction` proves the arbitrary-input expansion for every positive brickwork depth, the weighted conjugate-adjoint identity for arbitrary superoperators, and the actual odd-depth coefficient matrix factorization.

Only two public definitions were added upstream: the sector operator and its coefficient matrix. Existing Haar moments, site permutations, vectorization, register and channel APIs are reused. The application keeps its Mathlib-only dependency and 13 public definitions. No boundary structure or extra condition was introduced.

The new coefficient identities are complex. Realness, nonnegative normalized columns, local `Γ` and Haar parity identification, CP comparison and the wall/parity connection remain open. Earlier validation and Fable review records above concern their respective earlier snapshots.

Validation of this increment passed:

- Fresh builds of the new sector modules and both the new sector and existing circuit regression modules, with warnings treated as errors.
- Five named regressions, including the unequal-weight complex adjoint example, arbitrary-input reduction and both half-word parities; endpoint axiom guards.
- Library/test import-umbrella checks; an exhaustive axiom audit of 139 declarations in the four changed/new source modules and new test module. Only `propext`, `Classical.choice` and `Quot.sound` occur.
- Bundled kernel replay of those five modules.
- Independent code and documentation reviews, with the findings cross-checked by other agents. No material disagreement remains.
- The updated two-page blueprint compiled and passed visual inspection. All 10 archived review/history files and all 22 standalone application Lean source/test files remain byte-identical to the start of this increment.

These are targeted upstream checks, not a full parent-repository build. No dependency pins changed in this increment.

## Physical stochasticity and Haar coefficients

2026-11-24: `CircuitStochastic` proves that the existing physical sector coefficient matrix is real, nonnegative and column-normalized, with membership in Mathlib's `Matrix.colStochastic`. It applies to arbitrary local-Haar schedules, including empty and overlapping ones, and gives the weighted physical adjoint formula without complex conjugation.

`HaarSectors` computes the exact global Haar coefficients and identifies them with the manuscript's trace weights normalized within each parity. Its two-site specialization is exactly the local four-state `Γ`. `TwoCopySectors` now also proves the global-swap sign identity and positive semidefiniteness. No new definitions, structures, dependencies or restrictions on the paper's target were introduced.

The remaining steps are the full-matching product of local `Γ`, circuit parity preservation and stationarity interfaces, the wall/spin identification in both parity sectors, CP comparison, and final assembly. Stochasticity for an arbitrary schedule does not assert that its sector coefficients compose independently of the intermediate quantum operator.

Validation of this increment passed:

- Strict compilation and builds of both new modules, the updated sector regression module and existing circuit regressions; library/test import-umbrella checks.
- Four new named regressions check the entire qubit `Γ`, distinct three-qubit parity normalization, repeated uncovered gates and the empty register. The previous five sector regressions remain, with six new endpoint axiom guards.
- Exhaustive axiom audit of 150 declarations across the four changed/new source modules and the regression module; only `propext`, `Classical.choice` and `Quot.sound`. Bundled kernel replay of all five modules passed.
- Independent mathematical, source and documentation reviews, with findings cross-verified. Two test-only elaboration issues were fixed and independently recompiled; no material disagreement remains.
- The two-page blueprint compiled and passed visual inspection. All 10 existing archived review/history files and all 22 standalone application Lean source/test files remain byte-identical. Parent and application dependency files are unchanged.

Validation was targeted to the affected upstream modules and tests, not a full parent-repository build.

## Matching products and parity dynamics

2026-11-24: `MatchingSectors` proves that a covering matching's physical sector coefficient is the product of the local two-site Haar coefficients, already identified with the paper's `Γ`. The brickwork specialization handles both phases, the ordered periodic wrap and the empty register automatically. `brickworkMoment_sectorKernel_succ` proves exact chronological matrix evolution: the newest matching multiplies on the left. The zero-depth sector matrix is the identity.

`SectorDynamics` proves parity preservation, invariant trace weights, stationarity of each separately normalized parity law, and that the physical sector matrix fixes the global-Haar columns. Disjoint schedules satisfy detailed balance. Parity and stationarity allow empty, partial and overlapping schedules; detailed balance requires disjointness.

All additions are theorem-only. They reuse the existing sector, Haar, covering-layer, geometry and matrix APIs. The matching product is derived from the physical Weingarten expansion; stochasticity is not used as a substitute for that identification. No new definitions, structures, dependency pins or restrictions on the paper's target were introduced.

Next, restrict the real dynamics to each parity sector and instantiate the half-word χ² bound, connect the sector process to the spin theorem in both parities, and prove the CP comparison. The full 2-design theorem remains open.

Validation of this increment passed:

- Strict compilation of the changed/new proofs and combined sector regressions; targeted builds of `LeanHaarTest.TwoCopySectors` and `LeanHaarTest.Circuits`; library/test import-umbrella checks.
- Four new named regressions cover both matching phases, the ordered periodic wrap, the empty register, exact chronological two-layer multiplication and repeated partial-circuit parity. All nine earlier sector regressions remain; seven new endpoint axiom guards were added.
- Exhaustive axiom audit of 177 declarations across five changed/new source modules and the regression module, allowing only `propext`, `Classical.choice` and `Quot.sound`. Independent kernel replay of all six modules passed.
- Independent mathematical, code and documentation reviews, including independent verification of review findings and test arithmetic. Two test elaboration issues and stale documentation wording were corrected and rechecked. No material disagreement remains.
- The two-page blueprint compiled twice and passed visual inspection. All 10 archived review/history files and 22 standalone application Lean source/test files remain byte-identical. Parent and application dependency files are unchanged.

These checks target the affected upstream modules and tests; they are not a full parent-repository build. The standalone application code is unchanged in this increment.

## Physical half-word χ² bridge

2026-11-24: `SectorHalfWord` connects the existing physical circuit to the finite probability API. `brickworkMoment_diagonal_eq_chiSquared` identifies the depth-`2h+1` diagonal relative error with the χ² divergence of the depth-`h+1` column against its global-Haar column. `brickworkMoment_entrywise_le_of_chiSquared` turns uniform half-word column bounds into `|K_full(a,b)-K_H(a,b)| ≤ ε K_H(a,b)` for every pair, including opposite parities.

The theorem derives support, normalization, realness and the weighted-adjoint relation internally. Callers supply only the paper's dimension conditions and, for the conditional bound, the χ² estimate. Half-words of either parity are allowed; no reversibility is assumed. `HalfWord` adds support-aware versions of its existing finite identities, by restricting to positive reference support. No definitions, model structures or extra restrictions on the paper's target were added.

This proves the physical χ²-to-entrywise step. Transferring the spin mixing rate in both parity sectors and converting the entrywise comparison into CP order remain open.

Validation of this increment:

- Full application `lake build` and `lake test` passed, with strict compilation and both import-umbrella checks.
- Five new named regressions cover a nonreversible kernel with zero reference mass outside its invariant block, an orientation-sensitive four-site even-parity χ² value, an odd-parity column, the physical diagonal identity, and the two-site all-entry endpoint across both parity blocks. Four new endpoint axiom guards pass.
- Exhaustive axiom audit passed for all 209 application and 23 test declarations; only `propext`, `Classical.choice` and `Quot.sound` occur. Kernel replay of every application and test module passed.
- Independent source, mathematical and documentation reviews passed; other agents independently checked the findings and exact regression arithmetic. No material disagreement remains.
- The two-page blueprint compiled twice and passed visual inspection. The module map matches 19 modules and 22 internal import edges; the public definition count remains 13.
- All upstream LeanHaar sources/configuration, all other probability/spin source modules, and all 10 archived review/history files are unchanged. The application activates the local LeanHaar dependency; its nine previous dependency revisions remain unchanged, and inherited Git revisions match the parent lockfile.

This validation covers the full application and its tests. It does not claim a full parent-repository build or a new Fable review.

## Conditional CP comparison and the remaining boundary issue

2026-11-25: `SectorCP` proves that relative bounds on the actual sector coefficients imply both CP inequalities for arbitrary ancillas. Its endpoint `brickworkMoment_cp_of_chiSquared` consumes a uniform physical half-word χ² estimate and proves the manuscript's CP comparison at literal depth `2h+1`. All sector, normalization, realness and CP obligations are discharged internally. The reusable measure-and-prepare lemma uses the Choi matrix with the input effect transposed; it does not replace complete positivity by positivity on unamplified inputs.

Upstream `haarMoment_sector_reduction` now proves the corresponding arbitrary-input expansion for global Haar on any positive register. It shares the expansion proof with the existing brickwork theorem. This increment adds no definitions or extra restrictions on the paper's target.

The full convergence proof is **not complete**: it still needs the quantitative physical χ² estimate. Independent reviewers confirmed that the manuscript's pinned cumulative-coordinate update is incorrect at the periodic wrap. The actual four-qubit even matching can send `0000` to `1001` with probability `9/100`, changing three cumulative coordinates. Ordinary periodic differences also exclude odd parity.

The [minimal correction plan](docs/BoundaryCorrection.md) keeps the physical theorem unchanged and uses the input parity internally at the boundary, without a public twist structure. Implementation awaits the user's approval under the existing guide. The ordinary spin theorem has not been changed or silently restricted to an even-sector substitute for the full target.

Validation of this increment:

- Full application `lake build` and `lake test` passed; upstream sector/circuit regression builds and both application import-umbrella checks passed. Existing Physlib dependency warnings were replayed; the application has no new warnings.
- The nonreal measure-and-prepare regression checks the input transpose, output/input Choi order, and action on a non-Hermitian matrix unit. The two-site regression checks both physical CP differences at zero error. Two boundary regression proofs record the pinned-wrap counterexample and even parity of ordinary periodic differences. Four new endpoint axiom guards pass.
- Exhaustive axiom audit passed for all 217 application declarations, 27 test declarations, and 39 declarations in the changed upstream sector-reduction module. Only `propext`, `Classical.choice` and `Quot.sound` occur. Kernel replay of every application/test module and the updated upstream sector-reduction module passed.
- Independent source, mathematical and documentation reviews passed, with independent cross-checks of the findings and exact test arithmetic. Three minor documentation phrases were corrected; no material disagreement remains.
- The two-page blueprint compiled twice and passed visual inspection. The module map matches 20 modules and 23 internal import edges; the application retains 13 public definitions.
- Dependency pins, existing probability/spin source files, and all 10 archived review/history files remain unchanged. The quantum comparison adds no definitions or new conditions on the manuscript's target.

These checks cover the full application and affected upstream regression targets, not a full parent-repository build or a new Fable review. The boundary-correction implementation remains pending user approval; the complete quantitative convergence proof is not yet available.

## Optimal error equality

2026-11-25: Eq. (5) is proved in `OptimalError`. `brickworkMoment_optimal_error_isLeast` proves that the finite maximum is attained and is the least error satisfying the two CP inequalities. `brickworkMoment_optimal_error_eq` identifies the infimum of admissible errors with that maximum. `brickworkMoment_relative_error_eq_trace` proves the exact conversion to the paper's unnormalized `P_a`, using the complex trace norm and a positive denominator.

`SectorCP` now proves both directions of the CP/entrywise equivalence. The maximum includes precisely positive Haar entries, equivalently same-parity pairs; both channels vanish on omitted entries. No new definitions, dependencies, or restrictions on the physical circuit were introduced. The quantum interface takes only the existing dimension and positive-depth parameters. The periodic-coordinate issue and quantitative convergence rate remain separate, unresolved work.

Validation:

- Full application `lake build` and `lake test`, affected upstream circuit/sector regressions, strict new-module compilation, and both import-umbrella checks passed.
- Regression proofs establish the two-site optimum zero and the four-site first-layer necessary error bound `25/9`; six new endpoint axiom guards pass.
- The exhaustive axiom audit covers 235 application declarations, 30 test declarations, and 48 declarations in the updated upstream sector-reduction module. Only `propext`, `Classical.choice`, and `Quot.sound` occur.
- Lean kernel replay passed for every application/test module and the changed upstream sector-reduction module.
- Independent code and mathematical reviews passed, with independent cross-checks of the findings. A duplicate positivity helper was removed in favor of Physlib; explicit index typing resolved an elaboration timeout without raising heartbeat limits. No material disagreement remains.
- The two-page blueprint was compiled and visually checked. The module map has 21 modules and 24 internal import edges; the public definition count remains 13. Dependency pins, other probability/spin sources, and all 10 archived review/history files are unchanged.

These checks cover the application and affected upstream targets, not a full parent-repository build or a new Fable review.

## Diagonal maximum and conditional main-bound assembly

2026-11-25: `OptimalError` now proves Eq. (6), including the attained diagonal maximum, and identifies the optimal error with the largest physical half-word χ² divergence. The public `brickworkMoment_cp_iff_chiSquared_le` makes the reduction an equivalence at literal depth `2L+1`, using the actual `L+1`-layer half-word. The normalized `Π_a` trace quotient is identified exactly.

`DesignBound` contains one theorem: the actual physical half-word mixing estimate with exponent `m=n/2` implies the manuscript CP bound with exponent `n=2m`. Its mixing premise is explicit and is not yet proved. No new definitions or dependencies were introduced.

The remaining substantive task is the spin-to-sector mixing transfer in both parities, including the wrap gate. The proposed internal parity lift would correct the TeX's auxiliary coordinate/update statement while preserving the physical circuit and theorem. The user requested further explanation rather than approving that correction; no boundary code or manuscript source was changed. [BoundaryCorrection.md](docs/BoundaryCorrection.md) now spells out exactly which proof statements would be amended.

Validation:

- Full application `lake build` and `lake test`, strict new-proof compilation, and both import-umbrella checks passed.
- Four new regressions cover the `64/225` half-word witness and three-layer necessary error bound, the attained two-site diagonal maximum zero, and the manuscript constants/exponent at `q=2,L=0`. Five new endpoint axiom guards pass.
- The exhaustive audit passed for all 245 library and 35 test declarations, allowing only `propext`, `Classical.choice`, and `Quot.sound`. Lean kernel replay of every application and test module passed.
- Independent source, arithmetic, documentation, and review cross-checks passed; no material disagreement remains.
- The two-page blueprint compiled twice and passed visual inspection. The module map has 22 modules and 25 internal import edges; the public definition count remains 13. Upstream circuit sources, dependency pins/configuration, probability/spin sources, and all 10 archived review/history files are unchanged.

This validates the complete application and its tests; it does not claim a full parent-repository build, a new Fable review, or completion of the physical mixing proof.
