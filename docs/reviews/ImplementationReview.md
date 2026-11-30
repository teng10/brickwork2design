# Probability implementation review

2026-11-19. This review covers the 17 `LeanHaar/Applications/BrickworkDesign` modules and `test/LeanHaarTest/BrickworkProbability.lean`. The endpoint is `SchurWeyl.BrickworkDesign.spinLayers_chiSquared_le`.

## Outcome

Three independent agents reviewed modules they did not author and cross-checked the other reviews. The final assembly received independent checks from all three. No unresolved correctness issue or material disagreement remains.

The theorem concerns the actual matrix product of `h+1` alternating twisted spin layers, with error `(1+c*r^h)^m-1`, `m=card J`. Its public hypotheses are `q>1`, the finite cell type, a matching permutation, twists, the last-updated checkerboard, depth parameter and initial configuration. Sampling, stationarity, support, graph factorization and ancestry bounds are proved internally. It does not yet identify the wall/parity chain or prove the quantum CP statement.

## Changes made during review

- Derived starting-mass positivity from normalization and Boolean flip odds, removing a redundant public hypothesis.
- Made `spinLayer` explicitly Matrix-valued. This prevents Lean from selecting pointwise function multiplication for an unconstrained product. Tests check genuine matrix multiplication and the empty product's Kronecker identity.
- Corrected status text to distinguish the now-proved spin bound from the remaining wall/CP transfer, and stated the exact permutation/twist model without implying a separate formalized gauge-reindexing theorem.

Reviewers specifically checked zero reference probabilities, correlated reference marginals, sample-dependent parents, coalescence, reverse-time composition, the first-layer count, the `h+1` versus `h` distinction, and the twisted single-cell case. The public definition count is 13; there is no added probability/kernel structure or dependency.

## Validation

- Full `lake build` and `lake test`: passed, with project warnings treated as errors.
- Both `mk_all --check` import-umbrella checks: passed.
- Whole-library/test axiom audit: passed for 1,003 library declarations and 31 test declarations, including 161 application declarations. Allowed axioms were only `propext`, `Classical.choice`, and `Quot.sound`.
- Bundled kernel replay of all 65 current source modules: passed. This used the unchanged `LeanChecker.replayFromImports` function on an independently reviewed exact source list, with installed build artifacts and no staging-path override.
- `lake exe checkdecls blueprint/lean_decls`, local import/source checks, documentation links and whitespace checks: passed.

The ordinary prefix-scanning checker encountered 100 obsolete compiled modules left by earlier reorganizations, including deleted `MagicMonotone.LayerGates`. Those artifacts are outside the current source/import graph. The successful replay above covers the current library and configured tests, including all 17 probability modules. This is standard kernel replay against imported dependency environments, not an external verifier or a fresh replay of every dependency declaration.

The permanent suite contains seven proof regressions and ten guarded theorem-axiom reports. Independent temporary proofs additionally checked empty sets, retention endpoints, zero rounds, singleton cells, both phases/twists, and the `q=2` specialization. Tests use the Lean kernel, without `native_decide`.

Claude Fable subsequently reviewed all 17 implementation modules, the regression file, and the complete current manuscript: **accepted with nonblocking comments**. See [the full-source review and dispositions](FableImplementationReview.md) for independently verified qualifications and the one small API cleanup. This is distinct from the archived outline-only review; Fable did not execute Lean. Earlier reports describing an unclosed sampler identity are superseded by the final assembly and this report.
