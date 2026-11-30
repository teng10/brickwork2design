# Fable review of the probability implementation

2026-11-19. Claude **Fable 5.1** (`claude-fable-5-1`, requested as `fable[1m]`, effort `xhigh`) reviewed all 17 probability modules, the regression file, and the complete current `Brickwork2design/main.tex`. Its verdict was **accepted with nonblocking comments**; it found no mathematical defect in the spin mixing theorem or its supporting proofs.

This was a source review with tools disabled. Fable did not compile Lean or replay proofs. The separate machine validation is recorded in [ImplementationReview.md](ImplementationReview.md).

The [exact feedback](FableImplementationReviewResponse.md), [numbered input](FableImplementationReviewInput.txt), and [source hashes](FableImplementationReviewManifest.json) preserve the reviewed snapshot. Two independent agents checked the source and then independently verified Fable's findings.

## Disposition of the feedback

1. **Depth conventions: accepted with a correction.** The Lean theorem bounds χ² after `h+1` spin layers by `(1+c*r^h)^m-1`, where `m=n/2`. For the planned physical word with `2h+1` matching layers, the half-word has `h+1` layers, so the rate is `r^h`. Fable's substitution `h=2L` correctly bounds χ² of the appendix's `Λ^(L)`, but through the half-word identity it concerns physical depth `4L+1`, not `2L+1`. It does not justify claiming `r^(2L)` at physical depth `2L+1`. The [existing outline](../ProofOutline.md) already has the correct conventions; the wall and quantum bridges remain unproved.
2. **Open boundaries: confirmed scope limit.** The model uses two perfect matchings and includes the intended periodic/twisted geometry. Open boundaries would require additional modeling and are outside the current periodic target.
3. **Future bridge: use the weighted adjoint, without assuming product reversibility.** Fable's reverse-product identity is valid, but its suggested restriction to palindromic half-words is unnecessary. The planned `M* M` diagonal/χ² identity works for either parity of `h`; `M` itself need not be reversible. This is already explicit in the outline.
4. **Optional API pruning: retain the reusable results.** The fully active `copyProcess` supports a general mixing theorem and regression coverage. The homogeneous thinning and marginal lemmas are useful specializations; lack of use by one endpoint does not make them redundant definitions. No additional carrier or abstraction is introduced. The public definition count stays at 13, and Mathlib's stochastic-matrix interface is retained.
5. **Small API suggestions: one accepted, one rejected after compilation.** Remove the redundant outer `Matrix.of` around the already Matrix-valued `spinLayer`; the unchanged proof compiles in an independent strict probe. Keep `[DecidableEq ι]` in `Thinning`: although Boolean filtering does not need it, the finite sum over dependent functions does. Removing it fails statement elaboration because the pinned Mathlib's `Pi.instFintype` needs domain equality. The documented point-mass formula at zero reference mass is unchanged; support hypotheses and positivity protect the probabilistic applications.

Both independent reviewers agreed on the depth and adjoint corrections. These qualify Fable's interpretation of the future application; they do not identify a defect in the proved probability theorem. The next mathematical work remains the periodic wall/parity projection and the quantum sector/CP bridge.

## Post-review change and validation

The only code change after Fable's frozen input is removal of the outer `Matrix.of` in `spinLayers_chiSquared_le`. Its theorem content and proof are unchanged. Fable reviewed the earlier spelling; independent agents checked the cleanup. Validation after the cleanup passed:

- Full `lake build` and `lake test`, including the matrix multiplication regression and guarded axiom reports.
- Whole-library/test axiom audit: 1,003 library declarations and 31 test declarations, including 161 application declarations; only `propext`, `Classical.choice`, and `Quot.sound`.
- Bundled kernel replay of the changed `SpinMixing` module and `BrickworkProbability` regressions, using installed artifacts. The earlier complete replay of all 65 current modules is recorded in [ImplementationReview.md](ImplementationReview.md).
- Both independent reviewers verified that the other 18 reviewed files are byte-for-byte unchanged, the sole source delta removes the wrapper, and the review dispositions are accurate. Local review links and whitespace checks passed.

The final `SpinMixing.lean` SHA-256 is `2849f3c7dc547f4a1da870fbd8284db1fc4244c3f0a69c29e2aab5ff712ebf17`. The manifest retains its pre-cleanup hash so the Fable review remains tied to its exact input.
