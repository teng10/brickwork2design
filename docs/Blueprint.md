# Brickwork 2-design proof blueprint

2026-11-25. This is the high-level dependency map for the [detailed outline](ProofOutline.md). For what to implement next, see [Milestones.md](Milestones.md). The main theorem is **not yet formalized**. The existing circuit foundations and new finite probability core and unconditional spin-chain mixing theorem are usable. See [Probability.md](Probability.md) for proved endpoints and the remaining concrete identification steps.

## Target

The paper's full theorem remains the target. The implemented ordinary periodic spin model alone does not cover the odd wall sector. Follow [guidefromuser.md](../guidefromuser.md) before adding structures or conditions.

For a periodic register of `n=2*m` qudits, `m≥1`, `q≥2`, and independent local Haar gates, prove at **literal matching depth `2h+1`**:

\[
(1-\epsilon_h)H\preceq_{CP}C_{2h+1}\preceq_{CP}(1+\epsilon_h)H,
\qquad
\epsilon_h=(1+c r^h)^n-1,
\]
\[
r=\frac{2q}{q^2+1},\qquad c=\frac{(q+1)^2}{(q-1)^2}.
\]

`C_d` is the ordinary-operator action of the existing `brickworkMoment q 2 m d`; `H` is the existing global two-copy Haar average. `≼CP` means the difference is completely positive, including arbitrary ancillas. The theorem will connect back to the actual sampled ensemble, not only an abstract matrix product.

## Dependency map

Green boxes are existing Lean results. Blue boxes require new Lean proofs. Amber boxes include repairs and partially implemented application steps; the concrete spin-chain mixing theorem is now proved, while the wall projection and transfer of the quantitative bound remain.

```mermaid
flowchart TD
  F[Existing circuit ensemble, Haar projection laws, disjoint gates]:::done
  T[Existing covering-layer formula, site permutations, two-copy Haar formula]:::done
  P[Existing Physlib CP and Choi theorems]:::done
  A[1. Matching projections and odd-depth palindrome]:::done
  S[2. Full-input sectors, matching Γ products, parity and Haar law]:::done
  C[3. CP equivalence, diagonal and chi-square maxima]:::done
  D[4. Physical half-word chi-square identity and entrywise bound]:::done
  L[5. Spin stationarity proved; wall projection remains]:::repair
  G[6. Exact sampling, graph factorization and checkerboard ancestry]:::done
  R[7. Spin chi-square bound proved; wall transfer remains]:::repair
  M[Main relative 2-design theorem]:::new
  E[Even-depth and logarithmic-depth corollaries]:::new
  F --> A
  T --> S
  S --> C
  P --> C
  A --> D
  S --> D
  S --> L
  L --> R
  G --> R
  D --> M
  R --> M
  C --> M
  A --> M
  M --> E
  classDef done fill:#e2f3e8,stroke:#2f7850,color:#163d29
  classDef new fill:#e7effa,stroke:#456b9b,color:#203c60
  classDef repair fill:#fff0cf,stroke:#a77722,color:#66470f
```

## Proof milestones

| Milestone | Main assertion | Why it is necessary |
|---|---|---|
| **1. Projection algebra** | For the first `h+1` layers `M`, the odd-depth moment is `M* M`; subtracting Haar gives `(M−H_v)* (M−H_v)`. | Supplies centered Hilbert–Schmidt positivity and fixes the depth count. |
| **2. Exact classical reduction** | Genuine sector projections `E_a`; `C=QCQ`; each matching kernel is the product of the local four-state `Γ`; Haar gives `π_p` within fixed parity. | Connects physical quantum circuits on arbitrary inputs to the finite stochastic model. |
| **3. CP comparison** | Relative kernel inequalities are equivalent to the two CP differences; their attained finite maximum is the least admissible error (Eq. (5)). | A claim about PSD input tests alone would be insufficient. |
| **4. Half-word identity** | Centered positivity controls off-diagonal entries; diagonal relative error is `χ²(K_M δ_a ‖ π_p)`. | Reduces the operator theorem to one finite probability estimate. |
| **5. Wall/sector connection** | Identify the paper's sector dynamics from the available ordinary spin model, or consult the user about any necessary change of setup. | Current ordinary periodic wall differences have even parity; the odd-sector argument remains open. |
| **6. Ancestors** | First backward layer leaves `m` coordinates; each of the next `h` layers independently thins active lineages before coalescence. | Replaces the unsupported independence assertion in the manuscript. |
| **7. Rate and assembly** | Marginal inverse probabilities are at most `(1+c)^N`; the generating-function recurrence implies `E[(1+c)^N]≤(1+c r^h)^m≤(1+c r^h)^n`. | Finishes the chi-square estimate and then the CP theorem. |

## Implementation order

1. Completed: finite thinning/coalescence, explicit ancestor PGFs, support-aware χ² and Boolean marginals using the pinned Mathlib.
2. Resolve the wall-map identity and parity coverage without silently changing `main.tex` or adding assumptions. Consult the user before introducing another setup. The concrete sampler identity, stationarity and checkerboard time count are proved.
3. Matching/palindrome identities and the finite weighted-reverse half-word bound are proved. The sector formula, complex physical adjoint identity and actual half-word coefficient product are now also proved in LeanHaar. Real stochasticity, the local `Γ`, the Haar parity weights and the conjugation-free physical adjoint are also proved. Matching products, chronological sector-matrix evolution, parity preservation, parity-law stationarity and disjoint-layer detailed balance are also proved. `SectorHalfWord` now instantiates the half-word bound within parity and proves the physical diagonal identity and conditional entrywise estimate. `SectorCP` proves the CP equivalence, and `OptimalError` proves Eqs. (5)–(6), including attainment, the half-word χ² maximum, and both projector trace normalizations. `DesignBound` proves the final rate formula conditional on the physical half-word mixing premise. The half-word bridge is a conditional quantum-to-classical theorem. The remaining physical χ² premise requires approval of the proposed periodic-coordinate correction, followed by the spin-rate transfer.
4. Join the branches to prove the main theorem and its physical ensemble interpretation.
5. Derive even-depth and explicit logarithmic-depth corollaries; run full relevant builds, regressions and axiom checks.

Reusable circuit and sector results belong in LeanHaar. Parity spins, ancestor graphs, constants and the final theorem belong in this standalone `BrickworkDesign` package. Reuse `placeUnitary`, `sitePerm`, `haarMoment`, `brickworkMoment`, `operatorMap` and Physlib CP. No new circuit or channel hierarchy is required.

## Decisions and verification limits

- Restrict the first theorem to the periodic even ring with `q≥2`; the empty register and open chain are outside this claim.
- The [boundary correction plan](BoundaryCorrection.md) documents the Lean-checked wrap obstruction; implementation is pending user approval.
- Work on one parity sector at a time. The manuscript's combined parity-dependent weights sum to two, not one.
- Preserve literal depth. The appendix word `(AB)^(2L)A` contains `4L+1` matching layers.
- Prove the natural stronger estimate with exponent `m=n/2`; recover the manuscript's exponent `n` as a one-line weakening. The spin-chain estimate with exponent `m` is proved; transferring it to the wall/CP statement remains.
- Check both parity sectors, the two-site ring, wrapping orientation, zero probabilities after graph conditioning, and half-words of either parity.
- Existing prerequisites have source/compilation checks. Numerical checks of finite stochastic examples support the repair but are not proofs. The missing theorem chain still requires Lean implementation.

The archived Fable reviews assessed the earlier setup before the user requested removal of the twist machinery. Independent agents checked both the source and the review findings; two formula slips in the feedback were corrected in the outline. That earlier review concerned the outline. Fable subsequently [reviewed the implementation](reviews/FableImplementationReview.md); neither review substitutes for the missing Lean proofs. See the [review](reviews/BrickworkFableReview.txt) and detailed outline for the exact missing lemmas and validation evidence.

The current implementation plan uses a direct generating-function recurrence in place of factorial moments. This equivalent simplification was independently reviewed after Fable’s review of the original derivation.
