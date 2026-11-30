# Correspondence of BrickworkDesign with main.tex

26 November 2026. Source: `/Users/yanting/TexFiles/Brickwork2design/main.tex` (1110 lines, unchanged since 19 November). Scope: the 22 modules in `BrickworkDesign/`, their tests, and the upstream sector modules in `LeanHaar/Circuits/` that their statements depend on.

## How this was checked

| Question | Check used | Result |
|---|---|---|
| Are the proofs correct? | Lean kernel: `lake build`, `lake test`, `#print axioms` on 16 headline theorems | Both pass against today's upstream. Only `propext`, `Classical.choice`, `Quot.sound`. No `sorry`. |
| Do the definitions mean the paper's objects? | Values computed from the tex's Γ, layers and π alone, compared with values Lean proves in the tests | Agree. `9/100` for 0000 to 1001 under the even matching (the transposed kernel would give 81/100) fixes kernel direction, bit convention and wrap pair. `9/136` is π(0101) and `25/9` the one-layer error at n=4, q=2. `64/225` is the three-layer error. |
| Do the statements say what the paper says? | The table below, read side by side by me and by five slice reviewers | No statement contradicts the tex. Deviations are listed below. |

Not done: a second, adversarial pass over each finding, an audit of the docs, and a full typo audit of the tex. These were stopped as not worth the cost.

## Statement table

| Tex | Statement | Lean | Status |
|---|---|---|---|
| l.92-105 | Moment channel, relative error as CP order | `haarMoment`, `brickworkMoment`, `MatrixMap.IsCompletelyPositive` on both differences | Same. Lean uses U X U†; Eq. (1) writes U† X U. They agree on the odd-depth circuit. |
| l.116-122 | Brickwork circuit, odd layer first, 2L+1 layers | `brickworkLayer`, `brickworkMoment q 2 m (2*L+1)` | Same for the closed chain. The open chain of l.119 has no Lean counterpart. |
| Theorem, l.126-135 | ε ≤ (1 + c r^L)^n − 1 | `brickworkMoment_cp_bound_of_halfWord_mixing` | Same constants, depth and exponent. Conditional on one χ² hypothesis. |
| Theorem, l.289-309 | Appendix version with Φ^(2L) | same theorem | The appendix circuit has 4L+1 layers. The Lean statement implies it. |
| Eq. (5), l.141 | ε as a maximum over a, b | `brickworkMoment_optimal_error_eq`, `brickworkMoment_relative_error_eq_trace` | Proved, with the maximum over same-parity pairs. The tex ratio is 0/0 on the others. |
| Eq. (6), l.146 | ε as a maximum over a | `brickworkMoment_optimal_error_eq_diagonal` | Proved for depth 2L+1. |
| l.376-398 | P_a algebra, Tr(P_a) | `twoCopySector_mul`, `trace_twoCopySector`, `twoCopySector_mul_swap` | Same, with E_a = P_a / 2^n. Four Π_a identities are not stated separately. |
| Lemma 1 | Γ, parity, π | `twoCopySectorKernel_haar_two_sites`, `twoCopySectorKernel_haarMoment_eq_parityWeight` | Same. The product of Γ is proved for full matchings only. |
| Lemmas 2, 3 | Stationarity, detailed balance | `twoCopySectorKernel_circuitMoment_stationary_parity`, `twoCopySectorKernel_detailedBalance_of_disjoint` | Same. |
| Lemma 4 | χ² identity for the half-word | `brickworkMoment_diagonal_eq_chiSquared` | Same, and covers the odd case the tex promises at l.181. |
| l.711-725 | y₀ = 0, cumulative parities, Λ̂, π̂ | none | Missing. |
| Lemma 5 | A gate on (i, i+1) changes only y_i | `copyRefresh` for an abstract spin model | Not formalized. Γ is never related to `copyRefresh`. |
| Lemmas 6, 7, 8 | Data processing, ancestors, marginal bound | `chiSquared_dataProcessing`, `chiSquared_observation_bound`, `inv_boolean_marginal_le` | Same content, more general. |
| Lemma 9 | E[b^|A_G|] ≤ (1 + (b−1) r^L)^n | `checkerboard_ancestors_pgf_le` | Lean is stronger (exponent n/2, one factor r per layer) and uses a different proof. |
| l.1037-1104 | Assembly | `spinLayers_chiSquared_le`, `DesignBound` | The link from spins to the circuit is missing. |

## Deviations from the tex

1. Lemmas 5 to 9 are proved for spins on `Bool × J` with an arbitrary permutation. This is never specialised to the paper's ring or linked to Γ, and with ordinary periodicity it reaches even-parity sectors only.
2. The tex's pinned coordinates are correct for the open chain: every gate (i, i+1) with 1 ≤ i ≤ n−1 changes only y_i. They fail only at the closed chain's gate (n, 1). The docs describe this as an error in the manuscript and do not offer the open chain as an option.
3. The main-text and appendix theorems differ by a factor 2 in depth. Lean follows the main text. The appendix lemmas as written support only the weaker appendix statement.
4. Lean adds, beyond the paper: real q > 1 in the spin modules, the general permutation, and arbitrary parent maps in the copy process. None restricts the result.

Both chains were checked exactly for n = 2, 4, 6 and q = 2, 3: the bound (1 + c r^L)^(n/2) − 1 holds, and the optimal error equals the diagonal maximum.

## Open decisions

| Decision | Options |
|---|---|
| Geometry | Closed chain with the parity-dependent lift of `BoundaryCorrection.md` (the tex's coordinate paragraph must change), or open chain (the tex's proof as written; needs a non-covering even layer upstream and boundary spins in the copy process). |
| Depth statement | Keep the main-text form (2L+1 layers, r^L), which Lean states. The appendix theorem and Lemma 9 would be rewritten to match. |
| Lemma 5 | It needs a Lean statement for the physical Γ in either geometry. Interior gates can be done now. |

## Tex items for the authors

- l.271: γ = q²/(q²+1) should be q/(q²+1).
- l.664, 820, 1053: (e_xᵀ Λ e_x)² should be (e_xᵀ Λ e_a)².
- l.189: the sum over all x is off by one, because π sums to 1 in each parity sector and to 2 overall.
- l.107-112 and 357-361: the test over PSD pairs is not equivalent to the CP order in general.
- l.588 (μ, ν), l.791 (case text), l.960 (|D|), l.1047-1096 ("=" where "≤" is meant).
