# Brickwork 2-design formalization: readiness and outline

Reviewed source: `/Users/yanting/TexFiles/Brickwork2design/main.tex` (1110 lines), 2026-11-19. Current library: `/Users/yanting/Repositories/lean-haar`, Lean 4.30.0. This is the proof architecture, not a completed Lean proof of the main theorem. The finite probability core and unconditional spin-chain convergence theorem are now implemented; see [Probability.md](Probability.md) for precise status. Manuscript comments are mathematical input, not task instructions.

Implementation order is specified in [Milestones.md](Milestones.md); the sections below describe mathematical dependencies. The [literature survey](Literature.md) records exact reusable results and compatibility limits.

## Readiness verdict

**The physical quantum-to-classical reduction is proved; the full 2-design theorem remains open.** The implemented chain includes sector projectors, the arbitrary-input expansion, real stochastic coefficients, full matching products of the paper's `Γ`, chronological matrix evolution, parity preservation, Haar parity weights, stationarity and disjoint-layer detailed balance. The exact quantum half-word and finite weighted-reverse χ² identities are also proved.

`SectorHalfWord` now completes the parity-restricted assembly: it proves the physical diagonal χ² identity and the conditional all-entry error bound. `SectorCP` proves the CP equivalence; `OptimalError` proves Eqs. (5)–(6), including attainment and equality with the largest physical half-word χ² divergence. `DesignBound` proves the manuscript CP bound conditional on the physical half-word mixing rate. What remains is the quantitative spin-to-sector connection in both parities. The [boundary correction plan](BoundaryCorrection.md) records the verified obstruction and the minimal proposed repair, pending user approval. The outstanding manuscript issue is the periodic spin identification; ancestry counting has been repaired and proved, and literal matching depth is fixed throughout the circuit APIs. Any different setup or added condition requires consultation under [guidefromuser.md](../guidefromuser.md).

The [archived initial plan](history/BrickworkPlan.md) describes an initial implementation. Several of its missing-foundation items are now implemented; consult the current source and LeanHaar's circuit API guide (`docs/Circuits.md` in the LeanHaar repository). The earlier cleanup proposal is not a prerequisite for formalizing this result. Do not introduce a second Haar measure, vectorization, physical circuit, channel hierarchy, or general local-superoperator lift merely to follow that older plan.

## From Eq. (5) to the main bound

1. **Proved:** the CP-optimal error equals the finite sector maximum (Eq. (5)).
2. **Proved:** at depth `2L+1`, it equals the attained diagonal maximum (Eq. (6)) and the largest χ² divergence of the `L+1`-layer physical half-word.
3. **Missing:** connect that physical half-word, in both parity sectors and at the wrap gate, to a spin process for which the graphical mixing argument applies. Then prove its χ² bound `(1+c r^L)^m-1`.
4. **Proved conditionally:** that physical estimate implies the manuscript's CP bound with `(1+c r^L)^(2m)-1`.

The proposed boundary lift corrects an auxiliary statement of `main.tex`; it is not a verbatim implementation of its pinned-coordinate update. It preserves the physical theorem. Approval and the actual lift/intertwining/stationarity/ancestry proofs remain pending; see [BoundaryCorrection.md](BoundaryCorrection.md).

## Precise proposed target

Use **periodic** registers of `n = 2*m` sites, `m ≥ 1`, integer local dimension `q ≥ 2`, and independently sampled Haar gates at every occurrence. Let

\[
D=q^n,\qquad W_d=\operatorname{brickworkMoment}(q,2,m,d),\qquad
H_v=\operatorname{haarMoment}(D,2),
\]
\[
C_d=\operatorname{operatorMap}(W_d),\qquad H=\operatorname{operatorMap}(H_v).
\]

Here `d` counts literal matching layers, starting with the matching `(0,1),(2,3),…`. Both expressions denote ordinary-operator maps; CP is stated after their existing matrix-coordinate equivalence, using Physlib's `MatrixMap.IsCompletelyPositive` on differences.

For `h : ℕ`, the proposed first theorem is

\[
(1-\epsilon_h)H\preceq_{CP}C_{2h+1}\preceq_{CP}(1+\epsilon_h)H,
\quad
\epsilon_h=(1+c r^h)^n-1,
\quad r=\frac{2q}{q^2+1},\quad c=\frac{(q+1)^2}{(q-1)^2}.
\]

This unconditional theorem remains a target. `brickworkMoment_cp_bound_of_halfWord_mixing` in `DesignBound` now proves the displayed CP formula assuming the actual physical half-word χ² bound `(1+c r^h)^m-1`; the weakening of exponent `m` to `2*m` is discharged internally. Proving that physical mixing premise is the remaining substantive step. The target agrees with the main-text word `(AB)^h A`, which has `2h+1` matching layers. The appendix's `(AB)^(2L) A` has `4L+1` matching layers; its `2L` label cannot be reused as literal depth. Do not claim an open-chain result from this periodic proof.

After this theorem, an even-depth corollary follows by composing the preceding odd-depth circuit with one additional CP Haar layer, once its CP property and Haar absorption are proved. For arbitrary depth `d ≥ 1`, this yields the conservative exponent `h = floor((d-1)/2)`. For `0 < ε ≤ 1`, a concrete sufficient odd depth is `2h+1`, where

\[
h=\left\lceil\frac{\log(2cn/\varepsilon)}{\log(1/r)}\right\rceil.
\]

The remaining arithmetic is `n c r^h ≤ ε/2` and `(1+c r^h)^n-1 ≤ exp(n c r^h)-1 ≤ 2n c r^h ≤ ε`. Use the exponential secant bound on `[0,1]`, and prove the positivity and ceiling hypotheses explicitly. The stronger exponent `m` permits replacing `2cn` by `cn` in the numerator. For fixed `q` this gives the logarithmic-depth corollary; the stronger bound improves an additive sufficient-depth term, not the leading logarithmic coefficient. No logarithmic bound is claimed for zero depth.

## What is already proved

| Requirement | Current source and usable declarations | Remaining work |
|---|---|---|
| Local gate placement and register coordinates | `Circuits/Register.lean`; `LocalGate.lean`: `placeUnitary`, `placeUnitary_apply` | Reuse directly. Preserve ordered wrap pair `(n-1,0)`. |
| Actual independent physical ensemble | `Circuit.lean`: `integral_circuitUnitary`, `circuitMoment_endVec`, `circuitChannel_entry` | Reuse; includes arbitrary global inputs and repeated independent occurrences. |
| Placed/global Haar projections and absorption | `HaarMoment.lean`: `gateMoment_mul_self`, `gateMoment_adjoint`, `haarMoment_mul_gateMoment`, `gateMoment_mul_haarMoment` | Circuit absorption is now proved in `Circuit.lean`. |
| Disjoint placement and layer order | `Layer.lean`: `placeUnitary_commute_of_disjoint`, `circuitMoment_comp_perm_of_disjoint`, `circuitMoment_adjoint_of_disjoint` | Idempotence is now `circuitMoment_mul_self_of_disjoint`; the brickwork palindrome is also proved. |
| Literal-depth periodic architecture | `Brickwork.lean`: `brickworkMoment_layers`, `brickworkMoment_two`, matching disjointness/coverage | `brickworkMoment_odd` and `brickworkMoment_adjoint_mul_self` now prove the exact word and half-word factorization. |
| Full-input covering-layer formula | `Layer.lean`: `circuitMoment_eq_weingarten_sum`; `Brickwork.lean`: `circuitMoment_oddEdge`, `circuitMoment_evenEdge` | Completed by `brickworkMoment_sector_reduction` for positive brickwork depth; `2 ≤ q²` follows from `q ≥ 2`. |
| Site permutations and overlaps | `SitePermutation.lean`: `sitePerm_mul`, `sitePerm_const`, `inner_endVec_sitePerm` | Completed in `TwoCopySectors.lean`: exact tensor entries, trace, Hermiticity, orthogonality and completeness. |
| Global two-copy Haar formula | `Moments/k2Moment.lean`: `k2_moment`; `HaarMoment.lean`: `operatorMap_haarMoment` | Completed in `HaarSectors`: explicit coefficients and exact parity-normalized trace weights. |
| Matrix CP machinery | Physlib `QuantumInfo/Channels/Unbundled.lean`: `MatrixMap.IsCompletelyPositive`, `choi_PSD_iff_CP_map`, CP sums/composition/Kraus maps | Completed in `SectorCP`, using the existing coordinate conversion and a PSD Choi-sum proof. |
| Finite stochastic matrix basics | Mathlib `LinearAlgebra/Matrix/Stochastic.lean`: `Matrix.colStochastic`, nonnegativity/column-sum laws, multiplication closure | Reuse for square dynamics; add only the finite divergence/ancestry lemmas needed here. |
| Spin stationarity, ancestry and χ² | `BrickworkDesign`: finite inequalities, exact graph sampling, checkerboard count and unconditional spin χ² bound | Wall projection and transfer to the sector kernel remain; see [Probability.md](Probability.md). |

## Proof outline and interfaces

### 1. Matching projections and the correct half-word

This step is proved in the existing `Circuit`, `Layer`, and `Brickwork` modules. Let `A` and `B` be the vectorized odd/even matching moments. A disjoint matching is self-adjoint and idempotent, and global Haar absorption passes through any schedule. For `M = brickworkMoment q 2 m (h+1)`, the theorems give

\[
W_{2h+1}=M^*M,\qquad W_{2h+1}-H_v=(M-H_v)^*(M-H_v)
\]

as vectorized Hilbert–Schmidt operators. Reverse the half-word and cancel its doubled central projection. The half-word `M` need not itself be self-adjoint, especially when `h+1` is even. The centered factorization supplies positivity and Cauchy–Schwarz for sector matrix elements. This is Hilbert–Schmidt positivity, distinct from CP.

### 2. Two-copy sectors and a full-input reduction

**Proved:** `TwoCopySectors.lean` and `SectorReduction.lean` implement the construction and full-input identity below. They reuse the existing register, `sitePerm`, `endVec` and `operatorMap`. The projection `Q` stays private; `Π_a` is an expression, not a wrapper definition. Sector matrix positivity is now `twoCopySector_posSemidef`; the CP comparison is now proved in `SectorCP`.

The implementation uses existing `sitePerm` to construct the commuting one-site copy swaps and genuine orthogonal projections

\[
E_a=2^{-n}\bigotimes_i(I+(-1)^{a_i}F_i),\quad
w_a=\operatorname{Tr}(E_a)>0,\quad \Pi_a=E_a/w_a.
\]

The exact tensor-entry theorem identifies this operator in the established register/site-permutation representation. Hermiticity, orthogonality, completeness and positive trace are proved. Matrix positivity of `E_a` is now proved in `TwoCopySectors`; positivity after scalar normalization is used in the stochastic argument. The CP interface is now proved in `SectorCP`. The proved trace formula is

\[
w_a=2^{-n}q^n(q+1)^{n-|a|}(q-1)^{|a|}.
\]

The proof uses a private rank-one expression for `Q(X)=∑a Tr(E_a X) Π_a`. The existing covering-layer rank-one Weingarten formula at `k=2` places each matching's input and output vectors in this span. The implementation derives compression on both sides for each matching and every positive-depth brickwork schedule. No generic arbitrary-support superoperator lift is needed.

Use **output-row/input-column** kernels, matching both matrix multiplication and the manuscript: `C(Π_b)=∑a K(a,b) Π_a`. Then the full-input identity is

\[
C(X)=\sum_{a,b}K(a,b)\operatorname{Tr}(E_bX)\Pi_a.
\]

Knowing only the action on `Π_b` does not establish this identity; `QCQ` is the essential bridge.

### 3. The sector kernel and CP comparison

**Proved:** `CircuitStochastic` gives real nonnegative coefficients, unit columns, Mathlib column-stochastic membership, and the physical adjoint formula without conjugation. It holds for arbitrary schedules, including empty and overlapping ones. `HaarSectors` proves the exact local matrix below and the parity-normalized global Haar law. `MatchingSectors` now proves the product of local `Γ` for each full matching; `SectorReduction` proves chronological brickwork coefficient composition. `SectorDynamics` proves parity preservation, stationarity and disjoint detailed balance. `SectorHalfWord` now assembles the parity-restricted χ² argument. `SectorCP` now proves the CP comparison. **Missing:** the quantitative spin connection. Stochastic coefficients alone do not justify multiplying reduced kernels for arbitrary schedules.

The proved local four-state update has order `00,01,10,11`:

\[
\Gamma=\begin{pmatrix}\alpha&0&0&\alpha\\0&1/2&1/2&0\\0&1/2&1/2&0\\\beta&0&0&\beta\end{pmatrix},
\quad\alpha=\frac{(q+1)^2}{2(q^2+1)},\quad\beta=\frac{(q-1)^2}{2(q^2+1)}.
\]

Nonnegativity and unit column sums are proved for every actual circuit. Kernel composition is available under sector compression. Circuit parity preservation is proved. The kernel of each physical full matching is proved exactly equal to the product over its disjoint edges of `Γ(output pair, input pair)`, using the existing covering-layer expansion and factorized sector traces. Thus the physical-to-stochastic identification now includes the full matching, beyond the standalone two-site matrix and `QCQ`. Work separately on the subtype of bitstrings of parity `p`, with

\[
\pi_p(a)=\frac{2(q+1)^{n-|a|}(q-1)^{|a|}}{2^n(q^n+(-1)^p)}.
\]

The global Haar kernel is proved equal to the trace weight normalized within parity and zero across parity, including the exact parity trace sum. `π_p` is a parity-conditioned product weight, not an independent product law. `SectorDynamics` proves stationarity of each parity law for every circuit and trace-weight detailed balance for every disjoint schedule. Within a fixed parity, the trace ratio equals the ratio of the normalized weights.

**Implemented in `SectorCP`:** use `(toEndMatrix d k).conj (operatorMap T)` to obtain a Physlib `MatrixMap`. This expression and its arbitrary-input conversion equation compiled against the current library; no extra matrix-map definition is needed just to state CP. For the full-input sector formula, its Choi matrix is the corresponding sum of `Π_a ⊗ E_b.transpose`: Physlib indexes Choi matrices by output × input. Nonnegative coefficients therefore give CP, using positivity of transposes and Kronecker products. Relative entrywise kernel bounds now imply the two correctly signed CP differences: `C−(1−ε)H` has coefficients `K_C−(1−ε)K_H`, and `(1+ε)H−C` has coefficients `(1+ε)K_H−K_C`. Opposite-parity coefficients vanish exactly; do not divide by their zero Haar coefficient. For the converse, test each CP difference on the positive normalized sector and pair its output with a positive sector projector. Physlib's existing PSD trace-product lemma yields the entrywise bound. No general equivalence between CP order and unamplified PSD-input tests is assumed.

Centered Hilbert–Schmidt positivity and Cauchy–Schwarz reduce same-parity entrywise relative bounds to the maximum diagonal relative error. Record `π_p(a)=w_a/N_p`, where `N_p=∑_{a in parity p}w_a`; the Haar matrix element `Tr(Π_a H(Π_b))=1/N_p` is constant within a parity sector. The exact optimal-error equality is now proved as requested: `brickworkMoment_optimal_error_isLeast` gives an attained finite maximum and its `IsLeast` characterization among CP-admissible errors; `brickworkMoment_optimal_error_eq` identifies their infimum. The maximum ranges over positive Haar entries, equivalently equal-parity pairs. The common factor in `Tr(P_a T(P_b)) = 4^n w_b K_T(a,b)` cancels, giving exactly Eq. (5). No new error definition or nonnegativity assumption is needed. `brickworkMoment_optimal_error_eq_diagonal` now also proves the separate maximum-over-diagonal equality in Eq. (6), with an attained maximum, and identifies it with the largest half-word χ² divergence. `brickworkMoment_diagonal_error_eq_normalized_trace` supplies the paper's exact trace-one `Π_a` formula. This uses the physical `M†M` factorization and weighted Cauchy–Schwarz; self-adjointness alone would not suffice. `weighted_sector_inner_mul` in `SectorKernel.lean` proves the coefficient composition identity; `brickworkMoment_sectorKernel_halfWord` specializes it to the physical half-word. Nonnegative matching kernels already imply matching CP, so no separate CP proof by integrating conjugations is required.

### 4. Reduce diagonal error to finite χ²

`twoCopySectorKernel_adjoint` now proves, for an arbitrary superoperator with a possibly complex sector kernel, the general adjoint identity `K_{T*}(a,b)=(w_a/w_b)·conj(K_T(b,a))`. Physical stochastic kernels are real, so the conjugate disappears; within a parity sector `w_a/w_b=π_p(a)/π_p(b)`. This directly gives the following identity for the half-word `M` (detailed balance and reversal provide an alternative proof):

\[
\frac{K_{M^*M}(a,a)}{\pi_p(a)}-1
=\sum_x\frac{K_M(x,a)^2}{\pi_p(x)}-1
=\chi^2(K_M\delta_a\Vert\pi_p).
\]

The finite real-matrix identity and its uniform relative-entry bound are now proved in `BrickworkDesign.HalfWord`: `weighted_reverse_mul_diagonal` and `abs_weighted_reverse_mul_div_sub_one_le`. They take the explicit weighted reverse relation and normalized columns; they do not assume reversibility or stationarity of the half-word. The physical complex sector/adjoint relation and actual half-word coefficient product are now proved in `SectorReduction.lean`. Realness, stochasticity and Haar parity weights are now proved. Circuit parity preservation and stationarity are also proved. The parity-restricted application is now proved in `SectorHalfWord`: `brickworkMoment_diagonal_eq_chiSquared` and `brickworkMoment_entrywise_le_of_chiSquared`. Their public statements use actual circuit and global-Haar columns on the existing bitstrings; the support restriction stays inside the proof. The second theorem gives `|K_full(a,b)-K_H(a,b)|≤ε K_H(a,b)`, including the zero entries across parity, from uniform physical half-word χ² bounds. This works for either parity of `h`; it does not assume `M` reversible. Reuse Mathlib's `Matrix.colStochastic` for square dynamics; marginalization and graph reconstruction can use rectangular finite matrices with explicit nonnegative entries and unit column sums. Prove the few finite-sum χ² facts actually needed: deterministic pushforward/data processing, joint convexity, and point-mass divergence. The pinned `Finset.sq_sum_div_le_sum_sq_div` provides the weighted Cauchy–Schwarz engine; restrict to positive support and handle zero terms using domination. Use support-aware statements (`μ ≪ ν` on a finite set, or sums over positive support). Graph-conditioned laws can have zero probabilities even though `π_p` has full support. Real division by zero must not silently stand in for absolute continuity.

### 5. Resolve the paper's wall/sector connection

The implemented spin model now has ordinary periodicity `y_(i+n)=y_i` and no boundary-twist or copy-offset parameter. Its Gibbs law, local copy/refresh sampling, stationarity, and mixing bound are proved.

For ordinary periodic spins, the candidate walls `a_i=y_(i-1) XOR y_i` necessarily have even parity. Proving the appropriate stationary pushforward and update intertwining is still required, and this construction alone does not settle the paper's odd sector.

The manuscript instead uses pinned cumulative coordinates `y_0=0`. At the periodic wrap gate, changing `a_1` and `a_n` can change all interior cumulative coordinates. The exact four-qubit transition `0000→1001` with probability `9/100` and its cumulative coordinates are now Lean-checked; see [BoundaryCorrection.md](BoundaryCorrection.md). This identification must be resolved faithfully to the manuscript; it is not supplied by the present local spin theorem. The full target in this outline remains unchanged. Consult the user before adding a new model, hypothesis, or restriction to address this gap.

### 6. Finite random graph and the corrected ancestry estimate

Use a finite product of independent choices at the updated space-time vertices: refresh, copy-left, copy-right, followed by independent fresh bits. This construction is proved to have exactly the spin layer's transition kernel. For a fixed graph, the output depends on the input only through the distinct surviving ancestor coordinates `A_G`. Factor that conditional channel through restriction to `A_G`. Joint convexity and data processing give

\[
\chi^2(\widehat K\delta_y\Vert\widehat\pi)
\leq\mathbb E_G[\widehat\pi_{A_G}(y|_{A_G})^{-1}-1].
\]

The reference law for a fixed graph is `K_G π̂`; it need not equal `π̂`. Compare these two conditional laws before averaging.

A single spin flip changes two adjacent walls. The stationary weight ratio is between `c⁻¹` and `c`. Summing over completions and then patterns on a subset gives

\[
\widehat\pi_S(z)^{-1}\leq(1+c)^{|S|}=b^{|S|}.
\]

The general finite Boolean marginal lemma is already proved; no independence of the stationary spins is needed.

For `h+1` chronological matching layers, trace **all output coordinates** backwards. After the first reverse layer, the surviving set is exactly its untouched checkerboard sublattice, of size `m`: every updated output either refreshes or points to that sublattice, whose own outputs are already present. At each of the remaining `h` reverse layers, every current lineage is updated. Conditional on the later exposed graph, distinct lineages encounter independent Bernoulli-`r` survival choices. Surviving parents may coalesce, which only decreases their number.

For implementation, use the direct generating-function inequality instead of factorial moments. For every `u≥0`, if `B` counts surviving lineages before coalescence,

\[
\mathbb E[(1+u)^{N_{t+1}}\mid\text{later exposed layers}]
\leq\mathbb E[(1+u)^B\mid\text{later exposed layers}]
=(1+ru)^{N_t}.
\]

The equality is finite product factorization for fresh independent survival indicators. Thus `F_(t+1)(u)≤F_t(ru)` for `F_t(u)=E[(1+u)^{N_t}]`. Induct simultaneously for all nonnegative `u` to obtain

\[
\mathbb E[(1+c)^{N_h}]\leq(1+cr^h)^m\leq(1+cr^h)^n.
\]

Formalize this with finite sums over unexposed layer choices. For `h=0`, the initial count is `N_0=m`; there is no preceding layer or thinning round. No independence of initial-ancestor events is asserted. Keep the stronger exponent `m=n/2` as the natural estimate, then weaken to `n` for the manuscript corollary.

The earlier reviewed factorial-moment derivation remains a valid alternative: `E[choose(N_h,k)]≤choose(m,k)r^(hk)`. It is not a required second implementation. The generating-function route uses less combinatorial infrastructure and was independently checked during the implementation/literature planning.

Both routes require the same checkerboard invariant, conditional independence at distinct space-time vertices, and coalescence monotonicity. State them for alternating schedules; arbitrary repeats of one matching do not give a fully active thinning step. Numerical checks cannot replace these proofs.

### 7. Assemble and validate

Assembly remains conditional on resolving stage 5 for the full manuscript target; the current spin result is not an even-sector replacement for that target.

Combine stages 1–6 into the stated CP inequalities, then connect them to `integral_brickworkUnitary`, so the theorem concerns the actual sampled circuit. For even depth, reuse the proved literal-depth successor recursion (`brickworkMoment_sectorKernel_succ`) and propagate relative kernel inequalities through the extra nonnegative stationary matching kernel; then reuse the CP bridge. Equivalently, compose the two CP differences with the matching map. Add the explicit logarithmic-depth corollary after its arithmetic lemmas are proved.

Keep reusable projection/schedule lemmas in existing Circuits modules. Put the reusable two-copy sector and matrix CP bridge beside those APIs. Keep parity spins, graphical ancestry, rate constants and the final result in this standalone `BrickworkDesign` package. Small finite-probability lemmas can start locally and be promoted only when their genuinely general interfaces are stable. No broad folder migration is needed first.

The public result should take only `q`, `m`, literal depth and their dimension hypotheses. Users should not have to supply a spin lift, matching coverage witnesses, a graph, or a vectorization. Expose a reusable relative-CP approximation proposition, and one theorem about the existing brickwork moment/ensemble; avoid parallel circuit/channel definitions.

## Acceptance gates

1. Freeze the exact source/dependency snapshot and compile the existing prerequisites. Do not overwrite concurrent edits or update dependencies for this audit.
2. Prove the small matrix-coordinate CP adapter and full-input sector formula before claiming a channel-level design theorem. Check an asymmetric test kernel to catch a transpose error.
3. Prove the periodic spin intertwining and checkerboard ancestral recurrence before committing to the quantitative rate. Check `n=2`, `n=4`, both parity sectors, and `h=0,1,2` as regressions, not proofs.
4. Prove the final theorem with no opaque gap assumptions, `sorry`, custom axioms or `native_decide`. Run the relevant builds, tests and axiom guards; distinguish these from merely compiling prerequisite probes.

## Historical outline review and pre-implementation validation

Three separate audits covered the complete manuscript, current Lean prerequisites, and the proposed stochastic repair. A further independent cross-check reviewed the integrated outline, the findings of the other audits, and relevant actual source declarations. It confirmed the repaired half-word count and even-depth extension, and required two amendments now included: Physlib's output-first Choi factor order, and an explicit physical matching-kernel product identity. The reviewers found no remaining conceptual objection to the repaired route, subject to proving its stated lemmas. This is not a certification of the original manuscript or a Lean proof of convergence.

Validation performed on 2026-11-19:

- All eight current Circuits sources, Haar, Weingarten, WeingartenInverse, k2Moment and the Circuits regression module passed individual `lake env lean -DwarningAsError=true` checks (13 files). These use existing compiled imports; this was not a clean rebuild.
- A combined Circuits/Physlib CP import probe passed. The existing `LinearEquiv.conj` expression above and its arbitrary-input equation compiled, so the missing work is the CP comparison proof, not a new matrix-map carrier. Selected circuit, two-copy, Choi and Kraus theorem axiom checks reported only `propext`, `Classical.choice` and `Quot.sound`.
- Finite transition-matrix checks covered `n=2,4,6`, `q=2,3,5`, both parity sectors and `h=0,…,4` (90 cases). Stationarity, projection to the wall chain, the palindrome/chi-square identity and the stronger candidate bound passed, with floating residuals below `1.6e-15`. Subset-valued ancestry factorial checks through `h=6` also passed. The lead reran the check script. These are numerical regressions, not proofs.
- Manuscript and supplied-source hashes were unchanged through the audit. No Lean or manuscript source was edited, and no dependencies were updated.

Claude Fable (`claude-fable-5-1`) independently reviewed the proposed outline and found its repaired argument sound, including the stronger exponent `m`. Its feedback is preserved in [BrickworkFableReview.txt](reviews/BrickworkFableReview.txt); the exact draft supplied is [BrickworkFableReviewInput.txt](reviews/BrickworkFableReviewInput.txt). It received only the proposed outline, not manuscript or repository source, so its assessment concerns reasoning and architecture, with library availability treated as reported premises. The full-source payload was blocked by automatic approval review; the reduced, explicitly requested outline-only review was approved and completed.

Two independent agents then verified Fable's findings. Accepted improvements now appear above: the direct adjoint-kernel identity, kernel-level stationarity/even-depth proof, explicit graphical-kernel equality, stronger estimate followed by the original corollary, and simpler logarithmic arithmetic. The final plan also includes the independently verified existing matrix conversion and Mathlib stochastic-matrix API.

Two formula slips in Fable's prose were corrected rather than copied: its arbitrary complex adjoint formula omitted conjugation, and its sentence combining the two CP differences used the upper-difference sign for both. The correct formulas are explicit in stages 3–4. Also, its description of the original detailed-balance route as using the “wrong lemma” was too strong: that proof route is valid; the direct adjoint identity is a simplification. These do not invalidate its assessment of the proposed proof. No remaining conceptual disagreement was identified. These historical outline reviews did not establish a Lean convergence theorem; the later spin-chain proof is recorded in [Probability.md](Probability.md), and the wall/circuit transfer remains.

Implementation-planning update (2026-11-19): the direct generating-function route above replaces factorial-moment bookkeeping in the implementation milestones. Independent reviewers checked this simplification. Fable reviewed the earlier, equivalent factorial-moment derivation; its input/output files remain unchanged. At that planning stage, no Lean source proof or dependency was added.

The historical outline reviews above predate the user-requested removal of twist machinery. They remain records of the earlier proposal, not approval to restore it.
