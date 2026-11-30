# Stochastic bounds: literature and Lean reuse

Surveyed 2026-11-19. The question is which existing results shorten the proof of the **relative-CP two-design bound for periodic brickwork with deterministic alternating layers**, not merely whether logarithmic mixing is known for a related model.

**Recommendation:** use the pinned Mathlib for finite products, stochastic matrices and weighted Cauchy–Schwarz. Prove the small finite χ² and thinning/coalescence lemmas locally. Statlib supplies genuine general divergence theorems, but its current toolchain is newer. The stochastic literature validates the graphical strategy; the inspected mixing theorems do not directly prove our checkerboard χ² estimate. See [Milestones.md](Milestones.md) for the implementation order.

## Code we can reuse immediately

Current project: Lean `4.30.0`, Mathlib `deb47159e3857969498932c93c085cc6550e4e48`, Physlib `d150395878c339df15a7a8d264ec73f352ec88ae`.

| Need | Verified pinned API | What remains |
|---|---|---|
| Independent finite choices | `Fintype.prod_sum`, `Finset.prod_sum`, `Finset.prod_one_add` in [finite sum/product algebra](https://github.com/leanprover-community/mathlib4/blob/deb47159e3857969498932c93c085cc6550e4e48/Mathlib/Algebra/BigOperators/Ring/Finset.lean) | Specialize to survival choices and iterate the bound. No factorial-moment library is needed. |
| Coalescence | `Finset.card_image_le` | Identify parents as the image of the retained lineage set. |
| Square transition kernels | `Matrix.colStochastic`, `mem_colStochastic_iff_sum`, nonnegativity/column-sum lemmas in [Stochastic.lean](https://github.com/leanprover-community/mathlib4/blob/deb47159e3857969498932c93c085cc6550e4e48/Mathlib/LinearAlgebra/Matrix/Stochastic.lean) | Prove membership for our kernels. This is a submonoid, so composition closure is available. |
| Finite χ² data processing and mixtures | `Finset.sq_sum_div_le_sum_sq_div` and `sum_sq_le_sum_mul_sum_of_sq_le_mul` in [finite Cauchy–Schwarz](https://github.com/leanprover-community/mathlib4/blob/deb47159e3857969498932c93c085cc6550e4e48/Mathlib/Algebra/Order/BigOperators/Ring/Finset.lean) | Restrict to positive reference support and handle omitted zero terms using domination. These are scalar engines, not already-proved χ² theorems. |
| Finite laws and sampling | `PMF.ofFintype`, `map`, `bind`, `bernoulli`; finite integral and independence APIs also exist | Use where helpful; avoid unnecessary `ENNReal`/real conversions for an elementary finite-sum proof. |

A compile probe proved the Boolean product identity

`∑ x : ι → Bool, ∏ i, (if x i then r*(1+u) else 1-r) = (1+r*u)^card ι`

using the current imports; an independent reviewer reran it successfully. This verifies the algebraic starting point, not the complete graph recurrence. The scalar inequality and finite-product theorem have only standard Lean axioms in the checked probe.

The pinned Mathlib has KL divergence/chain-rule files, but no general `fDiv` or χ² API was found in the audited probability/information-theory sources. `PMF.binomial` exists; the [measure-level binomial file](https://github.com/leanprover-community/mathlib4/blob/deb47159e3857969498932c93c085cc6550e4e48/Mathlib/Probability/Distributions/Binomial.lean) contains `proof_wanted` entries for expectation and variance. Do not count those entries as proved results.

## External Lean libraries: useful, but not interchangeable

| Library and checked snapshot | Actual reusable mathematics | Decision for this application |
|---|---|---|
| **Statlib**, `af349698`, Lean **4.36.0-rc2** | Implemented general kernel DPI `ProbabilityTheory.fDiv_comp_right_le`, deterministic `fDiv_map_le`, and mixture convexity `fDiv_smul_add_smul_le`. [DPI source](https://github.com/stat-lib/statlib/blob/af3496983daa5d0e4cc18bb05f91f07885db94b1/Statlib/Divergence/FDiv/CompProd.lean), [convexity](https://github.com/stat-lib/statlib/blob/af3496983daa5d0e4cc18bb05f91f07885db94b1/Statlib/Divergence/FDiv/Convex.lean), [toolchain](https://github.com/stat-lib/statlib/blob/af3496983daa5d0e4cc18bb05f91f07885db94b1/lean-toolchain). | Strongest general theorem source. Current imports use newer Mathlib APIs. A χ² specialization still needs the square generator and finite-sum conversion. Consult the proof; do not upgrade our dependency stack solely for this finite use. |
| **TestingLowerBounds**, `6c303c9`, Lean **4.35.0** | Implemented divergence DPI/convexity; [README says it migrated to Statlib](https://github.com/RemyDegenne/testing-lower-bounds/blob/6c303c98977be5a81e5a659823d83038d48a9a04/README.md). | Do not add the obsolete package. The inspected near-pin snapshot `efc296fd` uses Lean 4.29.1 and its map/Jensen path contains [unfinished Jensen proofs](https://github.com/RemyDegenne/testing-lower-bounds/blob/efc296fdd78b569497896492db15a2c81caed38c/TestingLowerBounds/Sorry/Jensen.lean); that route is not a safe shortcut. This is not a claim about every historical route. |
| **LeanInfoTheory**, `2eb80d0`, Lean **4.33.1** | Finite-channel KL DPI, bind/mixture inequalities and support-aware conversion: [DataProcessing.lean](https://github.com/serhatemrecoban/LeanInfoTheory/blob/2eb80d0e746688511618aaefc2624ffa4ae88f6e/LeanInfoTheory/Shannon/SemanticBridge/DataProcessing.lean). | Useful examples of finite interfaces and support handling. KL control does not supply the required χ² upper bound; no dependency addition recommended. |
| **leanamics**, `81fd071`, Lean **4.32.0** | Finite voter/coalescing duality `Voter.transition_dual`, `coalescingKernel` via `Finset.image`, and [independent product expectation](https://github.com/formal-dynamics/leanamics/blob/81fd0712a766bebfe6419a66bfa35f9c0f91e753/dynamics/Dynamics/Distribution.lean). [Duality source](https://github.com/formal-dynamics/leanamics/blob/81fd0712a766bebfe6419a66bfa35f9c0f91e753/voter/Voter/CoalescingDual.lean). | Good finite proof pattern. Its ordinary synchronous voter dynamics and custom Distribution/Kernel types do not directly model our noisy checkerboard chain. Reuse ideas, without importing another probability hierarchy. |
| **Causalean/CausalSmith**, `a7085d8`, Lean **4.33.0** | Actual `chiSqDiv`, product/i.i.d. tensorization, and measurable-equivalence invariance in [ChiSquared.lean](https://github.com/Jiyuan-Tan/CausalSmith/blob/a7085d88d2e4b30003db7097ca374f4718da0f01/Causalean/Stat/Minimax/ChiSquared.lean). | Relevant definitions and absolute-continuity contracts. The inspected file does not supply the needed general kernel DPI/joint convexity; our equilibrium is correlated, so product tensorization does not replace the ancestry proof. Full import closure was not audited. |

Mathlib developments were also checked: [PR #43104](https://github.com/leanprover-community/mathlib4/pull/43104) is an open finite-KL-formula PR; [PR #35349](https://github.com/leanprover-community/mathlib4/pull/35349) records the newer KL DPI now used by Statlib. Neither is an existing χ² solution on our pin. Closed Hellinger/TV proposals were not treated as merged merely because their status was closed.

Current external proof bodies and toolchains were inspected, not compiled together with LeanHaar. A textual absence of placeholders in downloaded current sources is not a transitive axiom audit. No public package or exact theorem is being certified compatible without an import/build check.

## Most relevant mathematical references

| Source and exact location | What it contributes | Why it does not finish the formalization |
|---|---|---|
| **Polyanskiy–Wu**, [§7 author notes](https://people.lids.mit.edu/yp/homepage/data/LN_fdiv.pdf), Definition 7.1, Theorems **7.2–7.3** | Channel data processing and joint convexity for f-divergences; generator `(x−1)²` gives exactly χ². Zero reference mass is treated explicitly. | These general mathematical theorems still need a Lean specialization. The finite Cauchy–Schwarz proof is small enough to avoid general measure machinery. |
| **Cox–Peres–Steif**, [Cutoff for the noisy voter model](https://arxiv.org/pdf/1408.5122), **§3.2, Eq. (3.5)** | Independent copy/refresh graphical construction; backwards paths coalesce and are killed by refreshes. | Main Theorems 1/3 concern continuous-time total variation. They do not cover our deterministic checkerboard schedule and χ² estimate. |
| **Lubetzky–Sly**, [Information percolation and cutoff for the stochastic Ising model](https://arxiv.org/pdf/1401.6065), **Definition 4.1, Lemma 4.2** | A random map depends only on a random support of input coordinates; restrictions control output distance. | Their stated support lemma uses TV. We need the χ² version from joint convexity and DPI, with conditional reference `K_G π̂`. No multiscale cutoff machinery is necessary. |
| **Harremoës–Johnson–Kontoyiannis**, [Thinning, Entropy, and the Law of Thin Numbers](https://arxiv.org/pdf/0906.0690), arXiv **Lemma 3, Eq. (7)**; published Lemma 2.1 | Bernoulli thinning multiplies factorial moments by the appropriate power. | Confirms the alternative factorial route, but the direct generating-function proof removes the need to formalize it here. It does not assert independence of initial-ancestor events. |
| **Guo–Kara–Zhang**, [Layerwise Systematic Scan](https://proceedings.mlr.press/v84/guo18a/guo18a.pdf), **Theorem 1**, §3 Eq. (4), Algorithm 2 | Alternating bipartite Gibbs updates, weighted adjoints and relaxation-time comparison. | Correct schedule structure, but a relaxation/TV comparison is not the explicit χ² bound. Generic conversions can introduce small stationary probabilities. |
| **Belkin–Allen–Clark**, [Apparent Universal Behavior… v2](https://arxiv.org/html/2510.23726v2), **Theorem 1, Appendix A.3–A.9** | The precise relative-design sector/Choi reduction and diagonal reduction under the required invariance/positivity assumptions. | The brickwork logarithmic-depth formula is semi-empirical, not a proved upper bound. Retain our repaired literal-depth palindrome rather than transcribing the displayed layer-word typo. |
| **Belkin–Allen–Clark**, [Absence of censoring inequalities… v2](https://arxiv.org/html/2502.15995v2), **Appendix B, Lemma 3** | Appending a Haar gate preserves or improves multiplicative error by CP composition and Haar absorption. | Applies to terminal composition, not arbitrary insertion of missing interior gates. Useful for the even-depth corollary. |

## Other results checked, with their limitations

| Reference | Useful context; limitation for our target |
|---|---|
| **Heinrich–Haferkamp–Roth–Helsen**, [Anticoncentration is (almost) all you need, v4](https://arxiv.org/html/2510.23719v4), Theorem 1 | Relative **state** 2-design from collision probability, not the worst-sector unitary-design bound. Its PSD-input testing implication does not remove the need for our full CP bridge. |
| **Deneris et al.**, [Exact spectral gaps… v2](https://arxiv.org/html/2408.11201v2), Eq. (17), Theorem 1/Corollary 1 | Exact local identity/swap action and spectral information. Different error metric and layer conventions; the stated design-depth corollary is linear. Do not build the spectral decomposition for this proof. |
| **Dalzell–Hunter-Jones–Brandão**, [Random Quantum Circuits Anticoncentrate in Log Depth](https://arxiv.org/pdf/2011.12277), Theorems 1/5, Appendix B | Periodic brickwork collision bounds and permutation-walk representations. Their observable and absorbing-walk state space differ from the normalized-sector chain. Establishes relevant scaling, not relative-CP sufficiency. |
| **Laracuente**, [Shallow Approximate Unitary Designs… v3](https://arxiv.org/html/2510.08537v3), Corollaries **3.1/A.11** | The 2026 version gives nearly logarithmic **additive diamond-norm** designs for ordinary qubit brickwork, including even periodic registers. It updates older general upper-bound summaries but does not prove the stronger relative-CP claim. |
| **Schuster–Haferkamp–Huang**, [Random unitaries in extremely low depth](https://arxiv.org/html/2407.07754v2), Theorem 1/Corollary 1 | Logarithmic-depth designs for deliberately structured block schedules. Arbitrary interior gate insertion is not justified by a censoring principle. |
| **LaRacuente–Leditzky**, [Approximate Unitary k-Designs from Shallow, Low-Communication Circuits](https://arxiv.org/html/2407.07876v3), Protocol 5.1/Theorem 5.2 | A different overlapping-block protocol and algebra-index route. It would expand the project rather than finish the finite ancestry proof. |
| **Ramadas**, [Mixing of the Noisy Voter Model](https://arxiv.org/pdf/1403.1991), Theorem 3.1 | Logarithmic continuous-time TV mixing. TV is too weak for the requested χ² bound, and the continuous-time schedule differs. |
| **Miller–Peres**, [Uniformity of the uncovered set…](https://arxiv.org/pdf/0912.5523), Proposition 3.2 | An exact χ²/intersection exponential-moment identity for a uniform-product reference. Our correlated equilibrium and shared descendant coins require the inverse-marginal argument instead. |
| **Caddeo–Lubetzky**, [The noisy voter model with general initial conditions](https://arxiv.org/pdf/2507.16188), Theorem 1.1 | Recent TV cutoff results using killed/coalescing walks. “Checkerboard” there describes an initial configuration, not our update schedule. |
| **Tosh**, [Mixing Rates for the Alternating Gibbs Sampler](https://proceedings.mlr.press/v48/tosh16.pdf), Theorem 3 | Alternating-block coupling contraction. Correct kind of schedule, but TV convergence does not supply our χ² bound. |
| **Peres–Winkler**, [Can extra updates delay mixing?](https://arxiv.org/pdf/1112.0603), Theorem 1.1 | Monotone-system censoring. This does not itself supply the explicit χ² bound for the alternating schedule. |
| **Santos**, [Glauber/diffusion-annihilation duality](https://arxiv.org/pdf/cond-mat/9609292), Eqs. (7)–(8), Table 1 | Explicit parity/boundary-condition correspondence. Zero-temperature continuous-time dynamics; not the positive-refresh checkerboard mixing theorem. |

The inspected results explain why “a logarithmic mixing theorem exists” is insufficient: the **distance**, **update schedule**, **boundary sector**, **initial distribution** and **physical-channel identification** must all match. The new application is also not a claim of optimal leading depth constant: the proposed proof has the correct logarithmic order, with its explicitly stated sufficient constants.

## What the survey changes in our plan

The direct generating-function bound is an application-specific deduction, independently checked during this planning task:

\[
\mathbb E[(1+u)^{N_{t+1}}\mid\text{exposed later graph}]
\leq(1+ru)^{N_t},\quad u\geq0.
\]

It follows by bounding coalesced parents by surviving lineages and factoring fresh independent choices. Iterating for all `u≥0` gives the desired `(1+cr^h)^m` bound. The checkerboard invariant, first-layer collapse and independent sampling are now proved in the probability implementation.

Thus the first contribution should be **a small finite generating-function lemma**, followed by the periodic spin identification. A separate quantum branch should prove the actual sector kernel and the conditional relative-CP theorem. We do not need to formalize a general noisy-voter process, continuous-time duality, negative association, spectral cutoff, or general f-divergences.

## Search and verification scope

The search covered the manuscript bibliography and newer arXiv versions; noisy-voter/Ising ancestry, information percolation, systematic scan, thinning and divergence literature; current and historical Lean libraries; and relevant Mathlib PRs. Primary papers, author notes and actual source files were preferred to search summaries. The selected ledger above includes 19 mathematical sources and five external Lean projects, in addition to Mathlib/Physlib.

Independent agents checked the PGF argument, material metric/schedule distinctions, dependency compatibility, the file organization and the pinned API probe. No inspected source supplied a ready-to-import proof of our exact checkerboard bound. This is a scoped search finding, not a global nonexistence or novelty claim. External libraries were not built under their own toolchains, and the final quantum-design theorem is still unformalized; the spin mixing theorem is proved.
