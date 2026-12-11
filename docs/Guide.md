# Guide to the open-chain proof

This guide follows `main.tex` at manuscript revision `7714e0a`, using its notation,
section titles, and TeX labels. It explains the proved argument and records the
normalization corrections and claims not yet formalized.

## The theorem

For integers $q\ge2$, $m>0$, and $L\ge0$, set $n=2m$. Consider $2L+1$ alternating
layers of independent Haar two-qudit gates on the open chain, starting and ending
with $(1,2),(3,4),\ldots,(n-1,n)$. The circuit's second moment is
$\Phi_{\mathcal E}=\Phi^{(L)}$; the global Haar second moment is $\Phi_{\mathrm{Haar}}$.
The optimal relative error satisfies

```math
\varepsilon_{\mathrm{opt}}
:=\inf\{\varepsilon\in\mathbb R:
(1-\varepsilon)\Phi_{\mathrm{Haar}}\preceq_{\mathrm{CP}}\Phi^{(L)}
\preceq_{\mathrm{CP}}(1+\varepsilon)\Phi_{\mathrm{Haar}}\}
\le(1+cr^L)^{n/2}-1,
\qquad r=\frac{2q}{q^2+1},\quad c=\frac{(q+1)^2}{(q-1)^2}.
```

This is [`openBrickworkMoment_optimal_error_le`](../BrickworkDesign/Paper/OpenChain.lean),
corresponding to **Main result and applications**. The admissible errors have a least,
nonnegative element, proved by
[`openBrickworkMoment_optimal_error_isLeast`](../BrickworkDesign/Error/OpenChainError.lean).
Both total parities and every $L$ are included. The displayed expression bounds the
optimal error; it need not equal it. See [README](../README.md) for the Lean statement.

## The paper's objects and their Lean representations

| Paper notation | Meaning and Lean representation |
|---|---|
| $\Phi_\mu$ | LeanHaar's `momentOp 2`: $`X\mapsto\int(U^\dagger)^{\otimes2}XU^{\otimes2}\,d\mu(U)`$. Products compose maps, with the first physical layer leftmost. `haarProb`, `localGate`, and `openLayer` come from LeanHaar. |
| $P_a,\Pi_a$ | $P_a=\bigotimes_i(I+(-1)^{a_i}F)$ and $\Pi_a=P_a/\operatorname{Tr}P_a$. [`bitstringProjector`](../BrickworkDesign/Circuit/BitstringProjectors.lean) stores $P_a/2^n$, an orthogonal projector. Dividing that stored operator by its trace gives exactly $\Pi_a$. |
| $\Gamma,\Lambda$ | $\Gamma$ is the matrix for one two-site Haar gate. The circuit matrix is defined by $\Phi^{(L)}(\Pi_b)=\sum_a\Lambda^{(L)}_{ab}\Pi_a$. [`transitionMatrix`](../BrickworkDesign/Circuit/TransitionMatrix.lean) computes each coefficient as $2^{-n}\operatorname{Tr}(P_a\Phi^{(L)}(\Pi_b))$. Rows are outputs, columns are inputs; these matrices are real, nonnegative, and column stochastic. |
| $\pi$ | On the input's parity sector, $`\pi(x)=\operatorname{Tr}(P_x)/\sum_{z:\,\lvert z\rvert\equiv\lvert a\rvert\pmod2}\operatorname{Tr}(P_z)`$. [`transitionMatrix_haarMoment_eq_parityWeight`](../BrickworkDesign/Circuit/HaarTransition.lean) identifies this law with the corresponding column of the Haar matrix, which is zero outside that parity sector. |
| $\widetilde\Lambda$ | The matrix of the first $L+1$ matching layers in chronological order on column distributions. Its weighted reverse satisfies $\Lambda^{(L)}=\widetilde\Lambda^{\mathrm{rev}}\widetilde\Lambda$. Lean obtains $\widetilde\Lambda$ from `(circuit (L+1)).dual`; `.dual` is the trace adjoint. |
| $y$ | The cumulative parities are $y_0=0$, $y_j=a_1\oplus\cdots\oplus a_j$, and $y_n=p$, the total parity. The free variables $y_1,\ldots,y_{n-1}$ have Lean index type `Fin (2*m-1)`. [`bitstringOfCumulativeParities`](../BrickworkDesign/Parity/OpenCoordinates.lean) reconstructs $a_j=y_{j-1}\oplus y_j$. |
| $\widehat\Lambda,\widehat\pi$ | Hats denote cumulative-parity coordinates. [`openCumulativeParityWeight`](../BrickworkDesign/Parity/OpenProcess.lean) is the weight $\prod_{j=1}^n(q+(-1)^{y_{j-1}\oplus y_j})$; normalizing its finite sum gives $\widehat\pi$. |
| $\chi^2$ | [`chiSquared`](../BrickworkDesign/Probability/ChiSquared.lean) is $\sum_x\mu(x)^2/\nu(x)-1$, with $x/0=0$ in Lean. For normalized laws and positive reference weights, `chiSquared_eq_sum_sq` gives $\sum_x(\mu(x)-\nu(x))^2/\nu(x)$. When the reference vanishes, the proofs establish that the first law vanishes there too. |

## Proof map

The final proof identifies $\varepsilon_{\mathrm{opt}}$ with the largest divergence
$\chi^2(\widetilde\Lambda e_a\Vert\pi)$, changes to cumulative parities, and bounds
that divergence using the random graph $G$. Each reference to $\pi$ in a divergence
means the normalized law in the input's parity sector.

| Concept and current manuscript location | Lean statements | What is proved |
|---|---|---|
| **The matrix $\Gamma$ and the invariant distribution $\pi$.** *Mapping the design error to a Markov chain*: `eqn:elementary_markov_matrix`, `lemma:invariant_distribution`; appendix *Proof of lemmas*: `eqn:haar_projection`. | [`transitionMatrix_haar_two_sites`, `transitionMatrix_haarMoment_eq_parityWeight`](../BrickworkDesign/Circuit/HaarTransition.lean); [`transitionMatrix_prod_momentOp_stationary_parity`](../BrickworkDesign/Circuit/TransitionDynamics.lean). | The gate matrix is $\Gamma$; the matrices of the layers preserve total parity and $\pi$. |
| **The design error is a diagonal maximum.** *Preliminaries*: `eqn:design_error`; *Mapping the design error to a Markov chain*: `eqn:design_error_markov`; appendix *Second moment and distance to a 2 design*: `app:design_error`. | [`openBrickworkMoment_operator_expansion`, `openBrickworkMoment_cp_iff_entrywise`, `openBrickworkMoment_optimal_error_eq_diagonal`](../BrickworkDesign/Error/OpenChainError.lean); [`openBrickworkMoment_sub_haarMoment`](../BrickworkDesign/Circuit/OpenBrickwork.lean). | The channel is expanded using the $P_a$. CP comparison becomes inequalities on the entries of $\Lambda^{(L)}$. Factorization and weighted Cauchy–Schwarz reduce their maximum to diagonal entries. |
| **The diagonal expression is a $\chi^2$ divergence.** *Mapping the design error to a Markov chain*: `lemma:design_error_chi_square`, `eqn:design_error_chi_square`; appendix *Brickwork circuit architecture*: `lemma:detailed_balance_half_layer`, `lemma:chi_square_distance`. | [`openBrickworkMoment_diagonal_eq_chiSquared`, `openBrickworkMoment_optimal_error_eq_diagonal`](../BrickworkDesign/Error/OpenChainError.lean); [`transitionMatrix_dual`](../BrickworkDesign/Circuit/TransitionMatrix.lean). | $`\Lambda^{(L)}_{aa}/\pi(a)-1=\chi^2(\widetilde\Lambda e_a\Vert\pi)`$, and $`\varepsilon_{\mathrm{opt}}=\max_a\chi^2(\widetilde\Lambda e_a\Vert\pi)`$. |
| **Change to cumulative parities.** *Change of variables to the cumulative parities*: `lemma:elementary_moment_in_y_basis`. | [`exists_bitstringOfCumulativeParities`, `transitionMatrix_gate_cumulativeParities`, `transitionMatrix_openLayer_cumulativeParities`, `transitionMatrix_openLayers_cumulativeParities`, `chiSquared_openLayers_eq_cumulativeParities`](../BrickworkDesign/Parity/OpenCoordinates.lean); [`neighborTransition`](../BrickworkDesign/Probability/NeighborTransition.lean). | The coordinate map is a bijection on each parity sector. A gate changes one $y_j$, replacing it by a neighbor or a fresh random bit. Composing the updates gives $\widehat{\widetilde\Lambda}$ and preserves the divergence. |
| **Decompose into $G$ and random fresh bits.** *Convergence of the Markov chain in the y basis*; appendix *Change of variable and decomposition into two independent stochastic process*: `lemma:decomposition_graph_random_sign`. | [`sampleOpenCumulativeParityLayer_law`, `openCumulativeParityLayer_stationary`](../BrickworkDesign/Parity/OpenProcess.lean); [`openCumulativeParityLayers_eq_sum_graphKernel`](../BrickworkDesign/Parity/OpenConvergence.lean); [`chiSquared_mixture`](../BrickworkDesign/Probability/ChiSquared.lean). | $\widehat{\widetilde\Lambda}$ is the average of the matrices obtained by fixing $G$. Stationarity and joint convexity bound its divergence by the average divergence for a fixed graph. |
| **Reduce to the ancestors $A_G$.** *Convergence of the Markov chain in the y basis*: the unlabeled graph marginal bound and `lemma:bound_marginal_ancestors`; appendix *Reduction to the number of ancestors of the graph*: `lemma:upper_bound_ancestors`, `lemma:lower_bound_pi_ag`. | [`graphOutput_congr`, `chiSquared_graphKernel_le`](../BrickworkDesign/Probability/RandomGraph.lean); [`inv_boolean_marginal_le`](../BrickworkDesign/Probability/BooleanMarginal.lean); [`openCumulativeParityWeight_flip_le`](../BrickworkDesign/Parity/OpenProcess.lean). | For fixed $G$, the output depends on the input only through its values on $A_G$. Data processing gives $\chi^2\le1/\widehat\pi_{A_G}(y\vert_{A_G})-1\le(1+c)^{\lvert A_G\rvert}-1$. |
| **Count ancestors and conclude.** *Convergence of the Markov chain in the y basis*: `lemma:bound_ancestors_count`; appendix *Putting everything together*. | [`graph_subset_ancestors_le`, `graph_choose_ancestors_le`, `graph_pow_ancestors_le`](../BrickworkDesign/Probability/RandomGraph.lean); [`openCopyParent_totalWeight_le`, `openCumulativeParityLayers_chiSquared_le_sum_ancestors`, `openCumulativeParityLayers_chiSquared_le`](../BrickworkDesign/Parity/OpenConvergence.lean); [`openBrickworkMoment_optimal_error_le`](../BrickworkDesign/Paper/OpenChain.lean). | The probability that $k$ prescribed inputs are ancestors is at most $r^{kL}$; at most $m$ inputs can be ancestors. Thus $\mathbb E_G[(1+c)^{\lvert A_G\rvert}]-1\le(1+cr^L)^m-1$, uniformly over the input and its parity. |

### The random update of a cumulative parity

A gate on $(j,j+1)$ changes only $y_j$. With neighboring values $u,v$, the probability
of its new value $b$ is

```math
\frac{1-r}{2}+\frac r2\mathbf1_{b=u}+\frac r2\mathbf1_{b=v}.
```

This is the matrix $\Gamma$ after the change of variables: with probability $r/2$
copy the left neighbor, with probability $r/2$ copy the right, and with probability
$1-r$ take a fresh fair Bernoulli bit.
[`sampleOpenCumulativeParityLayer_law`](../BrickworkDesign/Parity/OpenProcess.lean) proves this representation
of the Haar dynamics. Copying $y_0=0$ or $y_n=p$ produces the fixed boundary value
and no ancestor among the input's free coordinates. On those branches, Lean's
auxiliary fresh-bit variable is forced to the boundary value; the bits sampled on
actual fresh-bit branches remain fair.

For fixed $G$, Lean takes the marginal on the type of assignments to $A_G$ and
pads that assignment to a full input only when needed. This proves the manuscript's
$R_G$ argument without defining another public transition matrix.

## Qualifications when reading the manuscript

**Normalization and support.** The piecewise formula for $\pi$ is normalized on
each parity sector separately. Combining the two laws gives total mass two.
Lean uses the Haar column for the input, extended by zero outside that parity sector.
Cross-parity ratios would have zero denominators; the CP proof instead uses
undivided inequalities there. Within a fixed parity sector the weights are positive.

The revised appendix supplies the centered factorization and Cauchy–Schwarz argument.
Its claim that $\operatorname{Tr}(P_b\Phi_{\mathrm{Haar}}(P_a))$ is constant within a
parity sector needs normalization. For $a,b$ of parity $p$, set
$Z_p=q^n(q^n+(-1)^p)/2$, the dimension of the global symmetric or antisymmetric space.
Then

```math
\operatorname{Tr}(P_b\Phi_{\mathrm{Haar}}(P_a))
=\frac{\operatorname{Tr}(P_a)\operatorname{Tr}(P_b)}{Z_p},
\qquad
\operatorname{Tr}(\Pi_b\Phi_{\mathrm{Haar}}(\Pi_a))=\frac1{Z_p}.
```

The first denominator factors as the geometric mean of the two diagonal
denominators, which suffices for weighted Cauchy–Schwarz. Lean accounts for these
trace factors.

**Expansion of the channel and order of the matrices.** Expanding the full channel
using the $P_a$ requires the complete first and last matchings. Locality alone would
not remove arbitrary operators on untouched sites. The maps used in this expansion
are proved completely positive by their Choi matrices in
[`isCompletelyPositive_of_posSemidef_expansion`](../BrickworkDesign/Error/CompletePositivity.lean).
Checking ordinary positivity alone, as in the appendix's brief justification,
would not suffice. The trace adjoint reverses the $L+1$ matching layers and gives
the weighted transpose of $\widetilde\Lambda$. There is no assumption that
$\widetilde\Lambda$ is itself reversible. The manuscript's
$\Phi^{(L)}=\Psi^\vee\Psi$ is Lean's `C = W * W.dual`, with $\Psi=W^\vee$.

**Coordinates and counting.** The boundary value $y_n=p$ is the total parity already
present in the manuscript. No extra boundary twist or even-parity restriction is
introduced. The equality of divergences for each input preserves the outer maximum
in the design error; the manuscript's transformed display omits that maximum on its
right side. The triple-update matrix uses its explicitly printed basis order,
which differs from the prose's claim of lexicographic order.

Different inputs' events of being ancestors need not be independent. Lean proves
their joint bound using the total probability that a coordinate is copied (at most
$r$) and injective choices of children. Ancestors lie outside the class updated
first. For the physical circuit these are the free even $y$ coordinates, although
the manuscript's counting prose says odd. Their number is at most $m$. The matrix
$\widetilde\Lambda$ has $L+1$ matching layers, while the probability bound uses
$r^L$. The current main-text estimate has exponent $n/2$; older appendix expressions
with exponent $n$, and equalities where an inequality is needed, are not used to
state the formalized bound.

**Finite probability support.** Fixing $G$ can give output laws with zeros. The
data-processing and mixture proofs establish the required support conditions;
they do not assume these laws are strictly positive. The formula defining
`chiSquared` alone would not justify those inequalities.

## Module map

The arrows show the mathematical argument. LeanHaar remains a package dependency.

In the full blueprint graph, light-green boxes mean definitions already available
in Lean. This includes imported definitions from LeanHaar and Physlib, which are
labeled by their library in the blueprint. Color indicates formalization status,
not where the definition was written.

```mermaid
flowchart TD
  Haar[LeanHaar: Haar moments and local circuits] --> Operators[Operators P_a and Pi_a; CP comparison]
  Haar --> Parity[Cumulative parities y]
  Operators --> Parity
  Probability[Finite probability: mixtures and data processing] --> Graph[Graphs G and ancestors A_G]
  Probability --> Marginal[Bounds on marginal probabilities]
  Graph --> Convergence[Convergence in cumulative parities]
  Marginal --> Convergence
  Law[Invariant distribution and random updates] --> Convergence
  Law --> Parity
  Parity --> Columns[Error/OpenDesignBound: circuit column chi-square bound]
  Convergence --> Columns
  Operators --> Final[Optimal design error bound]
  Operators --> CP[Relative CP inequalities]
  Columns --> Final
  Columns --> CP
```

| Responsibility | Modules |
|---|---|
| $P_a$, $\Pi_a$, the matrices $\Gamma,\Lambda$, and Haar averaging | [`Circuit/BitstringProjectors`](../BrickworkDesign/Circuit/BitstringProjectors.lean), [`Circuit/TransitionMatrix`](../BrickworkDesign/Circuit/TransitionMatrix.lean), [`Circuit/HaarTransition`](../BrickworkDesign/Circuit/HaarTransition.lean), [`Circuit/OpenBrickwork`](../BrickworkDesign/Circuit/OpenBrickwork.lean) |
| CP comparison and optimal-error identities | [`Error/CompletePositivity`](../BrickworkDesign/Error/CompletePositivity.lean), [`Error/WeightedReversal`](../BrickworkDesign/Error/WeightedReversal.lean), [`Error/OpenChainError`](../BrickworkDesign/Error/OpenChainError.lean) |
| Finite probability and bounds on $A_G$ | [`Probability/ChiSquared`](../BrickworkDesign/Probability/ChiSquared.lean), [`Probability/FiniteProcess`](../BrickworkDesign/Probability/FiniteProcess.lean), [`Probability/RandomGraph`](../BrickworkDesign/Probability/RandomGraph.lean), [`Probability/BooleanMarginal`](../BrickworkDesign/Probability/BooleanMarginal.lean) |
| Updates of $y$, the law $\widehat\pi$, and the graph proof of convergence | [`Probability/NeighborTransition`](../BrickworkDesign/Probability/NeighborTransition.lean), [`Parity/OpenProcess`](../BrickworkDesign/Parity/OpenProcess.lean), [`Parity/OpenConvergence`](../BrickworkDesign/Parity/OpenConvergence.lean) |
| Change from $a$ to $y$ | [`Parity/OpenCoordinates`](../BrickworkDesign/Parity/OpenCoordinates.lean) |
| The χ² bound for circuit columns and relative CP inequalities | [`Error/OpenDesignBound`](../BrickworkDesign/Error/OpenDesignBound.lean) |
| The optimal design error bound | [`Paper/OpenChain`](../BrickworkDesign/Paper/OpenChain.lean) |

`chiSquared_eq_sum_sq` belongs to `Probability/ChiSquared`;
`ancestor_sample_weights_sum` belongs to `Probability/FiniteProcess`.
`Probability/RandomGraph` is independent of the circuit and its geometry.
`Probability/CopyChoice` contains the shared probabilities for copying a neighbor
or generating a fresh bit. `Parity/OpenConvergence` applies the graph results to
cumulative parities on an open chain, the probability model used by this application.
[`openBrickworkMoment_dual_chiSquared_le`](../BrickworkDesign/Error/OpenDesignBound.lean#L29)
combines the change of variables with that convergence bound for every circuit column.
The final optimal-error theorem combines this result with the maximum-χ² equality.
The CP formulation
[`openBrickworkMoment_cp_bound`](../BrickworkDesign/Error/OpenDesignBound.lean#L50)
reuses the same column bound. Neither final assembly adds a mathematical definition.

## What is not formalized here

- **Perron–Frobenius discussion:** eventual strict positivity and uniqueness are not
  separate Lean theorems. Explicit Haar identification, stationarity, and the
  convergence estimate suffice for the design bound.
- **Operational interpretation:** arbitrary adaptive two-query protocols, quantum
  memory, and feedback are not modeled. The theorem compares second-moment channels
  in CP order.
- **Periodic chain:**
  [`brickworkMoment_cp_bound_of_chiSquared_le`](../BrickworkDesign/Error/DesignBound.lean)
  assumes a convergence bound for its $L+1$ matching layers. The proof in cumulative
  parities with fixed boundary values does not complete the manuscript's *Closed chain*
  construction.
- **Applications:** resource counts, classical shadows, Clifford circuits, and the
  other applications are not part of the proved design bound.

## Rebuilding the blueprints

After `lake build`, with LaTeX, Graphviz, and `leanblueprint` installed, run from
the repository root:

```bash
(cd docs && latexmk -pdf MinimalBlueprint.tex)
(cd blueprint/src && latexmk -output-directory=../print)
(cd blueprint/src && plastex -c plastex.cfg web.tex)
python3 blueprint/link_sources.py
```

The last command links each web blueprint declaration to its Lean source using
compiled declaration locations. Dependency links use the revisions in
`lake-manifest.json`; project links use this repository's `main` branch.
The generated HTML is in `blueprint/web/`; both blueprint PDFs are tracked.
