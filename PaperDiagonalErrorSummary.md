# Open-chain proof summary

This follows `main.tex` at revision `7714e0a`. Let $n=2m$, $q\ge2$, and $m\ge1$;
`m` is Lean's parameter for the paper's $n/2$.
The circuit's second moment channel is $\Phi^{(L)}$, with $2L+1$ alternating
matching layers, starting and ending with the odd matching. Set

```math
r=\frac{2q}{q^2+1},\qquad c=\frac{(q+1)^2}{(q-1)^2}.
```

The proof passes through the following objects and identities. All the
open-chain statements below are proved in Lean.

## Operators and the transition matrix

For a bitstring $a$, the paper uses

```math
P_a=\bigotimes_{j=1}^n(I+(-1)^{a_j}F),\qquad
\Pi_a=\frac{P_a}{\mathrm{Tr}\thinspace P_a}.
```

Here $F$ swaps the two copies at one site. The transition matrix is defined by
$\Phi^{(L)}(\Pi_b)=\sum_a\Lambda^{(L)}_{ab}\Pi_a$; rows are outputs and columns
are inputs. Lean's `bitstringProjector q a` is $2^{-n}P_a$, and its
`transitionMatrix q T a b` is
$2^{-n}\mathrm{Tr}(P_aT(\Pi_b))$.
These are code names for the paper's operators and transition coefficients.

Within the parity sector of the input, the stationary distribution is

```math
\pi(a)=\frac{\mathrm{Tr}\thinspace P_a}
 {\sum_{b:\,|b|\equiv|a|\ (2)}\mathrm{Tr}\thinspace P_b}.
```

Every occurrence of $\pi$ inside a divergence below means this probability
law, extended by zero outside the input's parity sector.

## Optimal error and the diagonal identity

**`openBrickworkMoment_optimal_error_le`** is the main theorem:

```math
\begin{aligned}
\varepsilon
&=\inf\{\varepsilon\in\mathbb R:(1-\varepsilon)\Phi_{\mathrm{Haar}}
\preceq_{\mathrm{CP}}\Phi^{(L)}
\preceq_{\mathrm{CP}}(1+\varepsilon)\Phi_{\mathrm{Haar}}\},\\
\varepsilon&\le(1+cr^L)^{n/2}-1.
\end{aligned}
```

[Lean statement](BrickworkDesign/Paper/OpenChain.lean#L28)

The matrix $\widetilde\Lambda$ uses the first $L+1$ matching layers in
chronological order:

```math
\widetilde\Lambda=
\begin{cases}
(\Lambda_{\mathrm{odd}}\Lambda_{\mathrm{even}})^{L/2}\Lambda_{\mathrm{odd}},&L\text{ even},\\
\Lambda_{\mathrm{even}}(\Lambda_{\mathrm{odd}}\Lambda_{\mathrm{even}})^{(L-1)/2}\Lambda_{\mathrm{odd}},&L\text{ odd}.
\end{cases}
```

Its weighted reverse satisfies
$\Lambda^{(L)}=\widetilde\Lambda^{\mathrm{rev}}\widetilde\Lambda$, with
$`(\widetilde\Lambda^{\mathrm{rev}})_{ab}=\pi(a)\widetilde\Lambda_{ba}/\pi(b)`$
within a parity sector.

**`openBrickworkMoment_optimal_error_eq_diagonal`** identifies the optimal
error with two maxima, each attained by a bitstring:

```math
\begin{aligned}
\varepsilon
&=\max_a\left|
\frac{\mathrm{Tr}(\Pi_a\Phi^{(L)}(\Pi_a))}
{\mathrm{Tr}(\Pi_a\Phi_{\mathrm{Haar}}(\Pi_a))}-1\right|\\
&=\max_a\left|\frac{\Lambda^{(L)}_{aa}}{\pi(a)}-1\right|
=\max_a\chi^2(\widetilde\Lambda e_a\Vert\pi).
\end{aligned}
```

[Lean statement](BrickworkDesign/Error/OpenChainError.lean#L529)

**`openBrickworkMoment_diagonal_eq_chiSquared`** proves the equality for each
input $a$, before taking a maximum:

```math
\frac{\Lambda^{(L)}_{aa}}{\pi(a)}-1
=\chi^2(\widetilde\Lambda e_a\Vert\pi)\ge0.
```

Its nonnegative right-hand side allows the absolute value to be removed.
The weighted-reverse factorization and parity support prove the identity.
Normalization of $\widetilde\Lambda e_a$ and $\pi$ makes its right side a
nonnegative probability divergence.
[Lean statement](BrickworkDesign/Error/OpenChainError.lean#L234)

## Cumulative parities and the Bernoulli variable

**`exists_bitstringOfCumulativeParities`** supplies the paper's change of variables:

```math
y_0^{(a)}=0,\qquad y_j^{(a)}=a_1\oplus\cdots\oplus a_j,
\qquad y_n^{(a)}=p,\qquad a_j=y_{j-1}^{(a)}\oplus y_j^{(a)}.
```

Here `p` names the input's conserved total parity in Lean; it is not an extra
restriction. Only $y_1,\ldots,y_{n-1}$ are free.
`extendCumulativeParities` inserts the two fixed boundary values, and `bitstringOfCumulativeParities` maps
back to $a$. [Lean statement](BrickworkDesign/Parity/OpenCoordinates.lean#L92)

In these coordinates, a gate on $(i,i+1)$ changes only $y_i$:

```math
y_i'=\begin{cases}
y_{i-1},&\text{with probability }r/2,\\
y_{i+1},&\text{with probability }r/2,\\
\xi,&\text{with probability }1-r,\quad\xi\sim\mathrm{Bernoulli}(1/2).
\end{cases}
```

`transitionMatrix_gate_cumulativeParities` derives this rule from the Haar gate's
matrix $\Gamma$. `neighborTransition_eq_sum_copyChoice` identifies it with the
three-way choice and an independent fair bit $\xi$; copy branches ignore $\xi$.
`openCumulativeParityLayer` applies the independent updates in one matching
layer. This is the paper's Markov chain in the $y$ basis.
[Coordinate and transition proofs](BrickworkDesign/Parity/OpenCoordinates.lean) ·
[Bernoulli identity](BrickworkDesign/Probability/NeighborTransition.lean)

The paper defines the stationary distribution by relabeling the same law
(*Change of variables to the cumulative parities*, lines 338–340):

```math
\widehat\pi(y^{(a)})=\pi(a).
```

Lean's `openCumulativeParityWeight` stores a **derived unnormalized expression**
for this law, not a new distribution. The paper's trace formula (lines 674–675)
and $a_j=y_{j-1}\oplus y_j$ give

```math
\prod_{j=1}^n(q+(-1)^{y_{j-1}\oplus y_j})
=(q+1)^{n-|a|}(q-1)^{|a|}
=\frac{\mathrm{Tr}(P_a)}{q^n}.
```

With $y_0=0$ and $y_n=p$ fixed, summing over the free coordinates is summing over
the input's parity class. Dividing this product by its sum cancels $q^{-n}$ and
recovers exactly the paper's normalized trace ratio for $\pi$ (line 238).

`transitionMatrix_openLayers_cumulativeParities` identifies the entire product
$\widehat{\widetilde\Lambda}$ with $\widetilde\Lambda$ after this change of
variables. `transitionMatrix_haarMoment_cumulativeParities` identifies the two stationary
laws. Consequently **`chiSquared_openLayers_eq_cumulativeParities`** proves

```math
\chi^2(\widetilde\Lambda e_a\Vert\pi)
=\chi^2(\widehat{\widetilde\Lambda}e_{y^{(a)}}\Vert\widehat\pi).
```

[Product identification](BrickworkDesign/Parity/OpenCoordinates.lean#L421) ·
[Stationary distribution](BrickworkDesign/Parity/OpenCoordinates.lean#L480) ·
[Divergence equality](BrickworkDesign/Parity/OpenCoordinates.lean#L508)

## Random graphs and ancestors

For the $L+1$ layers defining $\widehat{\widetilde\Lambda}$, the graph $G$
records which updates copy a neighbor and which generate a fresh bit. With
$G$ fixed, $\widehat\Lambda_G$ averages over the fresh bits. The output depends
on the input only through its values on the ancestor set $A_G$.
The graph probabilities are the paper's $p(G)$ (line 421):

```math
\widehat{\widetilde\Lambda}=\sum_G p(G)\widehat\Lambda_G.
```

**`layers_eq_sum_graphKernel`** gives the decomposition for general layer matrices.
**`chiSquared_layers_le_sum_ancestors`** combines it with stationarity,
joint convexity, data processing, and the bound on the stationary marginal:

```math
\begin{aligned}
\chi^2(\widehat{\widetilde\Lambda}e_{y^{(a)}}\Vert\widehat\pi)
&\le\mathbb E_G\left[
\frac{1}{\widehat\pi_{A_G}(y^{(a)}|_{A_G})}-1\right]\\
&\le\mathbb E_G[(1+c)^{|A_G|}-1].
\end{aligned}
```

The expectation uses $p(G)$. Lean's reusable graph theorems take `w` and `f` as
choice and conditional auxiliary-bit probabilities. Their expanded graph record
also labels unchanged coordinates; those choices are ignored and sum to one.
This bookkeeping leaves the paper's mixture unchanged and adds no physical
assumption.
[Lean statements](BrickworkDesign/Probability/GraphConvergence.lean)

The paper's `lemma:bound_ancestors_count` states

```math
\mathbb E_G[(1+c)^{|A_G|}-1]\le(1+cr^L)^{n/2}-1.
```

**`graph_pow_ancestors_le`** proves this centered bound with parameters `n` and `L`.
Its process has `L+1` layers and active sets `A t`; `hcard` bounds the eligible
class `(A L)ᶜ` by `n / 2`. The sum of probabilities of copying any given coordinate
is at most $r$. The proof establishes
a joint bound for a set of ancestors; it does not assume that distinct ancestor
events are independent. Reverse ancestry has a one-layer base bound of $1$;
the next `L` induction steps give $r^{kL}$ for $k$ prescribed ancestors. Eligible
initial ancestors lie outside the first chronological matching's updated class.
The theorem handles the cardinality bound and subtraction of one internally.
Its geometric and probability hypotheses are proved for the open chain.
[Lean statement](BrickworkDesign/Probability/RandomGraph.lean#L424)

**`openCumulativeParityLayers_chiSquared_le`** applies that estimate to the
Markov chain in the $y$ basis, giving the uniform bound
$\chi^2\le(1+cr^L)^{n/2}-1$.
[Lean statement](BrickworkDesign/Parity/OpenConvergence.lean#L246)

[`openBrickworkMoment_dual_chiSquared_le`](BrickworkDesign/Error/OpenDesignBound.lean#L29)
transfers this estimate back to every column $\widetilde\Lambda e_a$.
The main theorem combines this shared column bound with the maximum identity
above; `openBrickworkMoment_cp_bound` uses it for the relative CP inequalities.

See the [Guide](docs/Guide.md) for the module map and the few places where the
current manuscript needs a normalization or indexing clarification.
