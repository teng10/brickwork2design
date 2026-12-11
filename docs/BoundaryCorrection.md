# Closed chain: the manuscript's additional coordinate

The open-chain theorem is proved. The closed-chain section of the current
`main.tex` introduces $h_0$ and $h_i$ to handle the gate $(n,1)$, but its
ancestor argument and final bound remain unfinished. This document describes
that construction and the remaining formalization work. It replaces the older
proposal here with the manuscript's notation; it does not implement a change.

## Why the gate $(n,1)$ is different

In the open chain, the cumulative parities satisfy

```math
y_0=0,\qquad y_i=a_1\oplus\cdots\oplus a_i,\qquad y_n=p.
```

An interior gate $(i,i+1)$ changes only $y_i$. By contrast, the gate $(n,1)$
can flip both $a_n$ and $a_1$. It then flips every $y_i$ with $1\le i<n$,
while the total parity $y_n=p$ remains fixed.

For four qubits, the even layer sends $0000$ to $1001$ with probability
$9/100$. The cumulative-parity strings change from $00000$ to $01110$.
The theorem `periodic_cumulativeParity_counterexample` verifies this example
in the [boundary tests](../test/BrickworkDesignTest/PeriodicBoundary.lean).
It explains why the open-chain single-coordinate update cannot be applied
unchanged to the closing gate.

## The variables $h_0$ and $h_i$

The manuscript initializes $h_0=0$ and sets

```math
h_i=h_0\oplus y_i,\qquad h_n=h_0\oplus p.
```

If the closing gate flips $(a_n,a_1)$ by the common bit $d$, set
$h'_0=h_0\oplus d$. Since $y'_i=y_i\oplus d$ for $1\le i<n$,

```math
h'_i=(h_0\oplus d)\oplus(y_i\oplus d)=h_i.
```

Thus this gate changes $h_0$ while the interior $h_i$ stay fixed. The proposed
transition in `main.tex` is

```math
h'_0=\begin{cases}
\xi,&\text{with probability }1-r,\quad\xi\sim\operatorname{Bernoulli}(1/2),\\
h_1,&\text{with probability }r/2,\\
h_{n-1}\oplus p,&\text{with probability }r/2,
\end{cases}
\qquad r=\frac{2q}{q^2+1}.
```

The parity in the last branch is necessary: $h_{n-1}\oplus p=h_0\oplus a_n$.
Interior gates use the same neighbor-copying and fresh-bit rule as before,
with $h_n=h_0\oplus p$ at the boundary. This is the manuscript's construction,
not a new boundary parameter.

Recovering $a$ uses $a_i=h_{i-1}\oplus h_i$ for $1\le i\le n$.
Allowing either value of $h_0$ gives two representations of the same $a$,
related by complementing every $h_i$. Consequently the open-chain bijection
proof is not directly reusable.

## What remains to prove

The existing theorem
[`brickworkMoment_cp_bound_of_chiSquared_le`](../BrickworkDesign/Error/DesignBound.lean#L27)
reduces the periodic circuit bound to a uniform $\chi^2$ estimate for the
$L+1$ layers defining $\widetilde\Lambda$. It still assumes that estimate.
Completing the manuscript's route requires:

1. Prove that the updates of $h$ give exactly the Haar transition matrix
   $\Gamma$ on every gate, including $(n,1)$, after mapping back to $a$.
2. Identify a stationary distribution on the $h$ variables whose image is
   the Haar distribution $\pi$ in each parity sector.
3. Prove the graph and ancestor bounds with the parity-dependent copy at
   the boundary. The manuscript's claim about graphs with one ancestor is
   currently unfinished.
4. Transfer the resulting estimate to the distribution on $a$, accounting
   for its two representations, and apply the circuit reduction.

The existing theorem for ordinary neighbor copies around a ring does not
establish these steps: cyclic differences without the parity term always have
even total parity (`ordinary_periodic_walls_even` in the boundary tests).
No unconditional periodic circuit bound is claimed here. Any mathematical
extension beyond `main.tex` remains subject to [the user's guidance](../guidefromuser.md).
