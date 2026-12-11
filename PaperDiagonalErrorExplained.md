# From relative 2-design error to the paper’s χ² formula

This document expands the first two reduction lemmas in
[PaperDiagonalErrorSummary.md][summary]. It explains their mathematical
statements, the objects appearing in them, and how those objects and proofs
are represented in Lean.

Throughout, the circuit is the manuscript's **open chain** on $n=2m$ qudits,
with $q\ge2$, $m>0$, and $L\in\mathbb N$. Its full depth is $2L+1$ individual
matching layers. In particular, $L=0$ is included. We use the paper's
$\Phi_{\mathcal E}$, $\Phi_{\mathrm{Haar}}$, $P_a$, $\Pi_a$,
$\Lambda^{(L)}$, and $\widetilde\Lambda$ notation.

The two lemmas establish exact equalities. They turn the optimal relative
2-design error into a finite probability problem:

```math
\varepsilon_{\mathrm{opt}}
=\max_a\left|\frac{\Lambda^{(L)}_{aa}}{\pi(a)}-1\right|
=\max_a\chi^2(\widetilde\Lambda e_a\Vert\pi_a).
```

Here $\pi_a$ is the Haar probability law in the parity class of $a$,
extended by zero outside that class, and $\pi(a)=\pi_a(a)$.
The quantitative mixing estimate comes later.
The Lean excerpts and local source links below follow the current repository.
Dependency links are pinned to the versions used by this project. The names and
notation follow the paper; the projector normalization is explained explicitly.

## 1. The optimal error is the maximum diagonal error

**Lean theorem:** [`openBrickworkMoment_optimal_error_eq_diagonal`][optimal].

### 1.1 Mathematical statement

The relative CP error is defined by

```math
\varepsilon_{\mathrm{opt}}
=\inf\left\{\varepsilon\in\mathbb R:
(1-\varepsilon)\Phi_{\mathrm{Haar}}
\preceq_{\mathrm{CP}}\Phi_{\mathcal E}
\preceq_{\mathrm{CP}}(1+\varepsilon)\Phi_{\mathrm{Haar}}
\right\}.
```

For the open brickwork circuit, the theorem proves

```math
\boxed{
\begin{aligned}
\varepsilon_{\mathrm{opt}}
&=\max_{a\in\{0,1\}^n}
\left|\frac{\Lambda^{(L)}_{aa}}{\pi(a)}-1\right|\\
&=\max_{a\in\{0,1\}^n}
\chi^2(\widetilde\Lambda e_a\Vert\pi_a).
\end{aligned}}
```

Both maxima are over all input bitstrings, including both parities. The
reference law in the second line depends on the input's parity.
The diagonal maximum is attained: there exists a bitstring $a_*$ such that

```math
\varepsilon_{\mathrm{opt}}
=\left|\frac{\Lambda^{(L)}_{a_*a_*}}{\pi(a_*)}-1\right|.
```

In the paper's normalized-operator notation, this is also

```math
\boxed{
\varepsilon_{\mathrm{opt}}
=\max_a
\left|
\frac{\operatorname{Tr}(\Pi_a\,\Phi_{\mathcal E}(\Pi_a))}
     {\operatorname{Tr}(\Pi_a\,\Phi_{\mathrm{Haar}}(\Pi_a))}
-1
\right|.}
```

The named Lean theorem states the equalities using $\Lambda^{(L)}$ and χ².
The adjacent theorem
[`openBrickworkMoment_diagonal_error_eq_normalized_trace`][trace-bridge]
supplies the exact bridge to this last trace formula, including positivity
of its denominator.

The content is stronger than testing a few selected inputs: these diagonal
tests determine the least error in the **complete-positivity comparison of
the entire channels**.

### 1.2 Definitions used in the statement

#### The circuit and the Haar moment

The one-copy Hilbert space is

```math
\mathcal H=(\mathbb C^q)^{\otimes n},
\qquad \dim\mathcal H=q^n.
```

The second-moment channels act on operators on $\mathcal H^{\otimes2}$.
For a probability measure $\mu$ on $U(q^n)$, LeanHaar uses the Heisenberg
convention

```math
\Phi_\mu(X)
=\int (U^\dagger)^{\otimes2}XU^{\otimes2}\,d\mu(U).
```

This is [`momentOp 2 μ`][moment]. The $2$ counts copies.
[`haarProb d`][haar] is Haar probability measure on $U(d)$, so

```math
\Phi_{\mathrm{Haar}}
=\Phi_{\operatorname{Haar}(U(q^n))}.
```

Every local gate is sampled independently from Haar on $U(q^2)$.
[`localGate q block`][local-gate] embeds that two-site unitary into the
whole register, acting as identity on the other sites. Thus the Lean expression

~~~lean
momentOp 2 ((haarProb (q ^ 2)).map (localGate q block))
~~~

is the second-moment channel of one embedded two-qudit Haar gate.
Here $q^2$ is the local unitary dimension; it is separate from the
copy count $2$ in `momentOp`.

The paper's two matchings are

```math
\begin{aligned}
\mathrm{odd}&:\ (1,2),(3,4),\ldots,(n-1,n),\\
\mathrm{even}&:\ (2,3),(4,5),\ldots,(n-2,n-1).
\end{aligned}
```

The even matching leaves sites $1$ and $n$ idle. There is no wrap gate.
[`openLayer m t`][open-layer] gives these pairs, using site indices
$0,\ldots,n-1$ and layer indices starting at $0$.
Consequently an even Lean layer index selects the paper's odd matching.
There are $m$ gates in that matching and $m-1$ in the shifted matching.

Writing their moments as $\Phi_{\mathrm{odd}}$ and
$\Phi_{\mathrm{even}}$, the full channel is

```math
\Phi_{\mathcal E}
=\Phi^{(L)}
=(\Phi_{\mathrm{odd}}\circ\Phi_{\mathrm{even}})^L
  \circ\Phi_{\mathrm{odd}}.
```

In each Lean statement, `circuit depth` is a **local abbreviation** for a
product of layer moments, each itself a product of gate moments.
`List.ofFn` enumerates the finite indices and `.prod` forms those products.
Multiplication of these matrix maps means composition, with the first
physical layer on the left in the Heisenberg convention.
There is no additional public definition named `openBrickworkMoment` to unfold.
[`momentOp_openBrickwork`][ensemble]
proves that this product is the moment of the independently sampled circuit.

#### The operators $P_a$ and $\Pi_a$

Let $F$ swap the two copies of one site's $\mathbb C^q$.
For $`a=(a_1,\ldots,a_n)\in\{0,1\}^n`$, the paper defines

```math
P_a=\bigotimes_{i=1}^n\bigl(I+(-1)^{a_i}F\bigr),
\qquad
\Pi_a=\frac{P_a}{\operatorname{Tr}(P_a)}.
```

The bit $a_i$ selects $I+F$ or $I-F$: the symmetric or antisymmetric
subspace of the two copies at site $i$. It does not select $I$ or $F$
separately. The basic identities are

```math
P_aP_b=2^n\delta_{ab}P_a,
\qquad \sum_aP_a=2^nI,
\qquad
\operatorname{Tr}(P_a)=q^n\prod_{i=1}^n(q+(-1)^{a_i})>0.
```

The strict positivity uses $q\ge2$. Thus $\Pi_a$ is positive and has trace
one, although it is generally not a projector.

**Translation to Lean.** [`bitstringProjector q a`][sector] stores $P_a/2^n$,
which is an orthogonal projector. Its [trace is strictly positive][sector-positive].
The normalization

~~~lean
(bitstringProjector q a).trace⁻¹ • bitstringProjector q a
~~~

is exactly $\Pi_a$: the factor $2^n$ cancels. This implementation choice
introduces no new mathematical object into the argument below.

#### The matrices $\Gamma$ and $\Lambda$

The paper's $\Gamma$ describes the action of one Haar two-site gate on
$\Pi_{00},\Pi_{01},\Pi_{10},\Pi_{11}$. Multiplying the matrices for the gates
and matching layers gives $\Lambda^{(L)}$, characterized by

```math
\Phi^{(L)}(\Pi_b)=\sum_a\Lambda^{(L)}_{ab}\Pi_a,
\qquad
\Lambda^{(L)}_{ab}
=\frac{1}{2^n}\operatorname{Tr}\bigl(P_a\Phi^{(L)}(\Pi_b)\bigr).
```

The row $a$ is the output bitstring; the column $b$ is the input bitstring.
For the physical maps here, $\Lambda^{(L)}_{ab}$ is the probability of
outcome $a$ when the input is $\Pi_b$ and the output is measured by the
projectors $P_a/2^n$.

[`transitionMatrix q T a b`][kernel] computes
$2^{-n}\operatorname{Tr}(P_aT(\Pi_b))$ for any linear map $T$. The definition
allows complex entries. For products of physical gates, Lean proves
[realness, nonnegativity, and unit column sums][stochastic]. The `.re`
in the theorems extracts these real coefficients without losing information.

Since $\Pi_a=P_a/\operatorname{Tr}P_a$, we also have

```math
\operatorname{Tr}\bigl(\Pi_a\Phi^{(L)}(\Pi_a)\bigr)
=\frac{2^n}{\operatorname{Tr}P_a}\Lambda^{(L)}_{aa}.
```

The same factor $2^n/\operatorname{Tr}P_a$ appears for Haar averaging and
cancels in the ratio used to define the error. The normalization also matters
in the manuscript’s Cauchy–Schwarz argument: within a fixed parity sector,
$\operatorname{Tr}(\Pi_b\Phi_{\mathrm{Haar}}(\Pi_a))$ is constant, whereas
$\operatorname{Tr}(P_b\Phi_{\mathrm{Haar}}(P_a))$ carries the additional factor
$\operatorname{Tr}P_a\operatorname{Tr}P_b$.

#### Parity and the Haar distribution $\pi$

Write $p(a)=|a|\bmod2$ and $`S_p=\{x\in\{0,1\}^n:p(x)=p\}`$.
Every gate matrix preserves parity. The global swap has eigenvalue
$(-1)^{p(a)}$ on the range of $P_a$, and Haar averaging does not mix
the global symmetric and antisymmetric subspaces.

For clarity about the parity in a probability law, write

```math
\pi_a(x)=
\begin{cases}
\displaystyle\frac{\operatorname{Tr}P_x}
 {\sum_{y\in S_{p(a)}}\operatorname{Tr}P_y},&x\in S_{p(a)},\\[6pt]
0,&x\notin S_{p(a)}.
\end{cases}
\qquad \pi(a)=\pi_a(a)>0.
```

This is the paper's $\pi$, restricted to the input's parity sector and
extended by zero. Its normalization denominator is

```math
\sum_{y\in S_p}\operatorname{Tr}P_y
=\frac{(2q)^n\bigl(q^n+(-1)^p\bigr)}{2}.
```

[`transitionMatrix_haarMoment_eq_parityWeight`][haar-sector] proves
that Haar averaging has precisely these coefficients:

```math
\Phi_{\mathrm{Haar}}(\Pi_a)=\sum_x\pi_a(x)\Pi_x.
```

The Lean statements use the existing Haar matrix directly, without a
separate definition of $\pi_a$. The subscript in this explanation makes
its normalization explicit. Combining the paper's values $\pi(x)$ from
both parity sectors gives total mass two; each parity sector separately
gives a probability law. Every sum divided by Haar weights below is
restricted to the input's parity sector.

#### The distribution $\widetilde\Lambda e_a$ and complete positivity

The matrix $\widetilde\Lambda$ describes $L+1$ matching layers.
Let $e_a$ be the unit column vector concentrated at $a$, and set
$\mu_a=\widetilde\Lambda e_a$, so $\mu_a(x)=\widetilde\Lambda_{xa}$.
It is a probability law supported on $S_{p(a)}$.
Section 2 explains the matrix order, its Lean trace-dual representation,
and the precise definition of $\chi^2(\mu_a\Vert\pi_a)$.

For two maps $S,T$, the relation $S\preceq_{\mathrm{CP}}T$ means that
$T-S$ is completely positive. A map $M$ is completely positive when
$`M\otimes\mathrm{id}_r`$ sends positive semidefinite matrices to positive
semidefinite matrices for every finite ancilla dimension $r$.
Lean reuses Physlib's
[`MatrixMap.IsCompletelyPositive`][cp-definition].
The two inequalities defining $`\varepsilon_{\mathrm{opt}}`$ are therefore
represented by complete positivity of the two difference maps.

### 1.3 The actual Lean statement

The following is the [declaration's statement][optimal], with its proof omitted:

~~~lean
theorem openBrickworkMoment_optimal_error_eq_diagonal {q m : ℕ}
    (hq : 2 ≤ q) (hm : 0 < m) (L : ℕ) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp 2 ((haarProb (q ^ 2)).map (localGate q block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth =>
        (List.ofFn fun g => Φ (openLayer m t g)).prod).prod
    let C := circuit (2 * L + 1)
    let H := momentOp 2 (haarProb (q ^ (2 * m)))
    let χ := fun a : Fin (2 * m) → Bool => chiSquared
      (fun x => (transitionMatrix q (circuit (L + 1)).dual x a).re)
      (fun x => (transitionMatrix q (momentOp 2 (haarProb (q ^ (2 * m)))) x a).re)
    let D := fun a : Fin (2 * m) → Bool =>
      |(transitionMatrix q (circuit (2 * L + 1)) a a).re /
        (transitionMatrix q (momentOp 2 (haarProb (q ^ (2 * m)))) a a).re - 1|
    let εopt := sInf {ε : ℝ |
      MatrixMap.IsCompletelyPositive (C - ((1 - ε : ℝ) : ℂ) • H) ∧
      MatrixMap.IsCompletelyPositive (((1 + ε : ℝ) : ℂ) • H - C)}
    εopt = sSup (Set.range D) ∧ εopt = sSup (Set.range χ) ∧
      IsGreatest (Set.range D) εopt
~~~

Here is how to read the parts that differ from handwritten notation:

| Lean expression | Mathematical meaning |
|---|---|
| `Fin (2 * m) → Bool` | A bitstring $`a\in\{0,1\}^n`$; `true` selects $I-F$. |
| `let Φ := …` | One embedded gate moment, not the whole circuit channel. |
| `let C := circuit (2 * L + 1)` | $\Phi_{\mathcal E}$. |
| `let H := momentOp 2 (haarProb …)` | $\Phi_{\mathrm{Haar}}$. |
| `let D := …` | $D(a)=\lvert\Lambda^{(L)}_{aa}/\pi(a)-1\rvert$. |
| `let χ := …` | $\chi(a)=\chi^2(\mu_a\Vert\pi_a)$. |
| `((1 ± ε : ℝ) : ℂ) • H` | Scale the complex-linear map $H$ by the real scalar $1\pm\varepsilon$. |
| `sInf {ε : ℝ \| …}` | The infimum of all errors satisfying both CP inequalities. |
| `sSup (Set.range D)` | The supremum of the finite set $`\{D(a):a\in\{0,1\}^n\}`$. |
| `IsGreatest (Set.range D) εopt` | Some bitstring attains $\varepsilon_{\mathrm{opt}}$, and every value indexed by a bitstring is at most it. |

The index type is finite and nonempty, so these suprema are maxima.
The three parts joined by `∧` assert the two equalities and attainment.
There is no extra `ε ≥ 0` condition in the infimum.
The proof establishes a least admissible error; this is not an infimum
over an empty set. The adjacent
[`openBrickworkMoment_chiSquared_max_isLeast`][least]
records both attainment of the χ² maximum and that it satisfies the CP
sandwich and is no larger than any other admissible error.

At the operator level, the matrix row/column type is
`Fin 2 → Fin (q ^ (2 * m))`: a basis configuration of two copies of the
whole register. It has $(q^n)^2$ elements.
This is distinct from the bitstring index type of $\Lambda^{(L)}$.

### 1.4 Why the diagonal tests determine the whole CP error

There are three mathematical ingredients behind the Lean proof.

**First, expand the channel using the $P_a$.**
The first and last layers are the full odd matching, covering every site.
They allow the proof to expand the action on every matrix $X$ as

```math
\Phi_{\mathcal E}(X)
=\sum_{a,b}\Lambda^{(L)}_{ab}
  \frac{\operatorname{Tr}(P_bX)}{2^n}\Pi_a.
```

The [Lean theorem proving this expansion][sector-expansion] does not
assume that $X$ is already in the span of the $P_a$.
Haar has the analogous expansion with coefficients $\pi_b(a)$.
The complete matchings are essential: a gate acting only on part of a
register leaves arbitrary operators on the untouched sites.

**Second, inequalities on matrix entries are equivalent to the CP comparison.**
Every map

```math
X\longmapsto\frac{\operatorname{Tr}(P_bX)}{2^n}\Pi_a
```

is completely positive. It measures the positive effect $P_b/2^n$ and
prepares the positive state $\Pi_a$. Lean proves the general assertion
by a positive Choi matrix in
[`isCompletelyPositive_of_posSemidef_expansion`][cp-expansion].
Consequently, if

```math
(1-\varepsilon)\pi_b(a)
\le\Lambda^{(L)}_{ab}
\le(1+\varepsilon)\pi_b(a)
\quad\text{for every }a,b,
```

the two difference maps have expansions with nonnegative coefficients
and are completely positive. Conversely, applying the CP inequalities
to $\Pi_b$ and testing with $P_a/2^n$ gives these scalar inequalities.

For opposite parities both entries are zero. For equal parities,
$\pi_b(a)=\pi(a)>0$. Thus the least CP error is the largest relative
entrywise error within the parity sectors.

**Third, factor $\Lambda^{(L)}$ using $\widetilde\Lambda$.**
For $a,b$ of the same parity, the factorization explained in Section 2 gives

```math
\frac{\Lambda^{(L)}_{ab}}{\pi(a)}-1
=\sum_{x\in S_{p(a)}}
  \frac{(\mu_a(x)-\pi_a(x))(\mu_b(x)-\pi_a(x))}
       {\pi_a(x)}.
```

The same reference law can be used for both columns because
$\pi_a=\pi_b$ within one parity class.
Weighted Cauchy–Schwarz therefore gives

```math
\left|\frac{\Lambda^{(L)}_{ab}}{\pi(a)}-1\right|^2
\le
\chi^2(\mu_a\Vert\pi_a)\,
\chi^2(\mu_b\Vert\pi_b).
```

Every entry is controlled by the largest column χ².
For $a=b$, the identity in the second requested lemma identifies the diagonal
deviation with exactly that χ², which is nonnegative.
Hence the diagonal maximum, the χ² maximum, and the least CP error coincide.

In Lean, [the finite weighted Cauchy–Schwarz estimates][halfword-estimates]
provide the Cauchy–Schwarz step.
[`prod_momentOp_cp_iff_chiSquared_le_of_factorization`][cp-chi]
packages the equivalence

```math
\text{CP sandwich at }\varepsilon
\quad\Longleftrightarrow\quad
\forall a,\ \chi^2(\mu_a\Vert\pi_a)\le\varepsilon.
```

The [general optimal-error theorem][generic-optimal] then uses finite
maxima and the least-element property. The two requested open-chain theorems
reuse the same general identity; the first does not call the second open-chain
declaration by name.
The open-chain theorem supplies the expansion using $P_a$,
the factorization of $\Lambda^{(L)}$, and the reversed circuit, and applies that result.
It does not assume that self-duality alone implies diagonal optimality.

## 2. Each diagonal deviation is the χ² divergence of $\widetilde\Lambda e_a$

**Lean theorem:** [`openBrickworkMoment_diagonal_eq_chiSquared`][diagonal].

### 2.1 Mathematical statement

For every input bitstring $a$,

```math
\boxed{
\frac{\Lambda^{(L)}_{aa}}{\pi(a)}-1
=\chi^2(\widetilde\Lambda e_a\Vert\pi_a).}
```

Equivalently, with $\mu_a(x)=\widetilde\Lambda_{xa}$,

```math
\begin{aligned}
\frac{\Lambda^{(L)}_{aa}}{\pi(a)}-1
&=\sum_{x\in S_{p(a)}}\frac{\mu_a(x)^2}{\pi_a(x)}-1\\
&=\sum_{x\in S_{p(a)}}
   \frac{(\mu_a(x)-\pi_a(x))^2}{\pi_a(x)}
\ge0.
\end{aligned}
```

The named Lean declaration states the equality with `chiSquared`.
The nonnegativity displayed here is a consequence of the probability
normalization and the centered-square expression; it is not a separate
conjunct in that declaration.
It explains why the absolute value in the first lemma can be removed.

The left side compares a **return probability after the full circuit**
with its Haar value. The right side measures how far the **whole
distribution $\widetilde\Lambda e_a$** is from the Haar law in that parity.
The equality connects these two quantities exactly.

### 2.2 The additional definitions: $\widetilde\Lambda$, trace dual, and χ²

The operators $\Pi_a$, matrix convention, and Haar distribution are those in
Section 1.2. The new ingredient is the order of the shorter circuit.
The paper defines

```math
\widetilde\Lambda=
\begin{cases}
\Lambda^{(L/2)},&L\text{ even},\\
\Lambda_{\mathrm{even}}\Lambda^{((L-1)/2)},&L\text{ odd},
\end{cases}
\qquad
\Lambda^{(j)}=(\Lambda_{\mathrm{odd}}\Lambda_{\mathrm{even}})^j
\Lambda_{\mathrm{odd}}.
```

In both cases it contains $L+1$ individual matching layers.
The exponent $L/2$ in the even case counts pairs of matching layers:
$\Lambda^{(L/2)}$ has $L+1$ layers, not $L/2$ individual layers.

Let $W=\texttt{circuit}(L+1)$ be the Heisenberg product for the first
$L+1$ physical layers. Its trace dual $W^\vee$ is characterized by

```math
\operatorname{Tr}(A\,W(B))
=\operatorname{Tr}(W^\vee(A)\,B).
```

This is Physlib's [`MatrixMap.dual`][dual-definition].
Each Haar matching layer is self-dual, so taking the dual reverses
the order of the layers. The matrix describing these $L+1$ matching layers on probability columns is

```math
\widetilde\Lambda_{xa}
=\frac{1}{2^n}\operatorname{Tr}\bigl(P_xW^\vee(\Pi_a)\bigr),
\qquad \mu_a(x)=\widetilde\Lambda_{xa},
```

where $W^\vee$ denotes the trace dual. This is the paper's matrix
$\widetilde\Lambda$.

For example, when $L=1$ the full product is
$\Lambda_{\mathrm{odd}}\Lambda_{\mathrm{even}}\Lambda_{\mathrm{odd}}$.
The coefficients of $W$ form
$\Lambda_{\mathrm{odd}}\Lambda_{\mathrm{even}}$, whereas
$\widetilde\Lambda=\Lambda_{\mathrm{even}}\Lambda_{\mathrm{odd}}$.
On a column $e_a$, the rightmost factor acts first: the latter product
applies the odd matching and then the even matching.

This explains the expression in both Lean statements:

~~~lean
transitionMatrix q (circuit (L + 1)).dual x a
~~~

It means

~~~lean
transitionMatrix q ((circuit (L + 1)).dual) x a
~~~

The `.dual` applies to the **channel**.
It is not an ordinary transpose operation on the matrix of coefficients.
The relation between these coefficient matrices is a *weighted* transpose,
derived below.

For normalized probability laws supported on one parity class, the usual
χ² divergence is

```math
\chi^2(\mu\Vert\nu)
=\sum_{x:\nu(x)>0}\frac{(\mu(x)-\nu(x))^2}{\nu(x)}
=\sum_{x:\nu(x)>0}\frac{\mu(x)^2}{\nu(x)}-1,
```

provided $\nu(x)=0$ implies $\mu(x)=0$.
The second equality uses $\sum_x\mu(x)=\sum_x\nu(x)=1$.
The application's [existing finite definition][chi-definition] is:

~~~lean
noncomputable def chiSquared {X : Type*} [Fintype X] (μ ν : X → ℝ) : ℝ :=
  ∑ x, μ x ^ 2 / ν x - 1
~~~

This is a real-valued formula on finite functions, not a new probability
distribution structure. Its definition alone does not impose normalization
or the support condition and does not encode infinite divergence.
In Lean's real arithmetic, division by zero is totalized to zero.

In the present application, both laws vanish outside $S_{p(a)}$,
and $\pi_a$ is positive inside it. Thus the full-bitstring sum in Lean
agrees with the ordinary divergence on the supported parity class.
The proof establishes that support fact; it does not use division by zero
as a replacement for it.

### 2.3 The actual Lean statement

The source calls the depth parameter `h`; it is the same parameter
called $L$ in this document. Its [statement][diagonal], with proof omitted, is:

~~~lean
theorem openBrickworkMoment_diagonal_eq_chiSquared {q m : ℕ} (hq : 2 ≤ q) (hm : 0 < m)
    (h : ℕ) (a : Fin (2 * m) → Bool) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp 2 ((haarProb (q ^ 2)).map (localGate q block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth =>
        (List.ofFn fun g => Φ (openLayer m t g)).prod).prod
    (transitionMatrix q (circuit (2 * h + 1)) a a).re /
        (transitionMatrix q (momentOp 2 (haarProb (q ^ (2 * m)))) a a).re - 1 =
      chiSquared
        (fun x => (transitionMatrix q (circuit (h + 1)).dual x a).re)
        (fun x => (transitionMatrix q (momentOp 2 (haarProb (q ^ (2 * m)))) x a).re)
~~~

The left side reads the diagonal entry $\Lambda^{(L)}_{aa}$ and divides
by the Haar diagonal entry, which is $\pi(a)>0$.
The two arguments of `chiSquared` are the entire column of the
matrix $\widetilde\Lambda$ and the entire Haar column for input `a`.
Taking `.re` makes them functions
`(Fin (2 * m) → Bool) → ℝ`, the type required by `chiSquared`.

Only the physical assumptions `2 ≤ q` and `0 < m` are supplied by the caller.
The stochasticity, parity support, and factorization properties are proved
from the circuit construction; they are not extra hypotheses of this theorem.

### 2.4 Proof, with the corresponding Lean steps

**Step 1: factor the full circuit.**
The self-dual, idempotent matching layers give

```math
\Phi_{\mathcal E}=W\circ W^\vee.
```

Each factor contains $L+1$ matching layers. The repeated middle matching
collapses by idempotence, leaving $2L+1$ layers.
[`openBrickworkMoment_mul_dual_self`][factorization] proves this channel
identity. The [corresponding matrix identity][kernel-factorization]
uses preservation of the span of the $P_a$ to obtain

```math
\Lambda^{(L)}=\widetilde\Lambda^{\mathrm{rev}}\widetilde\Lambda,
\qquad
\widetilde\Lambda^{\mathrm{rev}}_{ax}
=\frac{1}{2^n}\operatorname{Tr}\bigl(P_aW(\Pi_x)\bigr).
```

**Step 2: identify the reversed factor.**
The trace-dual identity and $\Pi_a=P_a/\operatorname{Tr}P_a$ give

```math
\begin{aligned}
\widetilde\Lambda^{\mathrm{rev}}_{ax}
&=\frac{\operatorname{Tr}(P_aW(P_x))}
        {2^n\operatorname{Tr}P_x}\\
&=\frac{\operatorname{Tr}(W^\vee(P_a)P_x)}
        {2^n\operatorname{Tr}P_x}\\
&=\frac{\operatorname{Tr}P_a}{\operatorname{Tr}P_x}
  \frac{\operatorname{Tr}(P_xW^\vee(\Pi_a))}{2^n}\\
&=\frac{\operatorname{Tr}P_a}{\operatorname{Tr}P_x}
  \widetilde\Lambda_{xa}.
\end{aligned}
```

For $a,x$ of the same parity, their trace ratio equals
$\pi(a)/\pi_a(x)$. Hence

```math
\widetilde\Lambda^{\mathrm{rev}}_{ax}
=\frac{\pi(a)}{\pi_a(x)}\widetilde\Lambda_{xa}
\qquad(x\in S_{p(a)}).
```

[`transitionMatrix_dual`][kernel-dual] proves this weighted transpose
formula. The trace pairing is bilinear, so no complex conjugation appears.
The argument does not assume that $\widetilde\Lambda$ is reversible:
$\widetilde\Lambda^{\mathrm{rev}}$ and $\widetilde\Lambda$ need not be equal.

**Step 3: take the diagonal entry.**
Parity preservation lets us restrict the matrix-product sum:

```math
\begin{aligned}
\frac{\Lambda^{(L)}_{aa}}{\pi(a)}-1
&=\frac{1}{\pi(a)}
  \sum_{x\in S_{p(a)}}\widetilde\Lambda^{\mathrm{rev}}_{ax}\widetilde\Lambda_{xa}-1\\
&=\sum_{x\in S_{p(a)}}
  \frac{\widetilde\Lambda_{xa}^2}{\pi_a(x)}-1\\
&=\chi^2(\widetilde\Lambda e_a\Vert\pi_a).
\end{aligned}
```

The finite algebra is proved in
[`weighted_reverse_mul_diagonal_of_support`][supported-diagonal].
This algebraic identity only needs the support and weighted-reversal
relations; normalization is needed to interpret its right side as a
nonnegative probability divergence.
[`transitionMatrix_diagonal_eq_chiSquared_of_factorization`][generic-diagonal]
supplies the physical matrices and the support of the Haar distribution.
The open-chain theorem applies this general result with the actual
reversed gate product and factorization of $\Lambda^{(L)}$.

**Step 4: recover the centered-square expression.**
Both $\mu_a$ and $\pi_a$ sum to $1$ on $S_{p(a)}$, so

```math
\begin{aligned}
\sum_{x\in S_{p(a)}}
\frac{(\mu_a(x)-\pi_a(x))^2}{\pi_a(x)}
&=\sum_{x\in S_{p(a)}}\frac{\mu_a(x)^2}{\pi_a(x)}
 -2\sum_{x\in S_{p(a)}}\mu_a(x)
 +\sum_{x\in S_{p(a)}}\pi_a(x)\\
&=\sum_{x\in S_{p(a)}}\frac{\mu_a(x)^2}{\pi_a(x)}-1.
\end{aligned}
```

Every term on the left is nonnegative. This gives
$\Lambda^{(L)}_{aa}/\pi(a)-1\ge0$, and therefore

```math
\left|\frac{\Lambda^{(L)}_{aa}}{\pi(a)}-1\right|
=\frac{\Lambda^{(L)}_{aa}}{\pi(a)}-1
=\chi^2(\mu_a\Vert\pi_a).
```

The two requested lemmas thus finish the reduction from the optimal
relative CP error to the largest $\chi^2(\widetilde\Lambda e_a\Vert\pi_a)$.
The subsequent results in the summary change to cumulative-parity
coordinates and bound this divergence by $(1+cr^L)^{n/2}-1$, where
$r=2q/(q^2+1)$ and $c=(q+1)^2/(q-1)^2$.
That quantitative estimate is not an assumption of either lemma explained here.

[summary]: PaperDiagonalErrorSummary.md
[optimal]: BrickworkDesign/Error/OpenChainError.lean#L529
[trace-bridge]: BrickworkDesign/Error/OpenChainError.lean#L567
[sector]: BrickworkDesign/Circuit/BitstringProjectors.lean#L27
[sector-positive]: BrickworkDesign/Circuit/BitstringProjectors.lean#L67
[kernel]: BrickworkDesign/Circuit/TransitionMatrix.lean#L35
[stochastic]: BrickworkDesign/Circuit/CircuitStochastic.lean#L83
[haar-sector]: BrickworkDesign/Circuit/HaarTransition.lean#L147
[ensemble]: BrickworkDesign/Circuit/OpenBrickwork.lean#L43
[least]: BrickworkDesign/Error/OpenChainError.lean#L494
[sector-expansion]: BrickworkDesign/Error/OpenChainError.lean#L186
[cp-expansion]: BrickworkDesign/Error/CompletePositivity.lean#L31
[halfword-estimates]: BrickworkDesign/Error/WeightedReversal.lean#L41
[cp-chi]: BrickworkDesign/Error/OptimalError.lean#L217
[generic-optimal]: BrickworkDesign/Error/OptimalError.lean#L295
[diagonal]: BrickworkDesign/Error/OpenChainError.lean#L234
[chi-definition]: BrickworkDesign/Probability/ChiSquared.lean#L25
[factorization]: BrickworkDesign/Circuit/OpenBrickwork.lean#L112
[kernel-factorization]: BrickworkDesign/Error/OpenChainError.lean#L162
[kernel-dual]: BrickworkDesign/Circuit/TransitionMatrix.lean#L321
[supported-diagonal]: BrickworkDesign/Error/WeightedReversal.lean#L129
[generic-diagonal]: BrickworkDesign/Error/DiagonalError.lean#L137
[moment]: https://github.com/teng10/Lean-Haar/blob/832bd031bc3964b965820bc35bc43c99a805245b/LeanHaar/Moment.lean#L98
[haar]: https://github.com/teng10/Lean-Haar/blob/832bd031bc3964b965820bc35bc43c99a805245b/LeanHaar/Haar.lean#L72
[local-gate]: https://github.com/teng10/Lean-Haar/blob/832bd031bc3964b965820bc35bc43c99a805245b/LeanHaar/Circuits/LocalGate.lean#L28
[open-layer]: https://github.com/teng10/Lean-Haar/blob/832bd031bc3964b965820bc35bc43c99a805245b/LeanHaar/Circuits/Layer.lean#L430
[cp-definition]: https://github.com/leanprover-community/physlib/blob/af04d60bcd7618af849ff511e0a19d77f709937e/QuantumInfo/Channels/Unbundled.lean#L233
[dual-definition]: https://github.com/leanprover-community/physlib/blob/af04d60bcd7618af849ff511e0a19d77f709937e/QuantumInfo/Channels/Dual.lean#L34
