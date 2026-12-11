# Key theorems in the open-chain 2-design proof

This is a reading guide to `openBrickworkMoment_optimal_error_le`, following the
[minimal blueprint](MinimalBlueprint.pdf). Each numbered step gives the mathematics,
the exact Lean statement, its definitions, and its role in the proof. Proof bodies
are omitted from the statement excerpts; the final assembly is shown in full.
Each **Definitions used** summary links the mathematical objects needed to read that
statement. Local `let` bindings and theorem parameters are identified separately;
they do not introduce new repository definitions. Supporting lemmas are linked where they are used. The final proof uses Step 4
and `openBrickworkMoment_dual_chiSquared_le`, which combines Steps 5, 7 and 10.
The other steps explain the results behind those reductions.

The result concerns an **open chain** of $n=2m$ qudits, with $q\ge2$, $m>0$ and
$L\ge0$. There are $2L+1$ alternating matching layers of independent Haar gates.
Write

```math
r=\frac{2q}{q^2+1},\qquad c=\frac{(q+1)^2}{(q-1)^2}.
```

The goal is the bound

```math
\varepsilon_{\mathrm{open}}
:=\inf\{\varepsilon\in\mathbb R:
(1-\varepsilon)\Phi_{\mathrm{Haar}}\preceq_{\mathrm{CP}}\Phi^{(L)}
\preceq_{\mathrm{CP}}(1+\varepsilon)\Phi_{\mathrm{Haar}}\}
\le (1+cr^L)^{n/2}-1.
```

Here $A\preceq_{\mathrm{CP}}B$ means that $B-A$ is completely positive. The proof
passes through three statements:

```math
\varepsilon_{\mathrm{open}}
=\max_a\chi^2(\widetilde\Lambda e_a\Vert\pi)
=\max_a\chi^2(\widehat{\widetilde\Lambda}e_{y^{(a)}}\Vert\widehat\pi)
\le(1+cr^L)^m-1.
```

As in the paper, $\pi$ and $\widehat\pi$ mean the stationary laws in the
parity sector of the input under discussion. Both parities are included.
Mathematical displays use the manuscript's notation; any additional parameters
needed to read a general Lean theorem are identified as such below. The [README](../README.md) explains the main statement itself;
the [Guide](Guide.md) records the manuscript's normalization and indexing issues.

## Definitions shared by the statements

For a bitstring $`a\in\{0,1\}^n`$, let $F$ swap the two copies of one site and set

```math
P_a=\bigotimes_{i=1}^n(I+(-1)^{a_i}F),\qquad
\Pi_a=\frac{P_a}{\mathrm{Tr}\thinspace P_a},\qquad
\mathrm{Tr}\thinspace P_a=q^n\prod_{i=1}^n(q+(-1)^{a_i}).
```

| Lean expression | Mathematical meaning |
|---|---|
| `momentOp 2 μ` | $`X\mapsto\int(U^\dagger)^{\otimes2}XU^{\otimes2}\,d\mu(U)`$, imported from LeanHaar. |
| `haarProb d` | Haar probability on $U(d)$, imported from LeanHaar. |
| `localGate q block` | Embed a gate on the two distinct sites selected by `block : Fin 2 ↪ Fin n`. |
| `openLayer m t g` | Gate `g` of matching layer `t`; even `t` selects $(0,1),(2,3),\ldots$, odd `t` the shifted matching without a wrap gate. |
| [`bitstringProjector`](../BrickworkDesign/Circuit/BitstringProjectors.lean#L27) | `bitstringProjector q a` is **$P_a/2^n$**. Its trace normalization is exactly $\Pi_a$. |
| [`transitionMatrix`](../BrickworkDesign/Circuit/TransitionMatrix.lean#L35) | `transitionMatrix q T a b` is $2^{-n}\mathrm{Tr}(P_aT(\Pi_b))$. Rows are outputs; columns are inputs. |
| [`chiSquared`](../BrickworkDesign/Probability/ChiSquared.lean#L25) | `chiSquared μ ν` is $\sum_z\mu(z)^2/\nu(z)-1$. |
| `T.dual` | The trace adjoint: $`\mathrm{Tr}(Y\,T(X))=\mathrm{Tr}(T^\vee(Y)\,X)`$, imported from Physlib. |

The `Φ` and `circuit` appearing below are **local `let` bindings**, not further
assumptions or public definitions. `Φ block` is one embedded Haar gate's second
moment; `circuit d` composes its first `d` matching layers. `List.ofFn` enumerates
the finite indices, and `.prod` multiplies the corresponding matrices or maps.
Lean uses zero-based site indices; the paper uses $1,\ldots,n$.

In the Heisenberg convention, `circuit d` has the first physical layer on the
left. The matrix governing chronological evolution of column distributions for
the first $L+1$ layers is therefore

```math
\widetilde\Lambda
=\mathrm{transitionMatrix}\bigl((\mathrm{circuit}(L+1))^\vee\bigr).
```

`.dual` reverses those layers; it is neither an inverse nor entrywise complex
conjugation. Transition coefficients are defined over $\mathbb C$, so the Lean
probability statements take their real parts with `.re`. For these circuits the
coefficients are real, nonnegative and column stochastic.

For the probability laws used here, `chiSquared` agrees with the centered
definition $\sum_{z:\nu(z)>0}(\mu(z)-\nu(z))^2/\nu(z)$.
This uses normalization and support: $\mu(z)=0$ wherever $\nu(z)=0$.
Lean's division by zero is zero; the supporting inequalities prove their support
conditions rather than interpreting an unsupported input as infinite divergence.

## 1. A Haar gate gives the transition matrix Γ

**Mathematics.** For the two-site Haar channel, in the order $00,01,10,11$,

```math
\Gamma=
\begin{pmatrix}
\alpha&0&0&\alpha\\
0&\tfrac12&\tfrac12&0\\
0&\tfrac12&\tfrac12&0\\
\beta&0&0&\beta
\end{pmatrix},\qquad
\alpha=\frac{(q+1)^2}{2(q^2+1)},\quad
\beta=\frac{(q-1)^2}{2(q^2+1)}.
```

Each column is the distribution of the output label. Only its input parity
matters, and that parity is preserved.

**Lean statement:** [`transitionMatrix_haar_two_sites`](../BrickworkDesign/Circuit/HaarTransition.lean#L163).

```lean
theorem transitionMatrix_haar_two_sites {q : ℕ} (hq : 2 ≤ q)
    (a b : Fin 2 → Bool) :
    transitionMatrix q (momentOp 2 (haarProb (q ^ 2))) a b =
      if (a 0 ^^ a 1) = (b 0 ^^ b 1) then
        if a 0 = a 1 then
          ((q : ℂ) + if a 0 then -1 else 1)^2 / (2 * ((q : ℂ)^2 + 1))
        else 1 / 2
      else 0
```

**Definitions used.**

| Lean expression | Meaning here |
|---|---|
| [`haarProb (q ^ 2)`][def-haarProb] | Haar probability on the two-site unitary group $U(q^2)$. |
| [`momentOp 2`][def-momentOp] | The second moment of that measure, acting on two copies of the two-site register. |
| [`transitionMatrix`][def-transitionMatrix] | The coefficient $2^{-2}\mathrm{Tr}(P_aT(\Pi_b))$; its entries form $\Gamma$ here. |
| [`bitstringProjector`][def-bitstringProjector] | The operators used inside that coefficient: $P_a/4$ for two sites; their trace normalization is $\Pi_a$. |

**Reading the code.** `a b : Fin 2 → Bool` are the output and input labels.
`^^` is XOR, so the outer `if` tests equal parity. If the output bits agree,
the inner `if a 0 then -1 else 1` distinguishes $11$ from $00$; otherwise the
coefficient is $1/2$. The expression on the left is the existing Haar moment's
transition coefficient: Γ is derived from Haar averaging.

**Use in the proof.** This is the local calculation behind the layer matrices
and the neighbor-copying rule in Step 6.

## 2. Haar averaging identifies the stationary reference law

**Mathematics.** For input $b$, the Haar column is

```math
\pi(a)=
\begin{cases}
\displaystyle\frac{\mathrm{Tr}\thinspace P_a}
 {\sum_{z:\,|z|\equiv|b|\pmod2}\mathrm{Tr}\thinspace P_z},
 & |a|\equiv|b|\pmod2,\\
0,&\text{otherwise}.
\end{cases}
```

This is a probability law on the input's parity class, extended by zero to the
other class. It is not one law with total mass two.

**Lean statement:** [`transitionMatrix_haarMoment_eq_parityWeight`](../BrickworkDesign/Circuit/HaarTransition.lean#L147).

```lean
theorem transitionMatrix_haarMoment_eq_parityWeight {n q : ℕ}
    (hq : 2 ≤ q) (hn : 0 < n) (a b : Fin n → Bool) :
    transitionMatrix q (momentOp 2 (haarProb (q ^ n))) a b =
      if (∏ i, if a i then (-1 : ℂ) else 1) = (∏ i, if b i then (-1 : ℂ) else 1) then
        (bitstringProjector q a).trace /
          (∑ c : Fin n → Bool with
            (∏ i, if c i then (-1 : ℂ) else 1) = (∏ i, if b i then (-1 : ℂ) else 1),
              (bitstringProjector q c).trace)
      else 0
```

**Definitions used.**

| Lean expression | Meaning here |
|---|---|
| [`haarProb (q ^ n)`][def-haarProb], [`momentOp 2`][def-momentOp] | The global Haar second moment on $n$ sites. |
| [`transitionMatrix`][def-transitionMatrix] | Column `b` of its matrix is the stationary law $\pi$. |
| [`bitstringProjector`][def-bitstringProjector] | Its trace is $2^{-n}\mathrm{Tr}\thinspace P_a$; the ratio of these traces gives the normalized parity-sector weight. |

**Reading the code.** The products of signs encode $(-1)^{|a|}$ and
$(-1)^{|b|}$. The filtered sum in the denominator runs only over the matching
parity. Replacing $P_a$ by `bitstringProjector q a` scales every trace by the
same $2^{-n}$, which cancels in the ratio. This theorem allows any positive
number `n` of sites; the application takes `n = 2*m`.

**Use in the proof.** It identifies the Haar reference in every later χ²
expression. Stationarity under circuit gates is separately established by
[`transitionMatrix_prod_momentOp_stationary_parity`](../BrickworkDesign/Circuit/TransitionDynamics.lean#L121); in cumulative
parities it is [`openCumulativeParityLayer_stationary`](../BrickworkDesign/Parity/OpenProcess.lean#L321).

## 3. The transition matrix determines the whole channel

**Mathematics.** For every input operator $X$,

```math
\Phi^{(L)}(X)
=2^{-n}\sum_{a,b}\Lambda^{(L)}_{ab}\mathrm{Tr}(P_bX)\Pi_a.
```

This describes arbitrary operators, beyond the individual inputs $\Pi_b$.
The complete first and last matching layers are what make this expansion valid.

**Lean statement:** [`openBrickworkMoment_operator_expansion`](../BrickworkDesign/Error/OpenChainError.lean#L186).

```lean
theorem openBrickworkMoment_operator_expansion {q : ℕ} (hq : 2 ≤ q) (m h : ℕ)
    (X : Matrix (Fin 2 → Fin (q ^ (2 * m))) (Fin 2 → Fin (q ^ (2 * m))) ℂ) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp 2 ((haarProb (q ^ 2)).map (localGate q block))
    let openCircuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth =>
        (List.ofFn fun g => Φ (openLayer m t g)).prod).prod
    openCircuit (2 * h + 1) X =
      ∑ a : Fin (2 * m) → Bool, ∑ b : Fin (2 * m) → Bool,
        (transitionMatrix q (openCircuit (2 * h + 1)) a b *
          (bitstringProjector q b * X).trace) •
          ((bitstringProjector q a).trace⁻¹ • bitstringProjector q a)
```

**Definitions used.**

| Lean expression | Meaning here |
|---|---|
| [`haarProb`][def-haarProb], [`localGate`][def-localGate], [`momentOp 2`][def-momentOp] | The measure of a Haar gate embedded on `block`, and its second moment. |
| [`openLayer`][def-openLayer] | The adjacent pairs in each alternating open-chain matching. |
| [`transitionMatrix`][def-transitionMatrix] | The coefficients $\Lambda^{(L)}_{ab}$ of the full channel. |
| [`bitstringProjector`][def-bitstringProjector] | $P_a/2^n$; the trace-normalized factor on the right is $\Pi_a$. |

`Φ` and `openCircuit` are local bindings for the gate channel and its layer product.

**Reading the code.** The theorem calls the depth parameter `h`, with full
depth `2*h+1`. `X` is a matrix indexed by two copies of the full register:
`Fin 2 → Fin (q^(2*m))` has $(q^{2m})^2$ elements. The coefficient
`(bitstringProjector q b * X).trace` supplies $2^{-n}\mathrm{Tr}(P_bX)$;
the final trace-normalized projector is $\Pi_a$. `•` means scalar multiplication.
Unlike the final circuit theorem, this expansion also permits `m = 0`.

**Use in the proof.** It lets complete positivity of a channel difference be
tested through its transition coefficients. This connection is proved using
Choi matrices, not by assuming ordinary positivity suffices for complete positivity.
The relevant criterion is [`openBrickworkMoment_cp_iff_entrywise`](../BrickworkDesign/Error/OpenChainError.lean#L331).

## 4. The optimal CP error is exactly a maximum χ² divergence

There are two statements here: a per-input equality, then the equality for the
optimal error of the entire channel.

**Per-input mathematics.** For each bitstring $a$,

```math
\frac{\Lambda^{(L)}_{aa}}{\pi(a)}-1
=\chi^2(\widetilde\Lambda e_a\Vert\pi)\ge0.
```

**Lean statement:** [`openBrickworkMoment_diagonal_eq_chiSquared`](../BrickworkDesign/Error/OpenChainError.lean#L234).

```lean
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
```

**Definitions used.**

| Lean expression | Meaning here |
|---|---|
| [`haarProb`][def-haarProb], [`localGate`][def-localGate], [`momentOp 2`][def-momentOp], [`openLayer`][def-openLayer] | Build the gate channel and the open circuit, as in Step 3. |
| [`transitionMatrix`][def-transitionMatrix] | Gives the full-depth diagonal entry, the shorter circuit column, and the Haar reference column. |
| [`T.dual`][def-dual] | The trace adjoint; it reverses the shorter circuit so its matrix evolves column distributions chronologically. |
| [`chiSquared`][def-chiSquared] | $\sum_x\mu(x)^2/\nu(x)-1$, applied to that circuit column and the Haar law $\pi$. |

**Reading the code.** `h` is $L$; `a` selects a column. The numerator uses
depth `2*h+1`, whereas the χ² law uses the trace dual at depth `h+1`.
The denominator is the diagonal Haar entry $\pi(a)$, which is positive.
The left side is a signed ratio minus one; the theorem does not insert an
absolute value.

**Optimal-error mathematics.** The larger theorem proves

```math
\varepsilon_{\mathrm{open}}
=\max_a\left|\frac{\Lambda^{(L)}_{aa}}{\pi(a)}-1\right|
=\max_a\chi^2(\widetilde\Lambda e_a\Vert\pi),
```

and some bitstring attains the diagonal maximum.

**Lean statement:** [`openBrickworkMoment_optimal_error_eq_diagonal`](../BrickworkDesign/Error/OpenChainError.lean#L529).

<details>
<summary>Exact Lean statement</summary>

```lean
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
```

</details>

**Definitions used.**

| Lean expression | Meaning here |
|---|---|
| The circuit, transition matrix, trace adjoint and χ² definitions above | The same objects as in the per-input identity; `C`, `H`, `χ`, `D` and `εopt` are local bindings. |
| [`MatrixMap.IsCompletelyPositive`][def-cp] | Complete positivity: after tensoring with an identity map on any finite ancilla, positive semidefinite inputs still have positive semidefinite outputs. |
| `sInf`, `sSup`, `Set.range`, `IsGreatest` (Mathlib) | The infimum of admissible errors, the supremum of attained values, the set of those values, and the assertion that its greatest value is attained. |

**Reading the code.** `D a` is the absolute diagonal error, `χ a` the
divergence, and `εopt` the infimum defining the CP error. `Set.range D` is the
finite set of values of `D`; `sSup` is its supremum. `IsGreatest` additionally
asserts membership and attainment. The conjunction is nested as
`first ∧ (second ∧ third)`, so `.2.1` extracts the equality with `sSup (Set.range χ)`.
That is the equality used by the main proof.

**Why the optimal-error conclusion needs more than the per-input equality.**
The expansion from Step 3 converts CP bounds to entrywise inequalities.
Factorization of the brickwork channel and weighted Cauchy–Schwarz then show
that the diagonal bounds control every entry. The per-input equality identifies
those diagonal bounds with χ². The channel factorization is
[`openBrickworkMoment_mul_dual_self`](../BrickworkDesign/Circuit/OpenBrickwork.lean#L112).
In code, both open-chain identities specialize general factorization results.
The optimal-error theorem calls
[`prod_momentOp_optimal_error_eq_diagonal_of_factorization`](../BrickworkDesign/Error/OptimalError.lean#L295), whose
per-input calculation uses [`transitionMatrix_diagonal_eq_chiSquared_of_factorization`](../BrickworkDesign/Error/DiagonalError.lean#L137).
No reversibility of the whole matrix $\widetilde\Lambda$ is assumed.

## 5. Every input can be written in cumulative parities

**Mathematics.** For any input $a$, take its total parity $p$ and set

```math
y_0=0,\qquad y_i=a_1\oplus\cdots\oplus a_i,\qquad y_n=p.
```

The free coordinates $x=(y_1,\ldots,y_{n-1})$ recover the input through
$a_i=y_{i-1}\oplus y_i$. Lean's `p` supplies the fixed endpoint $y_n$;
its argument `x` stores the free entries of the paper's $y^{(a)}$.

**Lean statement:** [`exists_bitstringOfCumulativeParities`](../BrickworkDesign/Parity/OpenCoordinates.lean#L92).

```lean
theorem exists_bitstringOfCumulativeParities {m : ℕ} (hm : 0 < m) (a : Fin (2 * m) → Bool) :
    ∃ p y, bitstringOfCumulativeParities m p y = a
```

**Definitions used.**

| Lean expression | Meaning here |
|---|---|
| [`extendCumulativeParities`][def-extendCumulativeParities] | Inserts $y_0=0$ and $y_n=p$ around the free coordinates; it does not compute prefix XORs. |
| [`bitstringOfCumulativeParities`][def-bitstringOfCumulativeParities] | Reconstructs $a_i=y_{i-1}\oplus y_i$ from adjacent entries of that extension. |

The free-coordinate argument has type `Fin (2*m-1) → Bool`; its value at `k`
is the paper's $y_{k+1}$. Prefix XORs are constructed only inside this existence proof.

**Reading the code.** `∃ p y, ... = a` says that every input has such a
representation. Injectivity is the separate theorem
[`bitstringOfCumulativeParities_injective`](../BrickworkDesign/Parity/OpenCoordinates.lean#L45); the recovered parity is
[`parity_bitstringOfCumulativeParities`](../BrickworkDesign/Parity/OpenCoordinates.lean#L68). Together these give the bijection
between free coordinates and bitstrings of fixed parity.

**Use in the proof.** `openBrickworkMoment_dual_chiSquared_le` obtains `p, x`
and substitutes `a = bitstringOfCumulativeParities m p x`. Neither parity is discarded.

## 6. The Haar transition becomes copying a neighbor or taking a fresh bit

**Mathematics.** The gate on paper sites $(i,i+1)$ changes only $y_i$.
Conditional on its neighbors, the probability of the new value $b$ is

```math
\Pr(y_i'=b\mid y)
=\frac{1-r}{2}
 +\frac r2\mathbf1_{b=y_{i-1}}
 +\frac r2\mathbf1_{b=y_{i+1}}.
```

Equivalently, copy the left neighbor with probability $r/2$, copy the right
with probability $r/2$, or sample an independent fair Bernoulli bit with
probability $1-r$.

**Lean statement:** [`transitionMatrix_gate_cumulativeParities`](../BrickworkDesign/Parity/OpenCoordinates.lean#L261).

```lean
theorem transitionMatrix_gate_cumulativeParities {q m : ℕ} (hq : 2 ≤ q) (hm : 0 < m)
    (sites : Fin 2 ↪ Fin (2 * m)) (k : Fin (2 * m - 1))
    (h0 : (sites 0).val = k.val) (h1 : (sites 1).val = k.val + 1) (p : Bool)
    (y x : Fin (2 * m - 1) → Bool) :
    (transitionMatrix q (momentOp 2 ((haarProb (q ^ 2)).map (localGate q sites)))
      (bitstringOfCumulativeParities m p y) (bitstringOfCumulativeParities m p x)).re =
      neighborTransition (2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1))
          (extendCumulativeParities m p x ⟨k.val, by have := k.isLt; omega⟩)
          (extendCumulativeParities m p x ⟨k.val + 2, by have := k.isLt; omega⟩) (y k) *
        ∏ k' : Fin (2 * m - 1), if k' = k then 1 else if y k' = x k' then 1 else 0
```

**Definitions used.**

| Lean expression | Meaning here |
|---|---|
| [`haarProb`][def-haarProb], [`localGate`][def-localGate], [`momentOp 2`][def-momentOp] | The Haar second moment of the adjacent gate specified by `sites`. |
| [`transitionMatrix`][def-transitionMatrix] | The gate transition coefficient on the original bitstrings. |
| [`bitstringOfCumulativeParities`][def-bitstringOfCumulativeParities] | Converts the input `x` and output `y` back to those bitstrings. |
| [`extendCumulativeParities`][def-extendCumulativeParities] | Supplies the two neighboring values, including the fixed endpoints. |
| [`neighborTransition`][def-neighborTransition] | The three-term probability $(1-\rho)/2+(\rho/2)\mathbf1_{b=u}+(\rho/2)\mathbf1_{b=v}$. |

**Reading the code.** `sites`, `h0` and `h1` specify the adjacent gate at
zero-based sites `k.val` and `k.val+1`. It changes free coordinate `k`, namely
paper coordinate $y_{k+1}$. [`neighborTransition`](../BrickworkDesign/Probability/NeighborTransition.lean#L33) is the displayed
three-term probability. The product at the end is one exactly when every
other free coordinate stays fixed, and zero otherwise. Thus the theorem
identifies the entire transition matrix on that parity class, not just one
marginal distribution.

**Where the Bernoulli bit appears.** The same transition is exactly the law of
the paper's three-way choice and an independent fair bit `ξ`:

**Lean statement:** [`neighborTransition_eq_sum_copyChoice`](../BrickworkDesign/Probability/NeighborTransition.lean#L40).

```lean
theorem neighborTransition_eq_sum_copyChoice (ρ : ℝ) (left right b : Bool) :
    neighborTransition ρ left right b =
      ∑ c : Option Bool, ∑ ξ : Bool,
        (copyChoiceWeight ρ c / 2) *
          (if (match c with | none => ξ | some false => left | some true => right) = b
            then 1 else 0)
```

**Definitions used.**

| Lean expression | Meaning here |
|---|---|
| [`neighborTransition`][def-neighborTransition] | The same one-coordinate transition probability as above. |
| [`copyChoiceWeight`][def-copyChoiceWeight] | `none`, `some false`, `some true` have weights $1-\rho$, $\rho/2$, $\rho/2$: fresh, left, right. |

`ξ : Bool` is the summed fair-bit value, with weight `1/2`. The inline `match`
selects its output; there is no additional sampler definition.

On either copy branch, `ξ` is ignored, including when the copied neighbor is
the fixed value $y_0=0$ or $y_n=p$.

[`openCumulativeParityLayer`](../BrickworkDesign/Parity/OpenProcess.lean#L49)
takes the product of these transition probabilities over the updated coordinates,
leaving the others unchanged. `phase` selects coordinates by
`k.val.bodd = phase`; `.bodd` records oddness. The identity holds for every real
`ρ`; its probability interpretation uses $0\le\rho\le1$, with $\rho=r$ here.

**Use in the proof.** Step 6 proves that the stochastic construction used in
the ancestor argument is the transition derived from Haar gates.

## 7. The two χ² expressions are equal

**Mathematics (paper notation).** In *Change of variables to the cumulative
parities*, `main.tex:338–340` defines the new stationary law by

```math
\widehat\pi(y^{(a)})=\pi(a)
=\frac{\mathrm{Tr}(P_a)}
 {\sum_{b:\,|b|\equiv|a|\pmod2}\mathrm{Tr}(P_b)}.
```

The trace ratio is the paper's definition in *Mapping the design error to a
Markov chain* (`main.tex:238`). The hat is a change of coordinates, with the
same parity-sector normalization. For the first $L+1$ matching layers,

```math
\chi^2(\widetilde\Lambda e_a\Vert\pi)
=\chi^2(\widehat{\widetilde\Lambda}e_{y^{(a)}}\Vert\widehat\pi).
```

**Lean representation, not an additional distribution.** The existing definition
`openCumulativeParityWeight` stores the following unnormalized numerator:

```math
\prod_{i=1}^n\left(q+(-1)^{(y_{i-1}\oplus y_i)}\right)
=(q+1)^{n-|a|}(q-1)^{|a|}
=\frac{\mathrm{Tr}(P_a)}{q^n},
\qquad a_i=y_{i-1}\oplus y_i.
```

This follows from the paper's trace formula (`main.tex:674–675`). Equal adjacent
parities contribute $q+1$; unequal ones contribute $q-1$. There are $n$ factors
even though only $n-1$ coordinates are free: the endpoints $y_0=0$ and $y_n=p$
are included. Dividing by the sum over those free coordinates cancels $q^n$ and
gives exactly $\widehat\pi$ on parity $p$. The product alone is **not** a probability
law and does not assert independence of the $y_i$.

The weight is named in Lean to share its positivity, flip-ratio and stationarity
proofs. The earlier shorthand $w_p(z)$ was not in the paper and was unnecessary
in this guide; it is removed. As in the paper, $z$ is reserved below for a substring
on ancestor coordinates. The Lean parameter `h` equals the paper's `L` here.

**Lean statement:** [`chiSquared_openLayers_eq_cumulativeParities`](../BrickworkDesign/Parity/OpenCoordinates.lean#L508).

<details>
<summary>Exact Lean statement</summary>

```lean
theorem chiSquared_openLayers_eq_cumulativeParities {q m : ℕ} (hq : 2 ≤ q) (hm : 0 < m) (h : ℕ)
    (p : Bool) (x : Fin (2 * m - 1) → Bool) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp 2 ((haarProb (q ^ 2)).map (localGate q block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth =>
        (List.ofFn fun g => Φ (openLayer m t.val g)).prod).prod
    chiSquared
      (fun b => (transitionMatrix q (circuit (h + 1)).dual
        b (bitstringOfCumulativeParities m p x)).re)
      (fun b => (transitionMatrix q (momentOp 2 (haarProb (q ^ (2 * m))))
        b (bitstringOfCumulativeParities m p x)).re) =
    chiSquared
      (fun y => (List.ofFn fun t : Fin (h + 1) =>
        openCumulativeParityLayer (2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) m p (h.bodd ^^ t.val.bodd)).prod y x)
      (fun z => openCumulativeParityWeight (q : ℝ) m p z / ∑ w, openCumulativeParityWeight (q : ℝ) m p w)
```

</details>

**Definitions used.**

| Lean expression | Meaning here |
|---|---|
| Circuit definitions from Step 3 and [`T.dual`][def-dual] | Form the trace adjoint of the first `h+1` matching layers. |
| [`transitionMatrix`][def-transitionMatrix], [`bitstringOfCumulativeParities`][def-bitstringOfCumulativeParities] | The left-hand laws are its input column and the corresponding Haar column, for the reconstructed input $a$. |
| [`openCumulativeParityLayer`][def-openCumulativeParityLayer] | One layer in $y$: multiply the neighbor-transition probabilities on updated coordinates and equality indicators on the others. |
| [`openCumulativeParityWeight`][def-openCumulativeParityWeight] | The derived unnormalized product above; division by its fixed-parity total gives the paper's $\widehat\pi$. |
| [`extendCumulativeParities`][def-extendCumulativeParities] | Inserts the fixed endpoints used by both the layer and the stationary weight. |
| [`chiSquared`][def-chiSquared] | The same finite divergence on each side, summed over different coordinate systems. |

**Reading the code.** The left side uses the circuit transition matrix and
the Haar column from Step 2. The right side uses the product of
`openCumulativeParityLayer` matrices and the normalized
[`openCumulativeParityWeight`](../BrickworkDesign/Parity/OpenProcess.lean#L41). The phase `h.bodd ^^ t.val.bodd` puts
the layers in the correct order for column distributions.

**How equality is proved.** The proof unfolds the finite sum defining χ²,
restricts it to the input parity, and reindexes it by the bijection in Step 5.
[`transitionMatrix_openLayers_cumulativeParities`](../BrickworkDesign/Parity/OpenCoordinates.lean#L421) identifies each
transition coefficient, and [`transitionMatrix_haarMoment_cumulativeParities`](../BrickworkDesign/Parity/OpenCoordinates.lean#L480)
identifies the reference weights. Outside the parity class the terms vanish.
It is a change of variables after both laws have been identified, not a claim
that χ² is unchanged under an arbitrary projection.

**Use in the proof.** This replaces the operator-derived divergence with the
one bounded in the remaining steps. `openBrickworkMoment_dual_chiSquared_le`
applies this equality with `h = L`.

## 8. Reduce the divergence to the number of ancestors

The paper first samples the copying choices and then the fresh bits
(*Convergence of the Markov chain in the y basis*, `main.tex:408–427`). It calls
the graph probability **$p(G)$**, and writes the transition as an average over
graphs. Applied to the shorter circuit $\widetilde\Lambda$, this is

```math
\widehat{\widetilde\Lambda}
=\sum_G p(G)\widehat{\widetilde\Lambda}_G.
```

Here $\widehat{\widetilde\Lambda}_G$ means the paper's fixed-graph transition for
these $L+1$ matching layers. Its dependence on the initial state is through the
ancestor set $A_G$. The three choices have probabilities $1-r$, $r/2$, $r/2$,
as stated in the paper; it does **not** introduce a separate function $w$ or
write the product formula previously displayed here.

**Mathematics (paper notation).** The marginal estimate and joint convexity give

```math
\chi^2(\widehat{\widetilde\Lambda}e_{y^{(a)}}\Vert\widehat\pi)
\le \mathbb E_G[(1+c)^{|A_G|}]-1.
```

**Lean statement:** [`chiSquared_layers_le_sum_ancestors`](../BrickworkDesign/Probability/GraphConvergence.lean#L80).
This general theorem applies to any finite Boolean process with the stated
one-layer law, a positive stationary probability law, and the coordinate-flip bound.

<details>
<summary>Exact Lean statement</summary>

```lean
variable {I Ω : Type*} [Fintype I] [DecidableEq I] [Fintype Ω]

theorem chiSquared_layers_le_sum_ancestors
    (K : ℕ → Matrix (I → Bool) (I → Bool) ℝ) (A : ℕ → Finset I)
    (retain : I → Ω → Bool) (par : I → Ω → I)
    (w : I → Ω → ℝ) (f : I → Ω → Bool → ℝ)
    (hK : ∀ t y x, K t y x = ∑ g : I → Ω, (∏ i, w i (g i)) *
      ∑ ξ : I → Bool, (∏ i, f i (g i) (ξ i)) *
        (if partialCopyStep (A t) retain (fun g i => par i (g i)) g ξ x = y then 1 else 0))
    (hw : ∀ i a, 0 ≤ w i a) (hwsum : ∀ i, ∑ a, w i a = 1)
    (hf : ∀ i a b, 0 ≤ f i a b) (hfsum : ∀ i a, ∑ b, f i a b = 1)
    (π : (I → Bool) → ℝ) (hπ : ∀ x, 0 < π x) (hπsum : ∑ x, π x = 1)
    (hstat : ∀ t y, ∑ x, K t y x * π x = π y)
    (c : ℝ) (hc : 0 ≤ c)
    (hflip : ∀ x i, π (Function.update x i (!(x i))) ≤ c * π x)
    (h : ℕ) (x : I → Bool) :
    chiSquared (fun y => (List.ofFn fun t : Fin (h + 1) => K t).prod y x) π ≤
      (∑ G : Fin (h + 1) → I → Ω, (∏ t, ∏ i, w i (G t i)) *
        (1 + c) ^ (graphAncestors A retain par G).card) - 1
```

</details>

**Definitions used.**

| Lean expression | Meaning here |
|---|---|
| [`chiSquared`][def-chiSquared] | The divergence of the product-kernel column from `π`. |
| [`partialCopyStep`][def-partialCopyStep] | The deterministic update in `hK`: copy a parent or use an auxiliary bit on active coordinates; keep the input elsewhere. |
| [`graphAncestors`][def-graphAncestors] | The ancestor set $A_G$ whose cardinality appears in the bound. |
| [`layerAncestors`][def-layerAncestors] | The one-layer backward step used inside `graphAncestors`: keep untouched coordinates and replace retained active coordinates by their parents. |
| [`graphKernel`][def-graphKernel] | Used in the decomposition proof: average the composed updates over the auxiliary bits to obtain $\widehat{\widetilde\Lambda}_G$. The composition is written directly inside this definition. |

`K`, `A`, `retain`, `par`, `w`, `f` and `π` are parameters of this general theorem,
not additional definitions or structures. Their open-chain choices are local to the
application proof.

**Reading the code.** `K t` is the layer matrix and `A t` its active coordinates.
For a choice `a`, `retain i a` says whether coordinate `i` copies a free input,
and `par i a` gives that input. `w i a` is the graph-choice weight; `f i a b`
is the conditional law of an auxiliary bit. `hK` identifies this process with
`K t` exactly. The remaining hypotheses say that these weights are nonnegative
and normalized, that every layer preserves `π`, and that flipping one input
coordinate changes its probability by at most the factor `c`.

**Implementation difference.** `G : Fin (h+1) → I → Ω` is Lean's complete
record of choices, including unused choices at inactive coordinates. The product
`∏ t, ∏ i, w i (G t i)` is the probability of this record under independent choices.
Ignoring inactive labels gives the paper's graph law $p(G)$; summing their weights
contributes one. This uniform finite index type makes the product-sum proof reusable
without a separate type for each layer. It adds no random update to the circuit.

For the open chain, `h = L`, `I = Fin (2*m-1)`, `Ω = Option Bool`, and `w`
is `copyChoiceWeight r` from Step 6. It is a parameter of the general theorem,
not new paper notation. Boundary-copy labels are retained: they supply a fixed
value and no free ancestor, whereas a fresh choice supplies a fair bit. The
conditional bit weights `f` encode this distinction. `.card` counts ancestors.

**Why the bound holds.** The exact decomposition is the general theorem
[`layers_eq_sum_graphKernel`](../BrickworkDesign/Probability/GraphConvergence.lean#L28):

```math
\widehat{\widetilde\Lambda}=\sum_G p(G)\widehat{\widetilde\Lambda}_G,
\qquad
\sum_G p(G)\widehat{\widetilde\Lambda}_G\widehat\pi=\widehat\pi.
```

The second identity uses stationarity of the mixture. A fixed
$\widehat{\widetilde\Lambda}_G$ need not preserve $\widehat\pi$.
For a fixed graph, [`chiSquared_graphKernel_le`](../BrickworkDesign/Probability/RandomGraph.lean#L96) instead gives

```math
\chi^2(\widehat{\widetilde\Lambda}_G e_{y^{(a)}}\Vert\widehat{\widetilde\Lambda}_G\widehat\pi)
\le \frac{1}{\widehat\pi_{A_G}(z^{(a)})}-1,
```

where $z^{(a)}$ is the substring of $y^{(a)}$ on $A_G$, and
$\widehat\pi_{A_G}$ is its stationary marginal, as in `main.tex:446–447`.
The output depends only on those coordinates, so data processing reduces to
the divergence of a point mass from that marginal.
Flipping one free coordinate changes two factors of the unnormalized product; its weight
changes by at most a factor $c$. [`openCumulativeParityWeight_flip_le`](../BrickworkDesign/Parity/OpenProcess.lean#L164) and
[`inv_boolean_marginal_le`](../BrickworkDesign/Probability/BooleanMarginal.lean#L133) therefore bound the reciprocal marginal by
$(1+c)^{|A_G|}$. Joint convexity, [`chiSquared_mixture`](../BrickworkDesign/Probability/ChiSquared.lean#L90), combines the
fixed-graph estimates. The proof tracks the support conditions when intermediate
laws have zero entries.

The auxiliary-bit distribution can depend on $G$ at fixed-boundary copies.
The decomposition uses this conditional law explicitly; it does not assume
that all auxiliary bits are independent of the graph.

## 9. Bound the ancestor-count expectation

**Mathematics (paper statement).** In *Convergence of the Markov chain in the
y basis*, `main.tex:509–511` (`lemma:bound_ancestors_count`) states

```math
\mathbb E_G[(1+c)^{|A_G|}-1]\le(1+cr^L)^{n/2}-1.
```

**More general Lean statement.** The next display is a reusable counting theorem,
not the manuscript's literal notation. Its additional parameters are a finite
coordinate set $I$, the updated set $A(t)$ and a length parameter `h`, for `h+1`
layers. These allow the counting argument to be independent of the open-chain
geometry. For independent choices, alternating updated sets $A(t+1)=A(t)^c$,
parents outside $A(t)$, total incoming copying weight at most $r$, and $c,r\ge0$, it proves

```math
\mathbb E_G[(1+c)^{|A_G|}]
\le (1+cr^h)^{|A(h)^c|}.
```

**Lean statement:** [`graph_pow_ancestors_le`](../BrickworkDesign/Probability/RandomGraph.lean#L422).

```lean
theorem graph_pow_ancestors_le {I Ω : Type*} [Fintype I] [DecidableEq I] [Fintype Ω]
    (A : ℕ → Finset I) (retain : I → Ω → Bool) (par : I → Ω → I) (w : I → Ω → ℝ) (r : ℝ)
    (halt : ∀ t, A (t + 1) = (A t)ᶜ)
    (hpar : ∀ t i a, i ∈ A t → retain i a = true → par i a ∈ (A t)ᶜ)
    (hw : ∀ i a, 0 ≤ w i a) (hwsum : ∀ i, ∑ a, w i a = 1) (hr : 0 ≤ r)
    (hflow : ∀ τ, ∑ s, ∑ a, w s a * (if retain s a = true ∧ par s a = τ then 1 else 0) ≤ r)
    (c : ℝ) (hc : 0 ≤ c) (h : ℕ) :
    (∑ G : Fin (h + 1) → I → Ω, (∏ t, ∏ i, w i (G t i)) *
      (1 + c) ^ (graphAncestors A retain par G).card) ≤
      (1 + c * r ^ h) ^ (A h)ᶜ.card
```

**Definitions used.**

| Lean expression | Meaning here |
|---|---|
| [`graphAncestors`][def-graphAncestors] | The initial ancestor set $A_G$ for all output coordinates of the fixed graph. |
| [`layerAncestors`][def-layerAncestors] | The backward update iterated to obtain that set. |

The graph weight `∏ t, ∏ i, w i (G t i)` is written directly in the theorem.
`A`, `retain`, `par` and `w` are parameters, as in Step 8.

**Reading the code.** This theorem is independent of the circuit geometry.

| Argument or hypothesis | Meaning |
|---|---|
| `I`, `Ω` | Finite coordinates and graph-choice values. |
| `A t`, `halt` | Active coordinates; consecutive layers update complementary sets. |
| `retain i a`, `par i a`, `hpar` | Whether choice `a` copies a coordinate, which parent it uses, and that the parent is outside the active set. |
| `w i a`, `hw`, `hwsum` | Nonnegative, normalized choice probabilities at each coordinate. Their product defines the graph law. |
| `hflow` | For each target `τ`, sum **all incoming copying probabilities**; the sum is at most `r`. |
| `c`, `hc`, `r`, `hr` | Nonnegative real parameters. This general statement does not require `r ≤ 1`. |
| `(A h)ᶜ.card` | Number of coordinates eligible to be ancestors after the first chronological layer. |

Layer indices in these products run backward in time: $K_0\cdots K_h$ acts
on columns with $K_h$ first. Thus the first chronological layer updates
$A(h)$, and initial ancestors must lie in $A(h)^c$. Separately, the
backward counting proof starts with layer `0` (the last chronological layer),
bounding its event probability by one. Each of the remaining `h` backward steps
contributes a factor $r$ per target ancestor, giving $r^{kh}$ for $k$ targets.

**Why the estimate holds.** [`graph_subset_ancestors_le`](../BrickworkDesign/Probability/RandomGraph.lean#L309) bounds the
probability that any prescribed $k$ eligible inputs are all ancestors by
$r^{kh}$. Summing these joint bounds gives
[`graph_choose_ancestors_le`](../BrickworkDesign/Probability/RandomGraph.lean#L383), and the binomial expansion of
$(1+c)^{|A_G|}$ gives the displayed result. Ancestor events are not assumed
independent.

**Recovering the paper's bound.** In the application, `h = L`, $m=n/2$,
and $|A(h)^c|\le m$. Since $1+cr^L\ge1$, the generic theorem gives

```math
\mathbb E_G[(1+c)^{|A_G|}-1]
\le (1+cr^L)^{|A(L)^c|}-1
\le (1+cr^L)^{n/2}-1.
```

Thus the specialization is the paper's main-text bound; the generic exponent is
a sharper intermediate count. The proof supplies `hflow` because at most $r/2$
arrives from each neighbor, and proves the cardinality bound internally.
[`chiSquared_layers_le_of_graphs`](../BrickworkDesign/Probability/GraphConvergence.lean#L157)
combines it with Step 8. No extra circuit assumption is imposed.

**Manuscript differences.** The appendix's `lemma:expectation_graph` states the
weaker exponent $n$ (`main.tex:1524`), while its proof ends at $n/2$
(`main.tex:1553`); the main text uses $n/2$. Also, for the first odd matching,
the eligible free input coordinates are $y_2,y_4,\ldots,y_{n-2}$, despite the
paper's counting prose saying odd indices. There are $m-1\le m$ of them, so the
stated bound is unaffected. The guide follows the main-text theorem and records
these indexing differences explicitly.

## 10. Convergence in cumulative parities

**Mathematics (paper parameters).** Combining Steps 8 and 9 gives, for every input $a$,

```math
\chi^2(\widehat{\widetilde\Lambda}e_{y^{(a)}}\Vert\widehat\pi)
\le (1+cr^L)^{n/2}-1.
```

The Lean theorem also permits either last-layer phase, real `q > 1`, and `m = 0`.
These are generalizations of the probability lemma; the circuit application uses
integer `q ≥ 2`, `m > 0`, `h = L`, and `lastPhase = L.bodd`.

**Lean statement:** [`openCumulativeParityLayers_chiSquared_le`](../BrickworkDesign/Parity/OpenConvergence.lean#L246).

```lean
theorem openCumulativeParityLayers_chiSquared_le {q : ℝ} (hq : 1 < q) (m : ℕ)
    (p lastPhase : Bool) (h : ℕ) (x : Fin (2 * m - 1) → Bool) :
    chiSquared (fun y =>
      (List.ofFn fun t : Fin (h + 1) =>
        openCumulativeParityLayer (2 * q / (q ^ 2 + 1)) m p (lastPhase ^^ t.val.bodd)).prod y x)
      (fun z => openCumulativeParityWeight q m p z / ∑ a, openCumulativeParityWeight q m p a) ≤
        (1 + ((q + 1) / (q - 1)) ^ 2 * (2 * q / (q ^ 2 + 1)) ^ h) ^ m - 1
```

**Definitions used.**

| Lean expression | Meaning here |
|---|---|
| [`openCumulativeParityLayer`][def-openCumulativeParityLayer] | The one-layer matrix; the displayed list product gives the law after `h+1` layers. |
| [`neighborTransition`][def-neighborTransition], [`extendCumulativeParities`][def-extendCumulativeParities] | Supply the neighbor-copying probability and, when `m > 0`, the fixed endpoints. |
| [`openCumulativeParityWeight`][def-openCumulativeParityWeight] | The unnormalized stationary weight; its quotient by the finite sum is $\widehat\pi$. |
| [`chiSquared`][def-chiSquared] | Compares the evolved point mass with that normalized stationary law. |

**Reading the code.** This is a probability theorem with `q : ℝ` and
`hq : 1 < q`. It allows all natural `m` and `h`, including zero. The first
argument of χ² is a column of the product of `h+1` layer matrices; the second
is the normalized stationary weight. `p` fixes the boundary parity and
`lastPhase` fixes the leftmost, last-applied layer's active coordinates.

The mathematical constant `c` is written as `((q+1)/(q-1))^2`; the circuit
statement writes the equal expression `(q+1)^2/(q-1)^2`.
To use the result for the circuit, substitute real `q`, `h = L`, and
`lastPhase = L.bodd`.

## Final assembly: how Lean proves the main bound

**Definitions used.**

| Lean expression | Meaning here |
|---|---|
| Circuit and Haar definitions from Step 3 | The local channels `C` and `H` are the depth-`2*L+1` circuit and global Haar moment. |
| [`MatrixMap.IsCompletelyPositive`][def-cp] and `sInf` | Define the admissible relative errors and their infimum in the main statement (as in Step 4). |
| [`transitionMatrix`][def-transitionMatrix], [`T.dual`][def-dual], [`chiSquared`][def-chiSquared] | Describe the circuit column divergences used by the two theorems in the proof. |

The main theorem's actual proof is:

```lean
by
  intro Φ circuit C H
  -- The optimal CP error is the largest χ² divergence of Λ̃ e_a.
  refine (openBrickworkMoment_optimal_error_eq_diagonal hq hm L).2.1.trans_le
    (csSup_le (Set.range_nonempty _) ?_)
  rintro _ ⟨a, rfl⟩
  beta_reduce
  -- The cumulative-parity change of variables and graph bound give each column estimate.
  exact openBrickworkMoment_dual_chiSquared_le hq hm L a
```

Its source is [`openBrickworkMoment_optimal_error_le`](../BrickworkDesign/Paper/OpenChain.lean#L28).
The proof first uses `.2.1` from Step 4 to identify the optimal error with
$\sup_a\chi(a)$. Then `csSup_le` reduces the goal to bounding each column.
The existing theorem
[`openBrickworkMoment_dual_chiSquared_le`](../BrickworkDesign/Error/OpenDesignBound.lean#L29)
supplies that bound, combining three steps already explained above:

1. Write the input as `bitstringOfCumulativeParities m p x` (Step 5).
2. Transport its divergence to cumulative parities (Step 7).
3. Apply the graph convergence estimate (Step 10).

Inside that theorem, `← div_pow` aligns the two expressions for `c`, and
`exact_mod_cast` transfers natural-number $q\ge2$ to real $q>1$.

These substitutions prove the bound uniformly over all input bitstrings.
No additional stochastic assumption remains in the main theorem. The separate
periodic-chain result still assumes a mixing estimate; this document concerns
the completed open-chain proof.

[def-bitstringProjector]: ../BrickworkDesign/Circuit/BitstringProjectors.lean#L27
[def-transitionMatrix]: ../BrickworkDesign/Circuit/TransitionMatrix.lean#L35
[def-chiSquared]: ../BrickworkDesign/Probability/ChiSquared.lean#L25
[def-extendCumulativeParities]: ../BrickworkDesign/Parity/OpenProcess.lean#L34
[def-bitstringOfCumulativeParities]: ../BrickworkDesign/Parity/OpenCoordinates.lean#L34
[def-neighborTransition]: ../BrickworkDesign/Probability/NeighborTransition.lean#L33
[def-copyChoiceWeight]: ../BrickworkDesign/Probability/CopyChoice.lean#L26
[def-openCumulativeParityLayer]: ../BrickworkDesign/Parity/OpenProcess.lean#L49
[def-openCumulativeParityWeight]: ../BrickworkDesign/Parity/OpenProcess.lean#L41
[def-partialCopyStep]: ../BrickworkDesign/Probability/PartialCopy.lean#L19
[def-layerAncestors]: ../BrickworkDesign/Probability/Checkerboard.lean#L18
[def-graphAncestors]: ../BrickworkDesign/Probability/RandomGraph.lean#L35
[def-graphKernel]: ../BrickworkDesign/Probability/RandomGraph.lean#L43
[def-momentOp]: https://github.com/teng10/Lean-Haar/blob/832bd031bc3964b965820bc35bc43c99a805245b/LeanHaar/Moment.lean#L98
[def-haarProb]: https://github.com/teng10/Lean-Haar/blob/832bd031bc3964b965820bc35bc43c99a805245b/LeanHaar/Haar.lean#L72
[def-localGate]: https://github.com/teng10/Lean-Haar/blob/832bd031bc3964b965820bc35bc43c99a805245b/LeanHaar/Circuits/LocalGate.lean#L28
[def-openLayer]: https://github.com/teng10/Lean-Haar/blob/832bd031bc3964b965820bc35bc43c99a805245b/LeanHaar/Circuits/Layer.lean#L430
[def-dual]: https://github.com/leanprover-community/physlib/blob/af04d60bcd7618af849ff511e0a19d77f709937e/QuantumInfo/Channels/Dual.lean#L34
[def-cp]: https://github.com/leanprover-community/physlib/blob/af04d60bcd7618af849ff511e0a19d77f709937e/QuantumInfo/Channels/Unbundled.lean#L233
