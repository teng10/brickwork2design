# Brickwork approximate 2-designs

The main result is
[`SchurWeyl.BrickworkDesign.openBrickworkMoment_optimal_error_le`](BrickworkDesign/Paper/OpenChain.lean).
It bounds the optimal relative 2-design error of an open-chain brickwork circuit.

## The mathematical statement

**Theorem.** Let $q,m,L\in\mathbb N$ with $q\ge2$, $m\ge1$, and $n=2m$.
Consider an open chain of $n$ qudits with $2L+1$ alternating matching layers:
$(1,2),(3,4),\ldots$ and $(2,3),(4,5),\ldots$, using only sites $1,\ldots,n$,
starting and ending with the first matching. Each gate is independently
Haar-random on $U(q^2)$.

Let the circuit's second moment channel be

```math
\Phi^{(L)}(X)=\mathbb E_{U\sim\mathrm{circuit}}
\left[(U^\dagger)^{\otimes2}XU^{\otimes2}\right],
```

and let $\Phi_{\mathrm{Haar}}$ use Haar measure on $U(q^n)$ instead.
Define the optimal relative error by

```math
\varepsilon_{\mathrm{open}}:=\inf\left\{\varepsilon\in\mathbb R:
(1-\varepsilon)\Phi_{\mathrm{Haar}}
\preceq_{\mathrm{CP}}\Phi^{(L)}
\preceq_{\mathrm{CP}}(1+\varepsilon)\Phi_{\mathrm{Haar}}\right\},
```

where $A\preceq_{\mathrm{CP}}B$ means $B-A$ is completely positive. Then

```math
\boxed{\varepsilon_{\mathrm{open}}\le(1+c\,r^L)^{n/2}-1},
\qquad r=\frac{2q}{q^2+1},\qquad c=\frac{(q+1)^2}{(q-1)^2}.
```

In Lean, $\Phi^{(L)}$ is `C`, $\Phi_{\mathrm{Haar}}$ is `H`, and the infimum is `sInf`.

## The Lean statement

```lean
theorem openBrickworkMoment_optimal_error_le {q m : ℕ} (hq : 2 ≤ q) (hm : 0 < m) (L : ℕ) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp 2 ((haarProb (q ^ 2)).map (localGate q block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth =>
        (List.ofFn fun g => Φ (openLayer m t g)).prod).prod
    let C := circuit (2 * L + 1)
    let H := momentOp 2 (haarProb (q ^ (2 * m)))
    sInf {ε : ℝ |
      MatrixMap.IsCompletelyPositive (C - ((1 - ε : ℝ) : ℂ) • H) ∧
      MatrixMap.IsCompletelyPositive (((1 + ε : ℝ) : ℂ) • H - C)} ≤
      (1 + ((q : ℝ) + 1) ^ 2 / ((q : ℝ) - 1) ^ 2 *
        (2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) ^ L) ^ m - 1
```

## Reading the statement

**Parameters.** `q` is the local dimension and the number of qudits is `n = 2*m`.
`hq` and `hm` are proofs that `q ≥ 2` and `m > 0`. `L : ℕ` includes zero and
specifies a depth of `2*L+1` layers. Braces make `q` and `m` implicit arguments.
The four `let` bindings are local definitions, not extra hypotheses.

**`Φ block`: one gate's second moment.** `Fin 2 ↪ Fin (2*m)` selects two distinct
sites. `haarProb (q^2)` is Haar probability on $U(q^2)$; `localGate q block`
embeds that two-qudit gate into the full system, acting as identity elsewhere.
`.map` gives the distribution of the embedded gate. `momentOp 2 μ` averages its
action on operators $X$ on two copies of the system:

```math
X\longmapsto\int (U^\dagger)^{\otimes2}XU^{\otimes2}\,d\mu(U).
```

**`circuit depth`: compose the layers.** `openLayer m t g` gives the two sites of
gate `g` in layer `t`. With Lean's site numbering starting at zero, even `t` uses
$(0,1),(2,3),\ldots$; odd `t` uses $(1,2),(3,4),\ldots$, without wrapping around.
`List.ofFn` lists a finite family in index order. The inner `.prod` composes gate
moments within a layer; the outer `.prod` composes layers. These are products of
linear maps under composition, with the first physical layer on the left in this
Heisenberg convention. They describe independently sampled Haar gates.

**`C` and `H`: the two maps being compared.** `C` is the circuit's second moment
after `2*L+1` layers. `H` is the second moment of a single global Haar unitary on
$U(q^{2m})$. Both act on matrices on two copies of the full system.

**`sInf {ε : ℝ | ...}`: the optimal error.** This is the infimum of all real
`ε` satisfying both complete-positivity conditions, equivalently

```math
(1-\varepsilon)H\preceq_{\mathrm{CP}} C
\preceq_{\mathrm{CP}}(1+\varepsilon)H.
```

`MatrixMap.IsCompletelyPositive (B - A)` means $A\preceq_{\mathrm{CP}}B$:
$B-A$ preserves positive semidefinite matrices even with any finite auxiliary
system attached. `∧` means both conditions hold. `•` scales the map `H`; the
casts to `ℂ` embed the real coefficients as complex scalars. For this circuit,
the admissible errors have an attained minimum, so `sInf` is the actual least
error, as established in the [proof that the minimum is attained](BrickworkDesign/Error/OpenChainError.lean).

**The right-hand side.** `(q : ℝ)` converts `q` to a real number. Writing
$r=2q/(q^2+1)$ and $c=(q+1)^2/(q-1)^2$, the conclusion is exactly

```math
\varepsilon_{\mathrm{open}}\le(1+c\,r^L)^m-1
=(1+c\,r^L)^{n/2}-1.
```

Thus the best relative error tends to zero as the depth increases, since $r<1$.

For the key proof steps, their mathematical statements, Lean code, and definitions,
see [Key theorems](docs/KeyTheorems.md). The [Guide](docs/Guide.md) gives the module
map and the correspondence with the manuscript. Start with the
[minimal blueprint](docs/MinimalBlueprint.pdf); the
[full blueprint](blueprint/print/print.pdf) includes the supporting results.

## Build

[LeanHaar](https://github.com/teng10/Lean-Haar) is a Git dependency pinned in
[`lakefile.toml`](lakefile.toml); Lake fetches it automatically. From this directory:

```bash
lake exe cache get
lake build
lake test
```

## Contributors

This Lean formalization is **AI-developed** by
[Claude (Anthropic)](https://github.com/claude) and
[Codex (OpenAI)](https://github.com/codex), under the guidance and review of
[Yanting Teng](https://github.com/teng10).
