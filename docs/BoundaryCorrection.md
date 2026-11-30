# Periodic coordinate correction — awaiting user approval

25 November 2026. This is a proposed correction of an auxiliary proof step, not a change to the physical circuit or the main theorem. The implementation is pending the user's decision under [guidefromuser.md](../guidefromuser.md).

## Verified obstruction

For four qubits, the actual even matching sends `0000` to `1001` with probability `9/100`. The manuscript's pinned cumulative coordinates change from `00000` to `01110`; three interior coordinates change. Consequently, the local-spin update stated in `main.tex` does not apply to the periodic wrap gate in these pinned coordinates. Independent reviewers checked this example, and its exact coefficient and cumulative coordinates compile in Lean; see [the boundary regression proofs](../test/BrickworkDesignTest/PeriodicBoundary.lean).

There is a second obstruction: ordinary cyclic differences always have even parity. Thus the existing ordinary periodic spin theorem cannot by itself cover the odd sector. This does not disprove the paper's main convergence theorem.

## Minimal proposed correction

Fix the physical sector parity `p`, already determined by the input bitstring. Use free spins `y₀,…,yₙ₋₁` and write

\[
(d_p y)_i=y_{i-1}\oplus y_i\quad(1\le i<n),\qquad
(d_p y)_n=y_{n-1}\oplus y_0\oplus p.
\]

This is the boundary relation `yₙ=y₀⊕p`. Each sector bitstring of parity `p` has exactly two lifts, related by flipping every spin. The lifted stationary law is

\[
\widetilde\pi_p(y)=\tfrac12\pi_p(d_p y)
\propto\prod_i w_q((d_p y)_i),\qquad
w_q(0)=q+1,\quad w_q(1)=q-1.
\]

Interior updates use the existing copy/refresh rule. A copy across the cut is complemented exactly when `p=1`. The update choices still have probabilities `1-r,r/2,r/2`; only the copied bit's value changes. No arbitrary boundary parameter or public twist structure is needed.

## What would change in the TeX proof?

This is a correction of the auxiliary proof, not a verbatim formalization of the current coordinate paragraph. The physical circuit, dimension/depth hypotheses, constants `r,c`, and main bound stay unchanged. The TeX would need three local changes:

1. Replace the pinned bijection `y₀=0` with the parity-dependent two-to-one spin lift (or explicitly track global regauging flips in the pinned representation). The relation `yₙ=y₀⊕p` is forced by telescoping the wall differences.
2. State the wrap update using parity-adjusted neighbors. For odd parity, copying across the cut complements the copied value; the probabilities remain `1−r,r/2,r/2`.
3. Prove stationary pushforward and transfer the χ² estimate by data processing, in place of assuming a bijective local-spin identification.

For example, the even-parity transition `0000→1001` can be lifted as free spins `0000→1000`, changing only `y₀`. Pinning the output back to `y₀=0` flips all four free spins, giving `0111` and endpoint `y₄=0`—exactly the nonlocal change `00000→01110` in the manuscript coordinates.

The graphical ancestry strategy is retained, but its application to complemented boundary copies requires proofs. The existing ordinary-spin theorem cannot simply be invoked unchanged. The user has requested this explanation; implementation remains unapproved.

## Proof obligations after approval

1. Prove the two-to-one lift, stationary pushforward, and exact local `Γ` intertwining, including the wrap gate and the two-site ring. Assemble the matching and circuit identities using the existing physical product theorems.
2. Prove stationarity of the lifted update. A single-spin flip changes two edge factors, so the existing constant `c=((q+1)/(q-1))²` applies unchanged.
3. Apply the existing general random-map theorem. Complemented copies have the same ancestors and retention probabilities as ordinary copies; the proved checkerboard generating-function bound still gives `(1+c r^h)^(n/2)-1`. Keep the ordinary public copy-process APIs unchanged.
4. Push the bound through `d_p` using the existing χ² data-processing theorem. Supply it to the physical half-word and CP comparison results, then weaken exponent `n/2` to the manuscript's `n`.

The final theorem will retain only the paper's dimension and depth hypotheses. The parity lift, support checks, and auxiliary graph stay internal to the proof. Until these obligations are proved, the full 2-design convergence theorem remains open.
