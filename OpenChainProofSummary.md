# Open-chain error proof summary

Let $n=2m$ be the number of qudits, with $m\ge 1$ and local dimension $q\ge 2$. The full open-chain circuit has $2L+1$ matching layers, and its chronological half-word has $L+1$ layers. Write $\widetilde{\Lambda}_L$ for the sector transition matrix of that half-word. For even $L$, this is the manuscript's $\Lambda^{(L/2)}$. The half-word notation also covers odd $L$.

Let $e_a$ denote the point mass at the input bitstring $a$, and let $\pi_a$ be the global Haar sector law in the parity class of $a$. The subscript makes explicit which parity sector the manuscript's $\pi$ refers to. Set

$$
\begin{aligned}
r &= \frac{2q}{q^2+1}, &
c &= \frac{(q+1)^2}{(q-1)^2}, &
\varepsilon_L &= (1+cr^L)^{n/2}-1.
\end{aligned}
$$

Lean's `chiSquared` already subtracts one. For the probability distributions here, it is

$$
\chi^2(\mu\Vert\nu)
= \sum_{x:\,\nu(x)>0}\frac{\mu(x)^2}{\nu(x)}-1.
$$

The χ² bounds below therefore subtract one only on the right-hand side when expressing the explicit error $\varepsilon_L$.

## Main statement

`openBrickworkMoment_cp_bound` proves the following relative complete-positivity bounds for the two-copy moment $C$ of the full open-chain circuit and the global Haar moment $H$.

$$
(1-\varepsilon_L)H \preceq_{\mathrm{CP}} C
\preceq_{\mathrm{CP}} (1+\varepsilon_L)H.
$$

Here $A\preceq_{\mathrm{CP}}B$ means that $B-A$ is completely positive. The proof uses two statements. [Lean main theorem](BrickworkDesign/Error/OpenDesignBound.lean#L46)

1. `openHalfWord_chiSquared_le` bounds the divergence of the half-word output from Haar for every input bitstring $a$.

   $$
   \chi^2\!\left(\widetilde{\Lambda}_L e_a\;\middle\Vert\;\pi_a\right)
   \le \varepsilon_L
   = (1+cr^L)^{n/2}-1.
   $$

   [Lean half-word bound](BrickworkDesign/Error/OpenDesignBound.lean#L25)

2. `openBrickworkMoment_cp_of_chiSquared` converts a uniform half-word estimate into CP order. For an error parameter $\varepsilon$, its implication is

   $$
   \begin{gathered}
   \forall a\in\{0,1\}^{n},\quad
     \chi^2\!\left(\widetilde{\Lambda}_L e_a\;\middle\Vert\;\pi_a\right)
     \le \varepsilon
   \\
   {}\Longrightarrow{}
   (1-\varepsilon)H \preceq_{\mathrm{CP}} C
   \preceq_{\mathrm{CP}} (1+\varepsilon)H .
   \end{gathered}
   $$

   The main theorem supplies the estimate from the first statement with $\varepsilon=\varepsilon_L$. [Lean CP implication](BrickworkDesign/Error/OpenSectors.lean#L354)

## The half-word bound

The mixing argument is in `openHalfWord_chiSquared_le`. It combines three statements.

1. `exists_pinnedBits` represents each input bitstring $a$ by its total parity $p$ and its free cumulative-parity coordinates. In one-based site notation, the full spin string $y^{(a)}$ satisfies

   $$
   \begin{aligned}
   y_0^{(a)} &= 0,
   &
   y_j^{(a)} &= a_1\oplus\cdots\oplus a_j \quad (1\le j\le n),
   &
   y_n^{(a)} &= p.
   \end{aligned}
   $$

   The free coordinates are $y_1^{(a)},\ldots,y_{n-1}^{(a)}$. Lean states the representation using the inverse map `pinnedBits`, which recovers each bit as $a_j=y_{j-1}^{(a)}\oplus y_j^{(a)}$. [Lean coordinate representation](BrickworkDesign/Parity/OpenCoordinates.lean#L110)

2. `chiSquared_openHalfWord_eq` identifies the χ² divergence in sector-bitstring coordinates with the divergence in pinned spin coordinates. Let $\widehat{\Lambda}_L$ be the transition matrix of the same half-word in the pinned coordinates for parity $p$, and $\widehat{\pi}_p$ the corresponding pinned stationary law.

   $$
   \chi^2\!\left(\widetilde{\Lambda}_L e_a\;\middle\Vert\;\pi_a\right)
   =
   \chi^2\!\left(\widehat{\Lambda}_L e_{y^{(a)}}\;\middle\Vert\;\widehat{\pi}_p\right).
   $$

   [Lean χ² equality](BrickworkDesign/Parity/OpenCoordinates.lean#L525)

3. `openSpinLayers_chiSquared_le` bounds χ² in the pinned spin coordinates. It applies to every starting spin configuration and to either final update phase. For the physical half-word, Lean takes $h=L$ and final phase `L.bodd`, giving

   $$
   \chi^2\!\left(\widehat{\Lambda}_L e_{y^{(a)}}\;\middle\Vert\;\widehat{\pi}_p\right)
   \le (1+cr^L)^{n/2}-1.
   $$

   [Lean pinned-spin mixing bound](BrickworkDesign/Spin/OpenSpin.lean#L712)
