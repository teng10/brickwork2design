# Open-chain proof summary

Consider $n=2m$ qudits with $q\ge2$ and $m\ge1$. Write $\Phi_{\mathcal E}$ for the $2L+1$-layer circuit moment, $\Lambda^{(L)}$ for its sector matrix, and $\Pi_a$ for a normalized sector operator. Let $\pi_a$ be the Haar law in the parity class of $a$, with $\pi(a)=\pi_a(a)$, and set

$$
r=\frac{2q}{q^2+1},
\qquad
c=\frac{(q+1)^2}{(q-1)^2}.
$$

The chronological half-word $\widetilde{\Lambda}$ has $L+1$ layers. It is $\Lambda^{(L/2)}$ for even $L$, and $\Lambda_{\mathrm{even}}\Lambda^{((L-1)/2)}$ for odd $L$. Within each parity class, its weighted reverse gives

$$
\Lambda^{(L)}=\widetilde{\Lambda}^{\mathrm{rev}}\widetilde{\Lambda},
\qquad
(\widetilde{\Lambda}^{\mathrm{rev}})_{ab}
=\frac{\pi(a)}{\pi(b)}\widetilde{\Lambda}_{ba}.
$$

**`openBrickworkMoment_optimal_error_le`** bounds the optimal relative CP error of the full circuit.

$$
\begin{aligned}
\varepsilon_{\mathrm{opt}}
&=\inf\{\varepsilon:(1-\varepsilon)\Phi_{\mathrm{Haar}}
\preceq_{\mathrm{CP}}\Phi_{\mathcal E}
\preceq_{\mathrm{CP}}(1+\varepsilon)\Phi_{\mathrm{Haar}}\},\\
\varepsilon_{\mathrm{opt}}&\le(1+cr^L)^{n/2}-1.
\end{aligned}
$$

[Lean statement](BrickworkDesign/Paper/OpenChain.lean#L342)

**`openBrickworkMoment_optimal_error_eq_diagonal`** gives the maximum diagonal deviation, as in Eqs. (5) and (10). A sector attains this maximum.

$$
\begin{aligned}
\varepsilon_{\mathrm{opt}}
&=\max_a\left|
\frac{\operatorname{Tr}(\Pi_a\,\Phi_{\mathcal E}(\Pi_a))}
{\operatorname{Tr}(\Pi_a\,\Phi_{\mathrm{Haar}}(\Pi_a))}-1
\right|\\
&=\max_a\left|\frac{\Lambda^{(L)}_{aa}}{\pi(a)}-1\right|\\
&=\max_a\chi^2(\widetilde{\Lambda}e_a\Vert\pi_a).
\end{aligned}
$$

[Lean statement](BrickworkDesign/Error/OpenSectors.lean#L531)

**`openBrickworkMoment_diagonal_eq_chiSquared`** is Lemma 4's identity for each input sector. Its nonnegative right-hand side justifies removing the absolute value before maximizing.

$$
\frac{\Lambda^{(L)}_{aa}}{\pi(a)}-1
=\chi^2(\widetilde{\Lambda}e_a\Vert\pi_a)\ge0.
$$

[Lean statement](BrickworkDesign/Error/OpenSectors.lean#L235)

**`exists_pinnedBits`** proves that every bitstring has a cumulative-parity representation. `pinnedSpins` inserts the endpoints, and `pinnedBits` implements the inverse map.

$$
\begin{aligned}
y_0^{(a)}&=0,\qquad y_j^{(a)}=a_1\oplus\cdots\oplus a_j,\qquad y_n^{(a)}=p,\\
a_j&=y_{j-1}^{(a)}\oplus y_j^{(a)}\qquad(1\le j\le n).
\end{aligned}
$$

Here $p$ is the total parity, and $y_1,\ldots,y_{n-1}$ are free. [Lean statement](BrickworkDesign/Parity/OpenCoordinates.lean#L110)

**The laws $\widehat{\Lambda}$ and $\widehat{\pi}_p$.** A hat denotes cumulative-parity coordinates. `openSpinLayer` defines one transition layer by independent copy/refresh updates at the active positions. At rate $r$, each copies either neighbor with probability $r/2$, or takes a fair bit with probability $1-r$. Its half-word product is

$$
\widehat{\widetilde{\Lambda}}
=\widehat{\Lambda}_L\cdots\widehat{\Lambda}_0,
\qquad
\widehat{\widetilde{\Lambda}}_{y^{(a)},y^{(b)}}=\widetilde{\Lambda}_{ab}
\quad\text{within parity }p.
$$

[Layer definition](BrickworkDesign/Spin/OpenSpin.lean#L47) · [Half-word identification](BrickworkDesign/Parity/OpenCoordinates.lean#L438)

`openSpinWeight` defines $W_p$ as the product of edge weights, including the pinned endpoints. Normalizing gives $\widehat{\pi}_p$. Either layer phase preserves this law at rate $r$.

$$
\begin{aligned}
W_p(y)&=\prod_{j=0}^{n-1}w_q(y_j\oplus y_{j+1}),
\qquad w_q(0)=q+1,\quad w_q(1)=q-1,\\
\widehat{\pi}_p(y)&=\frac{W_p(y)}{\sum_zW_p(z)}.
\end{aligned}
$$

The sum is over free configurations with endpoints $0,p$. [Weight definition](BrickworkDesign/Spin/OpenSpin.lean#L39) · [Haar-law identification](BrickworkDesign/Parity/OpenCoordinates.lean#L497) · [Stationarity](BrickworkDesign/Spin/OpenSpin.lean#L318)

**`chiSquared_openHalfWord_eq`** expresses the half-word divergence in cumulative-parity coordinates, using the transition identification of Lemma 5 and the corresponding Haar law.

$$
\chi^2(\widetilde{\Lambda}e_a\Vert\pi_a)
=\chi^2(\widehat{\widetilde{\Lambda}}e_{y^{(a)}}\Vert\widehat{\pi}_p).
$$

[Lean statement](BrickworkDesign/Parity/OpenCoordinates.lean#L525)

**`openSpinLayers_chiSquared_le_of_graphs`** bounds the pinned-spin divergence. The physical half-word uses $h=L$ and final phase `L.bodd`.

$$
\chi^2(\widehat{\widetilde{\Lambda}}e_{y^{(a)}}\Vert\widehat{\pi}_p)
\le(1+cr^L)^{n/2}-1.
$$

[Lean statement](BrickworkDesign/Paper/OpenChain.lean#L314)

**`openSpinLayers_chiSquared_le_sum_ancestors`** combines the graph decomposition, joint convexity, and Lemmas 7–8. For the physical half-word, each graph $G$ records the copy/refresh choices in $L+1$ layers, and $A_G$ is its set of initial free-spin ancestors.

$$
\begin{aligned}
\chi^2(\widehat{\widetilde{\Lambda}}e_{y^{(a)}}\Vert\widehat{\pi}_p)
&\le\mathbb E_G[(1+c)^{|A_G|}]-1,\\
w(G)&=\prod_{t=0}^{L}\prod_{k=0}^{n-2}
\operatorname{copyChoiceWeight}(r,G_{t,k}).
\end{aligned}
$$

The expectation uses the graph probabilities $w(G)$. [Lean statement](BrickworkDesign/Paper/OpenChain.lean#L223)

**`graph_pow_ancestors_le`** is Lemma 9's ancestor-moment bound for $h+1$ layers. It assumes independent normalized graph choices, complementary active sets, retained parents in the opposite class, and a sum of incoming copy probabilities at most $r$ for each target, with $c,r\ge0$.

$$
\begin{aligned}
\mathbb E_G[(1+c)^{|A_G|}]&\le(1+cr^h)^K,\\
K&=|A(h)^c|.
\end{aligned}
$$

Here $A(t)$ is the active set at backward layer $t$, so $K$ counts the free sites untouched by the first chronological layer. For the physical half-word, $h=L$ and $K\le m=n/2$, giving the exponent in the preceding mixing bound. [Lean statement](BrickworkDesign/Paper/RandomGraph.lean#L427)
