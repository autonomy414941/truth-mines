# A two-scale bound in the linear Hadwiger theorem

For a finite simple graph $G$, let $h(G)$ be the largest order of a complete minor, with $h=0$ for the null graph. We prove

$$
\chi(G)\le 493{,}000\,h(G).
$$

Wood's Theorem 1.2 gives $1{,}118{,}430$ in the same normalization. The improvement below uses his construction of rooted minors and his bounds for coloring small graphs. Single-stage deletions and accumulated cores have different orders. Accounting separately for them lowers the cost of a chromatic separation. At each recursive rank the available colors already cover the threshold for two separations, eliminating Wood's additive term proportional to the top rank. A piecewise linear bound then charges each separation at its actual minor order. All numbered lemmas and steps below refer to arXiv v2 of Wood's paper. The linear theorem itself is due to Norin and Steiner. [Wood, v2](https://arxiv.org/abs/2610.10831v2) · [Norin and Steiner](https://arxiv.org/abs/2610.05291)

## Coloring the two vertex sets

Use natural logarithms. Write $M=10^5$, $\tau=4.56\cdot10^{18}$ and

$$
N_b=24\tau M^2 b(\log b)^2,\qquad
Q_b=2\tau M b(\log b)^{3/2}.
$$

For each integer $b\ge3$ and graph without a $K_b$ minor, the following bounds hold for its induced subgraphs.

| Maximum order | Maximum chromatic number |
|---|---:|
| $N_b$ | $B b$, with $B=45{,}024.9873$ |
| $Q_b$ | $A b$, with $A=15{,}666.7425$ |

The first row is Corollary 5.7. For the second, put $y=\log\log b$. We have $Q_b\le N_b$ since $\log b>1$. If $y<1161$, Lemma 5.6 gives $(144.4+4y)b<4788.4b$. For $y\ge1161$, the third main step in the proof of Proposition 5.5 (Table 4) bounds the chromatic number by $4285.4207b$ up to order $b(\log b)^{1.2235}$. The side step gives $615.6401b$ up to exponent $0.7345$ for $y\ge1160.9$. Apply Lemma 5.4 with $T=1161$, $\beta=1.2235$, $\beta_G=0.7345$, $\zeta=0.3667$ and $\Phi=615.6401$. Its two input bounds hold for real parameters, as required. We have $T\ge1000.9$, $\zeta>0$, $\beta_G\le1$, $c=4285.4207>0$, $0\le\Phi\le10^4$, $(\beta_G-2\zeta)T\ge1$ and $\zeta T\ge5$. Since $\Phi>190$, the uneven scheme attains the minimum in Theorem 4.3. This gives exponent $1.5902$ and coefficient

$$
2(4285.4207)+42+897.5+10(615.6401)+0.0001=A.
$$

The size factor fits since $2\tau M<2^{80}<e^{80}$ and $0.0902(1161)>80$.

## Separation at the two scales

An $s$-chromatic separation consists of two vertex-disjoint induced subgraphs, each with chromatic number at least $\chi(H)-s$. For an integer $b$ with $\log b\ge1{,}600{,}000$ set

$$
S=78+A+B=60{,}769.7298,\quad
\sigma_b=S b,\qquad
\Psi_b=(32+36{,}000+A+B)b+2.
$$

**Separation lemma.** Every $K_b$-minor-free graph $H$ with $\chi(H)\ge\Psi_b$ has a $\sigma_b$-chromatic separation.

Here are the modifications to the proof of Proposition 8.1. Keep its rank increment, pieces, fans, model and core invariant. Put $k=12b$, $d=18000b$, $\Theta=6b+Bb+2k$. At stage $n\le M\sqrt{\log b}+1\le2M\sqrt{\log b}$ the union of $n$ pieces has at most $n\tau b\log b\le Q_b$ vertices. In Step 1 the union $U$ of the maximal family in the contradiction case has fewer pieces and satisfies the same bound. Thus $\chi(H[U])\le Ab$. If the construction fails, degeneracy gives $\chi(H_1)\le 2d+Ab$, while the invariant and $\mu'\le1.0001b$ give

$$
\chi(H_1)\ge\Psi_b-\Theta-\mu'=2d+Ab+2b+2-\mu'>2d+Ab.
$$

The initial extraction in the zero stage is valid since $\Psi_b\ge\lceil 3.0625(k-1)\rceil$ and $\Theta\ge2k$.

Step 2 uses the same bound $Ab$ for the union $J$ of the chosen pieces. In Step 3 the resulting graph has chromatic number at least $\Psi_b-\Theta-24b-Ab=2d-22b+2$, enough for Corollary 3.3. Its $k$-connected induced subgraph $H_3$ has chromatic number at least $\chi(H)-\Theta-24b-Ab-2k=\chi(H)-\sigma_b$. Steps 4 and 5 depend on the sizes, connectivity and tangency already obtained. In Step 6 the accumulated set $T$ has at most $6n^2\tau b\log b\le N_b$ vertices. The part of the model outside $T$ takes at most $6b$ colors, so its removal together with $T$ costs at most $6b+Bb$.

In Step 7 the graph outside the model has chromatic number at least $\Psi_b-6b-Bb\ge\lceil3.0625(k-1)\rceil$. Its $k$-connected subgraph $H_5$ satisfies $\chi(H_5)\ge\chi(H)-\Theta$. If $H_5$ meets $H_3$ in fewer than $k$ vertices, delete their intersection from $H_5$. Since $\Theta+k\le\sigma_b$, the two disjoint subgraphs give the desired separation. Otherwise their induced union is $k$-connected, has chromatic number at least $\chi(H)-\Theta$, and restores the stated tangency and core invariant by Step 7. In the absence of a separation this construction reaches a model with at least $b$ branch sets, a contradiction.

## Charging the recursive separations

Let $t\ge3$ be integral with $L=\log t\ge4{,}000{,}000$. Define $a_0=t/L$, $\eta=5/(a_0-4)$ and $D(s)$ as the maximum chromatic number of a graph without a $K_{\lfloor s\rfloor}$ minor. For $1\le a\le t$ put

$$
\begin{aligned}
D_* &= D(46a_0/3+4)+1, \qquad K=897.5+10S,\qquad \Lambda=(1+\eta)K,\\
g(a)&=\sum_{j=0}^{3}\big(2(4/5)^j a-t\big)_+,\qquad
P(a)=\Lambda a-Sg(a),
\end{aligned}
$$

where $z_+=\max(z,0)$. On the two child ranks the discount satisfies

$$
g(a)-g(4a/5)\le(2a-t)_+,\qquad
g(a)-g(3a/5)\le 2(2a-t)_+ .
\tag{1}
$$

The first difference telescopes. For the second, $g(a)=0$ up to $a=t/2$. Above $t/2$, for $0<r\le1$ we have $(2ra-t)_+\le(2r-1)_+(2a-t)$ since $a\le t$ (subtract the unclipped terms to get $2(1-r)(t-a)\ge0$ on the right). At the four values of $r$ the coefficients sum to $1+0.6+0.28+0.024=1.904$. Thus $g(a)\le2(2a-t)_+\le2a$. Rounding either child size upwards preserves (1) because $g$ is nondecreasing.

**Weaving lemma.** For each integer $1\le a\le t$, every $21a$-connected $K_t$-minor-free graph $G$ with $\chi(G)\ge D_*+P(a)$ is $(a,\lceil10a/3\rceil)$-woven in Wood's sense. This gives a rooted $K_a$ model and the prescribed linkage for each admissible choice of roots and terminal pairs.

Use strong induction on $a$, following the uneven scheme of Lemma 4.2 and its adaptation in Lemma 9.2. We give the checks wherever the chromatic budget enters. The bound $P(a)\ge(897.5+8S)a$ suffices in Steps 1–6. Step 2 either supplies a rooted model and linkage directly or forces $a>a_0$ by the definition of $D_*$. Steps 3 and 5 use $\chi(G)\ge1+897.5a$. If Step 7a supplies the rooted model we are done. In the remaining case Step 7b gives an induced graph $G_4$ with

$$
h(G_4)<b=\min(2a,t),\qquad \chi(G_4)\ge\chi(G)-137.5a-17.
$$

The rank $b\ge a>a_0$ satisfies $\log b\ge L-\log L\ge L/2\ge1{,}600{,}000$. Here $\log L\le L/2$ for $L\ge4$. Write $u=110+36{,}000+2(A+B)$. The single potential covers the threshold for *both* separations, since

$$
\Psi_b+\sigma_b=ub+2\le 2ua+2
\le (897.5+8S)a-137.5a-17\le \chi(G_4).
$$

The middle inequality follows from $897.5+8S\ge137.5+17+2u+2$ and $a\ge1$. Separate $G_4$, then separate one of its two parts, which still has chromatic number at least $\Psi_b$. The three parts cost respectively $m\sigma_b$ with multiplicities $m=2,2,1$. Each has chromatic number at least $(897.5+8S)a-137.5a-17-4Sa\ge65a$. Thus Corollary 3.3 extracts a $21a$-connected induced graph from each at additional cost at most $42a$. For each resulting child $J'$,

$$
\chi(J')\ge\chi(G)-(179.5a+17+mSb).
\tag{2}
$$

For the single-separation child put $a'=\lceil4a/5\rceil$, and for either double-separation child put $a'=\lceil3a/5\rceil$. For these integer ranks,

$$
\Lambda(a-a')\ge179.5a+17+2mSa .
\tag{3}
$$

Indeed $K=5(179.5+2S)$ and $\eta(a-4)\ge5$. For $m=1$ use $5(a-a')\ge a-4$ and $(1+\eta)(a-4)\ge a+1$. For $m=2$ use $5(a-a')\ge2a-4$ and $(1+\eta)(2a-4)\ge2a+6$. These bounds absorb the additive 17 in both cases. Subtracting $S(g(a)-g(a'))$ in (3) and using (1) gives $P(a)-P(a')\ge 179.5a+17+mS[2a-(2a-t)_+]=179.5a+17+mSb$. By (2), each child meets the induction hypothesis. The children have smaller rank because $a>a_0=t/L\ge L^2/6>10$ by the exponential series. Their connectivity is at least $21a'$ and each excludes $K_t$. For the assembly in Step 9 of Lemma 4.2, put $p=\lfloor 2a/5\rfloor$. Assign $a-2p,p,p$ roots to the child pairs $12,13,23$ respectively. Their three terminal demands are $a-p,a-p,2p$, each within the corresponding child rank. Each child can weave the $2a$ required paths since $a'\ge3a/5$. Step 9 joins each root to its two assigned models along disjoint paths. Every two pairs of children have a common index, giving adjacency of the resulting branch sets. Step 6 then supplies the prescribed linkage as well. This proves the weaving lemma.

## Passing to the Hadwiger number

Take $t=h(G)+1$. For $h\le1$ the claim follows directly. If $h\ge2$ and $\log t<4{,}000{,}000$, Theorem 3.11 gives $\chi(G)<60t\sqrt{\log t}+1\le120000t+1\le180001h$.

Suppose now $L\ge4{,}000{,}000$. The series for $e^L$ gives $t\ge L^3/6$, so $a_0\ge L^2/6$ and $\eta K\le1$. For $s=\lfloor46a_0/3+4\rfloor$ we have $2\le s\le16a_0$, $\log s\le L+3$ and $4(960)^2(1+3/L)\le L$. Theorem 3.11 then yields

$$
D_*\le60s\sqrt{\log s}+2\le \frac{960\sqrt{L+3}}{L}t+2\le t/2+2\le t.
$$

If $\chi(G)\ge42t+D_*+P(t)$, Corollary 3.3 supplies a $21t$-connected induced subgraph of chromatic number at least $D_*+P(t)$ (the extraction threshold is at most $65t$). The weaving lemma at $a=t$ gives a $K_t$ minor, contradicting the definition of $t$. At the root $g(t)=1.904t$. Hence

$$
\chi(G)<\big(42+1+1+897.5+8.096S\big)t
=492933.2324608\,t\le493000(t-1).
$$

The last comparison already holds for $t\ge10000$. The density estimate uses the coefficient 30 in Wood's Theorem 3.11. His subsequent density theorem gives the stronger coefficient 4.5 for every integer minor order at least two, with density measured in edges per vertex in both results. The small-graph coloring bounds also use the Norin–Steiner result stated as Wood's Theorem 5.1. [Wood's explicit density bound](https://arxiv.org/abs/2610.41060)

## Verification

Run the following commands from this directory. They use the Python standard library. The exact checks certify the numerical implications and the piecewise linear inequalities. The graph-theoretic argument uses the cited lemmas with the changes proved above.

~~~sh
python3 verify.py
python3 independent_scale.py
python3 independent_potential.py
~~~

The [audit record](AUDIT.md) describes the independent implementations and their negative controls.

## Prior work checked on December 2, 2026

The [registry search](prior-work.md) covers arXiv, GitHub, Palomar and the other venues listed in its table. Supplementary searches queried DataCite, Zenodo and Hexagon for “linear Hadwiger”, “Hadwiger number” and “chromatic-separable”. The smallest explicit universal coefficient we located was Wood's $1{,}118{,}430$. His Appendix A discusses possible changes to the construction. The short-set bound above keeps his full estimate on the accumulated core. The repository accompanying Norin and Steiner also records their formalization. [Wood](https://arxiv.org/abs/2610.10831v2) · [Norin–Steiner formalization](https://doi.org/10.5281/zenodo.22963515)
