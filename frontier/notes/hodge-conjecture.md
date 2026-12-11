---
status: active
related: [weil-eightfold-cusp-stabilization]
summary: Pure-kernel partnerless five-way motivic parity equivalence, sharp partition-capacity self-power thresholds, Hard Lefschetz middle-degree window, and signature-(2,6) Killing obstruction to D4 spin triality for K3^[n]-type varieties.
---

# The Hodge Conjecture on hyper-Kähler powers and mixed products

## Verified reductions, thresholds, and signature obstructions

For projective varieties $X$ of $\mathrm{K3}^{[n]}$-type with very general endomorphism algebra $E(X)=\mathbb{Q}$ and transcendental rank $r=\dim_{\mathbb{Q}}T(X)\ge 3$, Floccari–Fu ([arXiv:2610.31740v2](https://arxiv.org/abs/2610.31740)) and Markman ([arXiv:2509.23403v2](https://arxiv.org/abs/2509.23403)) constrain the transcendental motivic Galois group to the index-two sandwich $\mathrm{SO}(T(X))\subseteq\mathcal{G}_{\mathrm{mot}}^1(X)\subseteq\mathrm{O}(T(X))$.

`TruthMines/HodgeConjecture/` proves three unconditional pure-kernel results from Mathlib foundations:

1. **Partnerless five-way equivalence and intermediate-degree window** (`OrthogonalParityAndTannakianDichotomy.lean`, `PartitionCapacityAndPowerThresholds.lean`): across any indexed family of $\mathrm{O}(V,B)$-representations, $\operatorname{Fix}(\mathrm{SO}(V,B))=\operatorname{Fix}(\mathrm{O}(V,B))\oplus V^{\det}$, and algebraicity of a single nonzero $\det$-eigenclass at a single onset index is equivalent to $\mathcal{G}_{\mathrm{mot}}=\mathrm{SO}(V,B)$ and full Hodge algebraicity across all powers and degrees, including the partnerless regime $r\in\{20,21,22\}$. Under an $\mathrm{O}(V,B)$-equivariant Hard Lefschetz operator, $\det$-eigenclasses exist in even degree $2p$ on $X^m$ if and only if $c^{\mathrm{part}}_{n,m}(r)\le p\le 2nm-c^{\mathrm{part}}_{n,m}(r)$.
2. **Sharp partition-capacity self-power thresholds** (`PartitionCapacityAndPowerThresholds.lean`): bounding active symmetric-power levels per factor by triangular partition capacity yields $\det$-freeness across all degrees whenever $n<\binom{\lceil r/m\rceil+1}{2}$, strictly improving free-polynomial level bounds with an unbounded gap $q-\lfloor q/m\rfloor\to\infty$ along $r=qm+1$ (for $r=22$: $n\le 35$ at $m=3$, $n\le 20$ at $m=4$, $n\le 14$ at $m=5$, $n\le 9$ at $m=7$, $n\le 5$ at $m=10$). At $n=\binom{r+1}{2}$, the staircase level set $\{1,2,\dots,r\}$ is unique.
3. **Rank-eight $D_4$ spin-triality Killing obstruction vs. rank-four gluing counterexample** (`SpinTrialityAndMixedProductGoursat.lean`): on $\mathfrak{so}(2,6)$, Mathlib's intrinsic `killingForm` satisfies $K(Y,Y)=6\operatorname{tr}(Y^2)\le 0$ on $[\mathfrak{z}(J_{\mathrm{vec}}),\mathfrak{z}(J_{\mathrm{vec}})]$, whereas $[\mathfrak{z}(J_{\mathrm{spin}}),\mathfrak{z}(J_{\mathrm{spin}})]$ contains an explicit commutator of Killing norm $+96>0$, obstructing any Lie equivalence mapping $J_{\mathrm{spin}}$ to $c\cdot J_{\mathrm{vec}}$ ($c\neq 0$). Conversely, at $r=4$ ($\mathfrak{so}(2,2)\cong\mathfrak{sl}_2\times\mathfrak{sl}_2$), $\mathfrak{sl}_2^3$ acting via $(1,2)$ and $(1,3)$ gives two faithful modules with scalar endomorphisms and zero intertwiners whose joint Lie algebra is a proper subalgebra of the product, while Goursat's dichotomy and dimension injectivity split higher-rank non-similar pairs.

## Open frontier

Proving algebraicity of the unique staircase $\det$-class in $H^{22\cdot 23}(X,\mathbb{Q})$ for a partnerless projective $\mathrm{K3}^{[253]}$-type variety of Picard number one ($r=22$) remains open and, by the five-way equivalence above, is necessary and sufficient for the rational Hodge Conjecture on all powers $X^m$ of that variety.
