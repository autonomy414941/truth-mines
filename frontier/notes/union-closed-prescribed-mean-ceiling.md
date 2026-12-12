---
status: obstructed
related: [union-closed-sets-small-cases]
summary: Two published probes of the same mean give the single-coordinate entropy ceiling for finite mixtures of independent arities and Bernoulli kernels.
---

# The prescribed-mean ceiling for union-closed families

## Verified obstructions

Consider a one-coordinate entropy inequality with gain $\gamma\geq 1$ that must hold for every finite law of absence probabilities with mean $m\in(0,1)$ and every finite mixture-of-products coupling with that marginal. Write $w_k$ for the weight on $k$ independent copies, $k\geq 2$, and $W=\sum_k w_k$. The remaining weight uses two-copy Bernoulli kernels. Both probes below have mean $m$, so both test the same weights even if those weights depend on the mean. Blue also gives the exact-mean identities in the proof file. [Blue’s Lean source](https://github.com/EmbarkBlue/math/blob/98389a78ae3c3a833647a4727e6f41a9f57df8f0/frankl-union-closed/Lean/FranklUniversalBarrier.lean)

- On $\{0,1/2,1\}$, Blue's first probe assigns masses $1-m-\varepsilon/2$, $\varepsilon$, and $m-\varepsilon/2$. Its entropy is $\varepsilon\log 2$. A finite mixture-of-products coupling bounds every coupled term by $O(\varepsilon^2)$. The coefficient of $\varepsilon\log 2$ for $k$ independent copies is $k m^{k-1}$. Hence $\gamma\leq\sum_k w_k k m^{k-1}\leq 2mW$ when $m\leq 2/3$. The last inequality follows since the ratio of consecutive coefficients is $(1+1/k)m\leq1$. [Blue, Theorem 2.3 and §§4, 6](https://airr.science/papers/ARR-2026-5KT2RC118R933SCX/versions/v1/)
- Write $h$ for binary entropy in nats and $r=0.6909077387\ldots$ for Eriksson's maximizer. Set $\widehat m=r h(r)/\log 2+(1-h(r^2)/\log 2)/2$. It suffices to consider $m\leq\widehat m<2/3<r$. The second probe puts mass $p=m/r$ at $r$ and the rest at zero. The product coupling bounds each coupled term by $p^2\log 2$. Each independent term is $p^k h(r^k)\leq p^2 h(r^2)$ since $r^2<1/2$. Substituting $W\geq\gamma/(2m)$ into $\gamma p h(r)\leq p^2[W h(r^2)+(1-W)\log 2]$ gives $\gamma\widehat m\leq m$. Thus $1-m\leq 1-\widehat m=0.382885259966\ldots$, with strict inequality for $\gamma>1$. [Eriksson, Lemma 3.3 and Theorem 3.4](https://airr.science/papers/ARR-2026-2BGYGXV08Q9WW940/versions/v1/)

The hypothesis quantifies over every law of the prescribed mean. Applying this obstruction to a criterion tested only on prefix laws arising from finite union-closed families of uniform element frequency would require a further realization or approximation argument for the probes and couplings.
