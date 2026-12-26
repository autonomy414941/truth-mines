# Prescribing the whole primary Sha group in rank two and rank three

> See also the [Fourier recovery theorem](recovery.md) for the full primary Selmer modules of arbitrary 7-power twists of the rank-three curve.

Take either row of the following table.

| $E/\mathbf Q$ | Equation | $p$ | $r$ | $d=\lceil r/2\rceil$ |
|:--|:--|--:|--:|--:|
| 389a1 | $y^2+y=x^3+x^2-2x$ | 5 | 2 | 1 |
| 5077a1 | $y^2+y=x^3-7x+6$ | 7 | 3 | 2 |

Fix **any** integer $a\ge1$ and finite abelian group
$$
       B=\bigoplus_{i=1}^m \mathbf Z/p^{b_i}\mathbf Z,\qquad 1\le b_i\le a
$$
including the empty sum. Write $m_a=\#\{i:b_i=a\}$. Use $N$ for the conductor of $E$.

## Theorem

There are infinitely many pairwise linearly disjoint cyclic extensions $L/\mathbf Q$ of degree $p^a$, split at $pN$, ramified at exactly **$m+d$** primes. Every ramified prime has just one place above it. At all layers $L_j$ of degree $p^j$, $0\le j\le a$, one has
$$
 \begin{gathered}
 E(L_j)=E(\mathbf Q),\qquad
 \operatorname{ord}_{s=1}L(E/L_j,s)=\operatorname{rank} E(L_j)=r,\\
 \mathrm{Sha}(E/L_j)[p^\infty]\ \simeq\ (p^{a-j} B)^{\oplus2}. \tag{1}
 \end{gathered}
$$
All classes in (1) are restrictions of Weil–Châtelet classes over $\mathbf Q$. The Galois action is trivial. One can use these identifications simultaneously with restriction the inclusion into $B^{\oplus2}$ and corestriction multiplication by the relative degree. The faithful twist
$$
   A_j=\ker\big(\mathrm{Res}_{L_j/\mathbf Q} E
                    \xrightarrow{\mathrm{Norm}}\mathrm{Res}_{L_{j-1}/\mathbf Q} E\big)
$$
has $\mathrm{Sel}_{p^\infty}(A_j/\mathbf Q)=0$ for each $j>0$.

Writing $D_j$ for the field discriminant and $\Omega$ for the full real Néron period, one has the relative BSD identity
$$
 v_p\left(\sqrt{D_j}\,
    \frac{L^{(r)}(E/L_j,1)}{\Omega^{p^j-1}L^{(r)}(E/\mathbf Q,1)}\right)
    =rj+2\sum_{i=1}^m\max(0,b_i+j-a). \tag{2}
$$
The argument of $v_p$ is positive rational. The term $rj$ comes from the regulator with heights summed over places. The formula leaves the absolute leading coefficient over $\mathbf Q$ open.

The prime count is **minimal** among degree-$p^a$ cyclic fields split at $pN$ satisfying the conclusions above. In fact the lower bound uses only a single place over each ramified prime, point equality, vanishing of the faithful twist Selmer groups and the two orders in (1) at $a-1,a$.

For each of infinitely many disjoint choices of the ramification set, at least
$$
  \varphi(p^a)^{d-1} \big((p-2)p^{a-1}\big)^{m_a}
                \prod_{b_i<a}\varphi(p^{b_i}) \tag{3}
$$
distinct fields work with **the same discriminant**. For example, for 5077a1 and $a=3$, taking $B=C_{343}\oplus C_{49}\oplus C_7$ gives five ramified primes, at least 18151560 fields per set, and relative valuations $5,12,21$ in the three nontrivial layers.

### Comparison

[Ouyang–Xie, *The growth of Tate–Shafarevich groups in cyclic extensions*, Theorems 4.11 and 5.4](https://www.cambridge.org/core/journals/compositio-mathematica/article/abs/growth-of-tateshafarevich-groups-in-cyclic-extensions/2762DBBA0238FC948CB080559856FB7F) obtain unbounded ranks of torsion groups in a fixed degree. [Graham, Theorem 1, Theorem 9 and Corollary 10](https://hexagonmath.org/pdf/2612.00109v2) starts in analytic rank zero, prescribes fixed groups in sufficiently large degrees, and computes whole groups with multiplicity restrictions in that construction. See in particular the fixed-degree issue on p. 3. [Shaibat, Theorem 1](https://hexagonmath.org/pdf/2612.03059v1) shifts existing elementary factors using a prime with no local $p$-torsion. [Xu, Theorem 1.2](https://arxiv.org/abs/2612.32072v1) studies variation for a CM curve over equal-discriminant cubic fields. These recent preprints are comparisons only.

Here one can choose the entire group at the outset, with any paired multiplicities and even with the extension degree equal to the group exponent. Both curves have positive rank and trivial primary Sha to start. The proof uses the local theory of [Mazur–Rubin](https://arxiv.org/abs/1503.04642v3) for point stability. The extra steps are to retain zero twist Selmer while inserting arbitrary pairs, and to match the resulting descended classes with the order of the whole group. The two types of ramification in this construction have different local conditions.

## Proof and reproduction

* [The arithmetic input](base.md) proves the ranks, primary base vanishing and the relative analytic criterion, including the new rank-three calculation.
* [The construction](fields.md) prescribes the primes, proves the local selection rule and counts the fields.
* [Descent and the lower bound](groups.md) computes the primary groups, maps and leading terms and proves optimality.

The new standard certificate in [manifest.toml](manifest.toml) verifies the odd-rank input using [verify.py](verify.py) and the primitive positive [symbol](plus.txt). It checks 20312 relations of rank 5077, the cubic-order Fourier witness, three reductions and rigorous Mellin sign bounds. Three negative controls corrupt a path, the cubic coefficient and the cutoff respectively. For the even-rank input use the [existing certificate](../relative-bsd-389/README.md). The reductions from these computations and the infinite construction are written mathematical arguments for review.
