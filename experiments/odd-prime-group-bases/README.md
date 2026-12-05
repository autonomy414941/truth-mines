# Four Jennings layers and the modular isomorphism problem in characteristic five

**Abstract.** For every finite $5$-group $G$, its modular group algebra modulo the sixth power of the augmentation ideal determines $G/D_6(G)$, with the prescribed action on the Frattini quotient. In particular, all groups with $D_6(G)=1$ are determined by their modular group algebras over $\mathbb F_5$. This resolves the characteristic-five case of Tuzzolo's Problem 7.1, including its automorphism assertion. More generally, if the relations in a minimal free presentation start in Jennings degree $k$, the corresponding reconstruction holds through degree $k+3$ for $p\ge5$, and through degree $k+1$ for $p=3$. For $k=2$, the improvement in the recoverable quotient from the full group algebra occurs at $p=5$. The proof separates the first variation of a group relator from the initial form of a group element using the linear extension of a power map.

## The reconstruction theorem

Let $p$ be an odd prime and $K=\mathbb F_p$. For a group $U$, let $I_U$ be the kernel of the augmentation $KU\to K$. Write

$$
 D_j(U)=\{u\in U:u-1\in I_U^j\},\qquad A_t(U)=KU/I_U^t .
$$

All groups under comparison are finite $p$-groups. The free group in a presentation is the ordinary free group. We identify the Frattini quotient $U/\Phi(U)=U/D_2(U)$ with $I_U/I_U^2$ by $u\mapsto u-1$. We call the induced map on these vector spaces the **tangent map**. Every unital isomorphism of the truncated algebras preserves their augmentation radicals and therefore has a tangent map.

**Theorem.** For an odd prime $p$, let $F\to G$ map a free basis to a minimal generating set, and suppose its kernel $R$ satisfies $R\subseteq D_k(F)$ for some $k\ge2$. Set

$$
 t=\begin{cases}k+2 & p=3,\\ k+4 & p\ge5.\end{cases}
$$

For every $K$-algebra isomorphism $f:A_t(G)\to A_t(H)$ there is a group isomorphism
$$
             G/D_t(G)\ \xrightarrow{\ \sim\ }\ H/D_t(H)
$$
with the same tangent map as $f$. Only $G$ needs the hypothesis on its presentation.

**Corollary.** For $p=5$, $A_6(G)$ determines $G/D_6(G)$ for every $G$. If $D_6(G)=1$, then $KG\cong KH$ implies $G\cong H$, and
$$
 \operatorname{Aut}_{K\text{-alg}}(KG)
 =\operatorname{Aut}(G)\,\ker\!\left(\operatorname{Aut}_{K\text{-alg}}(KG)
       \longrightarrow\operatorname{GL}(I_G/I_G^2)\right).
$$
Here we embed group automorphisms by linear extension.

Indeed a minimal presentation induces an isomorphism $F/D_2(F)\to G/D_2(G)$, so $k=2$ always applies. An isomorphism of full algebras gives equality of group orders as well as an isomorphism of the truncations. If $D_6(G)=1$, these two equalities force $D_6(H)=1$. For an automorphism of $KG$, compose with the inverse of the group automorphism that realizes its tangent.

**Relation to earlier results.** Röhl's Theorem 3.1.2 reconstructs groups with $D_{k+1}(F)\subseteq R\subseteq D_k(F)$ from $A_{k+1}$ among groups of the same Jennings length. His proof lifts automorphisms acting trivially on the associated graded algebra. Here $R$ need only satisfy the second inclusion. At $k=2$, Hertweck already obtains the isomorphism type of $G/D_4$ from the full algebra for all odd $p$, and Tuzzolo's Corollary 1.3 obtains $G/D_p$ from $A_p$. Thus, from the full algebra, the $k=2$ quotient agrees with Hertweck's at $p=3$ and lies within Tuzzolo's range at $p\ge7$. Our statement also specifies the truncation and realizes the individual tangent map. [Röhl, Theorem 3.1.2](https://doi.org/10.4153/CJM-1990-021-9) · [Hertweck](https://doi.org/10.5486/pmd.2007.3586) · [Tuzzolo, Corollary 1.3](https://arxiv.org/html/2610.40868v1#S1).

Tuzzolo's Problem 7.1 asks to “Extend Theorem A to bases $G/D_p(G)$ of class $p-1$”. Theorem A assumes $D_{p+1}=1$, with a class bound if $D_p\ne1$. With $\nu$ the last nonzero Jennings degree, its first conclusion reconstructs $H/D_{\nu+1}(H)\cong G$ from $A_{\nu+1}(H)\cong A_{\nu+1}(G)$, and its second factors automorphisms of the **full** algebra $KG$. In the outstanding case at $p=5$, $D_5\ne1=D_6$, so $\nu+1=6$. The theorem and corollary above give the two conclusions with no further class bound. The unrestricted odd-prime modular isomorphism problem remains open. [Tuzzolo, Theorem A](https://arxiv.org/html/2610.40868v1#S1) · [Problem 7.1](https://arxiv.org/html/2610.40868v1#S7).

Tuzzolo's companion computations and his separate paper on unipotent automorphisms have distinct deposits. GeWu's effective-head splitting concerns relative defects for class-two, exponent-$p$ systems. The searches for the general modular problem and for the Jennings ceiling are preserved separately. [Tuzzolo's companion code](https://doi.org/10.5281/zenodo.22774195) · [Unipotent automorphisms](https://doi.org/10.5281/zenodo.22774089) · [GeWu](https://doi.org/10.5281/zenodo.24222605) · [General prior-work search](prior-work.md) · [Jennings ceiling search](prior-work-ceiling.md).

## Proof

A group generator of $G$ maps under $f$ to a unit of $A_t(H)$. We will replace each such unit by an element of $H$ with the same tangent and show that the replacements satisfy all the relations in $A_t(H)$. Write $B=A_t(H)$, $J=I_H/I_H^t$, and identify $H/D_t(H)$ with its image in $B^\times$. For $z\in J^j$, its degree-$j$ component means its image in $J^j/J^{j+1}$. The trivial group case follows from the tangent map, so assume the groups are nontrivial.

### Aligning the two inversions

Let $\sigma$ be the linear anti-involution of $B$ given by inversion on $H$, and let $\tau$ be the corresponding anti-involution on $A_t(G)$ transported by $f$. Both act by $-1$ on $J/J^2$ since $h^{-1}-1\equiv-(h-1)\pmod{J^2}$. Their product $u=\sigma\tau$ is an algebra automorphism. It acts as the identity on the associated graded algebra, which is generated by $J/J^2$ and the scalars. It fixes scalars and $(u-\mathrm{id})J^j\subseteq J^{j+1}$, so $u-\mathrm{id}$ raises filtration on $B$. In characteristic $p$, $u^{p^a}=\mathrm{id}+(u-\mathrm{id})^{p^a}=\mathrm{id}$ for $p^a\ge t$. Since $p$ is odd, $u$ has a square root $v$ in its cyclic group. Conjugation by $\tau$ inverts $u$ and hence $v$, giving
$$
 v\tau v^{-1}=v^2\tau=\sigma .
$$
Replace $f$ by $vf$. This preserves its tangent map and makes it intertwine the inversions.

Write $u_i$ for the images of the generators. They satisfy $\sigma(u_i)=u_i^{-1}$. Choose $h_i\in H$ realizing their tangents. They generate $H$ by the Frattini criterion. Put $h_i^{-1}u_i=1+\delta_i$ in $B$, so $\delta_i\in J^2$. Since the product of two unitary elements is unitary for an anti-involution, $\sigma(\delta_i)\equiv-\delta_i\bmod J^3$. On a degree-two product $\sigma$ reverses its two tangent factors. Applying $(1-\sigma)/2$ to products shows that every skew degree-two vector is spanned by brackets $XY-YX$ of tangent vectors. A group commutator represents each such bracket: for $a,b\in H$ with respective tangents $X,Y$, the initial degree-two term of $aba^{-1}b^{-1}-1$ is $XY-YX$. Powers and products in $D_2(H)/D_3(H)$ realize all $\mathbb F_p$-linear combinations. Choose $b_i\in D_2(H)$ with the component of $\delta_i$, and replace $h_i$ by $h_i b_i$. The new error satisfies
$$
                    \delta_i\in J^3.                                      \tag{1}
$$
This ends the correction of the generators for $p=3$.

### A conjugation-equivariant projector

Assume $p\ge5$. Write $p^e=\exp H$, choose a positive representative $a$ of a unit of order $p-1$ modulo $p^e$ which generates $\mathbb F_p^\times$ after reduction, and write $\bar a$ for its residue. Such a lift is obtained by raising any lift of a generator to $p^{e-1}$. On $KH$, define $P$ by linear extension of $P(h)=h^a$ on the group basis. We need a filtered linear operator on $B$ that commutes with conjugation by $H$.

**Lemma.** The operator
$$
               \pi=\frac1{p-1}\sum_{b=0}^{p-2}\bar a^{-b} P^b              \tag{2}
$$
descends to such an operator and is idempotent. In every degree $j<t$, its graded action fixes the subspace
$$
       L_j(H)=D_j(H)/D_{j+1}(H)\ \hookrightarrow\ J^j/J^{j+1},
                   \qquad h\mapsto h-1 .
$$
In degrees $j=3,4$, its graded image equals $L_j(H)$.

*Proof.* Conjugation by $H$ commutes with $P$, and $P^{p-1}=1$ since successive linear power maps compose by multiplying their exponents on the group basis. Formula (2) is the eigenspace projector for the eigenvalue $\bar a$.

The classical Adams operator is the $a$-fold convolution power of the identity. We use its equivariance to separate the first variation from a group element. [Aguiar and Lauve](https://arxiv.org/abs/1403.7584).

To check filtration, use the group-algebra coproduct $\Delta_a(h)=h^{\otimes a}$. On $KH$ we have $P=m_a\Delta_a$, where $m_a$ multiplies the $a$ tensor factors in their specified order. Filter the tensor product by total augmentation degree. The map $\Delta_a$ is an algebra homomorphism and $\Delta_a(h-1)$ has total degree at least one. It follows that $\Delta_a(I_H^j)$ has total degree at least $j$. Ordered multiplication sends a tensor of elements of augmentation degrees $i_1,\ldots,i_a$ into $I_H^{i_1+\cdots+i_a}$. This proves filtration preservation on the full algebra, and consequently on $B$.

Pass first to the associated graded algebra of **the full group algebra**. Its coproduct is defined in all degrees. Write $w$ for the initial form of $h-1$ with $h\in D_j(H)$. Then $w$ is primitive, since the product term $(h-1)\otimes(h-1)$ in $\Delta_2(h-1)$ has degree at least $2j>j$. Under the iterated graded coproduct any primitive maps to the sum of its $a$ placements. Folding these terms shows that $P$ acts by $\bar a$ on primitives. In particular $\operatorname{gr}\pi$ fixes $L_j(H)$ for every $j$.

For a primitive $w$, the placements in distinct tensor factors commute. In the $l$-th power of their sum each of the $a^l$ ordered choices folds to $w^l$. Thus $(\operatorname{gr}P)(w^l)=\bar a^l w^l$. Extend scalars to $K[s_1,\ldots,s_l]$. The coproduct and folding map extend by linearity, and $w=\sum s_iw_i$ is primitive over this ring for primitive $w_i$. Compare coefficients of $s_1\cdots s_l$. It follows that the symmetrized product of $l$ primitives has weight $\bar a^l$, including when the factors have different positive degrees.

By the Jennings–Quillen theorem the graded group algebra is the restricted enveloping algebra of $\bigoplus L_j(H)$. In homogeneous degree $j\le4$ it is spanned by symmetrized products of $l\le j$ homogeneous Lie elements. Indeed, write a product as its average over all permutations plus differences from this average. Each adjacent swap introduces a Lie bracket, decreasing the number of factors by one. Induction gives the span because $l!$ is invertible. For $1\le l\le4$, $\bar a^l=\bar a$ occurs precisely at $l=1$. The polynomial $Z^{p-1}-1$ splits into distinct linear factors over $K$, so $\operatorname{gr} P$ is diagonalizable. Applying (2) to the spanning eigenvectors keeps precisely those of weight $\bar a$, which are the one-factor Lie elements. The graded pieces and induced operators agree with those of $B$ below degree $t$. This proves the lemma. [Jennings](https://doi.org/10.2307/1989916) · [Quillen](https://doi.org/10.1016/0021-8693(68)90069-0).

Starting with (1), correct the $h_i$ successively in degrees $j=3,4$. At the start of each step $\pi\delta_i\in J^j$. By idempotence, the degree-$j$ component of $\pi\delta_i$ is fixed by $\operatorname{gr}_j\pi$, even when $\delta_i$ itself has a lower-degree component. The lemma provides $b_i\in D_j(H)$ representing that component. Multiplication of $h_i$ on the right by $b_i$ changes the relative error to
$$
 b_i^{-1}(1+\delta_i)-1\equiv\delta_i-(b_i-1)\pmod {J^{j+1}} .
$$
The projected error now lies in $J^{j+1}$ and the error itself remains in $J^3$. After these steps,
$$
  e_i=(1-\pi)\delta_i\in J^3,\qquad \pi e_i=0,\qquad \delta_i-e_i\in J^5. \tag{3}
$$
All choices of $h_i$ were made independently of the relator to be tested.

### Evaluating every relation on the corrected generators

Fix $r\in R$. The free group algebra modulo $I_F^t$ identifies with the free associative algebra on $X_i=x_i-1$ truncated before word length $t$. Indeed, in one direction substitute $x_i=1+X_i$, using the finite geometric inverse for $x_i^{-1}$, and in the other substitute $X_i=x_i-1$. These maps are inverse on generators. Thus $r-1$ has an expansion supported on word lengths $d$ with $k\le d<t$.

In $B[s]$, for a central variable $s$, evaluate $x_i$ at $h_i(1+s\delta_i)$. These are units and all the images of $x_i-1$ belong to the nilpotent ideal $J[s]$. A monomial of length $d$ contributes to the coefficient of $s^j$ by choosing $j$ insertions of $h_i\delta_i$, of filtration at least three, and $d-j$ factors $h_i-1$, of filtration at least one. Therefore
$$
       [s^j]\big(r(h_i(1+s\delta_i))-1\big)\in J^{k+2j}.                 \tag{4}
$$
At $p=3$, $t=k+2$, so evaluating at $s=0$ or $1$ gives the same group word. Thus $r(h)=r(u)=1$ in $B$.

For $p\ge5$, $t=k+4$ kills all terms with two or more insertions. In the linear term we may replace $\delta_i$ by $e_i$, because (3) bounds each resulting difference in a length-$d$ monomial by $J^{d-1+5}=0$. Hence
$$
  1=r(u)=r(h)+c,\qquad
  c=\left.\frac{d}{ds}\right|_{s=0}r\big(h_i(1+s e_i)\big).             \tag{5}
$$
For a word evaluated at these new variables put $D(w)=w(0)^{-1}w'(0)$. The product rule gives
$$
  D(vw)=w(0)^{-1}D(v)w(0)+D(w),\qquad
  D(v^{-1})=-v(0)D(v)v(0)^{-1}.
$$
Since $D(x_i)=e_i$, $r(h)^{-1}c$ is a sum of signed $H$-conjugates of elements of $\ker\pi$. Equation (5) identifies this logarithmic derivative with $r(h)^{-1}-1$. Since $\pi$ commutes with every such conjugation and $\pi e_i=0$, we get
$$
                        \pi(r(h)^{-1}-1)=0 .
$$
If the group element $r(h)^{-1}$ differs from $1$ in $B$, the first nonzero component of its difference from $1$ belongs to some $L_j(H)$ with $j<t$. The lemma says that $\operatorname{gr}_j\pi$ fixes that component, a contradiction. Thus $r(h)=1$ in $B$ for every $r\in R$.

### Descending to the groups

The elements $h_i$ define a surjection $G\to H/D_t(H)$. Its linear extension into $B$ sends $I_G$ into $J$, and sends $I_G^t$ to zero. Its group kernel therefore contains $D_t(G)$. The resulting epimorphism of group quotients has the required tangent map by the construction of the $h_i$.

It remains to compare orders. If $\ell_j=\dim_K L_j$, the restricted PBW basis gives the Hilbert series of the full graded group algebra as
$$
       \prod_{j\ge1}(1+z^j+\cdots+z^{(p-1)j})^{\ell_j}.
$$
The truncated algebra determines its coefficients through degree $t-1$. After removing the factors with index below $j$, the coefficient of $z^j$ is $\ell_j$. Thus $G$ and $H$ have the same $\ell_j$ for $j<t$, and their group quotients both have order $p^{\sum_{j<t}\ell_j}$. The epimorphism is an isomorphism. This completes the proof.

## Examples and further consequences

**The class-four base in characteristic five.** Take $U=\operatorname{UT}_6(\mathbb F_5)$ of order $5^{15}$, and let $\mathfrak n$ be the algebra of strictly upper triangular matrices. The natural representation sends $I_U^j$ into $\mathfrak n^j$, whose entries below the $j$-th superdiagonal vanish. Since $\mathfrak n^6=0$ and $U$ acts faithfully, $D_6(U)=1$. For $i<j<k$, the commutator of $1+E_{ij}$ and $1+E_{jk}$, in the convention $aba^{-1}b^{-1}$, is $1+E_{ik}$. Thus $1+E_{16}\in\gamma_5(U)\subseteq D_5(U)$ is nonidentity. Likewise $1+E_{15}\in\gamma_4(U)$ survives modulo $D_5(U)$ because $E_{15}\notin\mathfrak n^5$. As $\gamma_5(U)\subseteq D_5(U)$, the quotient has class exactly four. This realizes the hypotheses excluded by the class bound in Tuzzolo's Theorem A.

**Two generators.** If $G$ has two minimal generators, $A_5(G)$ determines $G/D_5(G)$ at $p=3$, and $A_7(G)$ determines $G/D_7(G)$ at every $p\ge5$, with prescribed tangent. In the free group on two generators the degree-two Lie space is one-dimensional, spanned by their bracket, since $p$ is odd. If its image in $L_2(G)$ survives, no relator can have a nonzero degree-two component. The theorem applies at $k=3$. Otherwise $L_2(G)=0$, and the same holds for $H$ by its graded dimensions. The Jennings Lie algebra is generated as a restricted Lie algebra by $L_1$, by the dimension-subgroup formula $D_j=\prod_{ip^a\ge j}\gamma_i^{p^a}$. When the generators commute, their restricted powers commute too, by $\operatorname{ad}(x^{[p]})=(\operatorname{ad}x)^p$. The Lie algebra is then supported only in degrees $p^a$. Consequently $D_4=D_5$ on both sides at $p=3$ and $D_6=D_7$ at $p\ge5$. Apply the $k=2$ statement after passing to the smaller truncation. For $p\ge7$, the isomorphism type of this quotient from the full algebra also follows from Tuzzolo’s $G/D_p$ result.

**Arbitrarily deep relations.** Let $k=p^a$ with $a\ge2$, let $F$ be free on $x,y,z$, and let $R$ be the normal closure of $x^k$ and $D_t(F)$. Then $G=F/R$ is a finite $p$-group: $F/D_t(F)$ embeds in the normalized units of the finite free truncated algebra. The relation $x^k$ starts exactly at degree $k$, since $(1+X)^k-1=X^k$. The quotient map $F\to G$ maps $D_t(F)$ onto $D_t(G)$ by the dimension-subgroup formula, giving $D_t(G)=1$. Killing $x$ maps $G$ onto the free Jennings quotient on $y,z$ modulo $D_t$. The iterated commutator of $z$ with $t-2$ copies of $y$ has first term of degree $t-1$ containing $ZY^{t-2}$ with coefficient one. Each successive bracket with $Y$ preserves this coefficient. Hence $D_{t-1}(G)\ne1$. Since $t-1\ge k+1$, this example has $D_{k+1}(F)\not\subseteq R$. Its first relation degree is $k$ and its last nonzero Jennings degree is $t-1$. Taking $a\ge2$ makes $k$ unbounded with $k>p$. The theorem recovers the entire group among comparison groups of Jennings length below $t$, and recovers it from the full algebra among all finite $p$-groups.

## Exact checks

The proof is uniform in the rank and in $k$. The accompanying finite computations test its filtration estimates and exhibit their first limitations. In the free two-letter algebra in characteristic five, the $\bar a$-eigenspace of the power operator and the restricted Lie space have the same dimensions $2,1,2,3$ in degrees one through four. In degree five their dimensions are $12$ and $8$. For the commutator relation, two cubic insertions contribute the nonzero term $[X^3,Y^3]$ in degree six. The mismatch of spaces in degree five is specific to characteristic five among the primes $p\ge5$: for $p\ge7$, symmetrization still isolates one factor in degree five. The obstruction from two insertions persists for these primes.

The independent implementation uses the full group basis of the Heisenberg group $\operatorname{UT}_3(\mathbb F_5)$. Its 125 basis elements give 15,625 group-element/conjugator pairs. The projected image has total dimension 31, with graded dimensions $2,1,0,0$ in degrees one through four, exactly the dimensions of the initial group forms. Selecting eigenvalue 4 gives $0,3,2,1$ in the same degrees. A second check uses the 15 matrix units of $\operatorname{UT}_6$ to verify the fifth commutator and the absence of nonzero six-fold products. [Independent replay and audit](audit.md).

Run both standard-library verifiers from this directory.

```sh
python3 -E -B -O verify.py
python3 -E -B -O independent.py
```
