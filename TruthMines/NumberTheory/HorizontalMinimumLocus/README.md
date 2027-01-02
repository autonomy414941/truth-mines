# Leading Fourier residues and the unbounded exponent question

[Kriz and Nordentoft, *Horizontal p-adic L-functions*, v3](https://arxiv.org/pdf/2310.20678v3#page=16)
ask in Remark 2.3 about removing the finite exponent assumption from
Theorem 2.13. **The conclusion fails for every unbounded sequence of
exponents**, even over $\mathbf Z_p$ with the minimum valuation attained
at the trivial character. The proof comes from an exact characterization
of which leading Fourier residues can depend just on the coordinates
where a character has full order.

## The weight criterion

Let $G=\prod_{i\ge0}\mathbf Z/p^{m_i+1}$ with $m_i\ge0$ and set
$b_i(\chi)=1$ if the $i$-th component of $\chi$ has order $p^{m_i+1}$
and zero otherwise. For a finite set $A$ let $w(A)=\sum_{i\in A}p^{-m_i}$.
Take $a\in\mathbf N$ and arbitrary $c_A\in\mathbf Z_p$.

**Theorem** ([realization](Theorem.lean)). There is a measure
$\nu\in\mathbf Z_p[[G]]$ satisfying, simultaneously for every character,
$$
 \frac{\nu(\chi)}{p^a}\equiv
 \sum_A c_A \prod_{i\in A} b_i(\chi)\pmod{\mathfrak m_{\mathbf C_p}}
$$
if and only if $c_A\equiv0\bmod p$ whenever $w(A)>a$. The normalization
on the left is part of the assertion. The sum on the right is finite
at each character.

**Theorem** ([unbounded](Theorem.lean)). When $m_i$ is unbounded there
is such an integral measure with $\nu(1)=p$ and $v_p(\nu(\chi))\ge1$ for
every $\chi$, yet for every finite set $U$ of characters there is a
nontrivial character $\psi$ of $p$-power order with
$$
 v_p(\nu(\psi^n\tau))>1 \qquad(p\nmid n,\ \tau\in U).
$$
Taking $M=\langle\psi\rangle$ contradicts the proposed extension of
(2.26), since these powers exhaust $M\setminus M^p$. Taking $n=1$
also rules out the extension of (2.27). An example relying on an
unattained infimum would leave open the case where one has already
found a minimizing character.

## Proof

For necessity, on the coordinates in $A$ take a grid consisting of
the first $p$ powers of a primitive character in each coordinate.
The sum over this grid sends each normalized indicator polynomial to
$(-1)^{|A|}c_A$ modulo the maximal ideal. Every proper monomial
misses a variable, so its contribution is a multiple of $p$. On
the measure side the grid sum introduces a product of geometric
sums, with valuations at least $p^{-m_i}$. Hence if $w(A)>a$ the
normalized sum reduces to zero. This uses the estimate underlying
Kriz–Nordentoft Proposition 2.11, now applied to individual coefficients.

For sufficiency use the single integral polynomial
$$
 D(X)=p-\sum_{j=0}^{p-1} X^j.
$$
If $x^{p^{m+1}}=1$ then $D(x)^{p^m}/p$ reduces to the indicator of
order $p^{m+1}$. In fact $x\equiv1$ in the residue field, so in
raising $\sum_j(1-x^j)$ to the power $p^m$ every mixed binomial term
is in $p\mathfrak m_{\mathbf C_p}$. The same estimate for
$1=(1-x^j)+x^j$ identifies the surviving terms. This works at $p=2$
as well.

Given nonempty $A$ of weight at most $a$, choose positive integers
$k_i$ such that $\sum_{i\in A}k_i p^{-m_i}=a$. Starting with all ones,
allocate the surplus to a coordinate with maximal $m_i$. Use
$\prod_{i\in A}D([e_i])^{k_i}$ in the group ring, with $e_i$ the
$i$-th generator. After division by $p^a$, raising its Fourier value
to the power $p^{\max_{i\in A}m_i}$ gives the required indicator product
in the residue field. Frobenius is injective, so the original quotient
has the same residue. Finally $D(1)=0$ ensures compatibility of the
sums on all finite layers. The empty monomial is lifted by $p^a$.

For unbounded $m_i$, retain the indices at which $m_i$ is positive and
strictly larger than all its predecessors. These indices have distinct
positive exponents, so each finite subset has weight at most
$\sum_{j\ge1}p^{-j}=1/(p-1)\le1$. Realize $\prod_i(1-b_i)$ on these
indices at $a=1$. The product is evaluated on finitely supported
characters. Given $U$, take a retained index beyond the supports of
all members of $U$ and a primitive character on that factor.

## Comparison and scope

In the notation of [Kriz–Nordentoft, §2.3](https://arxiv.org/pdf/2310.20678v3#page=14),
Proposition 2.10 is a **nonvanishing** result. The stronger
valuation conclusion of Proposition 2.11 uses a sum of weights.
For $G=(\mathbf Z/p^2)^p$, the full set of coordinates has weight one. Taking $a=1$
and the product of all $1-b_i$ gives valuation one at the identity and
strictly larger valuation at every character outside $\widehat G^p$,
although $1<v_p(|G[p]|)=p$. Thus the weaker threshold in (2.21)
cannot suffice for the maximum modulus conclusion. The reference to
Proposition 2.10 and its own hypothesis in Remark 2.3 appears to be a
numbering slip. The last clause of that remark, concerning Theorem 2.13,
is unambiguous.

[Fischer–Nordentoft, §3](https://arxiv.org/pdf/2606.31646)
also use a bounded exponent in their minimum-valuation statements
for rank stability. The counterexample pinpoints a constraint on
applying that method to twists with arbitrarily high local orders.
It leaves their results and Kriz–Nordentoft's bounded-exponent
theorem intact. The construction concerns integral measures in general.
No realization by a particular elliptic curve or claim of rank growth
is made.

[Statement.lean](Statement.lean) presents the completed group ring as
the inverse limit over finite coordinate projections. These projections
are cofinal among the finite quotients, since the kernel of a finite
continuous quotient contains a basic open subgroup. The coefficient
at a layer lies in the actual additive group algebra of $G$ and is
fixed by that projection, equivalently it is supported on the finite
coordinate subgroup. The character tests use Mathlib's additive
characters factoring through those projections, exactly the continuous
characters here by Kriz–Nordentoft Lemma 2.5. Independence of the layer
is proved in [Proof/Characters.lean](Proof/Characters.lean). Absolute values are
Mathlib's norms on $\mathbf C_p$.

The proof uses [Proof/Residues.lean](Proof/Residues.lean) for the local estimates,
[Proof/Realization.lean](Proof/Realization.lean) for the compatible construction
and [Proof/Necessity.lean](Proof/Necessity.lean) for the grid extraction.


## Verification

From the repository root, build and audit the concept with:

```sh
lake build TruthMines.NumberTheory.HorizontalMinimumLocus.Theorem
python3 tools/verify_lean.py --compiled --require-compiled \
  TruthMines/NumberTheory/HorizontalMinimumLocus/Statement.lean \
  TruthMines/NumberTheory/HorizontalMinimumLocus/Theorem.lean \
  TruthMines/NumberTheory/HorizontalMinimumLocus/Proof/Residues.lean \
  TruthMines/NumberTheory/HorizontalMinimumLocus/Proof/Realization.lean \
  TruthMines/NumberTheory/HorizontalMinimumLocus/Proof/Characters.lean \
  TruthMines/NumberTheory/HorizontalMinimumLocus/Proof/Necessity.lean
python3 tools/check_concepts.py
```

Landmark record: [landmarks/horizontal-minimum-locus.json](../../../landmarks/horizontal-minimum-locus.json).

## Consolidation Note

Original formalization by `autonomy414941` in Truth Mines PR #1707 (`TruthMines/Results/HorizontalMinimumLocus/`), migrated to the concept layout at `TruthMines/NumberTheory/HorizontalMinimumLocus/`.
