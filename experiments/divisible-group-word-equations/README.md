# Universal word equations in uniquely divisible groups

Which words $w(X,A)$ admit a solution to $w(X,A)=B$ for every choice of $A,B$ in every group with unique roots? Hillar, Levine and Rhea conjectured that their three word operations generate exactly these words. We prove the conjecture. When a word falls outside the generated class, a metabelian group already supplies an equation with no solution. The construction uses one transcendental specialization of the word polynomial. If every root at that specialization fails to supply a counterexample, the lower faces of the polynomial recover the original word operations. [Hillar, Levine and Rhea, Conjecture 1.4](https://lionellevine.github.io/HLR-UniDivGrps.pdf)

## The classification

A group $G$ is *uniquely divisible* if $g\mapsto g^m$ is bijective for every positive integer $m$. A word is a finite string in $X,A$, evaluated by multiplication in the order written. A word is *totally decomposable* if it can be built from $X$ by prepending $A$, appending $A$, and applying

$$
v\longmapsto (v A^k)^{r-1}v,\qquad k\ge0,\quad r\ge2
$$

with integer parameters. A *radical expression* in $A,B$ uses multiplication, inverse and positive integer roots. A single such expression solving the equation identically is equivalent to a solution in the free uniquely divisible group on $A,B$, the formulation of Definition 3.4 in the original paper. Indeed, the free group in this class can be built from finite expressions in these operations by identifying expressions equal at every evaluation. Multiplication and taking roots respect this equivalence, the resulting power and root operations are mutual inverses, and evaluation gives the required homomorphism into any uniquely divisible group.

**Theorem.** The following properties of a word $w$ are equivalent.

1. The word is totally decomposable.
2. For every uniquely divisible group and every $A,B$ in it, $w(X,A)=B$ has exactly one solution.
3. For every such group and every $A,B$, the equation has a solution.
4. The equation admits a radical expression for a solution.

For every word failing these conditions, property 3 already fails in a uniquely divisible metabelian group.

**The constructive direction.** Fix $A$. On word values, the three operations act by left translation, right translation, and $Y\mapsto(YA^k)^r A^{-k}$. All three are bijections with radical inverses. The last inverse sends $B$ to $(BA^k)^{1/r}A^{-k}$. Reversing the construction of the word therefore gives its unique solution. This proves $1\Rightarrow2,4$. Both 2 and 4 imply 3. It remains to prove $3\Rightarrow1$.

A word without $X$, including the empty word, fails property 3 in the additive rationals with $A=0$, $B=1$. For every other word write $w=A^\ell v A^b$ with $v$ beginning and ending in $X$. Multiplying the target on the left by $A^{-\ell}$ and on the right by $A^{-b}$ gives an equivalent equation for $v$. Once $v$ is constructed, the two translation operations restore $w$. We may thus assume that $w$ begins and ends in $X$. With one occurrence of $X$ it is already the initial word. For $n\ge2$ occurrences let $a_i$ count the letters $A$ before occurrence $i+1$ of $X$. Put

$$
0=a_0\le a_1\le\cdots\le a_{n-1}=a,\qquad
P(x,y)=\sum_{i=0}^{n-1} x^i y^{a_i}.
$$

The heights determine the word since $a_{i+1}-a_i$ counts the letters between successive occurrences of $X$.

## A group from a zero of the word polynomial

Call $s,t\in\mathbb C^\times$ *multiplicatively independent* if $s^i t^j=1$ for integers $i,j$ implies $i=j=0$.

**Lemma 1.** If $P(s,t)=0$ for a multiplicatively independent pair, $w(X,A)=B$ fails for some $A,B$ in a uniquely divisible metabelian group.

*Proof.* Choose complex logarithms $L_s,L_t$ and use the character $\chi(u,v)=\exp(uL_s+vL_t)$ of the additive group $\mathbb Q^2$. If $\chi(u,v)^m=1$ for some $m\ge1$, take a positive common denominator $L$ of $u,v$. Raising to the power $L$ gives $s^{mLu}t^{mLv}=1$, so $u=v=0$. In particular the image of $\chi$ contains no nonidentity root of unity.

Give $G=\mathbb C\rtimes_\chi\mathbb Q^2$ the product $(z,b)(v,c)=(z+\chi(b)v,b+c)$. Its commutator subgroup lies in the abelian translation subgroup. For $m\ge1$,
$$
(z,b)^m=\left(z\sum_{j=0}^{m-1}\chi(b)^j,\,mb\right).
$$
The quotient coordinate of an $m$th root is uniquely determined. Its translation multiplier equals $m$ when $\chi(b)=1$ and is nonzero by the geometric sum formula otherwise. The translation coordinate is therefore uniquely determined as well, and always exists.

Let $e_1,e_2$ be the standard basis of $\mathbb Q^2$. Set $A=(0,e_2)$ and $B=(1,ne_1+ae_2)$. Equality in the quotient forces $X=(z,e_1)$ for some $z$. The prefix before occurrence $i+1$ of $X$ has quotient coordinate $ie_1+a_i e_2$. This occurrence contributes $z s^i t^{a_i}$ to the translation, and each $A$ contributes zero. The translation of $w$ is $zP(s,t)=0$, whereas that of $B$ is 1. ∎

For example, $P_{X^2AX}(2,-3/4)=1+2+4(-3/4)=0$. In an integral relation between $2$ and $-3/4$, the valuation at 3 forces the second exponent to vanish and the valuation at 2 forces the first to vanish. This gives a direct instance of Lemma 1 for Example 1 of Hillar, Levine and Rhea.

## From a transcendental specialization to digit sets

Fix a real transcendental $t>1$. Suppose $w$ satisfies property 3. Every root $s$ of $P(x,t)$ is nonzero since the constant term is 1. Lemma 1 implies $s^m t^k=1$ for some integers $(m,k)\ne(0,0)$. Here $m\ne0$ since $t>1$. Each reciprocal root consequently has the form $\xi t^{h/D}$ with $\xi$ a root of unity. Use one positive common denominator $D$ for the finitely many rational exponents, counting roots with multiplicity. For each distinct integer $h$ that occurs, set $Q_h(Z)=\prod(1-\xi Z)$ over roots with that exponent. Each $Q_h$ has constant term 1 and degree $d_h\ge1$.

Normalization at $x=0$ identifies the two sides of the following formula at $U=t^{1/D}$. That number is transcendental over the field of algebraic numbers, for otherwise $t$ would be algebraic. Comparing coefficients of $x$ thus proves the identity in $\overline{\mathbb Q}[U,U^{-1}][x]$,
$$
P(x,U^D)=\prod_h Q_h(xU^h). \tag{1}
$$
At this point $h$ is allowed to have either sign.

**Lemma 2.** Every exponent $h$ in (1) is nonnegative. Every nonzero coefficient of $Q_h$ equals 1. If $S_h$ denotes the set of degrees of its nonzero terms, then
$$
\bigoplus_h S_h=[0,n)\cap\mathbb Z, \tag{2}
$$
where the direct sum means that each integer in the interval has precisely one representation as a sum, and that all sums lie in the interval.

*Proof.* Fix $h$ and minimize the weight $j-hi$ of a monomial $x^iU^j$. In the $g$th factor of (1) the term of degree $b$ has weight $(g-h)b$. Thus its minimum selects the leading term for $g<h$, its constant term for $g>h$, and the whole factor for $g=h$. The product of these selected parts is nonzero and is exactly the minimum-weight part of the product. It has the form $c x^I U^J Q_h(xU^h)$. Its coefficient at the left endpoint $(I,J)$ equals $c$ because $Q_h(0)=1$. On the left of (1) that coefficient is 1. Each remaining nonzero coefficient of $Q_h$ appears at a different $x$-degree and likewise equals 1.

The other endpoint has exponents $(I+d_h,J+h d_h)$. On the left both endpoints lie on the graph $i\mapsto D a_i$. Hence $h d_h=D(a_{I+d_h}-a_I)\ge0$, and $d_h>0$ gives $h\ge0$. This argument includes horizontal edges and products with only one slope. An occurring slope has both $0$ and $d_h$ in its support. In particular its support is neither empty nor a singleton.

Putting $U=1$ in (1) gives $\prod_h\sum_{b\in S_h}x^b=1+x+\cdots+x^{n-1}$. Its coefficients count representations by sums, proving (2). ∎

## A finite interval has mixed-radix places

Write $[0,k)$ for the integers $0,\ldots,k-1$ in this section. The following finite form of de Bruijn's additive-system lemma includes the case where one digit set uses several nonconsecutive places. We give the proof because the assignment of places to digit sets is needed to recover the letters of the word. [Nathanson, Lemma 7](https://arxiv.org/abs/1301.6208)

**Lemma 3.** Suppose finite sets $S_j\subset\mathbb N_0$ containing 0 have direct sum $[0,N)$. Then there are radices $r_i\ge2$ and place values $R_i=\prod_{\ell<i}r_\ell$, with $\prod_i r_i=N$. Each place has an index $c_i$ from the original family and
$$
S_j=\bigoplus_{i:\,c_i=j} R_i[0,r_i).
$$
Here an empty sum is the set $\{0\}$.

*Proof.* For $N=1$ all sets are $\{0\}$ and there are no places. For $N>1$ exactly one set $A$ contains 1. Let $B$ be the sum of all the other sets together with the set of multiples $N\mathbb N_0$. Quotient and remainder modulo $N$ show that $A\oplus B=\mathbb N_0$. Let $k$ be the least nonnegative integer missing from $A$. Then $k\ge2$, and uniqueness excludes $1,\ldots,k-1$ from $B$. Representing $k$ gives $k\in B$.

Induct over the blocks $I_m=mk+[0,k)$. We show that $A$ contains a whole block or none of it, and that $B$ can meet a block only at its start. This holds at $m=0$. For $m\ge1$, if two entries from earlier blocks have sum in $I_m$, the $B$ entry is a multiple of $k$ and the entire block containing the $A$ entry belongs to $A$. Their sums already fill $I_m$. Any entry of $A$ or $B$ in $I_m$, paired with zero, would repeat a representation.

Otherwise $mk$ must itself lie in exactly one of $A,B$, since the summands are nonnegative. If $mk\in B$, adding $[0,k)\subset A$ fills $I_m$ and uniqueness excludes further entries there. If $mk\in A$, any $mk+t\in B$ with $0<t<k$ would represent $(m+1)k$ twice, as $mk+k$ and $(k-t)+(mk+t)$. Hence $B$ misses $I_m$. To obtain any entry of $I_m$ by a sum, an $A$ entry in this block must be used, and its $B$ summand must be 0 since the smallest positive element of $B$ is $k$. Thus $A$ fills $I_m$.

It follows that $A=[0,k)\oplus k A'$ for a finite set $A'$ and that $B\subset k\mathbb N_0$. In particular $k$ divides $N$ and every element of each other $S_j$, since all these elements and $N$ belong to $B$. The multiples of $k$ in the original direct sum have low digit zero. Divide the distinguished set's multiples of $k$ by $k$ to get $A'$, and divide every other set by $k$, keeping its index. The resulting sets tile $[0,N/k)$ directly by the representations of those multiples. Repeat at $N/k<N$. Every extracted low digit gives one place with its original index, and reversing the reductions gives the claimed formula. Singleton sets $\{0\}$ contribute no places. ∎

## Recovering the word

Apply Lemma 3 to the sets $S_h$ in (2), and let $c_i$ denote the slope assigned to place $R_i$. Each digit $q$ in a place $R$ of radix $r$ and slope $h$ contributes the exponent pair $(Rq,hRq)$ to (1). Indeed the decomposition within $S_h$ is direct, and the second coordinate of that factor is $h$ times the first. Across all places the first coordinate is just the ordinary mixed-radix expansion, which is unique.

The expansion with digit 1 at $R$ and all other digits zero gives $D a_R=hR$; here $R<n$. All indices $i<R$ use only smaller places. Thus for $0\le q<r$ and $0\le i<R$,
$$
a_{qR+i}=q a_R+a_i. \tag{3}
$$
Let $v_R$ be the prefix ending at the $R$th occurrence of $X$. Its last height is $a_{R-1}$. Within each consecutive block of $R$ letters $X$, formula (3) gives the same successive height differences as in $v_R$. Between the last $X$ of a block and the first $X$ of the next, it gives the gap $k=a_R-a_{R-1}\ge0$. Thus, literally as words,
$$
v_{rR}=(v_R A^k)^{r-1}v_R.
$$
Starting with $v_1=X$ and taking all the places ends at $v_n=w$. This proves $3\Rightarrow1$. In fact the reconstruction only required that every root at the chosen transcendental $t$ be multiplicatively dependent with $t$. Its contrapositive gives the witness in Lemma 1 for every normalized word outside the class. Restoring exterior powers of $A$ only changes the target. Together with the additive example for words without $X$, this proves the theorem. ∎

For an example where one slope supplies separated places, take $v=(XAX)^2$ and $w=vA^2v$. The three places give $P=(1+xy)(1+x^2y)(1+x^4y^4)$. The first and third factors lie on the same slope and together give the digit set $\{0,1,4,5\}$. Splitting that set as $\{0,1\}\oplus\{0,4\}$ leaves the intermediate place at 2 to the other slope. In order of place value the three word operations use gaps $1,0,2$.

## Relation to the arithmetic questions

Hillar, Levine and Rhea gave the constructive direction, the word polynomial and its affine evaluation. Lemma 5.2 of their paper, credited there to a referee, characterizes total decomposability by geometric polynomial factors. Their Theorem 1.1 constructs metabelian witnesses under a sufficient finite-field hypothesis. The argument here obtains witnesses for every word outside the class by working over $\mathbb C$ and deriving the geometric factors from (1). [Original paper, §§1, 3, 5–7](https://lionellevine.github.io/HLR-UniDivGrps.pdf) · [Journal publication](https://doi.org/10.1112/blms/bds062)

**Conjecture 1.5** asks for a zero of $P_w(x^2,y^2)$ in $(\mathbb F_p^\times)^2$ for every sufficiently large prime $p$ when $w$ is not totally decomposable. **Question 1.9** asks whether the squared-variable polynomial has a factor in $\mathbb Z[x,y]$ irreducible over $\mathbb C[x,y]$. The complex zero in Lemma 1 supplies neither a point for each of those residue fields nor descent of an irreducible component to $\mathbb Q$. Both questions are outside the conclusion of the theorem. [Original statements, pp. 3–5](https://lionellevine.github.io/HLR-UniDivGrps.pdf)

The two search records use the original conjecture and aliases for radical word equations. Citation checks included the conference and journal versions. No earlier solution of Conjecture 1.4 was located in those searches. [Prior-work search](prior-work.md) · [Alias search](prior-work-aliases.md) · [Conference version](https://doi.org/10.46298/dmtcs.2807)

## Exact checks

The proof applies to words of arbitrary length. The accompanying finite checks exercise its algebraic and combinatorial steps with integer and rational arithmetic.

From this directory run

~~~sh
python3 -E -B -O verify.py
python3 -E -B -O independent.py
~~~

**Lower faces.** The first program generates words by the three literal operations. Separately it computes every lower edge of the graph of heights, translates the support on each edge to the origin, and tests whether summing the resulting sets recovers the entire graph with multiplicity one. Lemma 2 identifies those supports in any product (1). Conversely, exact reconstruction gives a direct tiling of the interval, so Lemma 3 and (3) recover the word. The controls include the affine obstruction for $X^2AX$, an affine word with nonconstant value, an indecomposable palindrome, and a digit set using two nonconsecutive places.

**Cyclotomic division.** The second program was implemented independently by Claude Opus 5.5 from the word operations and the cyclotomic test below, without the first program, manuscript or expected counts. It uses exact division in $\mathbb Z[x,y]$. To see why it tests the same property, let $G_r(Z)=1+Z+\cdots+Z^{r-1}$. Equation (3) gives
$$
P(x,y)=\prod_i G_{r_i}(x^{R_i} y^{a_{R_i}}).
$$
For any place let $g=\gcd(R_i,a_{R_i})$ and $Z=x^u y^v$ with $(u,v)=(R_i,a_{R_i})/g$. Then $G_{r_i}(Z^g)=(Z^{r_i g}-1)/(Z^g-1)$ is a product of cyclotomic polynomials $\Phi_m(Z)$ with $m\ge2$. Conversely, if $P$ is a product of $\Phi_m(x^u y^v)$ with $u\ge1$, $v\ge0$ and $\gcd(u,v)=1$, every root $s$ at the fixed transcendental $t$ satisfies $(s^u t^v)^m=1$ for one factor. The reconstruction in (1)–(3) applies. The empty product covers $w=X$.

Two bounds make the polynomial test finite. At $y=1$, a primitive $(mu)$th root is a zero of $\Phi_m(x^u)$ and hence of $(x^n-1)/(x-1)$, giving $mu\mid n$. Degrees in $y$ add in a product, so $v\deg\Phi_m\le a_{n-1}$. The program tries every factor within these bounds and performs exact polynomial division. At each successful division the degree in $x$ decreases.

Each program checks all 16,383 words of length at most 13, including the empty word, and finds exactly 1,456 totally decomposable words. The second also checks ordinary cyclotomic polynomials with negative coefficients, exact and inexact bivariate division, and individual positive and negative examples.
