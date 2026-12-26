# A conic determines the elementary divisors of Sha

Let $E:y^2+y=x^3+x^2-2x$ (389a1). Take the unique degree-25 subfield of $\mathbf Q(\mu_q)$ for each of $q=\mathbf{101},\mathbf{151}$ and the cyclotomic $\mathbf Z_5$-extension of $\mathbf Q$. Denote their compositum by $L_\infty$ and its layer with cyclotomic degree $5^n$ by $L_n$. Its Galois group over $\mathbf Q$ has coordinates
$$
 C_{25}\times C_{25}\times\mathbf Z_5
$$
with generators $x,y,\gamma$ specified by the respective primitive roots $2,6,2$ (acting trivially on the other factors). Both tame primes have **zero** local 5-torsion. The [previous calculation in this family](README.md) establishes the normalization of the common positive symbol, the rank-two base, and the integral descent used below. Its three tame primes play no role here.

## Theorem

For every finite subfield $K$ of $L_\infty$, the points stay equal to $E(\mathbf Q)$, the analytic and algebraic ranks are two, and the 5-primary Tate–Shafarevich group is finite. The following rule gives its **isomorphism type**.

Let $G=\operatorname{Gal}(K/\mathbf Q)$, and let $D$ be its character group, regarded as characters of the displayed product. Set
$$
 F=D[5],\qquad H=5D[25]\subseteq F.
$$
Use the powers of a common fifth root of unity on $x,y,\gamma$ to identify the ambient order-five characters with $\mathbf F_5^3$. The conic is
$$
 Q(X,Y,Z)=2X^2+Y^2+Z^2+4XZ+3YZ=0.
$$
Put $r=\dim F$, $s=\dim H$, and let $c,d$ count the one-dimensional subspaces on which $Q$ vanishes in $F,H$ respectively. A simultaneous rescaling of the coordinates has no effect.

Read the row indexed by $(r,c,s,d)$ in [profiles.tsv](profiles.tsv). The next six numbers $m_1,\ldots,m_6$ count copies of $\mathbf Z/5^j$ for $j=1,\ldots,6$. The last column counts subfields with this row in $L_2$. The same data are reproduced here.

| $(r,c,s,d)$ | $m_1$ | $m_2$ | $m_3$ | $m_4$ | $m_5$ | $m_6$ | Fields |
|:--|--:|--:|--:|--:|--:|--:|--:|
| $(0,0,0,0)$ | 0 | 0 | 0 | 0 | 0 | 0 | 1 |
| $(1,0,0,0)$ | 0 | 0 | 0 | 0 | 0 | 0 | 25 |
| $(1,0,1,0)$ | 0 | 0 | 0 | 0 | 0 | 0 | 625 |
| $(1,1,0,0)$ | 2 | 0 | 0 | 0 | 0 | 0 | 6 |
| $(1,1,1,1)$ | 0 | 2 | 0 | 0 | 0 | 0 | 150 |
| $(2,0,0,0)$ | 8 | 0 | 0 | 0 | 0 | 0 | 10 |
| $(2,0,1,0)$ | 0 | 8 | 0 | 0 | 0 | 0 | 300 |
| $(2,0,2,0)$ | 40 | 0 | 8 | 0 | 0 | 0 | 250 |
| $(2,1,0,0)$ | 6 | 2 | 0 | 0 | 0 | 0 | 6 |
| $(2,1,1,0)$ | 0 | 6 | 2 | 0 | 0 | 0 | 150 |
| $(2,1,1,1)$ | 10 | 6 | 2 | 0 | 0 | 0 | 30 |
| $(2,1,2,1)$ | 30 | 10 | 6 | 2 | 0 | 0 | 150 |
| $(2,2,0,0)$ | 4 | 4 | 0 | 0 | 0 | 0 | 15 |
| $(2,2,1,0)$ | 0 | 4 | 4 | 0 | 0 | 0 | 300 |
| $(2,2,1,1)$ | 10 | 4 | 4 | 0 | 0 | 0 | 150 |
| $(2,2,2,2)$ | 20 | 20 | 4 | 4 | 0 | 0 | 375 |
| $(3,6,0,0)$ | 12 | 16 | 8 | 0 | 0 | 0 | 1 |
| $(3,6,1,0)$ | 12 | 12 | 16 | 8 | 0 | 0 | 25 |
| $(3,6,1,1)$ | 62 | 12 | 16 | 8 | 0 | 0 | 6 |
| $(3,6,2,0)$ | 176 | 24 | 12 | 16 | 8 | 0 | 10 |
| $(3,6,2,1)$ | 150 | 62 | 12 | 16 | 8 | 0 | 6 |
| $(3,6,2,2)$ | 76 | 124 | 12 | 16 | 8 | 0 | 15 |
| $(3,6,3,6)$ | 300 | 364 | 236 | 12 | 16 | 8 | 1 |

* If $\exp G\le25$, use the listed exponents unchanged.
* If $\exp G=5^a$ with $a>2$, pad the list of exponents (with repetitions) by zeros to length $2|G|/5^a-2$. Add $a-2$ to every entry, including the inserted zeros.

For example, among the 775 cyclic fields of degree 25 there are 625 with trivial 5-primary Sha and 150 with $(\mathbf Z/25)^2$. Over $L_2$ the group has 936 nontrivial cyclic factors and order $5^{1912}$. In $L_n$ for $n>2$ one first adds 312 zeros and then shifts, giving 1248 factors and order $5^{1912+1248(n-2)}$.

The proof recovers the **Galois action** as well. For $K\subseteq L_2$, [action.tsv](action.tsv) and formula (4) below present the dual of the group with its $G$-action by taking the kernel of augmentation on a single cokernel. In particular all the low fields use the same matrix. The rule in higher layers is for the abelian group structure.

## Relation with previous results

The external target is the arithmetic of the leading term in the [Birch and Swinnerton-Dyer conjecture](https://www.claymath.org/millennium/birch-and-swinnerton-dyer-conjecture/) in rank two. Here the calculation also distinguishes the groups giving that term. [Kurihara, *The structure of Selmer groups of elliptic curves and modular symbols*, Theorem 2.2.2 and Remark 2.3.2](https://kurihara.math.keio.ac.jp/StrSelmer3.pdf), gives a containment in an imprimitive Fitting ideal. A zeroth Fitting ideal in general does not determine even the abstract group. We show that a nonsingular ternary quadratic makes the determinant determine a whole two-generator presentation in this setting. The integral argument is needed even when some of the cyclic specializations are singular to first order.

Compare [Jaswal, §§3 and 5](https://hexagonmath.org/pdf/2612.00903v1), for tame quadratic coefficients for CM curves, [Shaibat, Theorems 1 and 5](https://hexagonmath.org/pdf/2612.03059v1), for a cyclic variable and a lift filtration, and [the rank-two cyclotomic calculation, Theorem A](https://hexagonmath.org/pdf/2612.02053v1), for one infinite direction. These preprints are comparisons only. An everywhere invertible two-variable tangent as in the [bicyclic calculation](../../TruthMines/Results/BicyclicCoinvariants/README.md) excludes even one singular rational direction. Here the rank-three group of exponent 25 has six such projective directions. The mixed-subfield order formula of the previous certificate leaves open how to recover elementary divisors or the action.

## 1. The analytic data and the Fitting ideal

Write $R_n=\mathbf Z_5[\operatorname{Gal}(L_n/\mathbf Q)]$, $I_n$ for its augmentation ideal, and $\mathfrak m_n=(5,I_n)$. Use $X=x-1,\ Y=y-1,\ Z=\gamma-1$. Let $\mathcal X_J$ denote the dual of the discrete $5^\infty$-Selmer group over $J$. By [the base and cohomology calculation](descent.md), §1 and §3, the curve has surjective 5-adic representation (the determinant is cyclotomic), $\mathcal X_{\mathbf Q}=\mathbf Z_5^2$, and the local 5-torsion at 5 and 389 is zero. The group orders at 101 and 151 are 106 and 162, also prime to 5. The vanishing persists in all local 5-extensions. Thus with $S_f=\{5,389,101,151\}$ the term $Z_J$ in (5) there vanishes for every subfield. We have a square presentation of $\mathcal X_{L_n}$ compatible with projection to every $J\subseteq L_n$. Cancelling unit pivots gives a two-by-two matrix $H_n$ over $R_n$, by reduction to the residue field. Its augmentation is zero since the augmented cokernel is free of rank two. In particular $\det H_n\in I_n^2$.

For $n\ge1$ put $m=101\cdot151$, $M=m5^{n+1}$, and define the raw element
$$
 \theta_n=\sum_{a\in(\mathbf Z/M)^\times}s(a/M)[a]\in R_n.
$$
Here $[a]$ acts on roots of unity by raising to $a$ and $s$ is the integer symbol in [fourier.md](fourier.md), §1. We claim
$$
                    \theta_n\in(\det H_n). \tag{1}
$$
We give the details since Kurihara's element is modified in both the tame and cyclotomic variables.

First, Kurihara's hypotheses (i)–(iv) hold. Good ordinary reduction, the image, the Tamagawa and non-anomalous conditions follow from the base calculation. For algebraic $\mu=0$, the [previous theorem](README.md) implies that on each pure cyclotomic layer the points are unchanged and primary Sha is zero. Indeed the weights for pure conductors are 2 at each positive level, including the two small levels by the rows in [orbits.tsv](orbits.tsv). Hence the discrete Selmer group over the cyclotomic extension is $(\mathbf Q_5/\mathbf Z_5)^2$ by passage to the direct limit. Equivalently this gives the required cofiniteness in (iii). There is no ramification at bad primes. The relaxation at 101 and 151 does not change the discrete Selmer group, by local vanishing and local duality. Therefore (2.13) of Kurihara's Remark 2.3.2 puts the projected $\xi$ for these two tame primes in the zeroth Fitting ideal of $\mathcal X_{L_n}$.

In the tame variables the raw projection omitting $q$ multiplies the remaining raw element by $A_q-[q]-[q]^{-1}$ by the Hecke relation, with $A_q$ the trace. This factor is a unit since $A_q-2\not\equiv0\bmod5$. It works also for the ordinary regularized elements $\vartheta$ by Kurihara (2.1). In the definition of $\xi$ in §2.1 each proper divisor term transfers a group-ring multiple of a lower $\vartheta$ back to the full level. After projection to the 5-group it is therefore a multiple of the top $\vartheta$ by an element in $\mathfrak m_n$. In detail, the lower element is a unit multiple of the projection of the top one, so lift the unit and the indicated Frobenius factors and multiply by the norm of the kernel. This norm has augmentation divisible by 5. The prime-to-5 multiplicities in projecting a transfer are units. Thus $\xi$ and the top $\vartheta$ differ by a unit.

In the 5-direction write $\theta^{(k)}$ for the raw array at $m5^k$, projected to the 5-group, allowing $k=0,1$. The two lowest arrays are related by $\theta^{(1)}=(A_5-[5]-[5]^{-1})\theta^{(0)}$. Projection of $\theta^{(2)}$ to the tame group gives
$$
 [A_5(A_5-[5]-[5]^{-1})-4]\theta^{(0)},
$$
by summing the five lifts of a unit and then the four unit lifts from the tame denominator. The bracket has augmentation $11$, a 5-unit. Thus the transfer of $\theta^{(1)}$ to the second level is a multiple of $\theta^{(2)}$ by an element of the maximal ideal. For $k\ge2$ projection of $\theta^{(k+1)}$ down one step gives $A_5\theta^{(k)}-\nu\theta^{(k-1)}$ with $\nu$ the transfer. Since $A_5=-3$ is a unit, induction gives the same maximal-ideal assertion for every such transfer. The ordinary regularization $\alpha^{-k}(\theta^{(k)}-\alpha^{-1}\nu\theta^{(k-1)})$ for the unit root $\alpha$ therefore generates the raw ideal at $k\ge2$. The normalization of the real symbol costs only a 5-unit. This proves (1).

Inverting all group elements gives the same ideal also under the opposite Fourier convention. Indeed for a unit $a$ modulo $M$ choose $b,c$ with $bM-389ac=1$. The Fricke involution followed by the matrix with rows $(b,a),(389c,M)$ carries the path $\infty\to c/M$ to $a/M\to\infty$. The Fricke eigenvalue is $-1$. Hence $s(a/M)=s(c/M)$, with $c\equiv-(389a)^{-1}\bmod M$, giving the assertion by reindexing.

## 2. The full quadratic

The verifier uses $M=1906375$ at $n=2$. The degree-two part of $\theta_2$ modulo 5 in the augmentation variables is $2Q$. The constant is exactly zero. On all 24 nonzero vectors of the conic the first nonzero coefficient after specialization is in degree four modulo 5. Indeed the verifier forms the polynomial in $1+t$ using the scalar product of each group exponent with the vector, reduced modulo 5. Terms of degree at most four in characteristic 5 only depend on this residue. This checks the quadratic by evaluation on $\mathbf F_5^3$ (individual degrees below 5), including vanishing of the linear part. The symmetric matrix of $Q$ is nonsingular, since its doubled matrix has determinant $3\bmod5$.

It follows from (1) that $\theta_2$ and $\det H_2$ are associates. Any nonunit multiplier would annihilate the degree-two term modulo 5. For $n>2$ the same holds by the unit projection relation in §1. The initial quadratic of a top presentation is therefore always a nonzero scalar multiple of $Q$.

In particular at exponent at most 25, the valuation in uniformizer units on a nonidentity character $\chi$ of order $5^e$ is 4 if $5^{e-1}\chi$ is on the conic and 2 otherwise (characters written additively). For order 5, the constant vanishes exactly, so $v_{\zeta_5-1}(5)=4$ does not interfere with the fourth coefficient. Passing from the raw conductor to the primitive one costs units by §1, including when the 5-part becomes trivial. At higher exponent the order-five direction is purely cyclotomic, where $Q(0,0,1)=1$, so the valuation is 2. This proves nonvanishing at all nonidentity characters. The stability and leading-term calculation of [descent.md](descent.md), §4, applies.

For an independent check, at exponent at most 25 the resulting log order of Sha is
$$
 2\left((5^r-1)/4+c+5^{r-1}\big((5^s-1)/4+d\big)-r-s\right), \tag{2}
$$
with the second-level summand zero for $r=0$. Indeed each line in $H$ has $5^{r-1}$ order-25 cyclic lifts in $D$, by counting lifts of each generator and dividing by 20. Higher levels add $2|G|/\exp G-2$ at each further step. The argument so far only computes the order.


## 3. Rigidity of the presentation

We prove the algebra needed to go from a determinant to the group. Work in $R=R_2$ with $I=I_2$ and $\mathfrak m=(5,I)$. The ring is complete local. Indeed its reduction modulo 5 is a truncated polynomial algebra with nilpotent augmentation ideal, and $R$ is finite free over $\mathbf Z_5$.

**Rigidity lemma.** Two two-by-two matrices with entries in $I$, associate determinants, and nonsingular initial ternary quadratic modulo 5 are related by invertible row and column operations over $R$.

First the multiplication map $\mathrm{Sym}^2_R I\to I^2$ is injective. Use the polynomial ring in $X,Y,Z$ over $\mathbf Z_5$ and write $J=(X,Y,Z)$ there. The group relations are $r_i=X_i h_i=(1+X_i)^{25}-1$ for the three variables. A quadratic expression with polynomial coefficients vanishing in $R$ is $\sum_i b_i r_i$. Comparing linear terms shows $b_i\in J$ since $h_i(0)=25$ and the coefficients are integral. Every term $b_i r_i$ written as a quadratic expression by splitting off a variable from $b_i$ is zero in $\mathrm{Sym}^2_R I$, since $h_i X_i=0$ in $I$. In the polynomial ring any two quadratic expressions for the same polynomial agree in $\mathrm{Sym}^2 J$. Indeed on a fixed monomial one may exchange either distinguished variable with a factor of its coefficient using bilinearity and commutation of the variables. This proves the assertion by lifting coefficients. In particular for any triple $w$ minimally generating $I$, a symmetric matrix $D$ with $w^t D w=0$ can be written
$$
              D=L+L^t,\qquad Lw=0. \tag{3}
$$
Here $w$ is a column. To see this, present $I$ by three free generators. The kernel on second symmetric powers is generated by products of linear relations with the generators. Symmetrize the corresponding tensors, dividing by 2. All entries of $L$ lie in $\mathfrak m$ by minimality.

For either matrix in the lemma its four entries span $I/\mathfrak m I$, since otherwise its determinant quadratic would use at most two independent linear forms. Thus they generate $I$. There is one relation up to scaling on their initial forms, and the two-by-two array of its coefficients is invertible over $\mathbf F_5$. Otherwise row and column changes could make one entry zero to first order and the quadratic a product of two linear forms. Lift the relation exactly by expressing the redundant entry using the other three. If the coefficient rows are $(a,b),(c,d)$, left multiplication of the original matrix by the matrix with rows $(b,d),(-a,-c)$ makes it symmetric. Its three entries minimally generate $I$.

Write the two symmetric matrices in coordinates $(w_1,w_2,w_3)$ for the two diagonal and the off-diagonal entries. Their coordinates are $w$ and $Cw$ for some $C\in\mathrm{GL}_3(R)$ by minimality. Denote the matrix of the form $w_1w_2-w_3^2$ by $J_0$. For a unit $u$ we have
$$
 w^t(C^t J_0 C-uJ_0)w=0.
$$
Use (3) on the parenthesized matrix. Replace $C$ by $C+\Delta$ with $\Delta=-(C^t J_0)^{-1} L$. It is still invertible, has the same action on $w$, and the new defect is $\Delta^t J_0\Delta$. It kills $w$ as a matrix, so from now on one can take $L$ equal to half the defect at every step. The $\mathfrak m$-adic precision at least doubles. Passing to the limit realizes the same coordinates by a similitude of $J_0$.

Finally any such similitude is a unit scalar times a congruence on symmetric two-by-two matrices. The two diagonal matrix units map to primitive symmetric matrices of determinant zero. Each has a unit diagonal entry (reduce modulo $\mathfrak m$), so is $\lambda_i v_i v_i^t$ with $\lambda_i$ a unit. Taking the determinant of their sum shows that $v_1,v_2$ form a basis. In that basis the off-diagonal generator maps to one with zero diagonal by orthogonality, and its off-diagonal entry $t$ satisfies $t^2=\lambda_1\lambda_2$. This map is $\lambda_1$ times congruence by $\operatorname{diag}(1,t/\lambda_1)$. This proves the lemma.

## 4. Recovering the matrix from finite data

Let $B=\mathbf Z_5[\langle x,y\rangle]$. The three consecutive 25-by-25 arrays in [action.tsv](action.tsv) specify $b,u,v$ modulo $5^9$ in $B$, with rows indexed by the power of $x$ and columns by that of $y$, starting at zero. All have zero augmentation modulo $5^9$. Choose integral lifts in the augmentation ideal, adjusting the coefficient of 1. Put
$$
 P=\begin{pmatrix}1+b&u\\v&1+b\end{pmatrix},\qquad
 H=\gamma\,\mathrm{Id}-P .
$$
Then we have an isomorphism of $R$-modules
$$
             \mathcal X_{L_2}/5^7 \simeq
              \operatorname{coker}(H\bmod 5^7). \tag{4}
$$

The verifier uses the raw representative $\theta_2(g)$ in the polynomial variable $g$ of degree below 25 for the powers of $\gamma$. It checks that both coefficients of the remainder of
$$
 \theta_2(g)-60(g^{25}-1)
$$
modulo $(g-1-b)^2-uv$ vanish in $B/5^9$. The subtraction keeps the group-ring element fixed and kills the derivative at 1 after augmenting $B$. One way to find the arrays is to take the distinguished quadratic factor in $g-1$ of that corrected lift, then complete the square. The remaining discriminant divided by four has initial binary form $2X^2+XY$ with distinct factors. Writing it as $A X^2+B'XY+C Y^2$ with $A$ a unit gives the two factors by the ordinary quadratic formula and Hensel lifting. Only the final remainder, augmentations and linear parts are needed to check the witness.

The linear parts of $b,u,v$ modulo 5 are $3X+Y,2X+Y,X$ respectively. Hence the entries of $H$ generate $I$ and its determinant has initial form $Q$. Polynomial division shows that in $R$
$$
 \theta_2=\epsilon\det H+e,\qquad e\in5^9R\cap I^2,\qquad
 \epsilon\in R^\times.
$$
Indeed the quotient has residue 2 by comparing the quadratic terms. We have $5^9R\cap I^2\subseteq5^7 I^2$ because $5^9 z\in I^2$ implies $z\in I$ by augmentation and $25I\subset I^2$ by the group relations.

One can therefore correct $H$ by a matrix with entries in $5^7 I$ to have determinant exactly $\epsilon^{-1}\theta_2$. In detail, the linear variation $\operatorname{tr}(\operatorname{adj}(H)D)$ for $D$ with entries in $5^k I$ ranges over $5^k I^2$, since the entries generate $I$. Subtract the defect using this variation. The remaining error has precision $2k$ from $\det D$ and the entries still generate $I$. Iterate and pass to the limit. By (1), §2 and the rigidity lemma, the corrected matrix is equivalent to $H_2$. This proves (4) without reducing the rigidity lemma itself to a ring in which 25 is a zero divisor.

Project (4) to $G$ for any $K\subseteq L_2$ by taking coinvariants. The compatible presentations show that it gives $\mathcal X_K/5^7$. The augmentation target is $\mathcal X_{\mathbf Q}/5^7$. By §2 and the Kummer sequence, $\mathcal X_K$ has rank two and torsion dual to primary Sha. Its surjection to $\mathcal X_{\mathbf Q}$ induces an isomorphism on free quotients. Thus the kernel after reduction is exactly the dual of primary Sha once the finite exponents are known to be at most six. The next calculation checks that bound.


## 5. Checking the 23 rows

The subgroup fixing $K$ in the exponent-25 cube intersects the tame group in a lattice modulo 25 with a unique Hermite basis $(a,c'),(0,b')$ in the inverse image in $\mathbf Z^2$. Here $a,b'$ divide 25, $0\le c'<b'$ and $b'\mid(25/a)c'$. The remaining relation is $\gamma^h=x^i y^j$ with $h\mid25$ the positive generator of the inverse image of the projected subgroup in the cyclotomic coordinate. The right side belongs to the tame quotient $P'$, and its order divides $25/h$. We take $0\le i<a$ and $0\le j<b'$ for a unique representative. Conversely these conditions suffice, by taking the subgroup generated by the tame lattice and the displayed relation. This enumerates the 2607 fields without identifying distinct embeddings. Their characters are the triples $(l,m',n')$ modulo 25 satisfying
$$
 al+c'm'\equiv b'm'\equiv hn'-il-jm'\equiv0\bmod25,
$$
giving the two subspaces in the theorem.

In (4) the variable $\gamma$ acts as $P$. Eliminating it therefore leaves the single square matrix
$$
             P^h-x^i y^j\,\mathrm{Id}
$$
over $(\mathbf Z/5^7)[P']$. Indeed evaluation of vectors in $\gamma$ with $\gamma$ acting by $P$ has precisely the linear relations given by $H$ before imposing the monic group relation. The latter implies $\gamma^{25}=1$. Use the regular basis to obtain an ordinary matrix of size $2ab'\le1250$. The verifier eliminates unit pivots, divides the remaining block by 5 and repeats through precision seven. The number of pivots after $j$ divisions gives the multiplicity for exponent $j$. Exactly two factors survive at precision seven in every case. Since the characteristic-zero rank is two, these are the two free factors. The computed finite factors and the number of occurrences of each key agree with the table, and every sum of exponents also agrees with (2).

## 6. Why the shift is exact

If $\exp G=5^a$ with $a>2$, decompose $G=C_{5^a}\times P'$ with $P'$ of exponent at most 25 and generated by at most two elements. This follows by embedding the character group in $C_{25}^2\times(\mathbf Q_5/\mathbf Z_5)$ and observing that its multiple by 25 is cyclic. Write $T$ for a generator minus one in the long factor and $B'=\mathbf Z_5[P']$, with augmentation ideal $J$.

Project a presentation $H_n$ with $K\subseteq L_n$ and lift its entries to $B'[[T]]$ using the polynomial representatives in the long generator. Write the matrix as $\sum M_i T^i$. Then $M_0$ has entries in $J$, and $M_1$ is invertible over $B'$. Indeed the order-five character in the long dual factor is a multiple of an order-$5^a$ character, so is purely cyclotomic in the ambient group. The determinant quadratic along that direction is nonzero by §2. After augmenting $P'$ and reducing modulo 5 it is exactly the determinant of the linear coefficient.

There is a matrix $A$ over $J$ with $\sum M_i A^i=0$. Starting at zero, iterate
$$
 A\longmapsto -M_1^{-1}\left(M_0+\sum_{i\ge2}M_i A^i\right).
$$
Products with at least two factors increase the precision of each difference by at least one in the maximal ideal. The ring is complete as before, and $J$ is closed. Right division now factors the presentation as a unit matrix of power series times $T\,\mathrm{Id}-A$. Indeed subtract $\sum M_i A^i$ termwise and factor $T^i\mathrm{Id}-A^i$ on the right. The remaining matrix reduces to $M_1$ at $T=0$ modulo the maximal ideal of $B'$.

Consequently $\mathcal X_K$ is presented over $\mathbf Z_5$ on the two copies of the regular basis of $B'$ by
$$
 W_a=(\mathrm{Id}+A)^{5^a}-\mathrm{Id}.
$$
For the subfield cut out by $D[25]$ the very same $A$ gives $W_2$. Indeed the extra relation just truncates the long factor at order 25. In characteristic 5, $W_2=A^{25}$, and $J^{49}\subseteq5 B'$ since both augmentation variables have 25th power zero modulo 5. Hence $W_2^2\equiv0\bmod5$. For $j\ge2$ we have
$$
 W_{j+1}=5W_j\left(\mathrm{Id}+2W_j+2W_j^2+W_j^3+W_j^4/5\right).
$$
When $W_j^2\equiv0\bmod5$, the bracket is integral and invertible by reduction modulo 5, and $W_{j+1}\equiv0\bmod5$. Thus every finite Smith exponent, including zero, increases by exactly one. The two free factors persist. The size of the matrix is $2|P'|$, proving the padding and shift rule.

## Verification boundary

The [manifest](manifest.toml) includes both the original symbol check and the conic claim. From the root run `python3 -E -B -O tools/verify_certificates.py certificates/relative-bsd-389 --tier standard`. The new [verifier](conic.cpp) uses [conic.hpp](conic.hpp) for the path sums and exact polynomial arithmetic. The arrays and table are treated as untrusted inputs. One negative control perturbs the ninth 5-adic digit of two entries of $b$ while preserving augmentation and all linear terms modulo 5. The other exchanges elementary divisors of the full field, preserving both order and number of generators. The arithmetic comparison, rigidity and passage to the infinite range above are written arguments for mathematical review. The machine checks cover the finite inputs, congruences and complete subgroup enumeration.
