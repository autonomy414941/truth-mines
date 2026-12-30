# When does a pair of shear partitions expand?

[Applications](README.md) · [Circuit estimates](circuits.md) · [Formalization](../../TruthMines/Results/PairedPartitions/README.md) · [Checks](check.py)

## 1. The finite theorem

Write $P=\mathbb F_5$, $K=\mathbb F_{5^d}$ and $V=K^3\setminus\{0\}$. With subscripts modulo three, let $A_i(t)$ add $t v_{i+1}$ to $v_i$, leaving the other coordinates alone. A tag $l\in K$ partitions
$$
 \Omega=\{0,1,2\}\times P\times V
$$
according to the value of $A_i(cl)v$ at $(i,c,v)$. Every class has size fifteen, one preimage for each $(i,c)$.

Let $R_l f(i,c,v)=f(A_i(cl)v)$, with **averaged** inner products on both sets. These are isometries. Call two tags compatible if for all real mean-zero $f,g$ on $V$,
$$
 \big|\langle R_l f,R_r g\rangle\big|
 \le\frac{29}{60}(\|f\|^2+\|g\|^2).                              \tag{1}
$$
Equivalently the norm of $R_l^*R_r$ on the mean-zero subspace is at most $29/30$, by scaling each nonzero function to unit norm.

**Theorem.** For $x=r-l$, compatibility is equivalent to
$$
 x\ne 0,\qquad P[x^3]=K.                                          \tag{2}
$$
When (2) holds, the two families of fifteen-cliques taken together have at least $|U|/4$ crossing edges for every $U\subseteq\Omega$ with $|U|\le|\Omega|/2$. Count parallel edges separately. When (2) fails, their union is disconnected. If $d$ is prime, the maximum compatible family of these tags has size $|K|/5$.

The [Lean statements](../../TruthMines/Results/PairedPartitions/Statement.lean) give the angle criterion, packing and cut lower bound. They use unnormalized sums and extend test functions by zero. The explicit disconnected set in the failure case follows directly from the orbit proof below.

**Antecedents.** The pairwise angle method for elementary groups is established. See [Ershov and Jaikin-Zapirain, §4](https://arxiv.org/abs/0809.4095v2) on representations of class-two groups and [Kassabov, §6.2, Theorem 6.7](https://arxiv.org/abs/0911.1983v2) on the cycle of elementary subgroups in a Steinberg group. The latter uses $1/\sqrt p$ for the angle bound on the pair of fixed spaces. Here we give an elementary proof and identify exactly the bad pairs for this partition construction. We do not claim a new general angle method.

## 2. Angles

By changing variables separately on each copy of $V$,
$$
 R_l^*R_r=(P_0+P_1+P_2)/3,\qquad
 P_i f(v)=\mathbb E_{c\in P} f(A_i(cx)v).
$$
Each average is an orthogonal projection by additivity and invariance of the uniform measure. Take $X=P_i$, $Y=P_{i+1}$, and let $Z$ average the central shears adding $c x^2 v_{i+2}$ to $v_i$. For $Xu=u$ we have
$$
 XYu=YZu+(u-Zu)/5.                                               \tag{3}
$$
Indeed let $a,b$ denote the successive parameters of the first two actions on the argument. Moving the first action past the second and using $Xu=u$ leaves central parameter $-ab$. At fixed nonzero $b$ averaging over $a$ gives $Z$, while $b=0$ gives $u$ instead of $Zu$. Also $YZu$ is fixed by $X,Y,Z$, by the same commutation and centrality.

For any $f$ subtract the common fixed vector $YZXf$ and write $v=f-YZXf$. Then $YZXv=0$. Apply (3) to $u=Xv$. We have
$$
 \|Yu\|^2=\langle u,XYu\rangle
          =(\|u\|^2-\|Zu\|^2)/5 .
$$
It follows that $2\langle Xv,Yv\rangle\le c(\|Xv\|^2+\|Yv\|^2)$ for $c=9/20>1/\sqrt5$. For $S=X+Y$ we obtain $\|Sv\|^2\le(1+c)\langle v,Sv\rangle$. Completing the square gives $\langle v,Sv\rangle\le(1+c)\|v\|^2$. Thus for $T=2I-S$,
$$
 \|Tf\|^2=\|Tv\|^2\ge(1-c)\langle v,Tv\rangle=(1-c)\langle f,Tf\rangle .
$$
The inequality follows by expanding $\|Tv-(1-c)v\|^2\ge0$.

Put $D_i=I-P_i$ and $D=\sum_i D_i$. Summing the preceding bound over the three pairs gives $D^2+D\succeq 2(1-c)D$, so $D^2\succeq D/10$. On the orthogonal complement of the common fixed space, $D\succeq I/10$. For a direct proof, write $z=Dy$ by rank-nullity. Expand $\langle z-y/10,D(z-y/10)\rangle\ge0$ and use $\langle y,Dy\rangle\le10\|z\|^2$. Consequently $0\preceq I-D/3\preceq 29I/30$ on that complement.

## 3. Orbits and packing

The common fixed functions are exactly the functions invariant under each of the individual shears with parameter in $xP$. Invariance under all three forward shears with parameters $a$ and $b$ implies invariance under the three reverse shears with parameter $ab$, by taking commutators on consecutive coordinates. Commutators in the other direction turn two reverse parameters into a forward one. Thus if $a$ and $x$ are allowed forward parameters, so is $(ax)(xx)=ax^3$. Additivity now gives every parameter in $xP[x^3]$.

Under (2) this gives all forward and reverse additions with arbitrary coefficients. They are transitive on $V$. To see this, arrange that the second or third coordinate is nonzero, adding the first to the third if necessary. Use the nonzero coordinate to set the first to one, then use that one to clear the other two. The common fixed space consists of constants, proving (1).

If $x=0$ the partitions coincide. Otherwise let $H=P[x^3]\ne K$. The nonzero triples satisfying
$$
 v_0\in H,\qquad x v_1\in H,\qquad x^2 v_2\in H
$$
form a nonempty proper invariant set. For the last shear this uses $x^3\in H$. Its centered indicator violates (1). Moreover its inverse images under the two labels coincide, giving a nontrivial cut with no crossing edges.

For prime $d$, every element outside $P$ generates $K$. Two tags in the same additive coset of $P$ therefore cannot coexist, giving the packing upper bound. If $x^3\in P$ then $x^{15}=x^3$ and $x^{25}=x$. If $x\notin P$, the second Frobenius fixes the whole generated field, so $|K|\le25$ by the root bound. Thus for $d>2$ one arbitrary representative per coset works. For $d=2$ take $z$ with $z^{15}\ne z^3$, which exists by the root bound. The line $Pz$ gives five compatible tags. Here an arbitrary transversal may fail. In $P[t]/(t^2-2)$ the element $1+t$ has cube in $P$.

## 4. Expansion and words of tags

Let $B$ be the common block size, initially fifteen, and $\sigma$ an upper bound for the norm of $R_l^*R_r$ on mean-zero inputs. The sum $R_lR_l^*+R_rR_r^*$ has norm at most $1+\sigma$ on the centered space. Indeed
$$
 \|R_l f+R_r g\|^2\le(1+\sigma)(\|f\|^2+\|g\|^2)
$$
for centered $f,g$, and the adjoint has the same norm. The Laplacian of the two systems of cliques is $B(2I-R_lR_l^*-R_rR_r^*)$. Testing the centered indicator of $U$ gives at least
$$
 B(1-\sigma)|U|\left(1-\frac{|U|}{|\Omega|}\right)
$$
crossing edges. With $B=15$ and $\sigma=29/30$ this proves the stated bound.

**A larger family.** For an integer $L\ge1$, use $L$ copies of the slots. A tag is a word $l$ of length $L$ over a compatible set. At a slot of copy $j$, use the label for $l_j$. Merge all classes carrying the same label across the copies, so $B=15L$. The comparison operator is the average of the $L$ old comparison operators. Any two distinct words give $\sigma\le1-1/(30L)$. Thus the same $|U|/4$ edge bound holds on the entire new set. In particular for every fixed $A$ one may choose fixed $L>3A$, take increasingly large prime $d$, and obtain at least $n^A$ tags on $n=15L(5^{3d}-1)$ slots.

**One pair at every degree.** For the application with repeated components we need only one pair, but need to choose the order of a component within a fixed factor. For arbitrary $d\ge1$ take $0$ and a generator $x$ of the multiplicative group. For $d>1$ the order of $x^3$ is at least $(5^d-1)/3>5^{d/2}-1$, too large for a proper subfield. Degree one is automatic. The component orders $15(5^{3d}-1)$ grow by a bounded ratio. Brute search for a monic irreducible polynomial, trial division for irreducibility, and searching elements by their powers all take polynomial time in the component order. One may instead test directly whether the powers of $x^3$ span the field over $P$.

## 5. Checks

[The independent program](check.py) uses integer arithmetic, including exact fraction-free leading minors on the 124 nonzero base triples. It tests the incidence change of variables on all 3,100 ordered tag-pair rows, and (3) as an identity of coefficient counts before passing to a permutation representation. It checks 600 ordered pairs of distinct tags for the cubic extension. In the quadratic extension all eight non-base differences with base cube give a first-coordinate orbit of size 124, against 15,624 for a good difference. The remaining tests compare 100 cuts and their layered multiplicity sums, and check all 120 pairs of a sixteen-tag outer code.
