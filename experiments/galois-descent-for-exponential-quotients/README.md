# Galois descent for the dimensions of exponential quotients

Let $[M](x,y)=(Mx,y^M)$ on $\mathbb G_a^n\times\mathbb G_m^n$. Which rational row spaces support the lower convex hull of the image dimensions under these maps? We give a finite algebraic construction of the lower convex hull of the dimensions, classify the equality spaces in a number-field family, and, for each $n\ge2$, construct dimension-$n$ varieties for which **every** rank-$k$ image has dimension $\min(2k,n)$. In the balanced construction with a linear additive factor, the least possible degree of a field of definition of the plane is exactly $n$.

## Reusable core & next barrier

* For an arbitrary geometrically irreducible variety over a number field, take the joint span of the additive and logarithmic differentials on **each conjugate**. Average the ranks before minimizing over constant algebraic subspaces. The smallest and largest minimizers descend to rational row spaces. This recovers every supporting line and its endpoint quotients (Theorem A).
* For selected embeddings, the rational spaces on the mean-slope line are exactly the vector spaces over one explicit intermediate field, even for a nonnormal input field. This gives **all** minimizers of the associated Masser exponent. The coordinate loads of a weighted sample of conjugates give its exact vertical distance from the rational polygon at every dimension (Theorem B).
* Pair a consecutive-embedding plane with the values of a variable monic polynomial at fixed rational nodes. This realizes the largest possible image dimensions simultaneously, with a sharp field-degree obstruction for the plane (Theorem C).
* The polygon can lose rational points in the interior of a face. Theorem B recovers them for its family. For arbitrary varieties, deciding which intermediate dimensions on a flat face have rational equality spaces is a separate problem. Quotient dimensions constrain the algebraic locus of a putative exponential point. They do not determine the transcendence degree of an individual complex point.

## A. Rational quotient dimensions by Galois descent

Write $F=\overline{\mathbb Q}$. Let $V\subseteq\mathbb G_a^n\times\mathbb G_m^n$ be geometrically irreducible over a number field $K$. For a $k$-dimensional $U\subseteq\mathbb Q^n$, choose an integral row basis of its rational span and let $r(U)=\dim\overline{[M]V}$. For each embedding $\sigma:K\to F$, put $L_\sigma=F(V^\sigma)$. For $W\subseteq F^n$ define
\[
 R_\sigma(W)=\dim_{L_\sigma}\operatorname{span}
 \left\{\sum w_i\,dx_i,\ \sum w_i\,dy_i/y_i:w\in W\right\}
 \quad\text{in }\Omega_{L_\sigma/F}.
\]
The two forms for each $w$ contribute to **one** span. Write $\bar R$ for the arithmetic mean over the embeddings. Algebraic row spaces in this formula require no nonintegral monomial maps.

**Theorem A.** For every real $t$,
\[
 \min_{U\le\mathbb Q^n}\{r(U)-t\dim U\}
   =\min_{W\le F^n}\{\bar R(W)-t\dim W\}.                 \tag{1}
\]
Both the smallest and the largest minimizer on the right are scalar extensions of the corresponding rational minimizers. The right hand side yields the lower convex hull of the pairs $(\dim U,r(U))$ and a nested rational flag through all its vertices. Given number-field equations for $V$ there is a terminating elimination procedure to compute the hull and these extremal rational subspaces.

**Proof.** In characteristic zero the rank of the differentials of rational functions equals their transcendence degree, by a separating transcendence basis. Scaling a monomial differential by the inverse monomial gives its logarithmic differential. Thus $R_\sigma(FU)=r(U)$, independently of basis or embedding. The span for $W+W'$ is the sum of the two spans, and the span for $W\cap W'$ is contained in their intersection. Hence $R_\sigma$ is submodular. So is $f_t=\bar R-t\dim$, since dimension is modular. The costs take finitely many values. The minimizers are closed under sum and intersection, so there are unique largest and smallest ones (choose maximal and minimal dimension). Every automorphism $\tau$ of $F/\mathbb Q$ induces a semilinear isomorphism $L_\sigma\to L_{\tau\sigma}$, so $R_{\tau\sigma}(\tau W)=R_\sigma(W)$ and the mean rank is invariant. Hence it fixes the two extremal spaces. Their unique reduced row echelon matrices have rational entries. This proves (1) and both extremality statements.

If $t<t'$, let $A,B$ minimize the respective costs. Submodularity gives
\[
 f_t(A)+f_{t'}(B)-f_t(A\cap B)-f_{t'}(A+B)
 \ \ge\ (t'-t)\dim(A/(A\cap B)).
\]
Minimality bounds the left hand side above by zero. Thus $A\subseteq B$. At a tie the dimensions of the least and greatest minimizers are the abscissae of the two ends of the face. At each vertex, a supporting slope in the interior of the normal cone has a unique minimizing row space. At intermediate dimensions along a face, the relaxed minimum can be smaller than the rational minimum (Section B). The canonical flag argument is the submodular slope filtration on the lattice of subspaces. [Randriambololona, Theorem 6](https://arxiv.org/pdf/1609.00738)

For the algorithm first take the radical of the ideal of the given equations, localized at the product of the torus coordinates. Geometric irreducibility makes this ideal prime after extension to $F$. Compute the conjugate ideals by conjugating coefficients. Choose a basis of each differential space by linear algebra in the function field, using a Jacobian presentation of the module of differentials. On each of the finitely many Schubert cells parametrized by a reduced echelon matrix with fixed pivot columns the two lists of forms have entries polynomial in the chart variables with function-field coefficients. To impose $R_\sigma\le j_\sigma$, clear the fixed function-field denominators of the minors and reduce their coefficients modulo the defining prime ideal (include inverse torus coordinates). The resulting normal-form coefficients are polynomial equations in the chart variables over $F$. For each dimension, enumerate all integer rank bounds $0\le j_\sigma\le 2n$ and test simultaneous nonemptiness over $F$ by elimination. Minimizing the sum of the bounds gives the exact minimum mean rank at that dimension. Take the lower hull. For each face slope choose the smallest and largest minimizing dimensions and solve the corresponding feasible systems with optimal sum. The union of the solution sets with optimal sum gives all minimizers at the chosen dimension. At an extremal dimension there is exactly one, so its echelon coordinates are rational. End vertices are also obtained by slopes outside $[0,2]$. All field and ideal operations involve finitely many algebraic numbers. No complexity bound is used. $\square$

At $t=1$, (1) computes the maximal shortfall from Zilber's rotundity inequality $r(U)\ge\dim U$. Rotundity already has finite and differential tests. The additional data here are the other slopes, their canonical rational quotients, and the obstruction to omitting conjugates.

## B. Equality in the selected-embedding bound

Let $E/\mathbb Q$ have degree $n$, $L$ be its normal closure, $G=\operatorname{Gal}(L/\mathbb Q)$, $J=\operatorname{Gal}(L/E)$, and $X=G/J$ the embeddings. Choose $\varnothing\ne S\subseteq X$ of size $a$. Write $\widetilde S$ for its inverse image in $G$. Define
\[
 H=\{h\in G:\widetilde S h=\widetilde S\},\qquad D=L^H\subseteq E.
\]
For $U\le_{\mathbb Q}E$, write $k=\dim U$, $v_S(u)=(s(u))_{s\in S}$, and $d_S(U)=\dim_F\operatorname{span}_F v_S(U)$.

**Theorem B.** The inequality $d_S(U)\ge ak/n$ is an equality precisely when $DU=U$, where $DU$ denotes the $D$-linear span. Thus the possible equality dimensions are exactly the multiples of $[D:\mathbb Q]$ from zero to $n$. If $\Lambda$ is a full lattice in $E$ and $\Gamma=v_S(\Lambda)$, then every proper complex subspace $P\subsetneq\mathbb C^S$ satisfies
\[
 \frac{n-\operatorname{rank}_{\mathbb Z}(\Gamma\cap P)}
      {a-\dim_\mathbb C P}\ge n/a.                                  \tag{2}
\]
Masser’s invariant $\mu(\Gamma)$ is the minimum of the ratio in (2), with the zero subspace included. This is the generalized Dirichlet exponent of Masser (1981, p. 82). Its value $n/a$ in this family is known. The minimizing $P$ are in bijection with the proper $D$-subspaces $U$ of $E$, by $U\mapsto \operatorname{span}_\mathbb C v_S(U)$. In particular the zero subspace is the unique minimizer exactly when $D=E$.

**Proof.** Separability identifies $E\otimes_\mathbb Q F$ with $F^X$ by the full evaluation map. Let $W$ be the extension of $U$ in these coordinates, and $\pi_I$ coordinate projection to $I\subseteq X$. Choose a set $B$ of $k$ coordinates that restrict to a basis of $W^*$. For every $g$,
\[
 d_S(U)=\dim\pi_{gS}W\ge |B\cap gS|.
\]
The equality on the left uses rationality of $U$ and conjugation of minors by an extension of $g$ to $F$. Transitivity makes the mean of the right side $ak/n$. This is the selected-embedding rank inequality in the proof of Banks’s Proposition 4.2. [Banks](https://arxiv.org/pdf/2610.31402)

At equality, for **every** coordinate basis $B$ and every translate $I=gS$, the inequality above is tight. Extend a coordinate basis of the restriction to $I^c$ to a full coordinate basis. Then $\dim\pi_I W+\dim\pi_{I^c}W=k$. This is equivalent to $W$ being invariant under the diagonal idempotent with support $I$, by the inclusion of $W$ in the direct sum of its two coordinate projections. Conversely, invariance under every translate idempotent gives equality: any coordinate basis must contain exactly $\dim\pi_I W$ coordinates from $I$.

The Boolean atoms of these translates are the fibers of $G/J\to G/H$. Indeed, $xJ$ and $yJ$ have the same membership in every translate exactly when $x\widetilde S^{-1}=y\widetilde S^{-1}$, or $y^{-1}x\in H$. Here $J\le H$ because $\widetilde S$ is right $J$-invariant. The algebra generated by the idempotents consists of all diagonal functions on the atoms, as each atom indicator is a product of indicators and complements. Under the separable splitting this algebra is precisely multiplication by $D\otimes_\mathbb Q F$: restrictions of the embeddings to $D$ index those atoms. Invariance descends to $DU=U$, and conversely. The dimension list follows from a $D$-basis of $E$. For example take $E=\mathbb Q(\sqrt[4]2)$ and select the two embeddings fixing $\sqrt2$. Their translates give precisely the two restriction fibers over $D=\mathbb Q(\sqrt2)$. The interior equality spaces are exactly the lines $uD$ for $u\in E^\times$.

For (2), put $U=v_S^{-1}(P)$ in $E$. Clearing denominators in $\Lambda$ shows that its dimension is the lattice intersection rank. Then $\dim P\ge d_S(U)\ge ak/n$; equality in (2) requires equality twice, hence $P=\operatorname{span}_\mathbb C v_S(U)$ with $U$ a $D$-space. Conversely for a proper $D$-space the span has dimension $ak/n<a$, and the rank inequality prevents its inverse image from having dimension larger than $k$. This proves bijectivity. $\square$

**Exact cost of using fewer conjugates.** Fix a rational basis $(b_j)$ of $E$. Let $A_S$ be the additive plane spanned by the rows $(s(b_j))_j$ for $s\in S$. For $A_S\times\mathbb G_m^n$ the rational rank is $k+d_S(U)$, identifying $\mathbb Q^n$ with $E$ in this basis. Its polygon is the single segment of slope $1+a/n$. Now assign probabilities $p_g$ to the elements of $G$ (elements with the same translate contribute their combined weight), set $h_x=\sum_{g:x\in gS}p_g$, and let $h_{(1)}\le\cdots\le h_{(n)}$ be the sorted loads. In the constant algebraic relaxation the exact minimum at dimension $k$ is
\[
 k+\sum_{j=1}^k h_{(j)}.                                               \tag{3}
\]
Indeed the additive rank on $W$ in full embedding coordinates is $\dim\pi_{gS}W$ and the independent torus contributes $k$. Any coordinate basis $B$ yields the lower bound $k+\sum_{x\in B}h_x$; the coordinate subspace on the $k$ least-loaded coordinates attains (3). The largest vertical drop below the rational **polygon** is $\tfrac12\sum_x|h_x-a/n|$, by taking all below-mean coordinates. A single conjugate can lose $a(n-a)/n$. Even the uniform average at a fixed interior dimension need not equal the rational minimum there, by the equality classification.

For $G=X=\mathbb Z/n$ and the consecutive set $S=\{0,\ldots,a-1\}$, $0<a<n$, preserving the polygon is equivalent to $h_j=a/n$ for all $j$. The difference $h_j-h_{j-1}=p_j-p_{j-a}$ makes this equivalent to constancy on the residue classes modulo $\gcd(n,a)$. Consequently the least support size is $n/\gcd(n,a)$, achieved by uniform mass on one such class. Coprime $n,a$ require all $n$ embeddings with equal weights in this relaxation.

## C. Maximal quotient dimensions at the least field degree

Fix $n\ge2$ and $1\le a<n$, and put $b=n-a$. Let $E/\mathbb Q$ be cyclic of degree $n$, with generator $\sigma$, and take $S=\{1,\sigma,\ldots,\sigma^{a-1}\}$ (here $1$ is the identity embedding). Such fields exist for all $n$, for example as degree-$n$ subfields of $\mathbb Q(\zeta_p)$ for primes $p\equiv1\bmod n$. Choose distinct rational $c_1,\ldots,c_n$ and let $Y_b$ consist of the points
\[
 y_i=P(c_i)\ne0,\qquad P(T)=T^b+\sum_{j=0}^{b-1}u_jT^j .
\]
This is the intersection of an affine $b$-plane with the torus. Put $V=A_S\times Y_b$.

**Theorem C.** $V$ is geometrically irreducible, additively and multiplicatively free, and Kummer-generic (each inverse image under division-cover map $[m]$, $m\ge1$, is geometrically irreducible). Its dimension is $n$ and every rational rank-$k$ quotient has image dimension
\[
                      \min(k,a)+\min(k,b).                            \tag{4}
\]
Thus it is perfectly rotund: every $0<k<n$ gives dimension $>k$. Taking $a=\lfloor n/2\rfloor$ gives the absolute upper bound $\min(2k,n)$ simultaneously for all quotients. Among products of an $a$-dimensional linear additive plane and a $b$-dimensional torus subvariety, the least field degree for the plane to realize (4) is exactly $n$.

**Additive rank.** If $u_1,\ldots,u_m\in E$ are rationally independent then the square matrix $(\sigma^i u_j)_{0\le i<m}$ is nonsingular. For induction divide row $i$ by $\sigma^i u_1$, making the first column ones. Subtract each preceding row, proceeding from the bottom. The remaining minor has the same form on the elements $\sigma(u_j/u_1)-u_j/u_1$, $j>1$. These are rationally independent, since a rational dependence would put a linear combination of the ratios in the fixed field $\mathbb Q$. This proves the claim including the base $m=1$. Apply it to $\min(k,a)$ independent elements of a rational basis of $U$. This is the automorphism version of the Moore determinant used in characteristic-zero Gabidulin codes. [Augot, Loidreau and Robert](https://arxiv.org/pdf/1703.09125)

**Torus rank.** The affine forms $P(c_i)$ cut out hyperplanes in general position: any $j\le b$ of the evaluations are independent affine coordinates by Vandermonde, their common zero set has codimension $j$, and a general point on it avoids all other hyperplanes. Indeed one can multiply the product of the $j$ selected linear factors by a monic polynomial of degree $b-j$ whose roots avoid the other nodes. For $j=\min(k,b)$ choose $j$ rows of $M$ and $j$ columns $I$ giving a nonzero minor. Wedge the $j$ logarithmic differentials of the corresponding monomials. In coordinates normal to the selected hyperplanes the coefficient of the simultaneous logarithmic pole, i.e. the iterated residue, is $\pm\det M_I$. Indeed multiplying the wedge by $\prod_{i\in I}y_i$ and evaluating at such a point leaves exactly $\pm\det M_I\,\bigwedge_{i\in I}dy_i$. Every other term has a vanishing factor. Hence the wedge is nonzero and the monomial rank is $j$. The additive and torus maps use independent factors, so their dimensions add.

**Freeness and division covers.** The identity embedding row excludes a constant nontrivial rational additive combination. Each hyperplane divisor $P(c_i)=0$ has valuation one on its own evaluation and zero on all others, which excludes a constant nontrivial monomial. Over the algebraically closed constant field the product is rational and geometrically irreducible. For an integer $m>1$, adjoining $m$-th roots of the $n$ evaluations to its function field has degree $m^n$: before adjoining the root of $P(c_i)$, roots of the other evaluations are roots of units at its generic hyperplane divisor. Their equations give finite étale algebras over that discrete valuation ring in characteristic zero, so an extended valuation still gives $P(c_i)$ value one. The next radical equation is Eisenstein. The division cover on the torus is finite étale of degree $m^n$, and on the additive plane it is an isomorphism. The full generic degree and finite étaleness over the smooth irreducible base give a single irreducible component. This proves the division claim. Any finite set of coherent roots occurs at the level given by the least common multiple of its indices. The unique generic prime at each such level therefore gives a unique coherent prime as in Kirby’s Definitions 3.4 and 3.10. The inequalities following (4) follow directly, including both parities of $n$.

**Sharp field-degree obstruction.** Here a linear plane passes through the origin. Its reduced echelon matrix generates its smallest field of definition. Suppose the plane has a full row rank $a\times n$ matrix over a field of degree $d$ over $\mathbb Q$. At $k=a$, attaining (4) forces its restriction to every rational $a$-space to have rank $a$, since the torus rank is at most $\min(a,b)$. Every nonzero word in the field-linear row space must therefore have entries of rational span at least $n-a+1$; otherwise its rational kernel would contain an $a$-space. Expand the words into $d\times n$ rational matrices. Their rational linear space has dimension $da$. Necessarily $d\ge n-a+1$. Deleting any $n-a$ rows of each expanded rational matrix is injective on the space because a word supported there has rank at most $n-a$. Counting dimensions gives $da\le(d-n+a)n$, or $d\ge n$. This is the rank-metric Singleton argument applied to the field of the additive plane. The cyclic construction gives the reverse bound. The same lower bound applies to affine translates, since their direction space is defined over their field of definition and determines their quotient dimensions.

Linearity of the additive plane matters. For example the polynomial image $x_i=\sum_{\ell=1}^a t_\ell^i$ ($1\le i\le n$) over $\mathbb Q$, with its Zariski closure, also has additive rank $\min(k,a)$ for every rational $k$-space. Independent row combinations give independent zero-constant polynomials whose derivatives are independent. Evaluation of $j$ such derivatives at $j$ independent variables has nonzero determinant, since the vectors of evaluations at scalar points span the whole $j$-space. This is a Jacobian minor for $j=\min(k,a)$. Pairing this image with $Y_b$ recovers (4) over $\mathbb Q$ with a nonlinear additive factor.

The differential ranks here measure ordinary image dimensions in function fields. No Ax–Schanuel inequality, transcendence conjecture, or unrefereed theorem enters the proofs. For the products $A_S\times Y_b$ with linear additive factor, Gallinaro’s Theorem 8.8 already gives intersection with the graph of the complex exponential. For the nonlinear example above we establish only the quotient ranks. The contribution concerns the sizes of **all** algebraic quotient images, their equality spaces and the minimum degree for the linear realization. Classical complex Schanuel and genericity of individual complex exponential solutions remain separate questions. See the [source comparisons and verification record](audit.md).
