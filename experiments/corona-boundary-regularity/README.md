# Hyperbolic translations and the corona problem on balls and polydiscs

The classical problem asks whether every finite row of bounded holomorphic functions separated from zero has a bounded holomorphic Bézout inverse. We prove a dimension reduction for data continuous in norm under hyperbolic translations. In every dimension one fixed zero-free function of the first coordinate can serve as an additional entry when testing the unrestricted uniform corona property. On the two-dimensional ball **one real one-parameter group suffices**. On the polydisc one complex coordinate can remain completely unrestricted. A second result locates a sharp regularity threshold for data with a boundary singularity. On the ball a Lipschitz numerator suffices. For every prescribed concave modulus weaker than Lipschitz, one holomorphic substitution preserves the inverse norm of **each** unrestricted row and gives its numerator that modulus.

Under the entire Heisenberg group of parabolic translations, the corresponding continuous algebra retains the full corona problem of the same dimension, including individual inverse costs.

The unrestricted corona problem in dimensions two and higher remains open. The dimension-reduction theorem gives existence for each separated row in the translation algebra. Its proof does not give a uniform bound over those rows in terms of separation and size alone. The qualitative-to-uniform implication for unrestricted rows is a separate theorem.

## Statements

Write $B^n$ for the Euclidean complex unit ball, $D$ for the unit disc and $S=\{s:|\Im s|<\pi/2\}$. Use the Cayley coordinate $s=\log((1+z)/(1-z))$ on $D$. On $B^n$ use
$$
 \tau=(1+z_1)/(1-z_1),\qquad s=\log\tau,\qquad
 w=z'/((1-z_1)\sqrt\tau).
$$
Principal branches give a biholomorphism onto
$$
 T=\{(s,w):s\in S,\ \|w\|<r(\Im s)\},\qquad r(y)=\sqrt{\cos y}.
$$
Indeed $\Re\tau>\|z'/(1-z_1)\|^2$. Translation adds a real number to $s$ and fixes $w$. The translation algebra consists of the $f\in H^\infty$ for which $\|f(\cdot+h)-f\|_\infty\to0$ in the indicated real coordinates. It is a closed unital algebra. All data belong to the indicated bounded holomorphic algebra. The size of a row is the maximum of its component supremum norms. Its inverse cost is the infimum of this size over Bézout inverses, with the empty infimum equal to infinity. A row is separated if $\inf\max_j|f_j|>0$. The **uniform corona property** on a domain means that for each fixed length, upper norm bound and strictly positive lower separation there is a common finite bound for the norms of Bézout solutions.

**Dimension reduction.** The translation algebra on $B^n$, $n\ge2$, has dense point evaluations in its maximal ideal space exactly when $B^{n-1}$ has the uniform corona property. On $S^r\times D^d$ ($r\ge1$), the algebra for translations in all $r$ real strip coordinates has dense evaluations exactly when $D^d$ has the uniform corona property. Here $d=0$ denotes a point. For both balls and polydiscs the lower-dimensional uniform property is equivalent to qualitative solvability of all finite rows, as proved below. In particular Carleson's uniform disc corona theorem (1962) gives Bézout solutions *in the translation algebra itself* on $B^2$ with one flow, and on $D^n$ with flows in any $n-1$ coordinates. For example on the polydisc it suffices that $(1-z_i^2)\partial_i f_j$ be bounded for those coordinates, by differentiation in $s_i$. There is no continuity requirement in the remaining coordinate.

**Boundary endpoint on the ball.** Put $p=e_1$, $x=1-z_1$ and $v=z'$. Suppose the data belong to $H^\infty(B^n)$ and are continuous on the closed ball away from $p$. For each entry $f$ suppose that for some integer $k\ge1$ the pure derivative $\partial_x^k(x^k f)$ is bounded near $p$ in the open ball, holding $v$ fixed. Every separated such row has a bounded holomorphic inverse. In particular $x^k f\in C^{k-1,1}(\bar B^n)$ suffices. For $n\ge2$ the condition allows discontinuous data. The bounded function $v_1^2/x$ equals zero on the complex axis and one on the approach $x\downarrow0$, $v=(\sqrt x,0,\ldots,0)$. Its weighted numerator for $k=1$ is a polynomial. The proof applies in every dimension independently of any lower-dimensional open problem.

**Sharp reduction below the endpoint.** Let $\mu$ be any increasing concave continuous modulus on $[0,1]$ with $\mu(0)=0$ and $\mu(h)/h\to\infty$. On every $B^n$ one holomorphic self-map $\Phi$ has the following properties for all $f\in H^\infty$ and all integers $k\ge1$.

* $f\circ\Phi$ is smooth on the closed ball away from $p$, in the sense of continuous extensions of derivatives of every order.
* $x^k(f\circ\Phi)\in C^{k-1,\mu}(\bar B^n)$. The derivatives through order $k-1$ extend continuously, and the $C^{k-1,\mu}$ norm is at most $C_{n,k,\mu}\|f\|_\infty$. Here the seminorm for each derivative of order $k-1$ is the supremum of its increment divided by $\mu$ of the distance for distances at most one.
* For every finite row $F$, composition preserves its supremum norm, its infimum separation and the infimal supremum norm of its Bézout inverses, including the value $+\infty$.

On $D^n$, taking the disc substitution coordinatewise gives the same row-by-row norm identities. In every coordinate $i$, $(1-z_i)^k(f\circ\Phi)$ has the indicated modulus for its $(k-1)$st derivative in that variable, uniformly in the other variables. At the Lipschitz endpoint, suppose that for each entry $f$ and each of $n-1$ fixed coordinates $i$, some integer $k_i\ge1$ makes $\partial_{z_i}^{k_i-1}[(1-z_i)^{k_i}f]$ Lipschitz in $z_i$, uniformly in the other variables. Then every separated row has an inverse in the translation algebra. The polydisc assertion requires no additional boundary continuity. The construction below works for moduli diverging from Lipschitz arbitrarily slowly. It transfers a hypothetical counterexample and does not posit that one exists.

## Characters of the product strip algebra

In a unital commutative Banach function algebra, dense evaluations are equivalent to solvability of every separated finite row. Indeed a proper ideal generated by a row lies in a maximal ideal. Conversely a character outside the evaluation closure has a neighborhood specified by finitely many functions that excludes evaluations. Subtract their values at the character to get a separated row. We use nets since a maximal ideal space need not be metrizable.

Let $Y$ be a domain (or a point), $A$ the translation algebra on $S^r\times Y$, and $D_Y=\ell^\infty(\mathbb Z^r,H^\infty(Y))$. Every $f\in A$ is uniformly approximable by functions entire in the strip coordinates and bounded on each finite-width product of strips, uniformly in $Y$. Convolve in the real translation variables with $K_h(t)=(\pi h)^{-r/2}\exp(-\sum t_j^2/h)$. Norm convergence as $h\downarrow0$ follows by splitting at a fixed small radius. Shifting each line of integration gives the entire continuation
$$
 f_h(s,y)=\int_{\mathbb R^r}K_h(s-a)f(a,y)\,da .
$$
The contour shift follows on rectangles by Cauchy's theorem, with vanishing end integrals from Gaussian decay. On finite strips integration of the absolute kernel is bounded by $\exp(\sum(\Im s_j)^2/h)$. This also gives uniform derivatives on smaller strips. Members of $A$ consequently have uniformly continuous traces in the strip variables on the closed strips, with values in $H^\infty(Y)$.

For a character $\chi$, set $E_i=\exp(i s_i)$ and choose $b_i\in\bar S$ with $\exp(i b_i)=\chi(E_i)$. This is possible since $E_i$ and its inverse both have norm $e^{\pi/2}$. Sample at $b+2\pi\ell$, $\ell\in\mathbb Z^r$, by the homomorphism $R_b:A\to D_Y$. A bounded linear right inverse $I_b$ interpolates with the product kernel
$$
 L(t)=e^{-t^2}\frac{\sin(t/2)}{t/2},\qquad
 (I_b u)(s,y)=\sum_{\ell\in\mathbb Z^r}u_\ell(y)\prod_i L(s_i-b_i-2\pi\ell_i).
$$
The removable value is one. The sum of absolute weights and their derivatives is bounded on every fixed-width strip by periodization of a Gaussian. Thus $I_b$ takes values in the dense class of extendible functions just described.

The kernel of $R_b$ is the closed ideal generated by $E_i-\exp(i b_i)$. To see the nontrivial inclusion on an extendible $f$, let $J_i$ interpolate its samples in coordinate $i$ alone. The $J_i$ commute and $J_1\cdots J_r=I_b R_b$. Telescope $f-I_bR_b f$ into terms $J_1\cdots J_{i-1}(1-J_i)f$. Each vanishes along the whole lattice of hyperplanes $s_i=b_i+2\pi\ell_i$. Dividing by the corresponding exponential difference gives an extendible function, bounded on every finite-width strip. Outside fixed small disjoint discs the denominator is bounded below there by periodicity. Inside the discs use the derivative bound on a larger strip and the uniform simple-zero lower bound. Approximation and boundedness of $I_bR_b$ finish the ideal identity. Hence $\chi$ factors through $R_b$.

The sequence algebra $D_Y$ has dense slot evaluations $(\ell,y)$ exactly when $Y$ has the uniform corona property. Uniform solutions assemble slotwise. If the uniform property fails, put rows of a common length and separation with unbounded optimal solution norms (or an unsolvable row) in the slots. This gives an unsolvable separated row. If the sequence algebra has dense evaluations, the factorization approximates $\chi$ by samples, moving boundary strip samples slightly inward by the uniform trace property (use the product directed set with the inward distance tending to zero). Conversely any character of $D_Y$ pulls back to $A$. If evaluations approximate the pullback, their exponentials tend to $\exp(i b_i)$, so their strip coordinates approach the lattice $b+2\pi\mathbb Z^r$ in Euclidean distance. Applying this to $I_bu$, whose derivatives are uniformly bounded, shows that the corresponding nearest slots and the same $Y$ points approximate the original character for every $u$. This proves the product theorem, including the scalar strip case.

## The ball and its central slices

In the tube $T$ above, Gaussian convolution under the *single* real translation again approximates every translation-continuous $f$. Its formula uses only $f(a,w)$ with $a$ real. At fixed $w$, all lines between $\Im s$ and zero are admissible, since the radius increases towards zero. The continuation is therefore bounded on every finite strip times the **entire open transverse unit ball**, including where the original fibers were smaller. We call these approximants cylinder functions. Bounds on a larger strip give uniform $s$-derivatives, without any uniform boundary regularity in $w$.

Restrict a character $\chi$ to the scalar translation algebra of $S$. By the product theorem with $Y$ a point, choose evaluations $s_\lambda$ approximating this restriction. Then $\Im s_\lambda\to\theta=-\log|\chi(e^{is})|$. In particular $|\chi(e^{ics})|=e^{-c\theta}$ for every real $c$, by applying the same net to $e^{ics}$. Write $w^*=\chi(w)$ coordinatewise. For any real $b$ and unit linear functional $L$ on the transverse space, apply the character norm bound to $e^{ibs}L(w)$. It gives
$$
 |L(w^*)|\le e^{b\theta}\sup_{|y|<\pi/2}e^{-by}r(y).
$$
The infimum of the right side over $b$ is $r(\theta)$. In the interior take $b=(\log r)'(\theta)=-\tfrac12\tan\theta$ and use concavity. At an endpoint take slopes of interior tangents approaching it, or split the supremum into a small endpoint interval and its complement and send $b$ to the appropriate infinity. Consequently $\|w^*\|\le r(\theta)$.

If $\theta\ne0$, then $r(\theta)<1$. For a cylinder function bounded by $M$ on the strip times the transverse unit ball, truncate its homogeneous Taylor expansion in $w$ at degree $N-1$. Each homogeneous part has norm at most $M$ by the circle coefficient formula, with bounded translation-continuous strip coefficients. The remainder $H_N$ satisfies $|H_N(s,w)|\le(N+1)M\|w\|^N$ by the one-variable Schwarz lemma on each line. Applying the preceding exponential test to $e^{ibNs}H_N$ gives $|\chi(H_N)|\le(N+1)M r(\theta)^N$. Choose $w_\lambda\to w^*$ with $\|w_\lambda\|<r(\Im s_\lambda)$, for example take $w_\lambda=0$ if $w^*=0$, and otherwise shrink $w^*$ to length $(1-\epsilon)\min(\|w^*\|,r(\Im s_\lambda))$, directing the net also by $\epsilon\downarrow0$. For a fixed Taylor polynomial the evaluations at $(s_\lambda,w_\lambda)$ converge to its character value. The remainder bound there has limsup at most $(N+1)M r(\theta)^N$. Letting $N\to\infty$ and then using density proves approximation of $\chi$ by evaluations.

If $\theta=0$, write $\chi(e^{is})=e^{ib}$ with $b$ real. The restriction at $s=b+2\pi\ell$ samples the **full** transverse ball. The same one-dimensional interpolation and division argument as above applies to cylinder functions, with bounds uniform on the full transverse ball. Thus the quotient by the closed ideal generated by $e^{is}-e^{ib}$ is $D_{B^{n-1}}$. When the latter has dense evaluations, these sample points approximate $\chi$. Conversely, density on $T$ implies density of slot evaluations for every character of this quotient. Indeed, in an approximating net the $s$ coordinates approach its lattice, and the transverse coordinates still belong to the unit ball. Test on $I_bu$ as before. This proves both directions of the ball theorem.

The quotients can contain arbitrary bounded sequences of holomorphic functions, including sequences without any norm-convergent subsequence. For example take $u_\ell(y)=y^{2^{|\ell|}}$ in a disc and interpolate. The slices at nonnegative integer slots are pairwise separated by at least $1/4$ in norm, by testing at $y=2^{-1/2^\ell}$ for the smaller index $\ell$. Real-translation continuity allows this freedom in the unregulated variables. To see that the algebra is proper, observe that along the complex axis the bounded singular inner function $f(z)=\exp[-(1-iz_1)/(1+iz_1)]$ tends to zero radially at $z_1=i$. Every nonidentity real hyperbolic translation moves that boundary point to a regular boundary point of $f$ with modulus one. Thus $\|f\circ T_R-f\|_\infty\ge1$ for $R\ne1$.

## A normal derivative at one boundary point

First consider the subalgebra of bounded holomorphic functions uniformly continuous on $T$ for the Euclidean coordinates $(s,w)$. Each such function lies in the uniform closure of polynomials in $w$ with scalar translation-continuous strip coefficients. Indeed $f(s,\rho w)\to f(s,w)$ uniformly as $\rho\uparrow1$. Convolve this dilated function in $s$ as above. The resulting cylinder function extends boundedly in $w$ to the ball of radius $1/\rho$. Its homogeneous Taylor series converges uniformly on the unit ball, by the circle coefficient bound on any intermediate radius. Conversely those polynomial generators are uniformly continuous (for strip coefficients this follows from Gaussian approximation). For a character use the same scalar net and the bound $\|w^*\|\le r(\theta)$. Evaluation of the polynomial generators shows directly that the lifted net converges to the character, now for **every** $\theta$, including zero. This algebra has the corona property in every dimension.

We show that the normal derivative assumption puts the transformed data in this algebra. On bounded intervals of $\Re s$, the inverse coordinate map extends continuously to the closed tube, where it stays away from $p$. Explicitly
$$
 x=2/(1+e^s),\qquad v=2e^{s/2}w/(1+e^s).
$$
As $\Re s\to-\infty$ the map tends uniformly to $-e_1$. Thus failure of uniform continuity would give two sequences of tube points whose Euclidean distances tend to zero and whose function values stay separated, with both real parts tending to $+\infty$.

Write $t=\exp(-\Re s)$ for the first point of each pair and use this *same* $t$ for the second. In $(X,V)=(x/t,v/\sqrt t)$ coordinates both sequences stay bounded, $|X|$ is bounded away from zero, and the paired coordinates tend together, by the displayed formulas. Their domain is $2\Re X> t|X|^2+\|V\|^2$. For $g=x^k f$ put $H_t(X,V)=t^{-k}g(tX,\sqrt t V)$. It is locally bounded by $\|f\|_\infty|X|^k$ on compact subsets of the limiting Siegel domain $2\Re X>\|V\|^2$, eventually contained in its domain. Along a subsequence $H_t$ converges uniformly on these compact subsets. Its $k$th normal derivative equals $\partial_x^k g(tX,\sqrt t V)$ and stays bounded on the bounded collars under consideration.

For fixed $0<h<1$ translate each point forward by $jh$ in $X$, $1\le j\le k$. These points belong to a compact subset of the open limiting domain. The segments from the original points stay in the scaled ball because along the segment the derivative of $2\Re X-t|X|^2$ in the positive real direction is $2-2t\Re X>0$ for small $t$. The $k$th forward difference of $H_t$ has modulus at most $Mh^k$ by $k$ integrations over $[0,h]$. Solving that identity for the term at $j=0$ expresses each original value as a fixed linear combination of translated values with error at most $Mh^k$. For the paired points the translated differences tend to zero. Taking limsup and then $h\downarrow0$ contradicts separation, since $f=H_t/X^k$. This proves the endpoint assertion. A $C^{k-1,1}$ numerator has bounded $k$th derivatives in the open ball by difference quotients.

For the coordinatewise polydisc endpoint, the Lipschitz condition in the regularity statement, uniformly in the other coordinates, also gives bounded $k$th derivatives of $g(u)=u^k f$, $u=1-z_i$. Along the convex disc in $u$, lower derivatives extend to $u=0$ by integration and bounded interior initial derivatives (uniformly by Cauchy estimates at $u=1$). Their boundary values through order $k-1$ vanish by $g=O(|u|^k)$ along the real radius and Taylor's formula. Integration along $[0,u]$ gives $|g'(u)|\le C|u|^{k-1}$ for $k\ge2$. For $k=1$ the hypothesis gives this directly. Hence $|u f'(u)|$ is bounded. The strip derivative criterion applies.

## A substitution for an arbitrarily prescribed modulus

We construct the ball map (the disc is included). Write $\omega(H)=H\mu(1/H)$ for $H\ge1$. Concavity makes $\omega$ nondecreasing and the hypothesis gives $\omega(H)\to\infty$. Set $L(H)=2+\log(1+\omega(H))$. For each fixed $C$, $L(H)^C=O_C(1+\omega(H))$. Choose nondecreasing $m_j\to\infty$ with $m_1=2$, $m_j\le2m_{j-1}$ and $m_j\le L(\max(1,2^{j-2}))$, for example by taking the minimum of the two upper bounds recursively. Set
$$
 a_0=1,\quad a_j=m_j a_{j-1},\quad R_j=\sqrt{a_{j-1}a_j}.
$$
Write $T_R$ for the ball automorphism adding $\log R$ to $s$. Explicitly it sends $(z_1,z')$ to $((z_1+r)/(1+r z_1),\sqrt{1-r^2}\,z'/(1+r z_1))$, $r=(R-1)/(R+1)$. Put $S_j=T_{1/R_j}$. For $x=1-z_1$ define holomorphic weights
$$
 h_i=(1+a_ix)^{-1},\quad u_i=1-h_i,\quad q_j=u_j^2\prod_{i<j}h_i^2 .
$$
The indices $i,j$ in these weights start at one. Since $|h_i|^2+|u_i|^2\le1$ on $\Re x\ge0$, telescoping gives $\sum_j|q_j|\le1$. Thus $U=\sum_j q_j S_j$ takes values in the closed unit ball, with locally uniform convergence by decay of the product away from $x=0$.

Set $\beta_1=0$ and $\beta_i=2/m_{i-1}-2/m_i$ for $i\ge2$. These are nonnegative with sum one and $\sum_{i>j}\beta_i=2/m_j$. Put $b=\sum_i\beta_i h_i$, $\Phi=bU$. At $x\ne0$ this scalar factor maps strictly into the unit disc. It tends to one at $x=0$ by dominated convergence. On compact subsets of $B^n$, $|x(T_{R_j}z)|$ is comparable to $1/R_j$, since $x(T_Rz)=(1-r)(1-z_1)/(1+r z_1)$. Therefore $a_j|x|\to\infty$ there, and $\sum_{i<j} a_i|x|=O(1/\sqrt{m_j})$. The $j$th weight tends uniformly to one (use $|1-h_i|\le a_i|x|$ in the preceding product). The remaining absolute weights tend to zero. It follows that
$$
                         \Phi\circ T_{R_j}\longrightarrow {\rm id}
                         \quad\text{locally uniformly}.
$$
Suprema and infima transfer by taking pointwise limits. Composition transfers any inverse of $F$ to one of $F\circ\Phi$. Conversely compose an inverse of $F\circ\Phi$ with $T_{R_j}$ and take a locally uniform subsequential limit by Montel. This gives an inverse of $F$ with the same bound. These two inequalities prove the norm identity.

Here are estimates at **all** intermediate scales. Write $\xi=|x|$, $H=\max(1,1/\xi)$ and $J=\min\{i\ge1:a_i\xi\ge1\}$. For $J\ge2$, $2^{J-1}\le a_{J-1}<1/\xi$ since every $m_i\ge2$. For $J=1$ we have $a_1=m_1=2$ and $\xi\le2$. In both cases $a_J\xi\le 2m_J$, $m_J\le L(H)$, and
$$
                   1-|b(x)|\ge \tfrac12\sum_{i>J}\beta_i=1/m_J.
$$
The last estimate uses $a_i\xi\ge2$ for $i>J$. Derivatives of $b$ of order $h$ are $O_h(\xi^{-h})$ by the explicit rational summands and $|1+a_ix|\ge\max(1,a_i\xi)$.

For nonnegative integers $h,s$ we bound the weighted sum by
$$
 \sum_j \xi^h |q_j^{(h)}(x)| (R_j\xi)^s
           \le C_{h,s}(1+m_J)^{C_{h,s}}.                         \tag{1}
$$
Indeed put $l=(j-J)_+$. On a complex circle of radius $\xi/[16(l+3)]$ about $x$, the numerator $(a_jx)^2$ in $q_j$ grows by a bounded factor. The relative denominator perturbations have sum bounded by a constant, since $\sum_{i\le j}\min(1,a_i\xi)\le l+3$ by doubling. Each perturbation has size at most $1/16$, so the product of inverse squared factors grows by a bounded factor. Cauchy's estimate thus bounds $\xi^h |q_j^{(h)}|$ by $C_h(l+3)^h|q_j|$. For $j\le J$ use the absolute weight sum and $R_j\xi\le2m_J$. For $j=J+l>J$ we have
$$
 (R_j\xi)^s |q_j|\le (a_j\xi)^s\prod_{i=J}^{j-1}(a_i\xi)^{-2}.
$$
When $l\ge s$, cancel the numerator against one power from the last $s$ factors, at cost at most $m_j^{s^2}$. A full product of inverse first powers remains, bounded by $2^{-l(l-1)/2}$. Since $m_j\le2^l m_J$, the tail sums even with the polynomial factor in $l$. For $l<s$, use $a_j\xi\le 2m_J(2^l m_J)^l$. This proves (1), and the same tail bound gives uniform convergence of derivative series on compact portions of the closed ball away from $p$.

The derivatives of $S_j$ of order $s$ are bounded on the ball by $C_s R_j^s$. For the first and transverse components their defining numerators are linear. Each derivative of the reciprocal denominator costs a relative factor of at most $(1-|r|)^{-1}=(R_j+1)/2\le R_j$, up to order-dependent factorials and the undifferentiated quotient is bounded by one. A differentiated numerator divided by the denominator costs at most $R_j$. Leibniz' rule and (1) now give
$$
 \|D^s\Phi(z)\|\le C_s \xi^{-s}(1+m_J)^{C_s}\quad(s\ge1).
$$
Cauchy estimates on a ball about $\Phi(z)$ of radius $1/(2m_J)$ bound derivatives of an arbitrary bounded holomorphic $f$ there by $C_s m_J^s\|f\|_\infty$. The chain rule, the definition of $L$, and multiplication by $x^k$ yield for $0\le j\le k$
$$
 \big\|D^j[x^k(f\circ\Phi)]\big\|\le C_{k,\mu}\|f\|_\infty
                  \xi^{k-j}(1+\omega(H)).                         \tag{2}
$$
These estimates apply to real derivatives by holomorphy. Derivatives through order $k-1$ tend to zero at $p$. To compare the top such derivative at points distance $h\le1/4$ apart, if the smaller $\xi$ is at most $2h$, both are at most $3h$ and (2) bounds the difference by $C\mu(h)$ using concavity. Otherwise $\xi\ge h$ along their segment, so integration of the order-$k$ bound gives the same result. Larger distances follow by boundedness. This proves the claimed regularity. In $D^n$ use this disc map in each coordinate. In (2) for derivatives in one variable one applies the disc proof with the other coordinates held fixed, where all estimates depend only on the common supremum norm. The coordinatewise automorphisms recover the identity on compact sets as before.

## Uniform corona bounds from qualitative solvability

On $X=B^n$ or $D^n$, if all separated rows of length $m+1$ have inverses, the uniform corona property holds for length $m$. In fact there is a fixed last entry $G_0$ depending only on the first coordinate, with $\Re G_0>0$. Qualitative solvability of all separated rows with this last entry suffices. For the polydisc, the equivalence for all lengths is due to Brudnyi. Even the same-length qualitative-to-uniform implication on either domain follows from Kusakabe's universal-map theorem (Theorem 1.5 and Proposition 4.7). Indeed take the connected open shell $Y=\{y\in\mathbb C^m:\delta/2<\|y\|_\infty<2M\}$, where $M\ge\delta>0$, and a fixed-point-free automorphism of $X$. The theorem supplies a map $X\to Y$ whose orbit is dense in $\mathcal O(X,Y)$ for local uniform convergence. This map is a separated row. Any bounded inverse for it yields one with the same bound for each target row of size at most $M$ and separation at least $\delta$, by taking a Montel limit along the orbit. Our explicit construction below instead prescribes one entry, independently of $m,M,\delta$.

Use the weights $q_j$ just constructed and write $T_j=T_{R_j}$. On the polydisc use the same disc automorphism in the first coordinate, fixing the others. We need only $\sum|q_j|\le1$ and $q_j\circ T_j\to1$ uniformly on compact sets. Take any sequence of rows $F_k$ of length $m$ with size bounded by $M$ and separation at least $\delta>0$. Repeat each index infinitely often in a schedule $k(j)$. Form the row with first $m$ entries $G$ and last entry $G_0$ given by
$$
 G=\sum_j q_j (F_{k(j)}\circ T_j^{-1}),\qquad G_0=1-\sum_j q_j^2 .
$$
Both series converge locally uniformly by the weight product estimate. In the open domain $\Re x>0$ and already $|h_1|^2+|u_1|^2<1$, so $\sum |q_j|<1$ there and $\Re G_0>0$. Put $\epsilon=\delta/[2(M+\delta)]$. Where $|G_0|<\epsilon$ we have
$$
 1-\epsilon<\left|\sum q_j^2\right|\le\sum |q_j|^2
       \le (\sup_j|q_j|)\sum |q_j|\le\sup_j|q_j|.
$$
Choose a weight of modulus greater than $1-\epsilon$. In a coordinate witnessing separation of its row, the triangle inequality gives $|G_i|>(1-\epsilon)\delta-\epsilon M=\delta/2$. Elsewhere $|G_0|\ge\epsilon$. Thus the augmented row is separated on the entire domain.

For each fixed $k$ and along the infinitely many slots with $k(j)=k$, we have $G\circ T_j\to F_k$ and $G_0\circ T_j\to0$ locally uniformly because the selected weight tends to one and the sum of the remaining absolute weights tends uniformly to zero on compact sets. Given any inverse of the augmented row, precompose by those automorphisms and take a normal-family limit. Its first $m$ entries solve the row $F_k$ with a common norm bound, independent of $k$. An unsolvable row or a sequence whose optimal costs tend to infinity would therefore produce a single unsolvable row with the prescribed last entry. This proves the assertion and allows the lower-dimensional hypothesis in the dimension reduction to be stated purely qualitatively. The argument furnishes no numerical estimate for the common bound.

## The full Heisenberg translation group

In the Siegel coordinates $(\tau,\eta)=((2-x)/x,v/x)$, Heisenberg translations are
$$
 (\tau,\eta)\longmapsto
 (\tau+2\langle\eta,a\rangle+\|a\|^2+it,\eta+a),
 \qquad a\in\mathbb C^{n-1},\quad t\in\mathbb R .
$$
The inner product is linear in its first argument. These maps preserve $\Re\tau-\|\eta\|^2$. Let $A_P$ consist of the $H^\infty(B^n)$ functions whose orbits are continuous in supremum norm under this group. **Every unrestricted row has a pullback in $A_P$ with identical size, separation and inverse cost, even when solutions to the pullback are required to belong to $A_P$.** In particular the qualitative corona problem for $A_P$ is equivalent to that for the full ball in the same dimension. The uniform problems are equivalent as well. Properness follows by observing that the central subgroup $a=0$ moves $i e_1$ along the boundary of the axial disc for every $t\ne0$, so the singular inner function used above has norm change at least one.

To see the regularity, use the map already constructed. Its normal derivative bound gives $|\partial_x(f\circ\Phi)|\le C\xi^{-1}(1+m_J)^C\|f\|_\infty$ by the first derivative estimate on $\Phi$ and the Cauchy estimate at $\Phi(z)$. Each transverse derivative of $S_j$ costs at most $\sqrt{R_j}$, since its transverse linear coefficient has modulus at most $\sqrt{1-r^2}/(1-r)=\sqrt{R_j}$ for $r=(R_j-1)/(R_j+1)$. The factors $q_j,b$ depend only on $x$, so $\partial_v\Phi=b\sum q_j\partial_v S_j$. Cauchy–Schwarz, (1) with $(h,s)=(0,1)$ and the bound $\sum|q_j|\le1$ give
$$
 \|\partial_v(f\circ\Phi)\|\le C\|f\|_\infty\,\xi^{-1/2}(1+m_J)^C .
$$
Along the path with parameters $(ha,ht)$, dots at $h=0$ satisfy
$$
 \dot x=-x\langle v,a\rangle-itx^2/2,\qquad
 \dot v=xa-v\langle v,a\rangle-itxv/2.
$$
Since $\|v\|\le\sqrt{2\xi}$, the infinitesimal change of $f\circ\Phi$ is bounded by $C(\|a\|+|t|)\|f\|_\infty\sqrt\xi(1+m_J)^C$, uniformly bounded on the ball. Indeed $m_J\le L(H)=O(1+\log(1+H))$ because $\omega(H)\le H\mu(1)$. The path is a one-parameter subgroup. Integrating the generator gives a norm change at most $C(\|a\|+|t|)\|f\|_\infty$. This assertion concerns the Heisenberg translation subgroup of the stabilizer of $p$.

Finally, for any row $F\in A_P^m$ an unrestricted inverse $G$ can be replaced by inverses in $A_P$ at arbitrarily small extra cost. Average $G(gz)$ against a nonnegative continuous approximate identity on the group with total mass one, using pointwise integrals to form $G_\epsilon$. Lebesgue measure in $(a,t)$ is invariant on both sides since translation changes $a$ by a constant and $t$ by a constant plus a real-linear function of $a$, with Jacobian one. Continuity of translates of an integrable compactly supported kernel in $L^1$ gives $G_\epsilon\in A_P$, and $\|G_\epsilon\|\le\|G\|$. Holomorphy follows by local uniform integration. Subtracting the integral of $F(gz)G(gz)=1$ from $F(z)G_\epsilon(z)$ bounds its error from one by $m\|G\|$ times the maximum norm change of $F$ on the shrinking support. Divide by the resulting scalar function using the Neumann series in $A_P$. Letting the support shrink proves equality of inverse costs. Applied to the substitution, this gives the assertion, including for unsolvable rows.

There is also a direct description on maximal ideal spaces. Let $J:H^\infty(B^n)\to A_P$ be $Jf=f\circ\Phi$. Fix a free ultrafilter on the positive integers. Define $L(G)$ to be its compact-open limit of $G\circ T_{R_j}$. For each $G$ this limit exists because the ball of bounded holomorphic functions of norm at most $\|G\|$ is compact and Hausdorff in the compact-open topology, by Montel. Common ultrafilter limits respect sums and products. Thus $L:A_P\to H^\infty(B^n)$ is a unital contraction, and $LJ$ is the identity. In particular $L^*$ embeds the entire maximal ideal space of $H^\infty(B^n)$ in the single fiber over $p$ in the maximal ideal space of $A_P$, with continuous left inverse $J^*$. Indeed each coordinate belongs to $A_P$ (the ball automorphisms converge uniformly to the identity on the closed ball as the group parameter tends to zero), and $T_{R_j}\to p$ locally uniformly, so $L(z_i)=p_i$ for every coordinate. With the Gelfand topologies on both spectra, $L^*J^*$ is a continuous idempotent onto this copy of the spectrum, and its restriction to the fiber is a retraction.

## Scope and verification

The substitution is row-preserving. A supremum over rows alone would give a weaker statement because ordinary dilations of unrestricted data approximate them on compacta, and each dilated separated row is solvable in the ball or polydisc algebra. Our proof of solvability for individual endpoint rows provides no common bound independent of their derivative bounds. The open several-variable problem would follow from such a bound by Montel.

The proofs use the classical uniform disc corona theorem only for positive-dimensional unrestricted disc slices. Gaussian regularization, lattice interpolation and the norm-preserving substitutions are given explicitly. See [sources.md](sources.md) for related theorems and [audit.md](audit.md) for verification. The finite algebraic checks can be run with `python3 -E -B -O verify.py` and `python3 -E -B -O independent.py`.
