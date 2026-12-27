# The split residue of a torus distribution and the Selmer average

w-4b26, 27 December 2026. Unsplit leading term, over the rationals. This calculation gives an exact transform on the full spectrum and an equality to be proved on that transform. The latter is the remaining BSD problem. In particular none of the formulas for a residue is a proof of the desired equality.

The starting motivation was the five Pfaffians of an elliptic normal quintic in the big cell of a spinor variety. See [Polishchuk 2204.09152](https://arxiv.org/abs/2204.09152), §3.2 and Theorem B, on the birational map out of that projective space. Keeping just scalar multiples of the curve gives a simpler construction for **every** degree. Compare the two operations of yun-hyperplane-masses.md and the first Fourier pole in yun-selmer-residue.md. Here the transform itself reaches the central parameter as a distribution. There is no unproved exchange of a global sum with continuation to that parameter. It has a zero coefficient carrying the inverse analytic leading term, and the highest polar coefficient off zero selects exactly the rational split configurations. Repeated points have the factorial weights needed for a full lattice sum.

## 1. Geometric input and the additive distribution

Let E be an elliptic curve over the rationals, with real period $\Omega=\int_{E(\mathbb R)}|\omega|$ for a minimal differential, $C_f=\prod_p c_p$ (component numbers), torsion order $\tau$, rank r and regulator R with diagonal pairing $2\hat h$. For $d=m+1\ge3$ fix a genus-one curve C with this Jacobian, everywhere locally soluble, and a degree d line bundle L. Fix a rational basis of the sections. Outside a finite set S containing the bad places use the smooth integral models, line bundle and bases. Let $q=1/p$, $a=a_p/p$ and
$$
 c= \int_{C(\mathbb Q_p)}|\omega|=c_p(1-a+\epsilon_p q),
 \qquad X=q^u,\quad Y=q X .
$$
Here $\epsilon_p=1$ at good places and 0 otherwise. The volume follows by translating by a local point, smooth specialization on the Néron model and the component index. At good primes $h=p c$ is the number of points over the residue field.

On $\mathbb R^d/\mathbb Z^d$ take the following convolution product, first for $\Re u>1$. Outside S use
$$
 \mu_{p,u}=(1-Y)\left(\delta_0+
 \sum_{j\ge1}p^{-(2+u)j}
 \sum_{P\in C(\mathbb Z/p^j)}\sum_{b\bmod p^j}\delta_{b e_P/p^j}\right).   \tag{1}
$$
Here $e_P$ is the vector of evaluations in any trivialization; units permute the sum. At S replace the inner weighted sum for j by $c X^j$ times the uniform probability on **all** $p^j$-torsion of this torus. The choice of these finitely many tests only uses local data. The total variations of the deviations from $\delta_0$ are summable by $\#C(\mathbb Z/p^j)=c p^j$. Denote the product by $\mu_u$.

Its mass is
$$
 I(u)=\widehat\mu_u(0)=\prod_p (1-q X)\left(1+c\frac{X}{1-X}\right)
 =\frac{\zeta(u)U(u)}{L(E,1+u)\zeta(1+2u)},\qquad U(0)=C_f.                \tag{2}
$$
This is exactly the mass in weil-chatelet-conductor.md. In U the numerator $(1-qX)(1+(c-1)X)$ and denominator $(1-aX+\epsilon_p q X^2)(1-qX^2)$ have difference $qX^2(X-1)(qX+q-a)$ at good p. Apply Hasse to get normal convergence near zero. Thus if the analytic order is b with leading coefficient $A>0$,
$$ I(u)\sim -C_f u^{1-b}/A.                                                 \tag{3} $$

## 2. Nonzero frequencies and the *whole* continued distribution

For a nonzero integral vector y let its section cut out $\sum_i m_i P_i$ with $P_i$ distinct closed points of residue fields $K_i$. Outside S, put $\rho_j(y)=\#\{P\bmod p^j:y(P)=0\bmod p^j\}$. Additive orthogonality gives
$$
 \widehat\mu_{p,u}(y)=(1-Y)\left(1+\sum_{j\ge1}Y^j\rho_j(y)\right).             \tag{4}
$$
At S this becomes $(1-Y)(1+c\sum_{j=1}^{v_p(y)} X^j)$ where $v_p(y)$ is the minimum coordinate valuation. The **global** coefficient has the factorization
$$
 \widehat\mu_u(y) =
 \frac{\prod_i\prod_{j=1}^{m_i}\zeta_{K_i}(1+j u)}{\zeta(1+u)}\,U_y(u).        \tag{5}
$$
In particular the order of the pole at zero is **at most** $\sum_i m_i-1$. To see this take a prime where y is primitive, the support remains disjoint and unramified, and S is avoided. Write $n_i(p)$ for the degree-one primes in $K_i$ above p. Then
$$
 \sum_{j\ge1} Y^j \rho_j(y)
   =\sum_i n_i(p)\frac{q(X+\cdots+X^{m_i})}{1-qX^{m_i}} .
$$
Indeed a root with multiplicity l requires distance at most $q^{\lceil j/l\rceil}$ from its lift. This gives (5) up to normally convergent factors.

Here are details of uniformity. For primitive y the bound
$\rho_j\le d\,p^{j-\lceil j/d\rceil}$ holds at every prime outside S, including collisions. On a residue disc of the curve the reduction order e of the section is at most d. With a smooth integral parameter, Weierstrass preparation on the disc gives a unit times a monic polynomial of degree e (equivalently use the finite flat divisor there). If its value has valuation at least j, at least one root has distance at most $q^{j/e}$. The rational parameters in each such ball are empty or in a single residue class to precision $\lceil j/e\rceil$. Sum over discs. Hence (4) is bounded locally on $|\Re u|<1/(10d)$ by $1+O_d(p^{-9/10})$. For nonprimitive y write $k=v_p(y)$, $y=p^k y_0$. The exact replacement is
$$
 \widehat\mu_{p,u}(y)=(1-Y)\left(1+c\sum_{j=1}^k X^j\right)
     +X^k\big(\widehat\mu_{p,u}(y_0)-(1-Y)\big).                              \tag{6}
$$
It has polynomial growth in $p^k$. Formula (6) follows by the $p^k$ lifts of a solution at depth $j-k$ for $j>k$.

For clarity on uniform exceptional primes and field discriminants, cover the fixed projective parameter space by finitely many locally closed strata on which the reduced support is finite étale and has a monogenic presentation, with the multiplicities locally constant on the support. One way is to do so first at the generic point of each irreducible component in characteristic zero, clear denominators and proceed by Noetherian induction on the complement. The finite support algebras, idempotents separating multiplicities, and equality of Cartier divisors with those multiplicities spread out after inverting a finite number of nonzero functions on each affine piece. Include the discriminant of the chosen power basis and the chart denominator. All these data use only fixed equations. For an integral parameter y the product of the distinct exceptional primes is polynomially bounded in $2+\|y\|$, by the numerators and denominators of these nonzero values. Clearing the denominators of the monic polynomial by scaling the generator also bounds the absolute discriminant of each field by such a polynomial.

Thus $U_y$ has polynomial growth in $2+\|y\|$ locally near zero. The factors at nonexceptional primes after (5) differ from 1 by $O_d(p^{-2+2d|\Re u|})$ or smaller. The Dedekind factors with poles removed also have polynomial growth there, e.g. apply the functional equation between fixed lines to the left of 0 and right of 1 and convexity, with degrees at most d. Equivalently one can bound them on fixed compacta using the usual theta integrals over ideal classes and polynomial discriminant bounds. It follows that after clearing the stated poles the Fourier series acts normally on smooth torus tests (rapid coefficient decay), also in a connected strip from the original domain by the same estimates. The zero mode in (2) is handled separately. This constructs an actual meromorphic distribution near zero.

## 3. The top nonconstant coefficient

Remove the constant mode and take the coefficient of $u^{-m}$ in $\mu_u$, denoting it by V. By (5) it is supported in frequency only on the sections with **all points rational**. A nontrivial torsor has $V=0$.

Write $y=n y_0$ for primitive $y_0$ and $n\ne0$. If the divisor splits rationally, outside S we have
$$
 \sum_{j\ge1} q^j \rho_j(y_0)
  =\int_{C(\mathbb Q_p)} v_p(y_0(P))\,|\omega|
  =d\,q/(1-q).
$$
Use the integral trivialization, and note that primitivity excludes a vertical component. The integral of each horizontal rational point is the sum of the volumes $q^j$ of its reduction discs, even when other points reduce to it. This argument includes nonreduced sections. Define
$$
 A_p=\begin{cases}1+m q&p\notin S\\1-q&p\in S,\end{cases}
 \qquad B_p=(1-q)c .
$$
By (5), (6) and the residues of zeta at $1+j u$,
$$
 \widehat V(n y_0)=\frac{1}{\prod_i m_i!}
         \prod_p(1-q)^m\big(A_p+v_p(n)B_p\big).                               \tag{7}
$$
All terms are positive. The normalization $1/\prod m_i!$ holds at every collision pattern; omitting these terms would omit the torsion configuration as well.

## 4. Mellin comparison for the nonconstant residue

Let $\mathcal M_C(w)$ be the Mellin transform in t of the pairing of V with the periodic Gaussian of Fourier coefficients $\exp(-\pi t^2\|y\|^2)$. Equivalently this is the pairing with the periodization of $t^{-d}\exp(-\pi\|x\|^2/t^2)$. For $\Re w$ large, (7) gives
$$
 \mathcal M_C(w)=D_d(w) S_C(w),\quad
 D_d(w)=\Gamma_\mathbb R(w)\zeta(w)^2
       \prod_p(1-q)^m\big((1-T)A_p+T B_p\big),\qquad T=p^{-w}.                  \tag{8}
$$
Here $\Gamma_\mathbb R(w)=\pi^{-w/2}\Gamma(w/2)$, with the factor $1/2$ in the Mellin integral canceled by the two signs. $S_C(w)$ sums $\|y_0\|^{-w}/\prod_i m_i!$ over primitive split directions up to sign. The factor in (8) is just the sum of (7) over all positive n, by $\sum_{k\ge0}(A+k B)T^k=((1-T)A+TB)/(1-T)^2$.

Extract from the product in (8)
$$ \frac{1}{\zeta(1+w)^m L(E,1+w)\zeta(1+2w)}. $$
At good primes outside S, the numerator after normalization is $1-a T-m q T+O_d(q^{3/2})$ for $|T|\le1$, just like the extracted factors. The estimate remains summable on a small disc around zero. At $T=1$ the remaining local ratio is exactly $c_p$, also at S. In particular (3) gives the cancellation
$$
 D_d(w)\sim -w^{m-1} I(w).                                                    \tag{9}
$$
These are continuations from the right, allowing intervening meromorphic factors. The Mellin integral itself need not converge at small w.

If C has a rational point, identify it with E, and let $P_L$ be the sum class of L. A rational split divisor of that class has a rational section unique up to scalar. By (7)
$$
 S_C(w)=\frac1{d!}\sum_{P_i\in E(\mathbb Q),\,\sum_iP_i=P_L}
    \|y_0(P_1,\ldots,P_d)\|^{-w}.                                              \tag{10}
$$
The log norm differs by a bounded function from $\sum_i\hat h(P_i)$: the hyperplane of divisors containing the chosen origin pulls back on the sum fiber to the sum of the d coordinate origin divisors. Here $2\hat h$ is the diagonal of the regulator form. This proves absolute convergence for $\Re w>0$. For the free group the quadratic form on the m independent point variables has factor $I_m+\mathbf{1}\mathbf{1}^t$ of determinant d. The shift by $P_L$ gives a fixed translate and fixed additive constant by completing the square. There are $\tau^m$ independent torsion choices. Ordinary lattice Poisson summation, or Gaussian Riemann summation, now gives for $w\downarrow0$
$$
 S_C(w)\sim\frac1{d!}
 \left(\frac{\tau}{\sqrt R}\right)^m(\lambda w)^{-rm/2},\qquad
 \lambda=d^{1/m}/(2\pi).                                                      \tag{11}
$$
This includes rank zero.

## 5. The missing trace identity

For each fixed degree put
$$
 v_C=\lim_{w\downarrow0}
 \frac{\lambda w}{-I(\lambda w)}
 \left|\frac{d!\,\mathcal M_C(w)}{-w^{m-1} I(w)}\right|^{2/m}.                 \tag{12}
$$
There is no rank, regulator or Sha in (12). When $b=r$ the limits exist by (3), (9), (11) and equal
$$
 v_C=\mathbf1_{C(\mathbb Q)\ne\emptyset}\,\frac{A\,\tau^2}{R C_f}.             \tag{13}
$$
Conversely on E itself a finite nonzero limit forces $b=r$ by the factor $(\lambda w)^{b-r}$. At degree three the test takes a particularly simple form
$$
 v_E=6\lambda\lim_{w\downarrow0}\frac{\mathcal M_E(w)}{I(w)I(\lambda w)},
 \qquad \lambda=\sqrt3/(2\pi).                                               \tag{14}
$$
The absolute value can be omitted there by (9). Thus the rank-two problem for $E_{17}$ or $E_{34}$ asks, in particular, to evaluate this quotient of the nonconstant second-order residue by **two copies of the zero frequency**, on the same distribution.

Use all Selmer classes $\alpha\in\mathrm{Sel}_d(E)$ with their degree d systems $(C_\alpha,L_\alpha)$ as in yun-selmer-residue.md: twisting by translations gives a rational divisor class which descends to a line bundle since its Brauer obstruction vanishes at every completion. Under $b=r$ the question left is
$$
 \boxed{\displaystyle
 \lim_{d=n!,\ n\to\infty}
 \frac{\sum_{\alpha\in\mathrm{Sel}_d(E)}v_{C_\alpha}}{\#\mathrm{Sel}_d(E)}
   \stackrel{?}{=}\Omega .}                                                 \tag{15}
$$
The Kummer sequence makes the fraction at level d equal to $A\tau^2/(R C_f\,\#\mathrm{Sha}[d])$. Every class of Sha is torsion (a point over a finite extension suffices, by restriction and corestriction). Hence (15) is equivalent, under rank equality, to **both** finiteness and the exact leading formula. One cannot delete the insoluble torsors, or replace all the $v_C$ by functions of their common mass. In particular (15) has not been proved here.

## Checks and scope

* Quintic.lean verifies the signed Pfaffians for a general Weierstrass curve, both affine and infinite charts and the cardinality of the nonzero cone in terms of the native point group. ConeFourier.lean verifies scalar orthogonality on the actual finite rings, the elementary split weighting and the local series algebra. ConeSelmer.lean verifies the radial normalization step from scalar limits, the finite-level average and its factorial limit on native Core Selmer and Sha groups, and the equivalence to finiteness and the locked leading term given these limits and the matching scalar. It reuses Flagship.lean on this fork. The analytic continuation, geometry, and identification of the radial inputs are paper arguments.
* conetests15.py checks split weights by valuation and counts in 49,728 modular reductions, with collisions, repeated points, torsion and infinity. It also evaluates 4,042 finite Fourier sums. conesplit15.gp uses actual primitive rational lines cut by 141,808 ordered pairs on $E_{34}$ and 414,781 on 389a at a finite height bound, including tangencies and flexes. At $w=0.1$ the ratios to (11) are roughly 0.76 and 1.03, respectively; bounded height differences can still have a visible effect.
* conemellin15.gp tests all scalar signs and constants through degrees 3–6 on four curves of ranks 2 and 3 using the extracted Euler factors. It uses (11), tentative bases and analytic estimates of Sha, not a proof of (15).
* d5math15.py and quinticmass15.py are separate exploratory algebra for the degree-five starting point. The former checks a pair of dual alternating matrices on a short Weierstrass model by symbolic composition. In particular their signed Pfaffian maps are generically inverted projectively by cubics. The latter computes the candidate zeta factors for the blow-up of the secant hypersurface. No results of these scripts are needed in (1)–(15).
