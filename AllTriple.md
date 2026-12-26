# Exact unramified sections for triple products in arbitrary ranks

26 December 2026

## 1. Statement

Write [G] for Getz–Gu–Hsu–Leslie, [*Triple product L-functions and the fiber bundle method*, arXiv:2503.21648v3](https://arxiv.org/pdf/2503.21648v3). All references with a decimal point are to that version. We work on precisely their affine $\Psi$-bundle. The problem is to obtain the exact spherical identity with support in the affine integral model **and** the uniform estimates needed for the global theta sum. The section of [G, Theorem 6.2] gives instead a rational correction (Corollaries 6.3 and 6.5).

Here is a construction in every triple of ranks covered by that paper. It uses two spherical Hecke kernels in each auxiliary rank, a triangular operation on alternants, and a joint Fourier cutoff on the fiber. The calculations in the three-by-three case motivating the construction are given separately in *An exact unramified section for the triple product of three GL(3)'s*, where even all the Rankin factors can be removed. The proof below is independent.

Use $r_i\ge3$, $m_i=r_i-2$, $i=1,2,3$. Let $F$ be nonarchimedean in the unramified setting of [G, §4.5], with integers $\mathcal O$, uniformizer $\varpi$, valuation $v$ and residue cardinality $q$. Use the character of conductor $\mathcal O$, the integral models and the measures of [G]. Let $\pi_i,\pi_i'$ be unitary generic unramified representations of $\mathrm{GL}_{r_i},\mathrm{GL}_{m_i}$ with inverse central characters, Satake matrices $\alpha_i,\beta_i$. In particular $\det\alpha_i\det\beta_i=1$. Use spherical Whittaker functions $W,W'$ normalized at the identity, with opposite additive characters as in (5.2.4). For distinct $i,j,k$ put
$$
 C_i=(s+s_i-s_j-s_k)/m_i,\qquad
 X=q^{-s-1/2},\quad Y_i=q^{-s_i-1/2},\quad Z_i=q^{-C_i-1/2}.
$$
Then
$$
       Z_i^{m_i}=q^{-m_i/2} X Y_i/(Y_jY_k).                              \tag{1}
$$
We also use $X,Y$ as geometric spaces, with subscripts or arguments distinguishing these usages. Denote the three types of factors by
$$
 \mathcal T=\det(1-X\,\alpha_1^{-1}\otimes\alpha_2^{-1}\otimes\alpha_3^{-1})^{-1},
 \quad \mathcal R_i=\det(1-Z_i\,\alpha_i\otimes\beta_i)^{-1},
 \quad \mathcal S_i=\det(1-Y_i\alpha_i^{-1})^{-1}.
$$

**Theorem A.** Fix the ranks. For every field in the unramified setting above and any subset $I\subset\{1,2,3\}$, there is a smooth $G(\mathcal O)$-invariant section $b_I$ of the line bundle $\mathcal H$ on $X^\circ(F)$, independent of the representations and the complex variables, supported in $X(\mathcal O)$, the unit section on $X^\circ(\mathcal O)$, such that
$$
           Z(W,W',b_I,s,\underline s)
                 =\mathcal T\prod_i\mathcal R_i\prod_{i\in I}\mathcal S_i. \tag{2}
$$
The identity holds first in the absolute convergence cone sufficiently far to the right, hence gives rational continuation of this integral. The section is $\Xi$-rapidly decreasing. For every fixed $d_0>0$, if $q$ is sufficiently large depending on $d_0$ and the ranks, then
$$
                |b_I|\,\sigma_{X^\circ}^{d_0}
                          \le{\bf1}_{X(\mathcal O)}\Xi_{X^\circ}.          \tag{3}
$$

Thus one obtains the good-place spectral identity used in [G, Corollary 10.6] and the basic-section bounds of (4), (5nA), at every place in the unramified setting. In (8) of §7 the Rankin input printed as $\pi_i^\vee$ has to be read as $\pi_i'$ as used in (1.3.1), Theorem 6.2 and Corollary 10.6. Indeed the two versions have different behavior under unramified twists even for $r_i=3$. Proposition B verifies the nonarchimedean rationality requirement on a stable space containing the open-orbit test functions. Proposition C realizes the equivariance and fixed vector at the level of a unitary involution on $L^2$. We do not identify a Fourier kernel preserving a full Schwartz space. The Poisson summation conjecture, (NV), and the continuation of general global triple products remain separate problems.

### Overview of the proof

1. Two auxiliary spherical convolutions insert independent Schur polynomials in the top $m$ Satake variables of rank $r$ and the auxiliary variables of rank $m$. The remaining Cauchy identity has only two missing variables. After dividing by $\mathcal R_i$, it gives a finite combination of alternants.
2. The corresponding triangular operation acts by lowering the two largest exponents of an alternant by at most $m$ each. It preserves nonnegativity after straightening. Its inverse by one exterior-power identity, combined with horizontal strips and a stability argument for three Specht modules, reduces (2) to sections on rays and isolated slices.
3. On a ray the Fourier cutoff is just an integral ball. To reach the finite initial slices we couple the last tensor coordinate with all three lower root coordinates. Capping the three shifts gives a strictly positive exponent of uniform decay. A comparison of elementary divisors cancels the potentially large factor from the top blocks in the Harish–Chandra estimate.

## 2. Hecke kernels

For several arguments we suppress $i$, writing $r=m+2$ and $K_j=\mathrm{GL}_j(\mathcal O)$. For a partition $\delta$ of length at most $m$ let $H_\delta$ be the bi-$K_m$ spherical Hecke function with Satake transform $s_\delta$, the Schur polynomial. We normalize $K_m$ to have volume one and use right convolution, so integration of a normalized spherical Whittaker function $W_\xi(tA)$ against $H_\delta(A)$ gives $s_\delta(\xi)W_\xi(t)$. The convention has $H_{(1^j)}$ equal to $q^{-j(m-j)/2}$ times the double coset with $j$ entries $\varpi$ and the others units. Write $H_\delta^*(A)=H_\delta(A^{-1})$.

We record elementary uniform bounds. The notation $\mathcal P(N)$ denotes a polynomial bound in $1+N$ with constants depending only on the ranks, possibly different in different occurrences. On the support of $H_\delta$, the elementary divisors have valuations between $0$ and $\delta_1$ and sum $|\delta|$. Indeed by dual Jacobi–Trudi each term is a convolution of $\delta_1$ elementary kernels of total degree $|\delta|$. Multiplying the matrices gives this support bound. We have
$$
   |H_\delta(A)|\le \mathcal P(|\delta|)\Xi_m(A),\qquad
   \int |H_\delta(A)|\Xi_m(A)\,dA\le \mathcal P(|\delta|),                \tag{4}
$$
where $\Xi_j=\Xi_{\mathrm{GL}_j}$, with $\Xi_0=1$.

For these estimates use ordinary Jacobi–Trudi, which has size at most $m$. The complete symmetric function $h_j$ corresponds to
$$
             q^{-(m-1)j/2}\,
           {\bf1}_{\{A\in\mathrm{Mat}_m(\mathcal O),\ v(\det A)=j\}} .
$$
Indeed on the diagonal of valuations $n_l$ the Satake transform uses the integral in $N_m$ with factor $\delta_{B_m}^{-1/2}$. For integral diagonal entries summing in valuation to $j$, the upper entries give volume $q^{\sum_l(l-1)n_l}$, canceling the normalization together with that factor. Otherwise the integral vanishes. The single-row kernel is $\ll\Xi_m$ by [G, Lemma 4.2] since the sum of all pairwise distances of its elementary-divisor valuations is at most $(m-1)j$. Its integral against $\Xi_m$ equals $h_j(1,\ldots,1)$, polynomially bounded. The spherical convolution identity
$$
       \int h(A)\Xi_m(A^{-1}g)\,dA
                  =\Xi_m(g)\int h(A)\Xi_m(A)\,dA
$$
for bi-invariant $h$ gives both estimates for products of at most $m$ such kernels. Summing the at most $m!$ terms proves (4). Inversion leaves $\Xi_m$ unchanged.

## 3. The sections in coordinates

Write a point of the open orbit as $(g,M_*,v_*)$ with $g_i$ modulo $N_{m_i,2}$ on the left, and $(M_*,v_*)\in Y^\circ$. On representatives sections transform by the prescribed character of $N_{m_i,2}$ in (3.6.4), (3.7.3), with the descent convention of (5.2.5). Only its triviality on stabilizers will need checking.

By compact reduction on the three projective row directions of $M_*$ arrange that each matrix is $(M_i,0)$ with $0\ne M_i\in F^{m_i}$ a column. In the fiber use
$$
                    v_*=(c_1,c_2,c_3,d)
$$
in the basis $e_{156},-e_{246},e_{345},e_{456}$ of [G, (3.5.3)], where $\prod c_i\ne0$. These coordinates follow from (3.4.4), (3.4.12)–(3.4.13) and Lemmas 3.6–3.7. For the compact reduction one may use the three copies of $\mathrm{SL}_2(\mathcal O)$ since the coefficient in (3.6.4) is a unit. The remaining changes from the compact of $H^e$ are upper triangular in $p_1$, with unit diagonals. Put $\kappa_i=v(c_i)\ge0$, specifying the three valuations exactly. Write $[c]=c_1c_2c_3$.

Again suppress $i$ when describing just one block. Use the representative modulo $N_{m,2}$ and $K_r$ given by
$$
 g=\operatorname{diag}(A,B_y),\qquad
 B_y=\begin{pmatrix}\varpi^a&y\varpi^b\\0&\varpi^b\end{pmatrix},
 \quad A\in\mathrm{GL}_m(F)/K_m,\quad y\bmod\varpi^{a-b}\mathcal O.       \tag{5}
$$
This is block Iwasawa decomposition followed by ordinary Iwasawa in the bottom block. Fix partitions $\tau,\mu$ of length at most $m$, and integers $a,b,e,J$ satisfying
$$
 \begin{split}
    &a,b,e\ge0,\quad R=a+b=|\tau|+|\mu|,\quad e-a\ge\tau_1,\\
    &\max(0,b-a)\le J\le b .
 \end{split}                                                            \tag{6}
$$
Pad all partitions with zeros. Require $v(y)\ge-J$. Define the kernel
$$
 U(A,M)=\int_{\mathrm{GL}_m(F)}
      H_\mu(A_2) H_\tau^*(A_2 A)
                 {\bf1}_{\varpi^e\mathcal O^m}(A_2^{-t}M)\,dA_2.           \tag{7}
$$
Here $-t$ denotes inverse transpose. On its support $A=A_2^{-1}A_1$, $v(\det A)=-R$, the entries of $A$ are in $\varpi^{-\mu_1-\tau_1}\mathcal O$, and $M=A_2^t M_0$ with $M_0\in\varpi^e\mathcal O^m$. In particular $\|M\|\le q^{-e}$. By (4) and the spherical convolution identity,
$$
                          |U(A,M)|\le \mathcal P(R)\Xi_m(A).                  \tag{8}
$$
The same bound holds with the two kernels replaced by their absolute values.

Use either a ray or a slice as follows.
* For a ray set $\Phi={\bf1}_{\mathcal O}(d)$.
* For a slice fix a strictly negative integer $p$ and require, for each block,
$$
                   J_i\le\kappa_i,\qquad p+\kappa_i\ge b_i-a_i.         \tag{9}
$$
Set
$$
 \Phi=H_p^{\rm add}\Big(d+\sum_i c_i y_i\Big),\qquad
 H_p^{\rm add}(z)=q^{-p}{\bf1}_{\varpi^{-p}\mathcal O}(z)
                      -q^{-p-1}{\bf1}_{\varpi^{-p-1}\mathcal O}(z).
$$
In both cases $d$ is integral on the support.

On the indicated representatives the section is
$$
   \boxed{\quad
       \mathrm{Pl}^{\underline m/4}(v_*)\,\Phi
        \prod_{i=1}^3 q^{r_iR_i/2+(b_i-a_i)/2-J_i} U_i(A_i,M_i).
        \quad}                                                         \tag{10}
$$
Use (4.2.10) for $\mathrm{Pl}$, so each block contributes $|[c]/c_i|^{m_i/4}$. Extend by equivariance and put zero off the indicated support.

**Verification.** First the character is trivial on the top unipotent stabilizers. If $z=(z_1,z_2)$ satisfies $A^{-1}z B_y$ integral then $z_1\in\varpi^{-a} A\mathcal O^m$. Hence $M^t z_1$ is integral since $M^t A=M_0^t A_1$ and $e-\tau_1\ge a$. The $K_m$-change $(A,M)\mapsto(k^{-1}A,k^tM)$ preserves (7) by changing $A_2$ to $A_2k$. Right $K_m$-invariance in $A$ is immediate. Changing $y$ within its coset leaves $\Phi$ unchanged, using (9) on a slice. Under the compact upper unipotents of parameters $u_i$ in $p_1$, the transformations are
$$
                 d\mapsto d+\sum_i c_i u_i,\qquad y_i\mapsto y_i-u_i.
$$
These follow from (3.5.3) and (3.7.2). For the diagonal entries $a_i',b_i'$ of these compact upper triangular matrices, $d$ is scaled by a common unit $\epsilon$, the $c_i$ by $\epsilon a_i'/b_i'$ and the $y_i$ by $b_i'/a_i'$. The $M_i$ change by units. These formulas prove well-definedness, local constancy and the required invariance.

By [G, Lemma 3.8] the affine integral model tests the determinant, the bottom two rows and the wedges of each top row with those two. The determinant is a unit and $B_y$ is integral by (6). The wedge test follows from $\varpi^R A$ integral since $\mu_1+\tau_1\le R$. The ambient coordinates of $Y$ are integral as well. As the point lies in the open orbit over $F$, it therefore belongs to the schematic closure over $\mathcal O$ used in [G, §3.8].


## 4. The local transform

For a partition $\lambda=(w,u,\tau)$ of length $\le r=m+2$ put $D=\alpha^{-1}$. Write $s_\theta^{\rm alt}(D)$ for the alternant quotient of any sequence $\theta$ with shift $(r-1,\ldots,0)$. Equal shifted exponents give zero. Otherwise sort the shifted exponents in decreasing order with the sign of the sorting permutation and then subtract the shift. Define
$$
 P_\lambda(D,\beta,Z)=\sum_{j,l=0}^m
   (-Z)^{j+l}e_j(\beta)e_l(\beta)
                          s^{\rm alt}_{(w-j,u-l,\tau)}(D).              \tag{11}
$$
Here $e_j(\beta)$ is an elementary symmetric polynomial, distinct from the integer $e$ in (6).

For a ray let $\mathcal I$ be the set of $p\ge0$ with $p+\kappa_i\ge J_i$ for every $i$. For a slice take just its prescribed $p$. In each block put
$$
                    w=e+p+\kappa-b,\qquad u=e-a .
$$
For $p\in\mathcal I$ we have $w\ge u\ge\tau_1$. The transform of (10) is
$$
       \sum_{p\in\mathcal I} X^p \prod_i
         Y_i^{\kappa_i}Z_i^{m_i e_i+|\mu_i|}\,
          \mathcal R_i\,s_{\mu_i}(\beta_i)
                     P_{(w_i,u_i,\tau_i)}(D_i,\beta_i,Z_i).             \tag{12}
$$

### 4.1. Unfolding and measures

We detail the normalization because of the two different Hecke convolutions. Use the second formula of (5.2.5). As in the proof of [G, Theorem 6.2] reduce the $H^e$ variable to the Borel, absorbing its compact factor into $g$ by invariance. Retain the full variable $t\in N_m(F)\backslash\mathrm{GL}_m(F)$ in each block, where $N_m$ is upper unitriangular. The compact on its right can equivalently be inserted along with a simultaneous compact change of the top block of $g$. In the coordinates of (3.5.3), after the central change $t\mapsto\Delta(\lambda_{\rm old})t$ on p. 47, the matrix argument in $Y$ is $(t^t\mathbf e_m,0)$ with $\mathbf e_m$ the last basis vector. The opposite central characters cancel. Set $\lambda_{\rm old}=\lambda[c]$ and $d=[c]y_{\rm old}$, where $y_{\rm old}$ is the unipotent sum there. The phase $\psi(\lambda_{\rm old}y_{\rm old})$ becomes $\psi(\lambda d)$. The ratio of the two bottom diagonal entries before multiplying by (5) is $\lambda c_i$, so the lower off-diagonal inserts precisely $\psi(\lambda c_i y_i)$. Thus the integral in $d$ in place of the cutoff $\mathbf1_{\mathcal O}(\lambda)$ in (6.2.4) is
$$
                 \int_F \Phi\,\psi\Big(\lambda(d+\sum_i c_i y_i)\Big)\,dd. \tag{13}
$$
A simultaneous sign change is immaterial. All these changes are before any summation over valuations. In particular the switch from the torus and compact in [G] to $t$ uses the quotient Haar measure, including the factor $\delta_{B_m}^{-1}$ there.

More explicitly, after the Jacobian in (13), using (6.2.2)–(6.2.4) and (3.5.9) for the factor $\mathrm{Pl}^{\underline m/4}$, the remaining integrand outside (13) and the kernels and powers of $q$ in (10) is $|\lambda|^{s+1/2}$ times the product of
$$
 |c|^{s_i+1/2}|\lambda c|^{(1-r)/2}
 |\det t|^{C_i-1/2}
 W_i\big(\operatorname{diag}(t A,\varpi^a,(\lambda c)^{-1}\varpi^b)\big)
 W_i'(t).                                                               \tag{14}
$$
Here $c$ in one block denotes $c_i$. The measures in $\lambda,c_i$ are multiplicative with units of volume one. Formula (14) also follows by keeping $g$ in the second formula of (5.2.5) throughout the calculation leading to (6.2.4), multiplying the Whittaker argument there on the right by (5).

For a slice (13) gives $\mathbf1_{v(\lambda)=p}$ by self-duality. For a ray it gives $\mathbf1_{v(\lambda)\ge0}$ times the extra phases in the $y_i$. Write $p=v(\lambda)$. On the support of the spherical Whittaker functions $p+\kappa_i\ge b_i-a_i$, by the last simple root, after Iwasawa decomposition of $t A$. The phases are then well-defined on the cosets in (5). Their average gives precisely $p+\kappa_i\ge J_i$.

For each allowed coset of $y$ the quotient measure in (5) is $q^{-rR}\,dA$, by the inverse modulus of the parabolic of type $(m,2)$, since $|\det A|=q^R$ and $|\det B_y|=q^{-R}$. Equivalently the top stabilizer condition $A^{-1}zB_y$ integral has volume $q^{rR}$. There are $q^{J+a-b}$ allowed cosets. We use Haar measure $dA$ of compact volume one and right compact invariant integrands.


### 4.2. Two spherical convolutions

Insert (7) and make the substitutions
$$
                  A=A_2^{-1}A_1,\qquad t=\varpi^e t_0 A_2 .
$$
The two measures are unchanged by left translation on the group in $A$ and right translation on $N_m\backslash\mathrm{GL}_m$ in $t$. The cutoff becomes $t_0^t\mathbf e_m\in\mathcal O^m$, i.e. the last diagonal valuation in an Iwasawa decomposition of $t_0$ is nonnegative. The $A_2$-dependence of the determinant factor in (14) is constant on its support. In the auxiliary Whittaker function the integration in $A_2$ now gives exactly $s_\mu(\beta)W_i'(\varpi^e t_0)$.

For the other integration use the Whittaker function restricted to the top block. Write $\xi$ for a subset of $m$ eigenvalues of $\alpha$ and $\eta,\zeta$ for the two remaining ones in order. Temporarily take generic distinct eigenvalues. If the last diagonal valuation of the top block is at least $a$ and $a\ge b-p-\kappa$, Casselman–Shalika and expansion of the numerator alternant give the character for an internally dominant top weight $\gamma$ as a sum of terms
$$
                   c(\xi;\eta,\zeta)
                      s_{\gamma}(\xi)\,\eta^a\zeta^{b-p-\kappa},           \tag{15}
$$
where the coefficients are given by Laplace expansion along the first $m$ exponents. They include the top Vandermonde, the extra powers from the shift and the full denominator and are independent of $\gamma,a,b-p-\kappa$. Sum over subsets in their original order and the two orders of the complement. If the top is internally nondominant the Whittaker function vanishes. In either case the top factor with its modulus and phase is the normalized spherical Whittaker function for $\xi$, multiplied by the cross modulus described below, with the usual zero convention for internal nondominance.

In our integral one may first perform the $A_2$-convolution. Thus $t_0$ has dominant weight $\delta$ and the cutoff gives $\delta_m\ge0$. The last row of $\varpi^e t_0 A_1$ has minimum valuation at least $e-\tau_1\ge a$, by (4) and (6). This minimum is its last Iwasawa valuation. Hence (15) applies throughout the $A_1$-integration. The extra modulus depends only on determinants and the bottom diagonal. Integrating the normalized top Whittaker function against $H_\tau^*$ therefore inserts $s_\tau(\xi^{-1})$. After the central shift by $e$ the two Whittaker characters give $(\det\alpha\det\beta)^e=1$, replacing the bottom exponents in (15) by $-u,-w$. This leaves a factor $s_\delta(\xi)s_\delta(\beta)$.

Here is the full modulus calculation. The two $\delta_{B_m}^{1/2}$ factors at $t_0$ cancel the quotient density. In the large Whittaker function the remaining cross and bottom modulus is
$$
      |\det(\varpi^e t_0 A_1)|\,
          q^{m(R-p-\kappa)/2+(b-p-\kappa-a)/2}.
$$
Its dependence on $p+\kappa$ cancels the factor $|\lambda c|^{(1-r)/2}$. The two determinant factors in (14) and this modulus give
$$
 |\det(\varpi^e t_0 A_2)|^{C_i-1/2}|\det(\varpi^e t_0 A_1)|
          =Z^{me+|\delta|+|\mu|}\,q^{|\tau|+|\mu|}.
$$
Here $Z=Z_i$. Since $|\tau|+|\mu|=R$, the net remaining exponent of $q$ is
$$
       -rR+J+a-b+rR/2+(b-a)/2-J+R+mR/2+(b-a)/2=0 .
$$

### 4.3. Only two missing variables

The sum over $\delta$ is $\det(1-Z\,\xi\otimes\beta)^{-1}$ by Cauchy. After division by $\mathcal R_i$ this is
$$
              \det(1-Z\eta\beta)\det(1-Z\zeta\beta).
$$
Expand the determinants. In (15), including $s_\tau(\xi^{-1})$, the terms with degrees $l,j$ have exponents $( -\tau_m,\ldots,-\tau_1,-u+l,-w+j)$ on $\alpha$ in the full alternant. Reversing and negating exponents gives the alternant for $(w-j,u-l,\tau)$ on $D$, including its sign. This proves (11) and (12). All equalities hold at repeated roots by polynomial identities coefficient by coefficient after common monomial shifts, or by continuity in a deep convergence domain.

Absolute convergence for these computations also follows from the bounds in §7 below. To justify expansion of (7) one may replace both kernels by absolute values and use the explicit compact supports in the $A_1,A_2$ variables. In particular every manipulation at fixed indices is valid far to the right.


## 5. Inverting the finite operation

The largest two shifted exponents in (11) before subtraction are $w+m+1$ and $u+m$. Since $j,l\le m$, all shifted exponents remain nonnegative. Every nonzero term after straightening is a genuine partition, componentwise at most $\lambda$ by monotonicity of decreasing rearrangement. The term $j=l=0$ is $s_\lambda(D)$.

Here is an explicit inverse with polynomial bounds. In a vector space with basis $v_b$ for $b\ge0$, let $S v_b=v_{b-1}$ with $v_{-1}=0$, and put
$$
     M=\prod_{j=1}^m (1-Z\beta_j S),\qquad
     M^{-1}=\sum_{a\ge0} Z^a h_a(\beta) S^a .
$$
Both act by finite sums on every basis vector. Identify $s_\lambda(D)$ with
$v_{\lambda_1+r-1}\wedge v_{\lambda_2+r-2}\wedge\cdots\wedge v_{\lambda_r}$.
For an operator $M$ of this form let $T(M)$ act by it on the first two factors of each **ordered basis wedge**, extending linearly. Thus $T(M)s_\lambda=P_\lambda$. Let $U(M)$ act instead on the last $m$ factors. Then
$$
   (\wedge^r M^{-1}) T(M)=U(M^{-1}),\qquad
                 T(M)^{-1}=U(M)\,(\wedge^r M^{-1}).
$$
Indeed the first identity is cancellation on the first two slots. The last $m$ slots under either $M$ or $M^{-1}$ only move down, so their straightening never crosses the first two slots. Thus $U(M^{-1})$ has inverse $U(M)$. One can work throughout on finite-dimensional spaces of bounded largest exponent.

In the full exterior power the coefficient from $\lambda$ to $\nu$ is the minor
$$
      Z^{|\lambda|-|\nu|}
             \det\big(h_{\lambda_i-\nu_j-i+j}(\beta)\big)_{1\le i,j\le r}
       =Z^{|\lambda|-|\nu|}s_{\lambda/\nu}(\beta)
$$
for $\nu\subseteq\lambda$, and zero otherwise, with the usual convention on negative degrees. Next $U(M)$ is a bounded number of choices, each lowering the last $m$ slots by at most $m$ per slot. It only uses products of elementary symmetric functions of $\beta$. Expand the resulting homogeneous symmetric polynomials into Schur polynomials, keeping the signs. We have proved that $s_\lambda(D)$ is a signed sum, with multiplicities, of
$$
                        Z^{d}s_\mu(\beta) P_{\lambda'}(D,\beta,Z),
 \qquad |\lambda'|+d=|\lambda|,\quad |\mu|=d,\quad\lambda'\le\lambda.     \tag{16}
$$
We call a choice of $\nu$, tail lowerings, straightening and auxiliary Schur term a history. At fixed $d$ the number of histories counted with absolute multiplicities is $\mathcal P(d)$, independently of $|\lambda|$. Indeed at most $(1+d)^r$ choices of $\nu$ occur. Before the tail signs, each auxiliary product is Schur positive by Littlewood–Richardson. Its value at all ones is bounded by $\mathcal P(d)$ by the displayed determinant of fixed size, whose nonnegative indices are at most $d$ in each nonzero determinant term because their sum is $|\lambda|-|\nu|$. This bounds the sum of the multiplicities. The exterior identity avoids an exponential cost for repeated triangular substitutions.

### 5.1. Stable tails of the input

Expand the right side of (2) after removing the three factors $\mathcal R_i$. Take degrees $n,k_i\ge0$ in $X,Y_i$, with $k_i=0$ for $i\notin I$. Put $K=\sum k_i$. From the symmetric power of the tensor product we have the Schur characters with partitions
$$
                \rho_i=(n-H_i,\sigma_i),\qquad H_i=|\sigma_i|,
$$
where $\sigma_i$ is the fixed tail with at most $r_i-1$ rows. The multiplicity $g_n$ is the dimension of the diagonal $S_n$ invariants in the tensor product of the three corresponding Specht modules, by Schur–Weyl duality. Set it to zero on invalid partitions.

We use three facts:
* $H_i\le H_j+H_k$ is necessary for a nonzero multiplicity.
* Under these inequalities $g_n$ is constant, denoted $g_\infty$, for $n\ge\sum H_i$.
* The multiplicity is bounded by a fixed polynomial in $1+\sum H_i$.

Indeed each Specht module embeds in the permutation module on ordered lists of $H_i$ distinct letters, by branching. The tensor product of the other two permutation modules is a sum of modules for lists of length at most $H_j+H_k$ by overlap patterns. Every constituent thus has first row at least $n-H_j-H_k$. This proves the first assertion by self-duality. For the other two use Jacobi–Trudi via the Frobenius characteristic. Each Specht character is a signed sum of at most $r_i!$ permutation characters on ordered decompositions into $r_i$ sets. All sizes except the first are fixed with sum at most $H_i$, and negative sizes give zero. The mean of a triple product counts orbits, hence counts nonnegative $r_1\times r_2\times r_3$ intersection tables with prescribed one-dimensional margins. The cells outside $(1,1,1)$ have sum at most $\sum H_i$. The missing cell is fixed by $n$ and is automatically nonnegative in the indicated stable range, where all the partitions are valid by the triangles. This proves both claims.

Next apply the horizontal-strip rule for degree $k_i$ in $Y_i$. Suppress $i$ again. Write the new partition as
$$
                   \lambda^0=(n+k-h,u^0,\tau^0),\qquad h=u^0+|\tau^0|.
$$
Exactly the following conditions are needed: the interlacing $u^0\ge\sigma_1\ge\tau^0_1\ge\sigma_2\ge\cdots\ge\tau^0_m\ge\sigma_{m+1}$, $h\le H+k$ and $n\ge H+u^0$. In particular $H\le h$, $h\le n$ (sum the lower interlacings) and $2u^0\le n+k$.

### 5.2. Which terms have stabilized?

Apply (16) in each block to this input. At its endpoint write
$$
                \lambda'=(n+k-h',u,\tau),\qquad
                 h'=d+u+|\tau|\ge h,\qquad u\le u^0.                    \tag{17}
$$
For fixed tails, $k,d,u,\tau,\mu$, the signed multiplicity in (16) is independent of $n$ once the input is valid and
$$
                              n+k\ge h'+u^0 .                           \tag{18}
$$
Indeed $U(M)$ leaves the top two rows of $\nu$ fixed, so $\nu_1=n+k-h'$ and $\nu_2=u$. When (18) holds, the skew shape $\lambda^0/\nu$ splits its first row off in columns strictly to the right of all other rows. Its first-row length $h'-h$ is fixed. Thus
$$
      s_{\lambda^0/\nu}(\beta)
            =h_{h'-h}(\beta)
                 s_{(u^0,\tau^0)/(u,\nu_3,\ldots,\nu_r)}(\beta).
$$
The other choices in the inverse are independent of the first row. The inequalities for $\nu\subseteq\lambda^0$ and for $\nu$ to be a partition are independent of $n$ in this range. This proves the assertion, including the individual auxiliary multiplicities.

In particular one may construct all stable histories at fixed $d$ by starting at any sufficiently large $n$ and retaining the endpoints. There are no extra histories in (18). Histories outside that range will be used individually at their actual $n$.

## 6. Realizing the expansion

For each triple of inputs and histories satisfying the conditions of §5, let $e_i=h_i$ initially, and put
$$
 \begin{split}
        E=\sum_i e_i,\quad p=n-E,\quad \kappa_i=k_i+E-2e_i,\\
        a_i=e_i-u_i,\quad b_i=h_i'-e_i,\quad
        R_i=a_i+b_i=d_i+|\tau_i|.
 \end{split}                                                            \tag{19}
$$
We have $E\ge e_i+H_i$ by the triangles, hence all $\kappa_i\ge0$. More generally the following identities hold whenever $u_i^0\le e_i\le h_i$ and all $\kappa_i\ge0$:
$$
 \begin{split}
      &a_i,b_i\ge0,\qquad e_i-a_i=u_i\ge\tau_{i1},\qquad
          e_i+p+\kappa_i-b_i=n+k_i-h_i',\\
      &X^p\prod_i Y_i^{\kappa_i} Z_i^{m_i e_i+d_i}
              =q^{-\sum_i m_i e_i/2} X^n\prod_iY_i^{k_i}Z_i^{d_i}.
 \end{split}                                                            \tag{20}
$$
The last equality is precisely (1). Thus in each construction below we multiply (10) by
$$
                 q^{\sum_i m_i e_i/2}
$$
and the signed multiplicity from §5, including $g_n$ or $g_\infty$. We distinguish three cases, first using the initial $E=\sum h_i$.

**Stable rays.** For $n\ge E$ the inputs are valid and $g_n=g_\infty$. Indeed $E\ge H_i+h_i\ge H_i+u_i^0$. For each collection of stable histories take a single ray with
$$
                       J_i=\max(0,h_i'+u_i^0-2e_i).
$$
Since $u_i\le u_i^0\le e_i$, these satisfy (6). As $p\ge0$ and $\kappa_i\ge0$, the cutoff of (12) is exactly (18) simultaneously in all three blocks. Thus one section gives the entire stable contribution of these histories.

**Positive initial slices.** For $n\ge E$ where at least one (18) fails, take each actual nonzero history separately. Fix one failing index $i$. Then
$$
                  b_i-a_i\le p+\kappa_i<h_i'+u_i^0-2e_i\le b_i ,
$$
where the lower inequality is the dominance of the endpoint. Take the difference of two rays, with $J_i=p+\kappa_i$ and $J_i=p+\kappa_i+1$, and with $J_j=\max(0,b_j-a_j)$ in the other two blocks. Both satisfy (6), both have the same normalized coefficient in (12), and their difference isolates exactly this $p$. This also works at $p=0$.

**Negative initial slices.** For $0\le n<E$ with nonzero contribution, adjust $e_i$ while maintaining
$$
                u_i^0\le e_i\le h_i,\qquad E>n,\qquad \kappa_i\ge0.
$$
Among these finitely many choices minimize $E$ and break ties in lexicographic order. Recompute (19). We claim the uniform saving
$$
                          2n+K-E\ge(n+K)/3>0.                           \tag{21}
$$
If $E\ge n+3$ and some $e_i>u_i^0$, minimality forces at least one $\kappa_j=0$, since otherwise a single entry could be decreased. Any zero index has $2e_j=E+k_j>2u_j^0$. If unique it can be decreased by one. If two are zero then they both equal $E/2$ in their $e$-entries, both their $k$-entries are zero, and the third $e$ is zero. One can decrease both by one, leaving $E>n$ and every $\kappa$ nonnegative. Three zeros are impossible since $\sum\kappa_i=K+E>0$. Hence
$$
                       E\le\max(n+2,\sum_i u_i^0)
                           \le\max(n+2,(3n+K)/2).
$$
This gives (21) for $n+K\ge3$. For $n=0$ we have $h_i\le n=0$, and for $n=1$ all $H_i=0$, so $E\le K$ and $E>n$ requires $K\ge2$. For $n=2,K=0$ we have $h_i=H_i\le1$ and $E\le3$, as required.

Use now a slice with $J_i=\max(0,b_i-a_i)$. Because the endpoint is dominant, $p+\kappa_i\ge b_i-a_i$. Since $p<0$ we obtain $J_i\le\kappa_i$. Thus (6) and (9) both hold. The joint argument in (13) allows even negative $p+\kappa_i$.

Combining (12) with (20), these three constructions give the entire desired series, counting every contribution once with its sign. The next step justifies the sum on the geometric space.


## 7. Uniform estimates and local finiteness

We prove an estimate on the absolute sum, allowing both kernels of every summand to be replaced by their absolute values. Write
$$
      T_i=-\log_q\|M_i\|\ge e_i,\qquad
      L=\sum_i m_i(T_i-e_i),\qquad N=K+E+\sum_i R_i
$$
using the actual shifts after any adjustment.

At a point the $T_i,\kappa_i$ and the valuations $R_i$ of the bottom two-row wedge norms are locally fixed in the sense that the wedge norms are $q^{-R_i}$. Indeed compact changes of coordinates preserve their sup norms. As $\sum\kappa_i=K+E$, the value of $N$ is fixed. On rays or positive initial slices $h_i=e_i$, and on negative slices $n<E$ and $h_i\le n$. Always $d_i\le R_i$ and $h_i'=u_i+R_i\le e_i+R_i$. For positive initial slices some (18) fails, so even $n$ there is bounded by $2E+\sum R_i$. Thus all section indices including the lengths of the histories are bounded by $O(1+N)$. The number of sections for fixed $N$, with absolute multiplicities, is at most $\mathcal P(N)$ by §5. This proves local finiteness, hence smoothness and compact invariance.

### 7.1. Controlling the top block

We give the key estimate comparing (8) with (4.2.7). After compact changes put $M=\varpi^T\mathbf e_m$ and
$$
               A=\begin{pmatrix}g&*\\0&z_0\end{pmatrix},
                  \quad v(z_0)=w_0,\qquad g\in\mathrm{GL}_{m-1}(F).
$$
The bottom block is as in (5). In (4.2.6) take $z=\varpi^a$, $t_{r-2}=z_0\varpi^{-a}$, $t_r=\varpi^{a-b}$, $g_1=g/z_0$ and $y_2=y$. Then $|\det g_1|=q^{R+m w_0}$. By (4.2.7) the contribution of this block apart from $\Xi_{Y^\circ}$ is
$$
  q^{m(a-w_0)-(2m+1)(a-b)/4+5(R+m w_0)/4}
         \left(\Xi_{m-1}(g)\Xi_m(A)
             \Xi_2\begin{pmatrix}1&y\varpi^{b-a}\\0&\varpi^{b-a}\end{pmatrix}
         \right)^{1/2}.                                                 \tag{22}
$$
The bottom matrix has elementary-divisor gap at most $a-b+2J$ by (6). From [G, Lemma 4.2], its $\Xi_2$ is $\gg q^{-(a-b+2J)/2}$. Dividing the block factor in (10) by (22), and using (8), therefore costs at most
$$
       \mathcal P(R) q^{-J/2-(R+m w_0)/4}
                     \left(\frac{\Xi_m(A)}{\Xi_{m-1}(g)}\right)^{1/2}.    \tag{23}
$$

For a matrix $U$ let $\Delta(U)$ denote the sum of all pairwise absolute differences of the elementary-divisor valuations. If $v_j$ are those of $g$, then
$$
                  \Delta(A)\ge\Delta(g)+\sum_j|v_j-w_0|.
$$
Indeed every determinantal minimum for the block diagonal matrix $\operatorname{diag}(g,z_0)$ is attained by a minor using the last row and column together or neither, hence by a minor of $A$. The sum of the smallest $j$ valuations for $A$ is thus at most that for the block diagonal for every $j$, with equal total. This proves the inequality by summing the differences of partial sums. By [G, Lemma 4.2] the ratio of $\Xi$'s in (23) is consequently at most a fixed power of the log norm times $q^{-\sum_j|v_j-w_0|/2}$. But
$$
                         R+m w_0=\sum_j(w_0-v_j).
$$
Hence the power of $q$ involving $w_0$ in (23) is completely absorbed. This also works at $m=1$ with an empty sum.

### 7.2. Remaining factors

In the $Y^\circ$ coordinates of (3.5.3) take $x_i=\varpi^{-T_i}$ with unipotent sum $d/[c]$. The torus determinant in block $i$ is $x_i^2[c]/c_i$ and $\delta_{B^e}=|[c]|^{-2}$. The denominator of (4.2.4) is one since $d$ is integral. Other representatives in the minimum have the same torus valuations and preserve the integrality of $d$ by §3, as in [G, proof of Lemma 6.6]. Thus
$$
               \Xi_{Y^\circ}=\mathrm{Pl}^{(\underline m-1)/4}(v_*)
                                       \prod_i q^{m_i T_i/2}.
$$
The remaining Plücker quotient is $\mathrm{Pl}^{\underline 1/4}(v_*)=q^{-\sum_i\kappa_i/2}$. Including the normalization of §6 we obtain, up to $\mathcal P(N)$ and a fixed power of the log norm, an upper bound for the ratio of the section to $\Xi_{X^\circ}$ of
$$
           q^{-(K+E+\sum J_i+L)/2}|\Phi|.                               \tag{24}
$$
On rays and their differences, $R_i\le2e_i+J_i$ since $a_i\le e_i$ and $J_i\ge b_i-a_i$. Thus $N\le3(K+E+\sum J_i)$. On negative slices $|\Phi|\le q^{E-n}$, $E\le3n$ and $R_i\le n+k_i$, so $N\le6n+2K$. By (21) the exponent in (24), including this size of $\Phi$, is at most $-N/36-L/2$. This latter upper bound works in all cases.

Every log norm above, as well as $\sigma_{X^\circ}$, is bounded by a fixed polynomial in $(1+N+L)(1+\log q)$. For the top block use (4), (7), $A=A_2^{-1}A_1$ and the same product for inverses. Its entries and inverse entries have size at most $q^{O(1+N)}$. The block triangular form is obtained by compact transformations, so the same bound applies to $g,g^{-1},z_0,z_0^{-1}$ and the other entries in (22) and (4.2.8). For the bottom use $v(y_i)\ge-J_i$, and for the $Y^\circ$ quotient norm use the above torus and unipotent representatives with $v(d/[c])\ge-\sum\kappa_i$. Now apply (2.1.1), (2.1.3) and (4.2.8)–(4.2.9).

For each fixed $d_0>0$ the full absolute majorant divided by $\Xi_{X^\circ}$ and multiplied by $\sigma_{X^\circ}^{d_0}$, away from $N=L=0$, is therefore bounded by
$$
      C\sum_{\substack{N,L\ge0\\N+L>0}}
       ((1+N+L)(1+\log q))^D q^{-N/36-L/2}.                      \tag{25}
$$
Here $C,D$ may depend on $d_0$ and the ranks. This converges for every $q\ge2$ and tends to zero as $q$ tends to infinity. The case $N=L=0$ forces the unique ray of zero indices, no Hecke shifts and no corrections. It is the unit on the integral open orbit, where $\sigma=\Xi=1$. Indeed $A$ and $B_y$ are then integral invertible, the three columns primitive, the $c_i$ units and $d$ integral. These are precisely the compact orbit in the indicated chart by (3.5.3) and §3.8. No other term meets that orbit.

This proves (3) and $\Xi$-rapid decrease as in [G, §4.3], with a scalar multiple of the compact ambient integral indicator as majorant at each fixed field. To apply [G, Proposition 5.2] to the absolute expansion one can use the section obtained by replacing each kernel, coefficient and $\Phi$ by its absolute value on representatives and extending with the same bundle character. The stabilizer argument of §3 applies unchanged. All such extensions have a common phase at each point, since the representatives (5) and the compact reductions can be chosen independently of the indices. Thus the norm of the resulting section majorizes the absolute sum with both kernels expanded. This justifies Fubini in the local integral.

Finally, the Schur expansions and all algebraic rearrangements converge absolutely in a sufficiently deep cone. For example take $s=2t$, $s_i=t$ with $t$ real and large and then a neighborhood, so $C_i=t/m_i$. At fixed $n,k_i$, the total sizes of all partitions and history lengths in (16) are $O(1+n+K)$ and the absolute multiplicities are at most polynomial in that quantity. At fixed Satake data the Schur values are at most exponential in that quantity, using the polynomial dimension formula at fixed ranks. The powers $X^n\prod Y_i^{k_i}$ dominate these bounds after (20), and the three $\mathcal R_i$ converge absolutely there. This proves Theorem A.

## 8. The nonarchimedean rationality condition

**Proposition B.** At a nonarchimedean place let $\mathcal S_0$ be the sum of $C_c^\infty(X^\circ(F),\mathcal H)$ and, in the unramified setting, the algebraic span of the $G(F)$-translates of the sections of Theorem A. This is a $G(F)$-stable space satisfying (4), (5nA) and (7nA) of [G]. For the summand generated by the translates the quotient in (7nA) is in fact Laurent polynomial. The assertion for the compactly supported summand is rationality as printed in (7nA).

**Estimates for translates.** Compact openness of stabilizers and stability are immediate. We spell out the preservation of rapid decrease. On translating by a fixed element, both the original support and its translate lie in compact subsets of the affine model over $F$. The log norms are comparable up to fixed powers by the quotient norm inequalities of [G, §2.1]. In compact row reductions before and after translation, the induced transitions on the rank-two row directions are upper triangular with entries and inverses in bounded sets, since they are products of compact choices and fixed elements. In particular $T_i,\kappa_i$ change by bounded amounts, by (3.4.4) and the diagonal action in §3 above. The reduced $d$ stays bounded. By (4.2.4) and the same calculation as in §7.2 the $\Xi_{Y^\circ}$ factors are comparable, with constants allowed to depend on the translation.

In the top block reduce the column to the last coordinate on both sides. Its left change in $A$ is now block upper triangular of type $(m-1,1)$ with bounded entries and inverse, since the last row of the change before inversion preserves the last line. In the bottom block the left change is upper triangular, again bounded with bounded inverse. For the right change, decompose the product of a compact choice and the fixed right translation by block Iwasawa. The two resulting diagonal blocks range in compact sets (the Iwasawa factors can be chosen on finitely many compact charts), and the top unipotent has no effect on norms. Thus $a,b,w_0$ change by bounded amounts, as do all elementary divisors of $A,g,B_y$ in (22), by comparing minors in both directions. For $g$ here one uses the further Iwasawa decomposition of the bounded right factor of $A$ in type $(m-1,1)$. The formula (22) with general integral valuations, and [G, Lemma 4.2], compare the $\Xi_{X^\circ}$ factors up to fixed powers of log norms. This proves the required estimates for translates. The compactly supported summand is immediate.

**Spherical summand.** By the first integral (5.2.4), translating the section by the unitary action amounts to translating both Whittaker functions by inverses and multiplying by the inverse character $\eta$ of the translating element. The latter is a Laurent monomial in the parameters of (7nA), by (5.2.1)–(5.2.2). More explicitly its exponents are integral combinations of the basic characters on the torus of $H^e$. To see the possible halves, put $p_1(h)_i=z_i h_i$ on the covering group in (3.1.4). Then
$$
 \eta_{s,\underline s}(g',h)
       =|\nu|^{A-\sum_i m_i C_i/2}
           \prod_i |\det g_i'|^{C_i}|z_i|^{-m_i C_i}.
$$
Equivalently the exponent of $s$ in $\eta$ on $H^e$ is given by the inverse modulus of the character $\nu^2\prod z_i$, and that of $s_i$ by the modulus of $(\nu\prod z_j)/z_i^2$. These descend through $E$ and have integral valuations. The exponents from $\det g_i'$ use the denominators $m_i$. By right compact invariance of $b_I$ we can project the translated Whittaker functions to their spherical vectors before integrating. The projection is zero if any input is ramified and otherwise a scalar multiple of the normalized tensor. Formula (2) proves the Laurent assertion, since reciprocal local $L$-factors are polynomials.

**Compact summand.** We include a direct recurrence proof to distinguish rationality from the stronger question of pole bounds. In (5.2.5) perform the Iwasawa reductions and central change used in §4.1, retaining the compact integrations and taking $t_i$ diagonal. Compact variables acting on smooth Whittaker functions give only finitely many translates. After the compact reductions the section variables are $g$ modulo the top unipotent, the last diagonal entries of $t_i$ in the column coordinates, and the tensor entries $c_i,d$. All these range over compact sets, with the last diagonal entries and $c_i$ bounded away from zero. This follows since the row norm and the three nonzero tensor norms in the reduced chart are continuous orbit coordinates up to unit changes, and the original support is compact in the open orbit. Representatives for $g$ can be taken in a compact set by local sections of the quotient. All changes of representatives cancel by descent.

Thus, up to compact integrations and monomials, the unbounded variables in the Whittaker arguments are just
$$
     \operatorname{diag}(t_i,1,(\lambda c_i)^{-1})\quad\text{and}\quad t_i,
$$
with fixed right translates drawn from finite sets. Here the upper triangular unipotent in $p_1(h)$ gives the common additive phase in (13) before any reduction of $g$. One may keep the full compact $g$ on the right of the displayed diagonal. Indeed (5.2.5) and the calculation on pp. 47–48 use the same scalar central change and Haar Jacobians prior to use of the spherical Whittaker formula. For arbitrary compact translates one keeps their dependence instead of discarding the compact integrations. Compact factors on the left of $g$ can be absorbed into the section and the right translates. Units in the diagonal arguments also give only finitely many right translates. By the gauge (5.1.1) all variable simple-root valuations are bounded below. In particular $v(\lambda)$ is bounded below, and the additive phase involving $\lambda d$ is one for all sufficiently large $v(\lambda)$, uniformly on the compact sets. The variables that remain to sum are the first $m_i-1$ simple-root valuations for each $t_i$ and the common valuation of $\lambda$. Their measures and parameter weights are geometric in these integers, as is clear from (6.2.4) before imposing its characteristic-function cutoffs.

For completeness, a smooth Whittaker function on a diagonal has a constant-coefficient recurrence in each simple-root valuation past a fixed threshold independent of all the other valuations. To see this, let $a_j=\operatorname{diag}(\varpi I_j,I_{r-j})$. On the Jacquet module of the corresponding maximal parabolic its central action satisfies a nonzero polynomial by finite length and the central characters of the constituents. Use the unnormalized Jacquet module. For a vector $v$, the polynomial applied to $v$ is a finite sum of differences $(\pi(u)-1)v'$ with $u$ in the unipotent radical. At a diagonal $t$ their Whittaker values vanish once $t_j/t_{j+1}$ is small enough, because only the $(j,j+1)$ entry of that radical contributes to the character. This proves the recurrence. Increasing $v(\lambda)$ in the large diagonal is the last such step times a central scalar. Products of finitely many recurrent sequences satisfy a common recurrence by tensoring their finite companion matrices. Consequently in each variable there is a recurrence uniform in all other indices, after a fixed threshold. This remains true after the compact integrations, which involve finitely many choices as above. Splitting off the finite initial ranges and multiplying the multivariate series by the univariate recurrence denominators gives a polynomial. This proves rationality in the parameters of (7nA), since taking the quotient there further multiplies by polynomials. This finishes Proposition B.

## 9. Hilbert-space symmetry and the global integral

Here is a limited form of Fourier symmetry that is compatible with the chosen section. It does not specify a Fourier kernel on compactly supported sections.

**Proposition C.** Fix one $I$ at a good place. On $L^2(X^\circ(F),\mathcal H)$ there exists a linear unitary involution $\mathcal F$ with
$$
             \mathcal F b_I=b_I,\qquad
             \mathcal F R_u(g)=R_u(\theta(g))\mathcal F,
 \qquad \theta(g,g',h)=(g^{-t},(g')^{-t},h^\iota).
$$
It preserves the algebraic span of translates of $b_I$ and is uniquely determined on the closed cyclic subspace generated by that vector. No assertion of preservation of the whole $\mathcal S_0$ by this extension is made.

To see this, first observe an isomorphism of split groups in the notation of (3.1.3)–(3.1.5),
$$
            H^e \ \simeq\ \mathrm{GL}_2^3\times\mathbb G_m,\qquad
       [z,h]\longmapsto(p_1([z,h]),\nu(h)\prod_i z_i).
$$
Indeed write the image as $(B_i,t)$. Then $\nu=\prod_i\det B_i/t^2$, $z_i^2=\det B_i/\nu$, and $\prod_i z_i=t/\nu$. The choices of roots with that product form exactly one $E$-torsor, and $h_i=B_i/z_i$. This construction is an inverse by descent and also works over the good integer ring. Under the isomorphism $\iota$ is conjugated inverse transpose by the fixed diagonal from (3.4.3) on the rank-two groups, and inversion on the last torus. Consequently $\theta$ preserves the maximal compact $K=G(\mathcal O)$, and $K\theta(g)K=Kg^{-1}K$ by elementary divisors.

There is a conjugation on the Hilbert space commuting with $R_u$. On representatives it sends $f$ to
$$
               (g,M_*,v_*)\longmapsto
                  \overline{f(\operatorname{diag}(-I_{\underline m},I_2)g,M_*,v_*)},
$$
using the sign change in each block. Indeed this reverses the character of the top unipotents before complex conjugation, commutes with the Levi actions and preserves the measure by §4.1 of [G]. The section (10) has real values on the representatives and is unchanged there by this sign on the top block, since $-A$ differs from $A$ by a right compact. Thus $b_I$ is fixed by this conjugation. It belongs to $L^2$ by (3), the local bounds of §7 and [G, Lemma 4.5].

Its diagonal matrix coefficient is therefore real. By bi-$K$-invariance the coefficient is unchanged by $\theta$. Hence sending $R_u(g)b_I$ to $R_u(\theta(g))b_I$ preserves every Gram matrix. It defines the required involution on the cyclic subspace. Its orthogonal complement is also stable under the conjugation. On that complement the representation is equivalent to its conjugate. By the Gelfand–Kazhdan contragredient theorem for general linear groups, every irreducible unitary representation of the product just described has conjugate equivalent to its $\theta$-twist. Uniqueness of type I direct integral decomposition, applied to the representation and its conjugate and twist, gives equivalence with its $\theta$-twist on the complement. Here we use the standard type I theorem for reductive groups over local fields, and the action is on a separable Hilbert space. If $V$ is a unitary implementer there, $V^2$ commutes with the representation and with $V$. Replace $V$ by $V f(V^2)$ with a Borel function on the circle satisfying $f(z)^2=z^{-1}$. This gives a unitary involution and proves the proposition. The freedom on the complement is a reason that Hilbert-space symmetry by itself gives no Poisson formula.

**Corollary D.** Over a number field, take unitary cuspidal inputs of the indicated ranks with opposite central characters in each pair. Choose all good-place data outside a sufficiently large finite $S$ to be spherical with section $b_I$, and choose open-orbit Schwartz sections at $S$, which includes infinity. For factored Whittaker data normalized outside $S$, the theta integral (9.0.1) in the convergence cone (8.0.5) sufficiently far to the right equals
$$
 V\left(\prod_{v\in S} Z_v(W_v,W_v',f_v,s,\underline s)\right)
 L^S(s+1/2,\pi^\vee,\otimes^3)
   \prod_i L^S(C_i+1/2,\pi_i\times\pi_i')
   \prod_{i\in I}L^S(s_i+1/2,\pi_i^\vee),
$$
where $V$ is the measure of $Z_{\mathrm{GL}_2}(F)\backslash Z_{\mathrm{GL}_2}(\mathbb A_F)^1$ as in [G, Theorem 9.2]. In particular all three standard factors can be omitted. The finite exceptional factors can be chosen identically one and the Archimedean ones, allowing finite sums, entire and nonzero at any prescribed point in the cone.

Indeed (3) and the compact invariance give the adelic conditions (f1)–(f3) in [G, §8], by multiplying the integral indicators away from a finite set and using Schwartz majorants there. The hypotheses of Theorem 9.2 are therefore met. Apply its absolute unfolding, factor the Whittaker functionals by multiplicity one and use (2). For the final choices use [G, Lemma 5.4]. This application uses no Hilbert involution or conjectural Poisson hypothesis.

## Reproducible checks

The accompanying program `AllTripleCheck.py` compares (11) with the separate top-block Cauchy and Laplace expansion, then tests the exterior inverse by independent complete and elementary minors for 351 partitions in ranks three through eight. It uses exact arithmetic modulo 1000003, with inverse central characters. A second calculation checks the three cutoff alternatives, normalization and decay exponents on 9804 sets of integer parameters, including exhaustive minimization over admissible shifts within each test. These finite calculations supplement the arguments above.
