# An exact unramified section for the triple product of three GL(3)'s

26 December 2026

## 1. Result

We use the space, line bundle, Haar measures and zeta integral of Getz–Gu–Hsu–Leslie, [*Triple product L-functions and the fiber bundle method*, arXiv:2503.21648v3](https://arxiv.org/pdf/2503.21648v3), denoted by [G]. The version matters. All equation numbers with a decimal point below refer to [G]. We take $\underline r=(3,3,3)$. This is the first triple of equal ranks beyond the classical triple product integral. In this case we construct two actual smooth sections.

* One realizes exactly the spherical identity in [G, desideratum (8)], with the integral support and all the uniform rapid decrease inequalities in [G, (4)].
* The other realizes the single degree-27 local factor **without any auxiliary Euler factor**. Thus over a number field there is an exact Eulerian integral for the incomplete degree-27 product, up to local data at the exceptional places, in the domain of absolute convergence.

The closest calculation is [G, Theorem 6.2 and Corollaries 6.3, 6.5]. Their naive section gives a rational correction, estimated as $1+O_\epsilon(q^{-1-\epsilon})$ in a range with tempered input. Our sections are independent of the three representations, include repeated Satake roots and require no temperedness. We do not identify either section as fixed by a Fourier transform. In particular the global Poisson summation conjecture of [G, Conjecture 4.9], the separate hypothesis (NV), and continuation of the degree-27 product to the plane are not assumed or proved.

More precisely, let $F$ be a nonarchimedean field in the unramified setting of [G, §4.5]. Write $\mathcal O$ for its integers, $\varpi$ for a uniformizer, $v$ for the valuation and $q$ for the residue cardinality. Use an additive character of conductor $\mathcal O$ and the good integral model, including the unit in (3.6.4). Take $\pi_i$ unramified unitary generic on $\mathrm{GL}_3(F)$, with Satake matrix $\alpha_i$, and $\pi_i'=\omega_i^{-1}$ its inverse central character on $\mathrm{GL}_1(F)$. Let $W,W'$ be the normalized spherical Whittaker functions. Put
$$
 D_i=\alpha_i^{-1},\qquad C_i=s+s_i-s_{i+1}-s_{i+2},\qquad
 X=q^{-s-1/2},\quad Y_i=q^{-s_i-1/2},\quad Z_i=q^{-C_i-1/2},
 \tag{1}
$$
using cyclic indices. The letters $X,Y$ used as geometric spaces below have their meanings from [G]. Write
$$
 \mathcal T=\det(1-X\,D_1\otimes D_2\otimes D_3)^{-1},\qquad
 \mathcal A=\prod_i
  \det(1-Y_iD_i)^{-1}\det(1-Z_i\,\wedge^2D_i)^{-1}.
$$
In particular $\wedge^2 D_i$ has the eigenvalues of $\alpha_i/\det\alpha_i$, so the second factor for $i$ is exactly the $\pi_i\times\pi_i'$ factor for the auxiliary rank one, as in the proof of [G, Corollary 10.6]. We use the $\pi_i'$ in (1.3.1), Theorem 6.2 and that corollary throughout.

**Theorem 1.** There are sections $b_{\rm all},b_{\rm tri}$ in $C^\infty(X^\circ(F),\mathcal H)$, invariant by the integral compact of $G$, supported on $X(\mathcal O)\cap X^\circ(F)$, equal to the unramified unit section on $X^\circ(\mathcal O)$ and $\Xi$-rapidly decreasing, such that
$$
       Z(W,W',b_{\rm all},s,\underline s)=\mathcal T\mathcal A,\qquad
       Z(W,W',b_{\rm tri},s,\underline s)=\mathcal T.                     \tag{2}
$$
For every fixed $d_0>0$, at all sufficiently large residue characteristics in the sense of [G, (4)], both satisfy
$$
                  |b|\,\sigma_{X^\circ}^{d_0}
                         \le {\bf1}_{X(\mathcal O)}\Xi_{X^\circ}.          \tag{3}
$$
The identities first hold in a common domain of absolute convergence and hence give rational continuation. Formula (2) for $b_{\rm all}$ is the spectral requirement of (8) with the auxiliary rank as in [G, §10]. At the display (8) itself one should read the second input of the Rankin product as the auxiliary $\pi_i'$ of rank $r_i-2$. We are not claiming a formula with a contragredient of rank $r_i$ in that position.

The proof organizes the Schur expansion by holding the last two rows of each partition fixed. The first row then moves on an arithmetic ray. A Fourier cutoff implements the stable part of a ray. The difficult part for integral support is its finite initial range. We implement this range by a **joint** Fourier coordinate in the open orbit and bound the sections directly against $\Xi$. In particular the support and decay estimates concern the sections themselves.

## 2. Coordinates and a local calculation

Recall the coordinates from [G, §§3–5]. There are three copies of
$N_{1,2}\backslash\mathrm{GL}_3$, times the open orbit in $Y$. A point is written $(g,m,v_*)$ where $m_i$ is a nonzero row of length two. Use $v_*$ for the tensor coordinate to distinguish it from the valuation. The section transforms under the unipotent radical $N_{1,2}^3$ by the character given by $m$ in (3.6.4). Use opposite signs for this character and the Whittaker character in the integral as required by descent. All Fourier tests below are even, so simultaneous sign reversal costs nothing.

By the compact action put $m_i=(t_i,0)$ and
$$
       v_*=(c_1,c_2,c_3,d)
$$
in the basis $e_{156},-e_{246},e_{345},e_{456}$. Here $t_i,c_i$ are nonzero and $d\in F$. This is the upper triangular chart after compact reduction of [G, Lemmas 3.5–3.7, (3.5.3), (4.1.3)]. Concretely the compact acts transitively on the three integral primitive row directions, using the conjugated inverse-transpose action on each row (the parameter in (3.6.4) is a unit). The four displayed coordinates describe the fiber over those directions, and the open condition there is $\prod c_i\ne0$. Write
$$
               T_i=v(t_i),\qquad \kappa_i=v(c_i).
$$
Only nonnegative $T_i,\kappa_i$ will occur. By Iwasawa decomposition modulo $N_{1,2}$ on the left and $\mathrm{GL}_3(\mathcal O)$ on the right, prescribe the following representative on the determinant-unit part of the $i$th factor:
$$
 g_i=\begin{pmatrix}
   \varpi^{-a_i-b_i}&0&0\\
      0&\varpi^{a_i}&y_i\varpi^{b_i}\\
      0&0&\varpi^{b_i}
 \end{pmatrix},\qquad
 y_i\bmod \varpi^{a_i-b_i}\mathcal O.                                   \tag{4}
$$
Write $a_i,b_i$ for nonnegative integers here and below. These representatives keep the bottom two rows integral if $v(y_i)\ge-b_i$. For $r_i=3$ the other Plücker coordinate is just the determinant, a unit. These are exactly the ambient integral tests of [G, Lemma 3.8]. The closure conditions follow as the point belongs to the open orbit over $F$.

We describe elementary sections using these prescriptions, setting them to zero elsewhere. We require
$$
    T_i\ge2a_i+b_i,\qquad \max(0,b_i-a_i)\le J_i\le b_i,\qquad
                        y_i\in\varpi^{-J_i}\mathcal O.                   \tag{5}
$$
The orthogonality on the top unipotent is important. A top row $(z_1,z_2)$ of a unipotent in the stabilizer of $g_i\mathrm{GL}_3(\mathcal O)$ satisfies
$\varpi^{2a_i+b_i} z_1\in\mathcal O$. Thus (5) makes its bundle character trivial. In (4) the number of allowed lower off-diagonal cosets is $q^{J_i+a_i-b_i}$.

On this support take the value
$$
        q^{\sum_i(a_i+2b_i-J_i)}
          |c_1c_2c_3|^{1/2}\,\Phi.                                      \tag{6}
$$
There are two choices for $\Phi$.

1. **Ray.** Take $\Phi={\bf1}_{\mathcal O}(d)$.
2. **Slice.** For a strictly negative integer $p$ let
   $$
    H_p(z)=q^{-p}{\bf1}_{\varpi^{-p}\mathcal O}(z)
           -q^{-p-1}{\bf1}_{\varpi^{-p-1}\mathcal O}(z),\qquad
    \Phi=H_p\Big(d+\sum_i c_i y_i\Big).
    \tag{7}
   $$
   In this case require
   $$
           J_i\le\kappa_i,\qquad p+\kappa_i\ge b_i-a_i.                 \tag{8}
   $$
   In particular $d$ is integral on this support.

These define compact-in-the-open-orbit, locally constant, compact-group invariant sections. To check independence in the slice, changing $y_i$ by $\varpi^{a_i-b_i}\mathcal O$ changes the argument of $H_p$ by an element of $\varpi^{-p}\mathcal O$ by (8). For the compact choices in the $m$-directions, the remaining matrices in $p_1(h)$ are upper triangular integral with unit diagonal entries. For their unipotent parts $n(u_i)$ the actions are
$$
      d\longmapsto d+\sum_i c_i u_i,\qquad y_i\longmapsto y_i-u_i.
$$
The first follows directly in the tensor basis, the second by left multiplication by $n(u_i)^{-1}$ on the bottom rows of $g_i$. For the diagonal parts $\operatorname{diag}(A_i,B_i)$, $d$ is multiplied by a common unit $\epsilon$, each $c_i$ by $\epsilon A_i/B_i$ and $y_i$ by $B_i/A_i$. The common unit includes the similitude factor. This proves the required invariance for both choices and explains the coupled argument of (7). The extra rank-one units change no valuation. Compactness for fixed indices follows from (4) and the fixed valuations of the nonzero $t_i,c_i$ with $d$ in a compact set. Equivariant extension from the representatives is now well-defined.

### Calculation of the zeta integral

Write $s_\lambda$ for the Schur polynomial with three entries, taking its value to be zero if the entries are not weakly decreasing or the last is negative. For a ray let $\mathcal I$ consist of the integers $p\ge0$ satisfying $p+\kappa_i\ge J_i$ for all $i$. For a slice let $\mathcal I$ consist of its single negative $p$. We claim that the zeta integral on (6) is
$$
 \sum_{p\in\mathcal I}
        X^p\prod_i Y_i^{\kappa_i} Z_i^{T_i}
        s_{(T_i+p+\kappa_i-b_i,\ T_i-a_i,\ a_i+b_i)}(D_i).              \tag{9}
$$

Here is a derivation including the volume changes. In the second expression of (5.2.5) take the same compact reductions, change in the torus variables and Fourier variable as in the proof of [G, Theorem 6.2], pp. 47–48. The section in their calculation has $g_i$ integral invertible modulo the top unipotent. We keep the integrations in $g_i$ and the last tensor coordinate. After moving the compact factors of $h$ across to $g$ by invariance, the latter argument is precisely (4). The unipotents from the remaining upper triangular part of $h$ contribute the phase $\psi(\lambda d)$, up to simultaneous inversion of the additive character. More explicitly, before the change of variable in $y$ there, the last tensor coordinate is $d=[c]y$ and the phase is $\psi(\lambda_{\rm old}y)$ with $[c]=\prod c_i$. Set $\lambda_{\rm old}=\lambda[c]$. An element (4) inserts the additional phase $\psi(\lambda c_i y_i)$, since the ratio of the second to the third diagonal in the left factor of the Whittaker argument is $\lambda c_i$. Thus after accounting for the Jacobian of $d=[c]y$ the former cutoff $\mathbf1_{\mathcal O}(\lambda)$ in (6.2.4) is replaced by
$$
             \int_F\Phi\,\psi\Big(\lambda\big(d+\sum_i c_i y_i\big)\Big)\,dd.
 \tag{10}
$$
The $\mathrm{Pl}^{(\underline r-2)/4}$ in their calculation is exactly $|[c]|^{1/2}$ by (3.5.9). In the slice (10) is the indicator of $v(\lambda)=p$, by self-dual measure and Fourier inversion. In the ray it is the indicator of $v(\lambda)\ge0$ times the additional phases. If the Whittaker value on the diagonal is nonzero then $v(\lambda)+\kappa_i\ge b_i-a_i$ by dominance. Thus each such phase is well-defined on the cosets in (4), and its average gives exactly the stronger cutoff $v(\lambda)+\kappa_i\ge J_i$.

For clarity the remaining integrand, apart from the phases just computed, the size factor $q^{\sum(a_i+2b_i-J_i)}$ and the volumes of (4), is (6.2.4) with the indicated diagonal changes:
$$
 |\lambda|^{s+1/2}\prod_i
 |c_i|^{s_i+1/2}|\lambda c_i|^{-1}|t_i|^{C_i-1/2}\,
 \omega_i(t_i)^{-1}
 W_i\left(\operatorname{diag}\left(
 t_i\varpi^{-a_i-b_i},\varpi^{a_i},(\lambda c_i)^{-1}\varpi^{b_i}
 \right)\right).
 \tag{11}
$$
It is integrated using multiplicative measures of unit volume one. Here $\omega_i$ is the central character. Indeed the central rescaling of the Whittaker argument cancels the rescaling of $W'_i$, since the two central characters are inverse. The compact chart integrations use only the Iwasawa decompositions of (5.2.5) and (6.2.2), so they apply to the coupled function in (7) as well.

Each right compact coset in (4) has quotient measure $q^{-3(a_i+b_i)}$. This is the inverse modulus for the Levi of type $(1,2)$ on that diagonal. Equivalently it follows from the covolume of the stabilizing unipotents, whose row coordinates are constrained by $z_1\in\varpi^{-2a_i-b_i}\mathcal O$, $z_1y_i+z_2\in\varpi^{-a_i-2b_i}\mathcal O$. The Whittaker modulus in (11) is
$$
                  q^{-T_i-p-\kappa_i+a_i+2b_i}.
$$
By Casselman–Shalika the character factor, including $\omega_i(t_i)^{-1}$, is the one in (9). Indeed the weight before taking out this central term is
$(T_i-a_i-b_i,a_i,b_i-p-\kappa_i)$. Subtract $T_i$ from all three entries and dualize, reversing their order. This also verifies the zero convention for nondominant weights. Multiplying the measure of a coset by the number of cosets, the power in (6) and the extra Whittaker modulus gives
$$
       q^{-3(a_i+b_i)}q^{J_i+a_i-b_i}q^{a_i+2b_i-J_i}q^{a_i+2b_i}=1.
$$
The remaining powers in (11) give (9). This proves the claim.

## 3. Combinatorics of the target

For $\mathcal T\mathcal A$ take degrees $n,k_i,l_i\ge0$ in $X,Y_i,Z_i$, initially as independent variables. For $\mathcal T$ restrict to $k_i=l_i=0$. Set $K=\sum k_i,\ L=\sum l_i$. We organize contributions by fixing all indices except $n$. In the three Schur polynomials from $\mathcal T$ take fixed row tails
$$
  r_i\ge s_i^*\ge0,\qquad H_i=r_i+s_i^*,\qquad
  \rho_i=(n-H_i,r_i,s_i^*).
$$
Here $r_i$ denotes a row length, with the group ranks all fixed at three. The coefficient $g_n$ of $\prod_i s_{\rho_i}(D_i)$ is the dimension of the invariant subspace of $\bigotimes_i[\rho_i]$ under diagonal $S_n$, by Schur–Weyl duality applied to the symmetric power of a tensor product. We set $g_n=0$ if any partition is invalid.

**Two elementary bounds.** A nonzero coefficient requires $H_i\le H_j+H_k$ for distinct $i,j,k$. Indeed $[\rho_j]$ embeds in the permutation representation on ordered lists of $H_j$ distinct letters by the branching rule. The product with the analogous permutation representation for $k$ is a sum over overlap patterns of permutation representations on at most $H_j+H_k$ distinct letters. Every constituent of the latter has first row at least $n-H_j-H_k$, again by branching. Use self-duality of the Specht modules.

Subject to these three triangle inequalities, $g_n$ is constant, say $g_\infty$, for $n\ge\sum H_i$. For all $n$ it is bounded by $6^3(1+\sum H_i)^{26}$. To see both assertions, all partitions are valid in the asserted stable range. Whenever they are valid, use the three-row Jacobi–Trudi formula under the Frobenius characteristic. Each character is a signed sum of at most six permutation characters on ordered decompositions of the letters into three subsets. Terms with negative sizes vanish. The sizes of subsets two and three are independent of $n$ with sum at most $H_i$ since the first size is $n-H_i+j-1$ for some $j\in\{1,2,3\}$. The mean of a product of three such permutation characters counts orbits on triples of decompositions. Those orbits are precisely nonnegative $3\times3\times3$ intersection tables with the specified one-dimensional margins. The sum outside cell $(1,1,1)$ is at most $\sum H_i$. The conditions there from subsets two and three are independent of $n$. The remaining cell is determined by the total $n$ and is automatically nonnegative in the stated range. This proves both bounds.

For each $i$ multiply first by $h_{k_i}(D_i)$ and then by $h_{l_i}(\wedge^2D_i)=\det(D_i)^{l_i}h_{l_i}(D_i^{-1})$, using complete symmetric functions. Write the intermediate and final partitions as
$$
 \nu_i=(n+k_i-A_i-B_i,A_i,B_i),\qquad
 \lambda_i=(n+k_i+2l_i-h_i,u_i,v_i),\qquad h_i=u_i+v_i.
$$
The horizontal strip rule first for $\nu_i/\rho_i$, then for $(\nu_i+l_i(1,1,1))/\lambda_i$, gives exactly
$$
 \begin{split}
      A_i\ge r_i\ge B_i\ge s_i^*,\qquad A_i+B_i\le H_i+k_i,\\
      A_i+l_i\ge u_i\ge B_i+l_i\ge v_i\ge0,\qquad h_i\ge A_i+B_i+l_i,
 \end{split}                                                            \tag{12}
$$
and the moving lower bounds
$$
                   n\ge H_i+A_i,\qquad n\ge h_i+A_i-k_i-l_i.             \tag{13}
$$
For the second application one can work with rational characters. The identity
$\langle s_\nu \det^l h_l(D^{-1}),s_\lambda\rangle
=\langle s_{\nu+l(1,1,1)},s_\lambda h_l(D)\rangle$
is the compact unitary inner product. The left character is polynomial, so no negative tails are needed. The sizes make both strip lengths automatic. Thus for each set of fixed indices satisfying the triangles and (12), called a path, we must produce
$$
             g_n X^n\prod_i Y_i^{k_i} Z_i^{l_i}s_{\lambda_i}(D_i)         \tag{14}
$$
for exactly the $n\ge0$ satisfying (13), counted once for this path.


## 4. Actual sections for every path

The variables on the integral satisfy $Z_i=q^{-1/2}X Y_i/(Y_jY_k)$. For a path start with
$$
           e_i=\min(h_i-l_i,H_i+k_i),\qquad E=\sum_i e_i .
$$
Then $H_i\le A_i+B_i\le e_i\le H_i+k_i$ by (12). Define
$$
 \begin{split}
        T_i=e_i+l_i,\quad a_i=T_i-u_i,\quad b_i=h_i-T_i,\\
        \kappa_i=k_i+E-2e_i,\qquad p=n-E .
 \end{split}                                                            \tag{15}
$$
We have $a_i,b_i\ge0$ and $\kappa_i\ge0$ by the triangles. In fact $E\ge e_i+H_i$. The weight in (9) is exactly $\lambda_i$ since $a_i+b_i=v_i$, $T_i-a_i=u_i$ and $p+\kappa_i=n+k_i-2e_i$. Thus also $T_i\ge2a_i+b_i$. Furthermore
$$
     X^p\prod_iY_i^{\kappa_i}Z_i^{T_i}
              =q^{-E/2}X^n\prod_iY_i^{k_i}Z_i^{l_i}.                      \tag{16}
$$
The weight and monomial identities continue to hold for any choice of $e_i$ using (15).

### The stable ray

For $n\ge E$ we have $g_n=g_\infty$, and the first inequalities of (13) are automatic. The second inequalities become $p+\kappa_i\ge b_i+A_i-e_i$. Choose
$$
                    J_i=\max(0,b_i+A_i-e_i).
$$
This gives (5) since $A_i\le e_i$ and $u_i\le A_i+l_i$. As $p,\kappa_i\ge0$, the ray cutoff in (9) is exactly what is required. Take this one ray section times $q^{E/2}g_\infty$. It contributes all of (14) for $n\ge E$.

### The finite slices and a uniform saving

Consider each $n<E$ satisfying (13) and $g_n>0$. Here the exponent $p$ will stay negative. Adjusting $e_i$ is important for rapid decrease. Set $D=\lfloor n/2\rfloor+1$ and replace
$$
                      e_i\longleftarrow\min(e_i,D+k_i)
$$
and recompute (15), including $E$. This preserves $E>n$. Indeed two or more changed entries contribute at least $2D$, and if only entry $i$ changes then the old $\kappa_i\ge0$ gives $e_j+e_k\ge e_i^{\rm old}-k_i>D$. The new $\kappa_i$ are still nonnegative. For a changed entry alone this follows by decreasing it, and any entry with another changed entry uses $e_i\le D+k_i$ and the contribution at least $D$ from the other one. We still have $T_i\ge u_i$ by $2u_i\le n+k_i+2l_i$ from dominance. Also $T_i\le h_i$, so $a_i,b_i\ge0$ as before.

Put $G=2n+K+L-E$. We have
$$
 E\le3D+K,\qquad
 E\le2n+2K/3+L/3,\qquad
 G\ge\max(n/2-3+L, K/3+2L/3).
$$
Indeed $e_i\le h_i-l_i\le(2n+2k_i+l_i)/3$ by dominance. Equality $G=0$ forces $K=L=0$ and $e_i=h_i=2n/3$ for each $i$, so that all partitions are rectangles, $3\mid n$, and $n\ge3$ as $E>n$. In just this case decrease $e_1$ by one and recompute (15). This preserves $\kappa_i\ge0,\ T_i\ge u_i$ and $E=2n-1>n$. In every case we now have
$$
                        G\ge (1+n+K+L)/40.                             \tag{17}
$$
For $n\ge12$ use $G\ge n/4$ and $G\ge(K+L)/3$, and for $n<12$ use also $G\ge1$.

Choose $J_i=\max(0,b_i-a_i)$. By dominance of $\lambda_i$ we have $p+\kappa_i\ge b_i-a_i$. As $p<0$, this gives $J_i\le\kappa_i$. Thus (5) and (8) both hold. Take the slice (7) times $q^{E/2}g_n$. By (9) and (16) it contributes just (14). In this step the individual values of $p+\kappa_i$ may be negative. A separate Fourier cutoff in $d$ followed by averaging the $y_i$ need not preserve such a term. The joint cutoff is why the construction works on the integral locus.


## 5. Convergence on the geometric space

Add the sections of §4 over all paths, with the restriction $k_i=l_i=0$ for $b_{\rm tri}$. We bound the sum of the pointwise norms of the summands, including their multiplicities.

**Local finiteness.** The valuations $T_i,\kappa_i$ are locally constant on the open orbit. Indeed compact reduction on the row directions can be performed on local charts, and subsequent changes are by the triangular stabilizers already used. We have $\sum_i\kappa_i=K+E$ and $\sum_i T_i=E+L$. Thus at a point all of $K,L,E$ are bounded. For rays all $H_i$ are bounded by $E$ and (12) bounds the remaining indices. For slices $n<E$ and $H_i\le n$. There are only finitely many contributing sections in a neighborhood. This proves smoothness and compact-group invariance.

**Harish–Chandra bound.** In (3.5.3) use $x_i=t_i^{-1}$, with unipotent sum $y=d/[c]$. Then $\det p_1(\mathrm{torus})_i=x_i^2[c]/c_i$ and $\delta_{B^e}=|[c]|^{-2}$. The maximum in the denominator of (4.2.4) equals one since $d$ is integral. This also holds for all representatives in that minimum, as in [G, proof of Lemma 6.6]. Indeed the compact ambiguity acts by units on the torus valuations and changes $d$ by a unit scaling and an integral combination of $c_i$. Thus
$$
                            \Xi_{Y^\circ}=\prod_i q^{T_i/2}.
$$
In (4.2.6)–(4.2.7), for each $i$ suppress the index and use $z=\varpi^a$, $t_{r-2}=\varpi^{-2a-b}$, $t_r=\varpi^{a-b}$ and $y_2=y_i$. The extra factor multiplying $\Xi_{Y^\circ}$ for this $i$ is
$$
         q^{2a+b-3(a-b)/4}\,
            \Xi_{\mathrm{GL}_2}
            \begin{pmatrix}1&y_i\varpi^{b-a}\\0&\varpi^{b-a}\end{pmatrix}^{1/2}.
$$
The smaller valuation of the two elementary divisors of the matrix is at least $b-a-J$, by $J\ge b-a,\ J\ge0$. Their difference is at most $a-b+2J$. The lower bound of [G, Lemma 4.2] therefore gives, uniformly,
$$
             \Xi_{X^\circ}\gg \prod_i q^{T_i/2+a_i+2b_i-J_i/2}.
$$
In (6), including the multiplicity $g$ and the factor $q^{E/2}$, this yields the following bound for the ratio to $\Xi_{X^\circ}$:
$$
  \ll g q^{-(K+E+L+\sum_i J_i)/2}|\Phi|
        \ \le\
  \begin{cases}
    g_\infty q^{-(K+E+L+\sum_i J_i)/2}&\text{on a ray},\\
    g_n q^{-(G+\sum_i J_i)/2}&\text{on a slice}.
  \end{cases}                                                          \tag{18}
$$
Here we used $|H_p|\le q^{-p}=q^{E-n}$.

For a ray set $N=K+E+L$, and for a slice set $N=n+K+L$. All indices describing the section, including $-p$ for a slice, are $O(1+N)$ by (12)–(15) and the cap in §4. Thus the number for each $N$ and all multiplicities are polynomially bounded in $1+N$. On their support $\sigma_{X^\circ}$ is bounded by a fixed polynomial in $(1+N)(1+\log q)$. Indeed use (4.2.8)–(4.2.9), (2.1.1) and (2.1.3) as in [G, (6.2.9)]. The matrix entries and inverses in the chosen representatives have size at most $q^{O(1+N)}$, since $v(y_i)\ge-J_i$ and $v(d/[c])\ge-\sum_i\kappa_i$. For $Y^\circ$ use this torus and unipotent representative in the quotient norm.

Consequently for $N\ge1$ the sum of the ratios times any fixed positive power of $\sigma_{X^\circ}$ is bounded by
$$
                    C\sum_{N\ge1} ((1+N)(1+\log q))^B q^{-N/80}
$$
by (17)–(18). It is finite and tends to zero as $q$ grows. The only section with $N=0$ is the zero-index ray, with coefficient one. It is precisely the unit section on the integral open orbit, where $\Xi=\sigma=1$. Indeed $g_i$ is integral invertible modulo the top unipotent, and all $t_i,c_i$ are units with $d$ integral. These coordinates give the integral orbit by (3.5.3) and compact reduction. No other term meets it since $T_i=\kappa_i=0$ for all $i$ forces $K=E=L=0$. This proves (3) and rapid decrease in the sense of [G, §4.3] at every good place.

Finally the same majorant gives absolute convergence after expansion inside the zeta integral. More explicitly the sum of the norms is locally finite and compact invariant and has the same bounds. The absolute convergence estimate in [G, Proposition 5.2] uses precisely these bounds on the absolute value. Alternatively, all the nonnegative majorizing summands in (6) can be extended with the same phase from the representatives, since the extension rule is common. This gives a smooth section whose norm is their sum. Use the proposition on this section. In a sufficiently deep common domain, for example near real $s=2t,\ s_i=t$ with $t$ large, the absolute Schur expansions also converge, by positivity of the polynomial coefficients after replacing all eigenvalues by their absolute values. Thus (9), (14) and (16) give (2) without any formal interchange. This proves Theorem 1.


## 6. Two consequences

**Proposition 2 (central compatibility).** With the second input written literally as $\pi_i^\vee$ in the Rankin factor at $C_i+1/2$ of [G, §7, display (8), v3], the universal integral-support assertion is impossible already for $(3,3,3)$.

Indeed twist just $\pi_i$ by $|\det|^{i\tau}$, $\tau$ real, and the auxiliary character by $|\cdot|^{-3i\tau}$. In the second version of (5.2.5) the support implies $|\det g_i|=1$ by [G, Lemma 3.8]. Hence the new factor from the two Whittaker functions is
$$
                     |\det p_1(h)_i|^{i\tau}|g_i'|^{-2i\tau}.
$$
By (5.2.1) this is the effect of simultaneously replacing $s,s_i$ by $s-i\tau,s_i-i\tau$ with the other two variables fixed. In fact $C_i$ decreases by $2i\tau$ while $A$ and the other $C_j$ do not change. The triple product and the degree-three standard factors obey this law. The Rankin factor with $\pi_i\times\pi_i^\vee$ is invariant under twisting the representation, whereas the shift rotates its variable $Z_i$ by $q^{2i\tau}$. It is a nonconstant reciprocal polynomial and cannot be invariant under all these rotations. Cancellation of the common factors in the convergence region proves the assertion. With $\pi_i\times\pi_i'$ the law is automatic. This also explains independently the interpretation in Theorem 1.

**Corollary 3 (a single incomplete Euler product).** Let $F$ now be a number field and $\pi_i$ arbitrary unitary cuspidal representations of $\mathrm{GL}_3(\mathbb A_F)$ with $\pi_i'=\omega_i^{-1}$. Take a sufficiently large finite set $S$ containing all exceptional places, including all Archimedean places. The theta integral (9.0.1) of [G] with $b_{\rm tri}$ at every place outside $S$ satisfies, for factorizable data normalized there,
$$
 Z(\varphi,\varphi',f,s,\underline s)
 = V\,L^S(s+1/2,\pi_1^\vee\otimes\pi_2^\vee\otimes\pi_3^\vee)
                     \prod_{v\in S} Z_v(W_v,W_v',f_v,s,\underline s)    \tag{19}
$$
in the cone (8.0.5) sufficiently far to the right. Here $V$ is the measure of $Z_{\mathrm{GL}_2}(F)\backslash Z_{\mathrm{GL}_2}(\mathbb A_F)^1$ in [G, Theorem 9.2], and at exceptional places we take Schwartz sections in the open orbit. The exceptional finite factors can all be chosen to be one. With finite sums of tensors the Archimedean factors can be taken entire and nonzero at any prescribed point in the cone.

Indeed the restricted tensor of the sections is defined since each good-place section is the unit on the integral open orbit. It satisfies (f1) and (f2) of [G, §8] by construction. For (f3), for each fixed exponent use (3) outside a finite set, the corresponding finite bounds at the remaining good places, and the open-orbit Schwartz bounds at $S$. These give the required ambient Schwartz majorant by multiplication. Hence [G, Theorem 9.2] applies without a Poisson hypothesis. Take the global Whittaker functionals factored as usual by multiplicity one, absorbing any global scalar in the choice of vectors. The absolute convergence there permits factorization, and (2) now gives (19). The last assertions follow by [G, Lemma 5.4] and multilinearity. In (19) replacing all three inputs by their contragredients gives the same assertion for the original degree-27 product.

The conditions at a place needed for (19) do not include stability under a conjectural Fourier operator. In particular no meromorphic continuation beyond the convergence cone follows here merely from the exact value of the good-place integrals.


## Reproducible arithmetic checks

The companion `TripleBasicCheck.py` checks 263 coefficients by independent evaluation of complete symmetric polynomials in 27 variables against Schur polynomials obtained using symmetric group characters and the sections' output partitions. The character calculation multiplies power sums by a Vandermonde determinant. The checks include $n\le10$ with no auxiliary powers, all six auxiliary degrees independently zero or one for $n\le3$, supplementary cap and rectangle tests, and exact finite additive Fourier sums. They supplement the proof.
