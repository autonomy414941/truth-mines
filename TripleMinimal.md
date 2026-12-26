# Which auxiliary Euler factors can be removed from the triple product integral?

26 December 2026

## 1. A sharp distinction between ranks three and four

Use [G] Getz–Gu–Hsu–Leslie, [*Triple product L-functions and the fiber bundle method*, arXiv:2503.21648v3](https://arxiv.org/pdf/2503.21648v3). We work in their unramified setting with the integral model of §3.8 and the measures of §4.1. Write $r_i=m_i+2\ge3$ for the three ranks and $K=G(\mathcal O)$. The Satake matrices of the two inputs in block $i$ are $\alpha_i,\beta_i$ of sizes $r_i,m_i$, with $\det\alpha_i\det\beta_i=1$. Use the spherical Whittaker vectors of value one at the identity. Set
$$
 X=q^{-s-1/2},\qquad Y_i=q^{-s_i-1/2},\qquad
 C_i=(s+s_i-s_j-s_k)/m_i,\qquad Z_i=q^{-C_i-1/2}.
$$
The four independent variables are $X,Y_1,Y_2,Y_3$, with fractional powers interpreted using the parameters. In particular
$$
                Z_i^{m_i}=q^{-m_i/2}X Y_i/(Y_jY_k).
$$
Define the Euler factors
$$
  \mathcal T=\det(1-X\alpha_1^{-1}\otimes\alpha_2^{-1}\otimes\alpha_3^{-1})^{-1},
 \quad
  \mathcal R_i=\det(1-Z_i\alpha_i\otimes\beta_i)^{-1},
 \quad
  \mathcal S_i=\det(1-Y_i\alpha_i^{-1})^{-1}.
$$
The convention for the auxiliary input is that in [G, Theorem 6.2 and Corollary 10.6].

**Theorem 1.** For subsets $I,J$ of $\{1,2,3\}$ there exists a representation-independent, smooth $K$-invariant section on the open orbit, supported in $X(\mathcal O)$ and $\Xi$-rapidly decreasing, realizing
$$
                   \mathcal T\prod_{i\in I}\mathcal S_i
                                     \prod_{i\in J}\mathcal R_i           \tag{1}
$$
for all unitary generic unramified inputs by (5.2.4) **if and only if**
$$
                           J\supseteq\{i:r_i\ge4\}.
$$
The sections on the existence side satisfy also the uniform bound of [G, (4)]. Thus among the allowed triples the single tensor-product factor alone is possible precisely for $(3,3,3)$.

The new necessity argument is independent of the construction. It applies even if the section is complex valued with unrestricted signs and depends on the field.

**Theorem 2.** Let $b$ be as above with value one on the integral open orbit in its spherical trivialization. Suppose that for every tempered unramified input the quotient
$$
                P= Z(W,W',b,s,\underline s)\Big/
                         \left(\mathcal T\prod_i\mathcal R_i\mathcal S_i\right)
                                                                         \tag{2}
$$
is a Laurent polynomial in the spectral variables with the fractional powers above. No uniform degree bound is assumed. Then there is a single such Laurent polynomial with coefficients Laurent polynomial in the Satake roots subject to the three determinant relations. For $m_i\ge2$ none of the factors
$$
                   1-Z_i\alpha_{ia}\beta_{ib}
                              \quad(1\le a\le r_i,\ 1\le b\le m_i)       \tag{3}
$$
can cancel in this universal rational expression. In particular a missing $\mathcal R_i$ in (1) cannot be repaired by an input-dependent Laurent-polynomial multiplier, even of pointwise varying degree, if the section is normalized as in this theorem.

The distinction between mere rationality and the Laurent-polynomial condition matters. No assertion about completely unrestricted alternative denominators is made. The underlying identity below is a forced part of the spherical series for any such normalized section even without a continuation hypothesis.


## 2. The frequency calculation

We give details since using the four variables as though the seven powers $X,Y_i,Z_i$ were independent would give an incorrect argument.

On a sufficiently deep real torus of convergence take Fourier coefficients in the four imaginary variables, with a common period for the fractional exponents. We index a term by $X^x\prod_i Y_i^{y_i}$ and use $x,y_i$ for its frequencies. We check below that each coefficient is a finite Laurent polynomial in the Satake roots. Extract coefficients using the second form of (5.2.5) and the unramified changes of [G, proof of Theorem 6.2, pp. 47–48] leading to (6.2.4). Keep the large group variable modulo the top unipotent, since it need not be integral invertible. Absolute convergence by [G, Proposition 5.2] allows extraction by integration. A common deep torus works for tempered data by the spherical Whittaker formula and the uniform polynomial dimensions bounding characters on the compact torus.

More explicitly, suppress $i$ in a block. After compact reduction in the row directions, use the block Iwasawa representative
$$
      \operatorname{diag}(A,B),\qquad
       B=\begin{pmatrix}\varpi^a&z\varpi^b\\0&\varpi^b\end{pmatrix},
            \qquad R=a+b .
$$
The letter $b$ in an exponent here is a lower diagonal valuation. By integral support and Lemma 3.8,
$$
       a,b\ge0,\quad v(z)\ge-b,\quad
             v(\det A)=-R,\quad \varpi^R A\in\mathrm{Mat}_m(\mathcal O).  \tag{4}
$$
The last condition is the top-row Plücker test, which will be essential.

Write $t$ for the auxiliary variable after the central change on p. 47. We use $t$ modulo the upper unipotent. The tensor variables are $(c_1,c_2,c_3,d)$ before the compact, with $d=[c]y_{\rm old}$, and the column in the matrix part of $Y^\circ$ is $t^t e_m$ with $e_m$ the last coordinate column. Denote by $\lambda$ the common scalar after $\lambda_{\rm old}=\lambda[c]$. Thus the two Whittaker arguments are
$$
           \operatorname{diag}(t A,\varpi^a,(\lambda c_i)^{-1}\varpi^b)
                        \qquad\text{and}\qquad t,                       \tag{5}
$$
up to the last lower root phase, compact choices and the unipotent character. Indeed this is the diagonal in (6.2.4) multiplied on the right by the block representative, with the off-diagonal moved to the left. All central characters cancel as in that computation.

Put $p=v(\lambda)$, $\kappa_i=v(c_i)\ge0$. Let $\gamma_i$ be the auxiliary Iwasawa weight and $L_i=|\gamma_i|=v(\det t_i)$. This is a partition since the Whittaker function requires dominance and the last row of $t_i$ is integral by the support of the section. Formula (6.2.3) now gives the spectral powers, up to constants independent of the parameters,
$$
                 X^p\prod_i Y_i^{\kappa_i} Z_i^{L_i}.
$$
Consequently, putting $D_i=m_i(x+y_i)/2$,
$$
     x=p+\sum_i L_i/m_i,\qquad x+y_i=p+\kappa_i+2L_i/m_i,\qquad
                      x+\sum_i y_i=p+\sum_i\kappa_i.                   \tag{6}
$$
Dominance of (5) in the large group gives
$$
       L_i\ge(m_i+1)a_i+b_i,\qquad
                   p+\kappa_i\ge b_i-a_i .
$$
Indeed the sum of the top $m_i$ Iwasawa valuations is $L_i-a_i-b_i$ and each is at least $a_i$. In particular
$$
            D_i=L_i+\tfrac{m_i}2(p+\kappa_i)
                                \ge \tfrac{m_i+2}2 R_i.                 \tag{7}
$$

These estimates prove the asserted finiteness. Each $R_i$ is bounded at fixed frequency, then so is $L_i$ by $L_i\le D_i+m_iR_i/2$, and (6) determines $p,\kappa_i$. The $A_i$ range over compact sets by (4) and the determinant constraint, as do the lower matrices and the $t_i$ modulo unipotents. The nonzero coordinates $c_i$ and last rows of $t_i$ have bounded valuations. Thus all remaining data are compact within the open charts. Only finitely many Iwasawa weights occur, and Casselman–Shalika gives the finite Laurent polynomials. Phases and section values are independent of the roots. The same argument at the zero frequency forces $R_i=L_i=p=\kappa_i=0$, $A_i,B_i$ integral invertible and each column primitive. This is the integral open orbit, with unit mass for the unit section as in [G, (6.2.4)]. Hence any section realizing (1) is automatically normalized as in Theorem 2.


## 3. An extremal part that cannot be changed

For each $m_i\ge2$ distinguish one auxiliary root, say $\beta_{i1}$. Give a Satake monomial with auxiliary exponents $w_1,\ldots,w_m$ the linear weight
$$
                 B_i=w_1-\frac{w_2+\cdots+w_m}{m-1}
$$
in that block, zero on the large roots. For $m_i=1$ take $B_i=0$. These are well-defined on the torus with $\det\alpha_i\det\beta_i=1$ since a common shift has weight zero. Give each term, including its spectral frequency, the single additive weight
$$
                    \mathfrak w=x+\sum_i y_i+2\sum_i(D_i-B_i).           \tag{8}
$$

**Key bound.** For $m\ge2$ every monomial from (5) satisfies
$$
                   B\le L-ma,\qquad D-B\ge mR/2.                       \tag{9}
$$
To prove it, write $t$ modulo its unipotent as $\operatorname{diag}(\varpi^{\gamma_j}) k$ and replace $A$ by $kA$, which preserves (4). For the top $m$-by-$m$ block $t A$ in (5), all Iwasawa valuations are at least $a$. Thus every maximal minor of its **last $m-1$ rows** has valuation at least $(m-1)a$. Indeed their wedge is the wedge of the last $m-1$ rows of the compact times the product of those diagonal entries, by upper triangularity. This step imposes no bound on upper unipotent entries.

Some maximal minor of the last $m-1$ rows of $kA$ has valuation at most zero. Otherwise expansion in the first row, whose entries have valuation at least $-R$, contradicts $v(\det A)=-R$. The preceding two observations give
$$
                       \gamma_2+\cdots+\gamma_m\ge(m-1)a.
$$
The auxiliary character is $s_\gamma(\beta)$, in which the distinguished exponent satisfies $w_1\le\gamma_1$ by the column condition on semistandard tableaux. Also $\sum_j w_j=L$. Therefore
$$
           B=\frac{m w_1-L}{m-1}\le L-ma .
$$
Use (6) and $p+\kappa\ge b-a$ to finish (9).

**Zero weight.** It follows from (7), (9) that $2(D_i-B_i)\ge2R_i$ in every block, also for $m_i=1$. If $p<0$, we have
$$
       p+\sum_i\kappa_i\ge -2p+\sum_i(b_i-a_i)
                              \ge-2p-\sum_i R_i ,
$$
so $\mathfrak w>0$. If $p\ge0$, every term on the right in (8) is nonnegative after replacing $x+\sum y_i$ by $p+\sum\kappa_i$. Equality is possible only if $p=0$, all $\kappa_i=R_i=0$ and $D_i=B_i$ for every $i$. In rank one on the auxiliary side this requires $L_i=0$. In all other blocks $B_i=L_i$ implies $w_1=L_i$, so $\gamma_i=(L_i,0,\ldots,0)$ and the selected monomial in $s_{\gamma_i}$ is $\beta_{i1}^{L_i}$ with coefficient one.

Thus every term of weight zero has primitive columns $M_i$, integral invertible large matrix representatives by (4), unit $c_i$ and integral $d$. There is no freedom left in the section. In (6.2.4) for these values the last two entries of each large Whittaker diagonal are units. The cross modulus from its top block equals $|\det t_i|$, and the two top and auxiliary Whittaker moduli cancel the quotient density $\delta_{B_{m_i}}^{-1}$. The remaining determinant power is $|\det t_i|^{C_i+1/2}=Z_i^{L_i}$. In particular the large character is $h_{L_i}(\alpha_i)$, with $h_l$ the complete symmetric function. All other factors have unit mass. For **any** normalized section the exact weight-zero part is consequently
$$
  \boxed{\quad
       [Z]_{\mathfrak w=0}
          =\prod_{i:\,m_i\ge2}
             \sum_{l\ge0}Z_i^l\beta_{i1}^l h_l(\alpha_i)
          =\prod_{i:\,m_i\ge2}\prod_{a=1}^{r_i}
                       (1-Z_i\alpha_{ia}\beta_{i1})^{-1}.\quad}          \tag{10}
$$
The equality is coefficientwise. In particular it asserts nonvanishing at every degree along these selected terms. All the other terms have strictly positive weight. The choice of the distinguished root was arbitrary separately in each block.


## 4. Denominators

Multiply the integral series by the inverse of the denominator in (2), a finite product of linear polynomials. The individual monomials coming with $X$ or $Y_i$ have strictly positive weight. For $Z_i\alpha_{ia}\beta_{ib}$ the frequency gives $x+\sum y_i=0$, $D_i=1$ and all other $D_j=0$. Hence its weight is zero exactly when $m_i\ge2$ and $b=1$ in the chosen ordering. Formula (10) proves that the quotient series has no negative weights and
$$
                             [P]_{\mathfrak w=0}=1 .                     \tag{11}
$$
This computation uses only multiplication by a finite polynomial, so there is no issue of rearranging an infinite series by a potentially nondiscrete frequency order.

By §2 all the frequency coefficients of this quotient are finite Laurent polynomials on the Satake torus. On its compact unitary subtorus they vanish outside a finite set of frequencies for each choice of parameters by the hypothesis of Theorem 2. Exhaust the countable frequency lattice by finite boxes. For each box, vanishing of every coefficient outside it is a closed condition, and the resulting closed sets cover the compact torus. By Baire one such condition holds on a nonempty relatively open set. A Laurent polynomial vanishing there vanishes identically, by ordinary Fourier uniqueness or analytic continuation in each circle variable. All points of this torus are allowed since normalized induction of spherical unitary characters for the general linear group is irreducible generic. We obtain a uniform finite box. This proves the single Laurent-polynomial assertion. The same conclusion follows if the hypothesis is made just on a nonempty open part of the compact torus.

The universal Laurent ring with the determinant relations is an integral domain, indeed a Laurent polynomial ring by elimination of one root in each block. Each binomial (3) with $b=1$ and $m_i\ge2$ is a nonunit homogeneous element of weight zero. It cannot divide $P$, since (11) would then make its product with the weight-zero part of the complementary polynomial equal to 1. We may also see that each binomial is prime by eliminating a different auxiliary root, so that the distinguished one occurs in this binomial to degree one and is a free Laurent variable. Reordering proves Theorem 2 for every root. Applied to (1) this proves the necessary direction of Theorem 1, and the same argument works with the Laurent-polynomial corrections described after (3).

## 5. Existence for every allowed pattern

For clarity we explain the small change to the construction of *Exact unramified sections for triple products in arbitrary ranks* (the companion manuscript, equations referred to below by their local numbers). In that construction the $Y_i$-degrees $k_i$ are set to zero outside $I$. Keep precisely the same rule in every block of $J$. The only remaining blocks have $m_i=1$. In each such block do the following independently.

* In §5 of the companion, use the identity as the inversion rule. Thus $\mu=0$, $d=0$, $\lambda'=\lambda^0$ and $h'=h$. There is no auxiliary history.
* In kernel (7) there require $v(M)=e$ in place of $v(M)\ge e$. The auxiliary $A_2$ now ranges over units. All support bounds and the stabilizer calculation are unchanged. This equality is invariant under the compact action and removes summands from the absolute majorant.
* In §4.2 there the one-dimensional variable $t_0$ consequently has valuation zero. Its character product is one after the central shift. There is no Cauchy summation in this block. In (15) the top character is just $\xi^{-|\tau|}$ from $H_\tau^*$, and the two bottom powers are $-u,-w$. The alternant is therefore the full $s_{(w,u,\tau)}(\alpha^{-1})$ without either a Rankin factor or a correction.

The three coupled cutoffs in §6 there use only $h'\ge h$, $u\le u^0$, $d+u+|\tau|=h'$ and the validity of the history after (18). These hold verbatim with the identity rule. All sums, including mixed ranks, satisfy precisely the absolute estimates in §7 there. This produces (1) with the asserted uniform bound and finishes the proof.

Thus the division into mandatory and optional factors comes from the affine integral support of the actual model. The conclusion leaves open what can be achieved using other integral representations, nonintegral support or global continuation methods.
