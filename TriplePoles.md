# Polar divisors of the local triple product integrals on the open orbit

26 December 2026

## 1. The assertion

Let $F$ be a local field of characteristic zero. We use Getz–Gu–Hsu–Leslie, [*Triple product L-functions and the fiber bundle method*, arXiv:2503.21648v3](https://arxiv.org/pdf/2503.21648v3), denoted [G]. In references with a decimal point the numbering is theirs unless another source is specified. Fix $r_i\ge3$, put $m_i=r_i-2$, $i=1,2,3$, and take irreducible unitary generic representations $\pi_i,\pi_i'$ of $\mathrm{GL}_{r_i}(F),\mathrm{GL}_{m_i}(F)$ with opposite central characters within each pair. Let $\psi$ be the fixed nontrivial additive character. Take smooth Whittaker data $W,W'$ with characters $\psi,\bar\psi$ respectively. Use the parameters
$$
 u=s+1/2,\qquad v_i=C_i+1/2,\qquad C_i=(s+s_i-s_j-s_k)/m_i
$$
for distinct $i,j,k$. This is an invertible affine change of four variables, with $s_i=s-\frac12\sum_j m_jC_j+\frac12 m_i C_i$. Define the local factor using local Langlands parameters, including monodromy,
$$
                 D(u,\underline v)=
 L(u,\pi_1^\vee\otimes\pi_2^\vee\otimes\pi_3^\vee)
                       \prod_{i=1}^3 L(v_i,\pi_i\times\pi_i').
$$

**Theorem.** For every open-orbit Schwartz section $f\in\mathcal S(X^\circ(F),\mathcal H)$, the integral (5.2.4) has meromorphic continuation and
$$
                    Z(W,W',f,s,\underline s)/D(u,\underline v)            \tag{1}
$$
is entire. For nonarchimedean $F$ it is Laurent polynomial in $q^{-s/m_i},q^{-s_j/m_i}$ ($1\le i,j\le3$), where $q$ is the residue cardinality. For Archimedean $F$, take a tube over any compact real set. If a polynomial $p$ makes $pD$ holomorphic on a neighborhood of that tube, $pZ$ decreases faster than every inverse power of the imaginary variables on the tube, with continuous seminorm estimates in the data.

This proves the local pole and growth requirements of [G, (7A), (7nA)] for the full space on the open orbit, with the Rankin inputs of Corollary 10.6. In fact no standard factors $L(s_i+1/2,\pi_i^\vee)$ are needed. The statement for finite places gives divisibility, stronger than rationality in (7nA). It includes ramified input, complementary series and repeated roots. Theorem A in *Exact unramified sections for triple products in arbitrary ranks* supplies sections reaching the factor $D$ without extra standard factors at good places. A choice of Schwartz extension preserved by an appropriate Fourier operator, and a global Poisson formula on that extension, are not assumed here.

### Principle and inputs

There are two Rankin–Selberg calculations in transverse variables. With the common scalar fixed, the integrals in the three auxiliary groups have the expected pair denominators. With those groups fixed, the scalar sees a **pointwise product** of three rank-one Rankin–Selberg kernels. Their Mellin pole lists combine by adding exponents and adding logarithmic degrees. A local parameter calculation embeds the resulting list with multiplicities in the tensor product. The two calculations are compatible because preliminary continuation has only coordinate hyperplanes as poles. We establish this preliminary statement with estimates, so passing from slices to the whole integral does not require a separate uniformity conjecture for ratios of local factors.

We use the ordinary unequal-rank Rankin–Selberg theorem. If $a>b$, the integral
$$
 \int_{N_b\backslash\mathrm{GL}_b}
       W_a(\operatorname{diag}(t,I_{a-b})) W_b'(t)
                   |\det t|^{z-(a-b)/2}\,dt
$$
is a holomorphic multiple of $L(z,\pi_a\times\pi_b')$, with Laurent-polynomial quotient at finite places. Here $N_b$ is upper unitriangular. At finite places this is Jacquet–Piatetski-Shapiro–Shalika, *Rankin–Selberg convolutions*, Amer. J. Math. 105 (1983), with local Langlands compatibility. At infinity use H. Jacquet, [*Archimedean Rankin-Selberg integrals*](https://www.math.columbia.edu/~hj/PerfectRankinSelberg.pdf), (2.5) with $j=0$, Theorem 2.1(ii). We also use the usual contragredient Whittaker realization $\widetilde W(g)=W(w_a\,{}^t g^{-1})$ with $w_a$ the long permutation matrix. These inputs apply to smooth vectors. Other representation-theoretic ingredients are finite length of nonarchimedean Jacquet modules and the Harish–Chandra isomorphism at infinity.


## 2. A scalar and three group variables

We first specify the test functions that occur after disintegration. Write $e_m$ for the last coordinate column. For a product $g=(g_i)$ in the three large groups, $t_i\in N_{m_i}\backslash\mathrm{GL}_{m_i}$ and $x\in F^\times$ put
$$
   B_i(t_i,x;g_i)=|x|^{(1-r_i)/2}
      W_i\left(\operatorname{diag}(t_i,1,x^{-1})g_i\right),
           \qquad M_i={}^t t_i e_{m_i}.
$$
The absolute value is the local module, in particular $|x|=x\bar x$ over $\mathbb C$. In the integrals, $B_i$ is paired with $W_i'(t_i)$ for descent. Up to a constant depending on measures, the formula to be studied is
$$
 \int |\lambda|^u\ \widehat\Phi(g,M,c,\lambda,k)
      \prod_i\left(
         |c_i|^{s_i+1/2}\,
         B_i(t_i,\lambda c_i;g_i) W_i'(t_i)
             |\det t_i|^{v_i-1}\,dt_i\,d^\times c_i\,dg_i\right)
                     d^\times\lambda\,dk .                              \tag{2}
$$
Here $c_i,\lambda\in F^\times$, $k$ runs over a compact group, and $\Phi$ is Schwartz in
$$
      (g,M,c,d)\in\prod_i
       \big(\mathrm{GL}_{r_i}(F)\times(F^{m_i}-\{0\})\times F^\times\big)
                               \times F.
$$
It depends smoothly on $k$, and the hat is ordinary additive Fourier transformation in $d$. At finite places Schwartz on this space means smooth of compact support. At infinity use Nash Schwartz spaces, in particular rapid decrease also at the deleted boundary. All estimates below apply to general such tests, with no separation assumption between the three blocks.

We write the proof for tensors of Whittaker data. At finite places this suffices by linearity. At infinity the same continuous seminorm estimates extend to completed tensor products by the projective tensor topology of the smooth models. In particular one need not choose $K$-finite data.

**Derivation.** First write $f=I\Phi_0$ as in (5.2.9) with $\Phi_0$ Schwartz on $\mathrm{GL}_{\underline r}\times Y^\circ$. At finite places local sections of the top unipotent quotient and a compact partition give this assertion by inserting a test of integral one in the unipotent variables with the inverse character. At infinity there is even a global Nash choice of representatives. Subtract from each top row its orthogonal projection onto the two bottom rows, using the ordinary Euclidean or Hermitian inner product. This is invariant by the top unipotent, depends Nash smoothly on the quotient, and yields a product with the additive row coordinates. In that trivialization insert a fixed Schwartz function of integral one in the additive coordinates with the inverse phase of (5.2.9). All derivatives of that phase are bounded by polynomials in Nash norms. This is a continuous lift of open-orbit Schwartz sections, using the standard Schwartz trivializations of the affine character bundle.

Use (5.2.10), retaining the integral in $g$ before applying the convolution there. This gives full groups in $g$ and Whittaker arguments $\operatorname{diag}(g_i',p_1(h)_i)g_i$. The formula is linear for general $\Phi_0$ by the same unipotent integral. Apply the Iwasawa decomposition to $H^e$ and keep its compact factor $k$. The left compact matrices multiplying $g_i$ can be included in $g_i$ by translation, carrying their dependence to the test. Keep $g_i'$ as full quotient variables. The compact in their Iwasawa decomposition is therefore also retained. Exactly as in the passage to (6.2.2)–(6.2.4), with $[c]=c_1 c_2 c_3$, write the tensor as $(c_1,c_2,c_3,[c]y)$ before the compact action. In that calculation take $g_i'=\lambda_{\rm old}t_i$, $\lambda_{\rm old}=\lambda[c]$, $d=[c]y$. The remaining column is $M_i$ and the bottom diagonal becomes $(1,(\lambda c_i)^{-1})$ after central cancellation. The lower root phase is $\psi(\lambda d)$, up to the chosen Fourier sign, and is independent of $g$ to its right. Formula (6.2.3) gives $|\lambda|^s\prod_i |c_i|^{s_i}|\det t_i|^{C_i}$. The remaining moduli and the Jacobian give (2) as in (6.2.4), absorbing $\prod_i|[c]/c_i|^{-m_i/4}$ in $\Phi$ to remove the Plücker power used there. The multiplicative Haar measures in (2) are independent of the parameters. No spherical vector or unramified field has been used.

For the test-space assertion, the fiber coordinates before applying $k$ are the three matrices $(M_i,0)$ and the four displayed tensor entries. The open locus in this chart has $M_i\ne0$ and $c_i\ne0$ by (3.5.3) and Lemmas 3.6–3.7. It is the closed fiber in $Y^\circ$ over the three fixed row directions under (3.4.12). Restriction to that fiber preserves Schwartz functions. Equivalently the coordinate map to the open orbit with the compact factor retained is proper, since one undoes that compact action and recovers $M,c,d$ continuously on the closed fiber. At infinity these maps are Nash and the coordinate changes and their derivatives have polynomial growth in the open-orbit norms. One may use a compact orthogonal or unitary subgroup for Iwasawa decomposition. The fixed powers of nonzero coordinates are Schwartz multipliers on the punctured domains. For the Schwartz calculus here one can use Aizenbud–Gourevitch, [*Schwartz functions on Nash manifolds*](https://arxiv.org/abs/0704.2891), in particular restriction to closed Nash submanifolds and extension by zero from open subsets. This proves the claimed test-space bounds. The manipulations start in a common region of absolute convergence, also clear from the estimates below.


## 3. Preliminary continuation with coordinate divisors

Take Iwasawa coordinates $t_i=\operatorname{diag}(t_{i1},\ldots,t_{im_i}) k_i$ on the quotient. Use the last variable $z_i=t_{im_i}$ and ratios $y_{ij}=t_{ij}/t_{i,j+1}$ for $1\le j<m_i$. On the Archimedean side take positive diagonal entries, leaving compact parts to $k_i$. The column is now $z_i\,{}^t k_i e_{m_i}$. Hence the test is rapidly decreasing in $z_i$ and its inverse and is independent of the ratios. The only ends requiring continuation are
$$
                      \lambda\to0,\qquad y_{ij}\to0 .                  \tag{3}
$$
Indeed the first $m_i-1$ root ratios in each large Whittaker argument are $y_{ij}$ when its compact factor is put to the right, and its last root ratio is $\lambda c_i$. The remaining ratio is $z_i$. In the small Whittaker functions the ratios are $y_{ij}$. The variables other than (3), including $c_i,g_i$, are controlled by the Schwartz test, and $\widehat\Phi$ decreases rapidly for large $\lambda$. The variable powers in the ratios, before the Whittaker functions, are
$$
       |y_{ij}|^{j(v_i-1)-j(m_i-j)}
$$
by the quotient measure. The power in the common scalar is $|\lambda|^u$ outside the $B_i$. In particular the parameters of distinct ends do not mix $u$ with the $v_i$ or different $v_i$'s.

### 3.1. Finite places

Only finitely many translates of the Whittaker vectors on the right occur as the compact variables vary. All ratios have valuations bounded below on the support, by smoothness and the simple-root characters, and the same is true for $\lambda$. At large valuation in any of (3) the Whittaker product satisfies a constant-coefficient recurrence, uniformly in the other valuations. Here is the argument. In a single group the step increasing the $j$th valuation is multiplication by $a_j=\operatorname{diag}(\varpi I_j,I_{r-j})$. In the scalar direction take $\operatorname{diag}(I_{r-1},\varpi^{-1})$ instead. The step acts centrally on the Levi of the corresponding maximal parabolic. It is annihilated on the unnormalized Jacquet module by a nonzero polynomial by finite length and the central characters of the constituents. Applied to any fixed vector, that polynomial of the translation gives a finite sum of differences $(\pi(n)-1)v'$ from the upper radical. Their Whittaker values at the diagonal vanish once the relevant simple-root valuation is large, since only the $(j,j+1)$ component of this radical enters the character. The threshold is independent of the other ratios. It works uniformly for the finitely many vectors here and for $c_i$ in compact annuli.

Products of such sequences have uniform recurrences by tensoring the companion matrices. Fixed powers in the $B_i$ just rescale the steps, and $\widehat\Phi$ is constant in $\lambda$ near zero. The unit variables are handled by finite residue classes. Multiplying the series by the corresponding recurrence polynomials in $q^{-u}$ and $q^{-jv_i}$ and splitting off the finite initial ranges gives a Laurent polynomial, including the bounded valuations in the other variables. In particular only coordinate divisors occur. This argument also works with any subset of the variables left fixed, with the same recurrence polynomials. After clearing the denominators for the summed variables, bounds in the remaining small variables have at worst fixed power growth uniformly on compact parameter sets, by the same recurrences or the Whittaker gauges.

### 3.2. Archimedean estimates

Put $\epsilon_F=[F:\mathbb R]$, so $|x|=r^{\epsilon_F}$ for ordinary radius $r$ in $F$. In discussing radial derivatives below, write $b$ for one such radius, $D_b=b\partial_b$. We explain why the continuation has polynomial growth in vertical strips after clearing finitely many coordinate poles. This will also give uniform estimates for any subcollection of the variables.

First, for a fixed continuous Whittaker functional on the smooth representation, values at a diagonal $a$ have an estimate
$$
                           |W_v(a)|\le\|a\|^A p(v)                      \tag{4}
$$
with a continuous seminorm $p$, using an algebraic norm controlling entries and inverse entries. This follows from moderate growth. If $v$ is replaced by any fixed right derivative, the same exponent works with a new seminorm. If a right translate by $g$ is also present, the new seminorm is bounded by a power of $\|g\|$ times a continuous seminorm by moderate growth, which is sufficient since $g$ is a Schwartz variable. The estimate is rapidly decreasing at large simple-root ratios after allowing the initial fixed powers in (4). Indeed differentiating on the right by the simple-root vector inserts the ratio by the Whittaker character. For a complex root one can use the two real root vectors and the nondegenerate real additive pairing to estimate its modulus. Iterating for any number of roots gives arbitrary decay at the large ratios, without increasing the loss at small ones. These estimates apply also to right differentiated vectors. This proves absolute convergence far to the right, with seminorm control. In particular no decay at a ratio tending to infinity is sacrificed to obtain an improved bound at a different ratio tending to zero.

**A differential identity.** For a given variable in (3) let $H$ generate the corresponding radial step in the product of the relevant groups, ignoring scalar powers of the module for now. This is a central Lie algebra element of a product Levi. In each varying group use the parabolic of the appropriate simple root, taking the whole group for the others. Let $\mathfrak n$ be the sum of the complexified upper radicals and $\mathfrak g,\mathfrak l$ the complexified Lie algebras of the product and its Levi. Then $[H,X]=X$ for $X\in\mathfrak n$. There is a monic polynomial $P$ such that on the smooth representation
$$
                      P(H)v=\sum_\ell X_\ell D_\ell v,
                  \qquad X_\ell\in\mathfrak n,\quad D_\ell\in U(\mathfrak g).
                                                                         \tag{5}
$$
Here and below algebra elements act by the differentiated representation. To prove this, order the Poincaré–Birkhoff–Witt factors as $\mathfrak n,\mathfrak l,\bar{\mathfrak n}$. A central element equals its relative Harish–Chandra projection in $Z(U(\mathfrak l))$ modulo $\mathfrak n U(\mathfrak g)$, since a term with only negative radical degree cannot have $H$-weight zero. The Levi center is integral over this projected algebra by the Harish–Chandra isomorphism. In fact the polynomial invariants for the Levi Weyl group are integral over the invariants for the whole Weyl group, with the usual translation of the arguments for the two shifts by half sums of roots. The same applies to products and to a complex group considered as a real group. Use a monic relation for $H$, lift its coefficients to the full center, and use the infinitesimal character. This gives (5) in the enveloping algebra modulo the central character ideal. Thus it holds on all smooth vectors, with the indicated fixed continuous operators.

Iterating (5) with $P(H-1),\ldots,P(H-N+1)$ puts $N$ radical factors on the left of each term, by the commutation relation. Evaluating the resulting identity on the diagonal against the Whittaker functionals gives
$$
        \prod_{a=0}^{N-1}P(D_b-a)\,\mathcal W
                         = b^N\sum_\ell c_\ell\,\mathcal W_\ell,          \tag{6}
$$
where $\mathcal W$ is the product of Whittaker functions with fixed right translates, $\mathcal W_\ell$ the same expressions with right differentiated vectors. The $c_\ell$ are constants for a ratio variable, and in the scalar direction are functions bounded by a polynomial in the $c_i$ and smooth in the angular variable. Indeed the Whittaker evaluation of each radical factor uses only the simple root in that radical. For the scalar this is precisely $\lambda c_i$. The scalar powers in $B_i$ merely translate $D_b$ by constants. The same bounds hold after angular derivatives, since these are compact diagonal Lie derivatives and commute with the radial ones. The estimates for (6) follow from (4). In particular the initial power losses at all the small ratios and at $\lambda=0$ are independent of $N$.


**Regularization.** To continue any one of the Mellin integrals in a small ratio, integrate by parts using (6). On the left this multiplies by a polynomial in $v_i$ since the radial weight is a fixed affine function of $v_i$ with nonzero slope. On the right one gains $b^N$ and retains estimates of type (4) in all variables. The ratios are independent and no derivative lands on the test, so the procedure may be repeated successively for every ratio. In the scalar variable first Taylor expand the smooth function $\widehat\Phi$ in $\lambda$ at zero to any desired order with a fixed cutoff there. For each homogeneous term the same argument applies with a constant shift in the Mellin exponent. Derivatives of the cutoff have support in a compact annulus and the Taylor remainder already gains the desired power. Taylor estimates are continuous Schwartz estimates in the other variables. Integrate by parts initially in the cone of absolute convergence, where all boundary terms vanish. Large-variable bounds were established above.

Given any compact set of real parts, choose $N$ large enough in these operations. We obtain a nonzero product $Q$ of univariate polynomials in $u$ and $v_i$ such that $QZ$ is holomorphic in a neighborhood of the corresponding tube, with at most polynomial growth in the imaginary parameters, bounded by continuous seminorms in all data. Larger rectangles containing the initial domain give compatible continuations by uniqueness. The same reasoning gives the following useful uniform version. If only some ends are regularized and integrated, their coefficients on compact parameter sets, after the clearing factors, have at most fixed power growth at the other small ends and arbitrary decay at the large ratios. Fixed power losses in the other group or punctured coordinates are absorbed by Schwartz seminorms. In particular one may take Laurent coefficients in $u$ while all $\Re v_i$ are sufficiently large, or in a selected $v_i$ while the other parameters are sufficiently far to the right, under the remaining integrals. Use a small contour in the chosen variable avoiding the preliminary poles. This also follows from §3.1 by a finite recurrence calculation over a nonarchimedean field.

## 4. Sharp auxiliary denominators

Keep $g,c,\lambda,k$ fixed and consider just the integral in $t_i$, with the other groups also fixed. Dependence of the test on $t_i$ is through the last row $M_i$. It is a Schwartz function $\phi(M_i)$ on the punctured vector space and extends by zero to a Schwartz function on $F^{m_i}$. We can absorb this function into the large Whittaker vector. For $b\in F^{m_i}$, right multiplication immediately after $\operatorname{diag}(t_i,1,(\lambda c_i)^{-1})$ by the unipotent with column $b$ in rows $1,\ldots,m_i$ of column $m_i+1$ gives the factor $\psi(M_i^t b)$. Hence Fourier inversion realizes the cutoff by integrating the translates against the inverse Fourier transform of $\phi$. This operation gives a smooth vector by compact support at finite places and by moderate growth of every seminorm at infinity. The scalar matrix in the last coordinate commutes with these translations and can also be incorporated in that vector.

The result is an ordinary rank $r_i$ by $m_i$ Rankin–Selberg integral, since $v_i-1=v_i-(r_i-m_i)/2$. Thus the pole order at each $v_i$ is bounded by that in $L(v_i,\pi_i\times\pi_i')$. By the uniform assertion of §3 we may first integrate these Laurent coefficients with the other real parts sufficiently large. All forbidden coefficients vanish. Meromorphic uniqueness in the remaining parameters propagates the bound along every such divisor. The weights $|c_i|^{s_i+1/2}$ are entire in all parameters and do not change this argument.

## 5. The common scalar

Fix all the other variables in (2). For any one of the three blocks the kernel $B_i(t_i,x;g_i)$ as a function of $x$ has the form
$$
                  |x|^{(1-r_i)/2}\,
                       \widetilde W_i(\operatorname{diag}(x,I_{r_i-1})h)
                                                                         \tag{7}
$$
for a fixed right translate $h$. Indeed $w_{r_i}\operatorname{diag}(x^{-1},I)=\operatorname{diag}(I,x^{-1})w_{r_i}$, so one chooses $w_{r_i}h^{-t}=\operatorname{diag}(t_i,I_2)g_i$. Thus for each unit character $\chi$, extended trivially on the positive radial part or a chosen uniformizer, the Mellin transform against $\chi^{-1}(x)|x|^z$ has no poles beyond
$$
                            L(z,\pi_i^\vee\otimes\chi^{-1}),             \tag{8}
$$
with pole orders included. This follows by ordinary rank $r_i$ by one Rankin–Selberg, with precisely the power in (7). Large $x$ gives an entire part by the Whittaker estimates. Replacing $x$ by $c_i\lambda$ with $c_i\ne0$ does not change the possible exponents or maximal logarithmic degrees in the corresponding mode of $\lambda$.

We make explicit the use of local expansions to pass to the product. At a finite place, after projecting to a unit character, §3.1 or one-variable rationality expands the sequence for large $a=v(x)$ in a finite sum $P(a)\gamma^a$. A pole of order $b$ of the generating function at $q^{-z}=\gamma^{-1}$ permits $\deg P\le b-1$. Only finitely many unit characters occur for fixed data by smoothness and (7). At infinity, writing $x=r\omega$, the kernel has, modulo $O(r^{A})$ for any prescribed $A$ (increasing the internal cutoff if necessary), an expansion at zero
$$
                       \sum_{\rho,j} r^\rho(\log r)^j b_{\rho j}(\omega)
                                                                         \tag{9}
$$
with finitely many exponents and smooth coefficients. Indeed (6) for just this one block, with a smooth cutoff at zero, gives meromorphic continuation of its radial Mellin transform with finitely many poles in each bounded real strip and bounds uniform with all angular derivatives. The bounds become rapid on vertical lines away from the poles by first applying arbitrary powers of $D_r$ to the cut-off kernel. Such derivatives away from the cutoff terms just replace the input by differentiated vectors, with the same polynomials (6). Mellin inversion and a contour shift therefore give (9), uniformly on the angular group. Equivalently one can solve the constant-coefficient equation (6) in $\log r$.

For the mode $\chi$ of $b_{\rho j}$, a nonzero coefficient requires a pole of order at least $j+1$ at $z=-\rho/\epsilon_F$ in (8), by uniqueness of Laurent coefficients. Over $\mathbb C$ only finitely many angular modes occur at any one exponent by the gamma factors below. Thus the displayed terms in (9) involve only finite Fourier sums. In multiplying three such expansions the remainders are harmless to any specified order by taking $A$ sufficiently large relative to the fixed initial power losses. The smooth remaining dependence $\widehat\Phi$ on $\lambda$ can be Taylor expanded to the same accuracy. At finite places this last factor is constant near zero.


### 5.1. Nonarchimedean parameters

Write each Frobenius-semisimple parameter of $\pi_i^\vee$ as a sum of blocks $\rho\otimes\mathrm{Sp}_a$ in Weil–Deligne notation, allowing norm shifts in $\rho$. A block contributes to (8) only if $\rho$ is one dimensional with that unit character. Indeed inertia invariants after twisting form a Weil-stable subspace of the irreducible $\rho$, and an irreducible unramified Weil representation has dimension one. The contributing line is the kernel of monodromy in the block. Its Frobenius eigenvalue is the $\gamma$ in the corresponding term above, since the unit twist is trivial on the uniformizer.

After unit integration a triple of terms contributes only if its three unit characters multiply to one. In that case the tensor product of the three contributing lines is inertia invariant in the kernel of the total monodromy, with eigenvalue $\gamma_1\gamma_2\gamma_3$. Thus the corresponding Euler denominator occurs in the local triple product. Moreover, if the individual factors occur with multiplicities $b_i$ at their specified unit characters and eigenvalues, these choices give at least $\prod b_i$ independent lines in distinct tensor summands. The order required for the product sequence is at most
$$
               1+\sum_i (b_i-1)\le\prod_i b_i .                         \tag{10}
$$
This proves the full pole bound even with nonzero monodromy and repeated roots. Distinct terms producing the same pole in a sum require only the maximum of their orders.

### 5.2. Complex parameters

Write the characters in the parameter of $\pi_i^\vee$ as $|x|^{a_i}\omega^{l_i}$, $l_i\in\mathbb Z$. For an angular mode $\chi_i(\omega)=\omega^{k_i}$ the contribution to (8) is $\Gamma_{\mathbb C}(z+a_i+|l_i-k_i|/2)$. Its allowed exponent in (9) is therefore
$$
                    2a_i+|l_i-k_i|+2n_i,\qquad n_i\in\mathbb Z_{\ge0}.
$$
For any fixed exponent this already proves the finiteness of angular modes used above. A Taylor monomial $\lambda^h\bar\lambda^l$ survives the angular integration only when $\sum k_i+h-l=0$. Then
$$
                 \sum_i |l_i-k_i|+h+l \ \ge\ |\sum_i l_i|
$$
and the two sides have the same parity. Hence the product exponent gives a pole allowed by
$\Gamma_{\mathbb C}(u+\sum a_i+|\sum l_i|/2)$ in the triple product. Every gamma factor has simple poles. Choosing among the contributing parameter characters for each of the three prescribed modes and exponents gives at least $\prod b_i$ gamma factors with that pole when the three individual pole orders in (8) are $b_i$. Apply (10) to the degrees of the logarithms in (9).

### 5.3. Real parameters

The one-dimensional constituents are $|x|^{a_i}\mathrm{sgn}^{l_i}$ with $l_i\in\{0,1\}$. Write $[\,\cdot\,]_2$ for the representative zero or one. In mode $\mathrm{sgn}^{k_i}$ the factor is $\Gamma_{\mathbb R}(z+a_i+[l_i-k_i]_2)$, so the exponents are
$$
                         a_i+[l_i-k_i]_2+2n_i.
$$
If all three are of this type, a Taylor monomial of degree $h$ requires $\sum k_i+h$ even. The total added integer has parity $\sum l_i$ and is at least $[\sum l_i]_2$, exactly as needed for the real gamma factor of the tensor.

An irreducible two-dimensional constituent is induced from $|z|_{\mathbb C}^{a_i}(z/\|z\|)^{p_i}$ with $p_i>0$, where $\|z\|$ is ordinary radius. It contributes $\Gamma_{\mathbb C}(z'+a_i+p_i/2)$ in Mellin variable $z'$ for either sign mode. Its exponents are $a_i+p_i/2+n_i$. If at least one chosen constituent is of this type, their tensor contains the two-dimensional induction with norm exponent $\sum a_i$ and positive angular index $\sum p_i$ (sum over the two-dimensional constituents only for the latter). Indeed restrict to $\mathbb C^\times$ and take the highest angular character and its conjugate, exchanged by the other coset of the real Weil group. Sign twists do not change this induction. Its complex gamma factor contains the proposed pole since all the remaining shifts including the Taylor degree are nonnegative integers. Again (10) handles multiplicities by choosing the three individual constituents in their direct sums.

This proves at every place that the scalar integral at fixed other variables has no poles beyond the triple factor of $D$. By §3 one can integrate its Laurent coefficients with all $\Re v_i$ sufficiently large, and then continue the result in the other parameters. This proves the bound along all scalar divisors.


## 6. Intersections, Laurent polynomials and vertical estimates

All possible poles from §3 are coordinate divisors in $(u,\underline v)$. Sections 4 and 5 bound the order at the generic point of each by its order in $D$. Since local $L$-factors have no zeros, division by $D$ removes all these poles, also at intersections. Explicitly, on a small polydisc the preliminary denominator is a product of powers of individual linear factors. After accounting for $D$, Taylor expansion in each variable gives divisibility of the holomorphic numerator by each remaining power, hence by their product. This proves entireness.

At finite places the bounded $c_i$ valuations in (2) and the affine transformation at the beginning of §1 show that all preliminary numerators are Laurent polynomials in the indicated fractional powers. Indeed $m_i C_i$ is an integral linear combination of the original variables and $s_i$ itself is among them. So are the recurrence denominators and the reciprocal local factors, with fixed scalar coefficients. Work on the complex torus for the common denominator of the exponents, equivalently the one generated by the variables stated in the theorem. The map from the four complex parameters by exponentiation is surjective onto that torus. Since the ratio is entire it has no divisorial poles there, hence belongs to its Laurent polynomial ring. This proves the finite assertion.

At infinity first observe that the estimates for $QZ$ in §3 can be taken rapid in the imaginary parameters. The clearing polynomial on any fixed enlarged rectangle can be chosen independently of the smooth vectors and the test. In (5) only the infinitesimal characters enter, and in (4) the power loss at the small variables can be fixed for the Whittaker functional independently of right derivatives. For any fixed number of derivatives in the $G(F)$-action, all differentiated sections are still Schwartz, and the same preliminary continuation applies with continuous seminorms. By (5.2.4), translating the section by $R_u(g,g',h)$ is equivalent to inverse right translation of the Whittaker vectors and multiplication by $\eta_{s,\underline s}(g',h)^{-1}$. Here $R_u$ denotes the unitary action of [G], with the subscript unrelated to the complex variable. Differentiate this identity. It bounds each parameter monomial times $QZ$ by a finite sum of the same expressions without the monomial and with differentiated data. The logarithmic derivatives of $\eta$ span all four parameter directions by (5.2.1)–(5.2.2). The three auxiliary determinants give the $C_i$, and a change in $\nu$ supplies the fourth direction. In the preliminary integration-by-parts argument the polynomial growth degree after clearing can be held fixed for these differentiated data. Indeed the same number of integrations at every end suffices and the derivatives are taken on the original data before regularization. This proves rapid decrease after clearing by $Q$.

Finally let $p$ be as in the theorem. In an enlarged real rectangle only finitely many pole hyperplanes of $D$ occur. If such a hyperplane meets the closed tube of interest, the polynomial $p$ must cancel it with its full order, by holomorphy near a point of the intersection and polynomial divisibility. The other hyperplanes have a positive real-part distance from the compact base. Thus $pZ$ is holomorphic on a uniformly thickened tube. To divide out the preliminary polynomial $Q$ in the estimates, take a complex line through each point in direction $(1,1,1,1)$ in $(u,\underline v)$, and choose a circle of radius between $\varepsilon$ and $2\varepsilon$ within the thickening. There are only finitely many roots to avoid on this line, counted with their multiplicities bounded by $\deg Q$. A radius can be chosen at a fixed positive distance from all their absolute values. On this circle $|Q|$ has a uniform positive lower bound because its leading coefficient on the line is constant. Apply Cauchy's formula to $pZ$ using the rapid estimates for $pQZ$. Bounded translations of the imaginary parameters preserve the rapid bounds. This proves the claimed estimates and the theorem.

## 7. Scope

For the nonarchimedean space formed from open-orbit sections and the translates of the spherical sections of *Exact unramified sections for triple products in arbitrary ranks*, the theorem and the compact projection argument there give Laurent-polynomial divisibility by the product in [G, Corollary 10.6]. For the translates with all three standard factors omitted one can use $D$ itself. At Archimedean places we have treated the open-orbit space, including all its smooth Schwartz sections. These assertions do not imply any functional equation for a transform preserving a larger space. In particular they do not, on their own, continue the global $L$-function outside the domain of the global unfolding.
