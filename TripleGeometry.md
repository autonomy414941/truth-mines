# A partial Fourier model and an obstruction to bounded propagation for triple products

26 December 2026

## 1. Question and answer

Getz–Gu–Hsu–Leslie [*Triple product L-functions and the fiber bundle method*, arXiv:2503.21648v3](https://arxiv.org/pdf/2503.21648v3), here [G], §11, propose combining transforms along two families of fibers. One difficulty is equivariance. Another is to retain an integral basic vector with the required spherical transform. We give an explicit equivariant Hilbert-space transform in a linear model and prove an obstruction to the second requirement for an entire class of transforms. This distinguishes a purely geometric failure from any failure of the conjectured global lift.

Use the nonarchimedean good-place setting of [G], with character $\psi$ of conductor $\mathcal O$, normalized valuation $v$, uniformizer $\varpi$ and residue cardinality $q$. Take any three ranks $r_i=m_i+2\ge3$. Use $G=\mathrm{GL}_{\underline r}\times\mathrm{GL}_{\underline m}\times H^e$, its maximal compact $K$, and the action $R_u$ on $L^2(X^\circ(F),\mathcal H)$ in (4.2.1). Write $\theta(g,g',h)=(g^{-t},(g')^{-t},h^\iota)$ as in desideratum (2). References with decimal points are to [G].

The row directions of the three matrices in $Y^\circ$ give a base $(\mathbb P^1)^3$. We use first the standard fiber, with the rows in the first coordinate direction, and normalize the action of its stabilizer to be unitary. After a partial Fourier transform the variables there are
$$
 \begin{split}
   &0\ne y_i\in V_i=F^{r_i},\qquad Q_i\in V_i^\vee,\quad
   P_i\in(\operatorname{ann}y_i)^{m_i},\\
   &\lambda\in F,\qquad c=(c_1,c_2,c_3)\in (F^\times)^3,\qquad
             t_i=Q_i(y_i).
 \end{split}                                                            \tag{1}
$$
In these coordinates the three upper unipotents act by characters with parameters $t_i-\lambda c_i$. We ignore null loci of zero scalar variables where needed.

Compose $\theta$ on the $H^e$-side with a fixed compact inner action so that the resulting involution $\theta_0$ preserves the upper Borel and the base point. Say that an operator acts **along the fibers** in this formulation if it is induced from a unitary intertwiner $T$ of the stabilizer action on the standard fiber with its $\theta_0$-twist. This is a specific class of operators, allowing arbitrary integral transforms within a fiber. Undoing the inner action recovers the original equivariance and does not change any compact-fixed vector.

**Theorem 1.** There is an explicit such equivariant unitary transform obtained by an ordinary Fourier transformation in the $P_i$, the exchange of $Q_i,y_i$ and the birational change
$$
           s_0=\lambda[c],\quad [c]=c_1 c_2 c_3,\qquad
           \lambda^*=\lambda s_0,\qquad c_i^*=c_i/s_0.                  \tag{2}
$$
For the $\theta_0$ convention its square is simultaneous reflection of the $P_i$. It fails the integral basic-vector requirement.

**Theorem 2.** Let $b$ be any $K$-fixed section supported in $X(\mathcal O)$, $\Xi$-rapidly decreasing, with the spherical identity of [G, Corollary 10.6] (also allowing any subset of the standard factors to be omitted). Suppose an operator as above fixes $b$. Let
$$
 d(c)=\min_i v(c_i),\quad
 E_n={\bf1}_{d(c)\ge n},\qquad
 P_{\mathcal B}={\bf1}_{(\lambda,t,c)\in\mathcal B}
$$
as multiplication operators in (1). For **every** bounded measurable subset
$\mathcal B\subset F^4\times(\mathcal O^\times)^3$ of positive additive measure, there is a constant $C_{\mathcal B,b}>0$ such that
$$
                     \|P_{\mathcal B}T E_n\|_{\rm op}
                                 \ge C_{\mathcal B,b} q^{-2n}             \tag{3}
$$
for all sufficiently large $n$.

In particular there cannot be a finite measurable upper bound on the incoming $d(c)$ at almost every outgoing $(\lambda,t,c)$ with unit $c_i$. This excludes any deterministic change of the scalar base followed by arbitrary unitary operations on the other variables, as well as finite correspondences and locally bounded ranges of incoming valuations in that base. It applies to (2). It does not exclude operators mixing the row directions or operators with unbounded propagation in the stated sense. Sections satisfying the hypotheses on $b$ are constructed in *Exact unramified sections for triple products in arbitrary ranks*. The proof here is independent of their construction.


## 2. The standard fiber as a unitary model

All vector measures are self-dual in standard coordinates. We write vectors as rows and evaluate a covector row on a vector row by pairing with its transpose. Suppress $i$ for individual blocks. By (3.4.12)–(3.5.3) on the standard fiber the matrix variables in $Y^\circ$ have the form $(M,0)$ with $M\in F^m-\{0\}$ a column. The tensor coordinate is $(c_1,c_2,c_3,d)$ in the basis $e_{156},-e_{246},e_{345},e_{456}$. The open condition is $[c]\ne0$. Write the rows of the large matrix as
$$
                   \begin{pmatrix} A\\ b_0\\ y\end{pmatrix},
             \qquad A\in V^m,\qquad b_0,y\in V .
$$
The top unipotent identifies $A$ modulo additions $z_1 b_0+z_2 y$ with $m$-columns $z_1,z_2$, with character $\psi(-M^t z_1)$ on section values. Use the simultaneous opposite convention for the Fourier signs if the character is reversed. The rows $b_0,y$ are independent on the open set.

### 2.1. The measure

In a local frame for the row directions use the fiber measure, up to an overall constant,
$$
       dd\,\prod_i dc_i\,dM_i\,d\dot A_i\,db_{0i}\,dy_i\
                   |\det g_i|^{-r_i}|[c]/c_i|^{-m_i/2}.                  \tag{4}
$$
Here $g_i$ is the matrix of rows above and $d\dot A$ is the quotient of additive measure by $dz_1\,dz_2$. The large matrix factor is immediate by quotienting Haar measure by the top unipotent.

For the $Y^\circ$ factor let $P_H$ be the upper Borel in $H^e$ stabilizing the row directions. For diagonal $h$ let $p_1(h)_i=\operatorname{diag}(a_i,b_i)$ and put $R_i=a_i/b_i$. Write $l$ for the common multiplier of the last tensor coefficient. The actions on $c_i,d$ are multiplication by $l R_i,l$ respectively and
$$
                              \nu(h)=l^2\prod_i R_i .
$$
Indeed on the cover in (3.1.4) write the entries of the diagonal in $H$ as $\tilde a_i,\tilde b_i$, with $\tilde a_i\tilde b_i=\nu$. Then $l=\prod_i\tilde b_i/\nu$ by (3.3.3), and the central factors of the cover leave the tensor unchanged. Upper unipotents of entries $u_i$ add $\sum_i c_i u_i$ to $d$. The action on $M_i$ of $(g_i',h)$ is $M_i\mapsto a_i^{-1}{}^t g_i' M_i$. The Jacobian on the base at the standard direction is $\prod_i |R_i|$ by (3.4.3). Together with $dd\prod dc_i$ this contributes $|\nu|^2$. Now $[c]/c_i$ scales by $\nu/R_i$, so (4) with the base Jacobian gives precisely $|\chi|$ of (4.1.1) in the $Y^\circ$ coordinates. This proves (4) by the transitive action of the stabilizer on that fiber. Transitivity follows from (3.5.3), together with the transitive column actions.

Equivalently the full unitary representation is normalized induction in the $H^e$ variable from the standard fiber with its unitary stabilizer action $\rho$, including the actions of the two products of general linear groups. Indeed after quotienting the base Jacobian, the positive square root of the remaining Jacobian normalizes the fiber action, as in (4.2.1). Disintegration along the base gives the compact picture of induction, since the compact of $H^e$ is transitive on the three projective lines. A vector fixed by the full maximal compact is represented there by its constant standard-fiber value. For an operator on that fiber intertwining the two stabilizer actions, the induced operator also changes the argument in the compact picture by $\theta_0$, which preserves the compact and the modulus of the Borel. This gives the full intertwining asserted in §1.

### 2.2. Linear Fourier coordinates

Multiply the section by the square root of the density
$\prod_i|\det g_i|^{-r_i}|[c]/c_i|^{-m_i/2}$
in (4), calling the result $f^\#$. For the additive integrations ignore singular matrices, a null set. For each $b_0,y$ perform Fourier transformation in the quotient top rows with kernel $\psi(\langle P,A\rangle)$, where
$$
                     P b_0^t=M,\qquad P y^t=0 .
$$
Here $\langle P,A\rangle$ is the sum of the row pairings. The first equality exactly cancels the line-bundle character. The dual of the quotient has been presented as an affine fiber. By Plancherel on that quotient and then integrating $dM$, the new variables are $P\in(\operatorname{ann}y)^m,b_0,y$, with measure $dP_y\,db_0\,dy$, where $dP_y$ is specified by the quotient
$$
                             dP=dP_y\,d(P y^t).
$$
In fact the full dual measure in $P$ decomposes by $P b_0^t$ and $P y^t$ and the dual measure of $d\dot A$, by ordinary duality of exact sequences of vector spaces. The omitted $M=0$ has measure zero. Now $b_0$ is a free vector modulo a null set. Transform all $b_{0i}$ to $Q_i$ and $d$ to $\lambda$ with the positive Fourier phase $\psi(\sum_i Q_i b_{0i}^t+\lambda d)$. This proves a unitary identification with (1), with measure
$$
                      d\lambda\,\prod_i dc_i\,dP_{i,y_i}\,dy_i\,dQ_i .     \tag{5}
$$
These descriptions by integrals can first be taken on compact test functions and then in $L^2$.

In the new coordinates the action is by pullback with the square root of the Jacobian, with a phase for the upper unipotents. More explicitly the diagonal and general linear entries act in the arguments by
$$
 \begin{split}
         P_i&\longmapsto{}^t g_i' P_i g_i^{-t},&
         Q_i&\longmapsto a_i Q_i g_i^{-t},&
         y_i&\longmapsto b_i^{-1}y_i g_i,\\
         \lambda&\longmapsto l^{-1}\lambda,&
         c_i&\longmapsto lR_i c_i .
 \end{split}                                                            \tag{6}
$$
In (6) the $g_i$ denote right translations. This follows by the Fourier changes of variables, with $M_i=P_i b_{0i}^t$. All the scalar factors in a linear change of variables are positive and are fixed by unitarity. An upper unipotent sends $b_{0i}$ to $b_{0i}-u_i y_i$ and $d$ to $d+\sum_i c_i u_i$ before the last Fourier transformation. Its multiplier is therefore
$$
                      \psi\Big(\sum_i u_i(t_i-\lambda c_i)\Big).          \tag{7}
$$


## 3. A unitary geometric operator

Take $w=\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)$ and $\xi=\operatorname{diag}(1,\beta)$ as in (3.4.3). Conjugate $h^\iota$ by the common $w\xi^{-1}$ in the three copies, a compact element of $H$ at the places under consideration. The resulting $\theta_0$ acts on the covering $H$ by $h_i\mapsto h_i/\nu$ and on its central extension factors by inversion. It fixes the upper unipotents and takes
$$
        (a_i,b_i,R_i,l,\nu)\longmapsto
                    (b_i^{-1},a_i^{-1},R_i,l/\nu,\nu^{-1}).
$$
It is an involution. In particular the row directions on the base are unchanged under the twist.

Ignore the null sets on which $t_i$ or $\lambda$ vanish. Exchange $y_i$ and $Q_i$ using transpose in fixed bases, change $\lambda,c$ by (2), and on the two fibers pair $\operatorname{ann}(y_i)$ with $\ker(Q_i)$ by ordinary duality. In row notation at the exchanged point $P_i^*$ consists of $m_i$ rows in $\ker Q_i$. Define
$$
 \begin{split}
        (T_0 F)(P,Q,y,\lambda,c)
              ={}&|s_0|^{-1}\prod_i|t_i|^{m_i/2}\\
               &\times\int F(P^*,y,Q,\lambda^*,c^*)\,
                   \psi\Big(\sum_i\langle P_i,P_i^*\rangle\Big)
                          \prod_i dP^*_{i,Q_i}.
 \end{split}                                                            \tag{8}
$$
The fiber pairings are perfect since $Q_i(y_i)\ne0$. For the normalization take $y$ to the last basis vector and $Q$ to $t$ times its dual. Then $dP_y$ is the standard measure on the first $r-1$ columns and $dP_Q^*$ is $|t|^{-m}$ times the ordinary dual measure. This relation is basis independent because inverse-transpose basis changes have reciprocal determinants in the two full matrix spaces and preserve the defining quotient pairings. Thus $|t|^{m/2}$ gives the unitary normalization in (8). The map (2) takes $s_0$ to $s_0^{-1}$ and preserves $\lambda c_i$. It is an involutive monomial map of the torus, hence preserves multiplicative Haar measure. In additive measures the Jacobian is $|s_0|^{-2}$, giving the remaining factor. The exchange of $y,Q$ is measure preserving. This proves unitarity, and ordinary Fourier inversion proves the assertion about the square.

The exchange intertwines (6) with its $\theta_0$-twist in $y,Q$. The pairing in (8) is invariant under the two opposite changes of basis on $P,P^*$. Also $s_0$ transforms by $\nu$ in (6), proving the required intertwining for $\lambda,c$. The positive normalizations agree by change of variables and unitarity. Both $t_i$ and $\lambda c_i$ are preserved by (8), so (7) also intertwines. This proves the equivariance of Theorem 1, after induction as in §2.1. The failure of basic-vector fixedness is proved next.


## 4. The value on the integral open orbit is forced

Assume the hypotheses on $b$ in Theorem 2. The spherical identity has constant term 1 as a Fourier series in the imaginary parts of the four parameters, sufficiently far to the right. Indeed if $X=q^{-s-1/2}$, $Y_i=q^{-s_i-1/2}$ and $Z_i=q^{-C_i-1/2}$, all degrees in their Euler expansions are nonnegative. The $s$-frequency of $X^n\prod Y_i^{k_i} Z_i^{d_i}$ has size $n+\sum d_i/m_i$, so zero frequency in all four variables requires every index zero. Frequencies are taken on a common period using a common denominator.

Extract that same term in the second formula of (5.2.5), using the unramified reduction of (6.2.2)–(6.2.4) but retaining the large matrix variable modulo the top unipotent. We include the details relevant to this extraction. In block $i$ write that matrix in block Iwasawa form with upper block $A$ and lower block
$$
                 B=\begin{pmatrix}\varpi^a&z\varpi^b\\0&\varpi^b\end{pmatrix}
$$
where in this calculation $b$ as an exponent refers to the lower diagonal valuation. The two bottom rows are integral and $\det A\det B$ is a unit by [G, Lemma 3.8], so $a,b\ge0$ and $v(\det A)=-a-b$. Let $t'$ denote the variable of the auxiliary group after the central change of (6.2.2), with $L_i=v(\det t_i')$. Write $\kappa_i=v(c_i)\ge0$, $p=v(\lambda)$ for the tensor and Fourier variables there. In particular the tensor is $(c,d)$ with $d=[c]y_{\rm old}$ and the original unipotent phase is $\psi(\lambda d)$. The variable powers by (6.2.3) are those of
$$
                           X^p\prod_i Y_i^{\kappa_i} Z_i^{L_i},
$$
up to factors independent of the spectral variables. This extraction is legitimate by absolute convergence for $\Xi$-rapidly decreasing sections, [G, Proposition 5.2]. At zero frequency we must have
$$
              p=-\sum_j L_j/m_j,\qquad
                         p+\kappa_i=-2L_i/m_i.                           \tag{9}
$$

The large Whittaker argument, up to the phase and the right compact, has top block $t_i'A$ and bottom diagonal $(\varpi^a,(\lambda c_i)^{-1}\varpi^b)$, as follows by retaining the right multiplication in (5.2.5). On its support all top Iwasawa valuations are at least $a$, and the bottom pair is dominant. Hence
$$
            L_i\ge(m_i+1)a+b,\qquad
                a-b\ge -p-\kappa_i=2L_i/m_i.
$$
These inequalities force $a=b=L_i=0$ in every block. Then $p=\kappa_i=0$. The auxiliary spherical Whittaker function requires dominance and the section requires an integral last row in $t_i'$, since the matrix in $Y^\circ$ is $({}^t t_i'e_{m_i},0)$. Thus all its diagonal valuations are zero and we may take $t_i'$ compact modulo its upper unipotent. Consequently the top Iwasawa valuations of $A$ are zero. In this last step one must also check possible unbounded top unipotents, which the Whittaker support alone does not control. By the Plücker test in Lemma 3.8, $\det(B) A$ is integral, hence $A\in K_m$. Likewise $B\in K_2$. The column $M_i$ is primitive, $c_i$ is a unit and $d$ is integral.

These are precisely the standard representatives on the integral open orbit. Its compact transitivity follows from §3.8 of [G] and (3.5.3). Its value in the spherical trivialization therefore multiplies the constant term for the naive integral section of (6.2.1), which equals the unit there. The latter constant is 1 by (6.2.4) (only unit variables remain, with measure one). This proves
$$
              b=1\quad\text{on the integral open orbit
                              in its spherical trivialization}.          \tag{10}
$$
In particular the obstruction below requires no independent normalization hypothesis. An initially non-compact-invariant fixed vector satisfying the universal spherical identity may also be averaged over $K$ since $\theta$ preserves $K$.


## 5. A necessary tail for every bounded scalar window

Let $B$ denote the image of the standard-fiber value of the section in (1). Restrict $y_i$ to primitive vectors and $c_i$ to units. All the following assertions about functions in the linear model are modulo null sets.

1. The vector $B$ is invariant under translation of $\lambda$ by $\mathcal O$ and of each $Q_i$ by the integral dual lattice. In fact the original section is supported on integral $d,b_{0i}$, and the first Fourier transformation does not change these support conditions.
2. On $\lambda\in\mathcal O$ its support requires $t_i\in\mathcal O$. This follows from (7) by the integral unipotents, since $c_i$ is integral.
3. On this locus the $L^2$ mass in $(\lambda,t)$ projects to **constant density** on $\mathcal O^4$, for almost every unit tuple $c$. More precisely, restricting the measure $|B|^2$ times (5) to the primitive $y_i$, unit $c_i$ and integral $\lambda$ and projecting onto $(\lambda,t,c)$ gives
$$
                    \mathbf1_{\mathcal O^4}(\lambda,t)
                         w(c)\,d\lambda\,dt\,dc,                        \tag{11}
$$
with $w(c)>0$ for almost every such $c$. To verify constancy, fix $y$ primitive. Each map from the integral dual lattice to $\mathcal O$ given by $Q_i\mapsto Q_i(y_i)$ is surjective. Translation invariance in item 1 and the support in item 2 give (11) by uniqueness of Haar measure, first for each such $y$ and then by integrating. For positivity, multiplication by $\mathbf1_{\mathcal O}(\lambda)$ before undoing the transforms corresponds to averaging the original function in $d$ by $\mathcal O$. This average does not vanish for any unit tuple $c$ on the positive-measure set of large integral invertible matrices, primitive $M_i$ and $d\in\mathcal O$ by (10). In particular $y_i$ are primitive there. The density changes in §2 are nonzero there and independent of $d$, and the remaining Fourier maps do not change $y,c$. This proves strict positivity by Plancherel.

Now put $\rho_n=\varpi^n$ and take the element $h_n$ in the common $H$ with each rank-two block $\operatorname{diag}(\rho_n,1)$. In (6) one has $l=\rho_n^{-1}$ and $R_i=\rho_n$. Thus on (1) the normalized action $\rho(h_n)$ is pullback by
$$
           (P,Q,y,\lambda,c)\longmapsto
                          (P,\rho_n Q,y,\rho_n\lambda,c)
$$
times $|\rho_n|^{(1+\sum r_i)/2}$. In contrast $\theta_0(h_n)$ has blocks $\operatorname{diag}(1,\rho_n^{-1})$, so scales the $c_i$ in the argument by $\rho_n^{-1}$. Since $B$ is supported on integral $c_i$, the input
$$
                          B_n=\rho(\theta_0(h_n))B
$$
is supported on $d(c)\ge n$ and has norm $\|B\|$. On the standard fiber $TB=B$ by compact fixedness and the induced action. Therefore
$$
                             TB_n=\rho(h_n)B .
$$
By unitarity of the normalized pullback, the squared norm of this output restricted to primitive $y$ and the window $\mathcal B$ equals the mass of $B$ with $(\lambda,t)$ replaced in the window by $(\rho_n\lambda,\rho_n t)$. For sufficiently large $n$ these coordinates are integral. By (11) this mass is
$$
                        q^{-4n}\int_{\mathcal B}w(c)\,d\lambda\,dt\,dc .
$$
It is strictly positive and proves (3).

In particular suppose there is a measurable function $N(\lambda,t,c)$ finite almost everywhere on the scalar base, such that every input supported in $d(c)\ge n$ has output vanishing wherever $N<n$. Some bounded positive-measure window with unit $c_i$ has $N$ bounded above, contradicting (3). The same conclusion holds with a finite exceptional union of deterministic incoming scalar choices, since one can take the maximum of the incoming depths. Formula (8) is of the forbidden kind by (2), as the incoming $d(c)$ is $d(c)-v(\lambda[c])$ off null sets. This proves both theorems.

The necessary feature is propagation from arbitrarily deep simultaneous tensor valuations even to windows where all of $c,\lambda,t$ are units. The argument uses no asymptotic expansion or sign assumption on the test section. A Fourier operator for the whole problem would need either such propagation in the scalar variables or a mechanism outside this class of fiber operators.
