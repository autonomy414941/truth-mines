# A universal lower logarithmic rate at negative CMC vacuum breakdown

Paper argument. The algebraic step below changes the time exponent in the continuation proof for closed negative constant-mean-curvature (CMC) slices. The quantitative statement concerns an evolving four-dimensional vacuum, and the current is used in its proof.

## Result and comparison

Let a smooth four-dimensional vacuum development have a smooth foliation by closed Cauchy surfaces $\Sigma_t$ of constant mean curvature $\operatorname{tr}k=t$ on $[t_0,t_*)$ with $t_*<0$, in the setting of Wang Theorem 1.1. Use shift zero by normal transport, lapse $n>0$, $T=n^{-1}\partial_t$ and $k=-\partial_t g/(2n)$. Put
$$
 H=|\nabla T|_G,\qquad G=\mathbf g+2T^\flat\otimes T^\flat,\qquad
 L(t)=\sup_{\Sigma_t} n H,\qquad Q(t)=1+\int_{t_0}^t L .
$$
Here $\mathbf g$ is the spacetime metric, $g$ the induced metric and $\nabla$ the spacetime connection. Let $P(t)$ be the supremum of the positive part of the largest eigenvalue of
$$
 \begin{pmatrix}D&-S\\ S&D\end{pmatrix},
 \quad D=n((\operatorname{tr}k)I-2k),\quad S v=\mathcal D n\times v
$$
in spatial orthonormal frames, $\mathcal D$ the slice connection. This is the positive part of the critical root in the convention of Burtscher–Grant–LeFloch. Changing the cross product sign does not change its value.

**Theorem.** There is a numerical $A<\infty$ such that on every proper subinterval, writing $W=\mathbf{Rm}$,
$$
 \|\nabla W(t)\|_{L^2(G)}+\|k(t)\|_\infty+\|\mathcal D n(t)\|_\infty
 \le C_{\rm data}\exp(A Q(t)). \tag{1}
$$
Constants with subscript data in this proof may also depend on the fixed interval and initial geometry but not on the time of evaluation. In particular actual finite-time breakdown of the smooth foliation implies
$$
 \liminf_{t\uparrow t_*}
 \frac{\int_{t_0}^t P(s)\,ds}{\log((t_*-t_0)/(t_*-t))}\ge c>0 \tag{2}
$$
for a numerical $c$. The proof never uses a uniform positive lower lapse as an input. The use of a **lower** logarithmic mean and the first time power matters. At the level of testing scalar profiles the continuation condition allows narrow peaks even with infinite weighted time square. This is not an assertion that a vacuum evolution with such unbounded peaks exists. Smooth continuation on compact slices itself bounds the critical root at the endpoint.

Compare the conjecture of [Burtscher–Grant–LeFloch, arXiv:1105.0168, §4.2](https://arxiv.org/abs/1105.0168), [Wang, arXiv:1004.2938, Theorem 1.1](https://arxiv.org/abs/1004.2938), and [Reiris, arXiv:1002.3302, equations (29)–(31)](https://arxiv.org/abs/1002.3302). Reiris retains a source norm in the first-order Bel–Robinson inequality and estimates curvature using additional geometric bounds. Here an algebraic correction removes the isolated curvature source in the divergence before the estimates. The substance of (1)–(2) is control through potentially unbounded accumulated deformation, in first time power, prior to the recovery of a uniform lapse bound. The finite-integral corollary alone is close to the existing observations of BGL and Wang. No general-gauge or generic cosmic censorship conclusion is asserted.

The fixed-trace comparison used below is $L\le 3P+C_{\rm data}$. Indeed the displayed real matrix represents the Hermitian $D+iS$ with each eigenvalue twice. The sum of the three eigenvalues is $nt$. Each is at most $P$, hence at least $nt-2P$. Both $D$ and $S$ have operator norm at most $2P+|nt|$ in the pointwise estimate. Thus $n|k|\le\sqrt3(P+|nt|)$ and $|\mathcal D n|\le2P+|nt|$. Use $nH=((n|k|)^2+|\mathcal D n|^2)^{1/2}$ and $n\le 3/t^2$ from the lapse equation.

## 1. A pointwise divergence identity

First replace the normal by **any** smooth future unit timelike field $U$, with $G,H$ defined from $U$. Set $Z=|W|_G$, $Y=|\nabla W|_G$. Let $J$ be the future Maxwell current of $\nabla W$ in its first curvature pair, summed in the other slots using $G^{-1}$ and with multiplier $U$. In particular $-\mathbf g(J,U)$ is a fixed positive multiple of $Y^2$. There is a real correction $K$, built algebraically from $U,\nabla U,W,\nabla W$ and the metric, such that
$$
 |K|_G\le C(Z^3+H Z Y),\qquad
 |\operatorname{div}(J+K)|\le C H(Y^2+Z^3+H Z Y). \tag{3}
$$
No second derivative of $U$ is placed on the right. The correction need not be causal.

For reference the polarized two-form stress is obtained from $S_{ab}(F)=F_{ac}F_b{}^c-\mathbf g_{ab}F_{cd}F^{cd}/4$ and the future current is $-S^a{}_b U^b$. For two forms $F,H_0$ the polarization is
$$
 S_{ab}(F,H_0)=\tfrac12(F_{ac}(H_0)_b{}^c+(H_0)_{ac}F_b{}^c)
 -\tfrac14\mathbf g_{ab}F_{cd}(H_0)^{cd}.
$$
Use this polarization when summing spectator indices. In the divergence of $J$, derivatives of observer slots of $J$ cost $C H Y^2$. Commuting the curl and divergence of $W$ once, their uncommuted values vanish by vacuum Bianchi, and the two sources for $\nabla W$ are algebraic quadratic terms in $W$. Thus all other terms are scalar contractions of
$$
 W\, W\,\nabla W \tag{4}
$$
using the metric, its inverse and $U$. We show for **each** such scalar $D_0$ that
$$
 D_0=\nabla_a V^a+O\big(H Y^2+H Z^3+H^2ZY\big),\qquad
 |V|_G\le C(Z^3+H ZY). \tag{5}
$$
The constants are fixed by the contraction in question. Subtracting these currents proves (3).

### 1a. Which contractions can occur?

We give the algebra using local two-spinors, with the standard conventions of Penrose–Rindler, *Spinors and Space-Time*, vol. 1, chapters 3–4. Only the elementary spinor description of the vacuum curvature and the invariant alternating forms are used. Overall nonzero normalization factors or the sign convention for the curvature can be retained in each contraction. Explicitly, complexify locally, identify a vector index with $AA'$, and use the alternating forms $\epsilon_{AB},\bar\epsilon_{A'B'}$ for index raising. With the appropriate signature convention the metric is their tensor product up to sign. The two curvature pieces have the form
$$
 W^+_{AA'BB'CC'DD'}=\Psi_{ABCD}\bar\epsilon_{A'B'}\bar\epsilon_{C'D'},
 \qquad W^-=\overline{W^+}.
$$
Here $\Psi$ is totally symmetric. These formulas follow also from the split of complex two-forms into $\operatorname{Sym}^2 S$ and $\operatorname{Sym}^2\bar S$, pair symmetry and the vanishing Ricci and scalar traces. The Bianchi equation is $\nabla^{AA'}\Psi_{ABCD}=0$, so
$$
 \chi_{ABCDE A'}=\nabla_{AA'}\Psi_{BCDE}
$$
is symmetric in **all five unprimed indices**. Indeed the skew part of any two of them is its alternating trace times the alternating form, and each such trace vanishes. The conjugate statement holds for $\nabla W^-$. The map $U^{AA'}$ identifies the two spin spaces, carrying their alternating forms into nonzero constant multiples of one another since $U$ is unit timelike. In an adapted frame all these operations have numerical bounds in the observer norm.

Expand (4) by chirality. The Hodge star on a curvature pair is parallel, so the chiral projections commute with $\nabla$. If the differentiated factor has the opposite chirality to **both** undifferentiated ones, move its derivative by the ordinary divergence product rule onto the other factors. This contributes a vector of size $O(Z^3)$ and errors of size $O(H Z^3)$. The remaining terms now each have an undifferentiated curvature of the same chirality as the differentiated one. This step uses the full derivative slot before reducing its symmetric spinor, so no differential operation on the symmetry constraint has been assumed. It remains to treat these latter terms.

Take the common chirality to be $+$, conjugating if needed. Use $U$ just for algebraic identification of the primed indices with unprimed ones. Every scalar contraction becomes a sum of complete alternating pairings of the following groups of slots:
$$
 \underbrace{5}_{\chi\ {\rm symmetric}},\qquad
 \underbrace{1}_{\chi\ {\rm derivative\ prime}},\qquad
 \underbrace{4}_{\Psi},\qquad
 \underbrace{4}_{\text{other curvature}} .
$$
Indeed the metric and volume contractions reduce to alternating tensors, and further $U$ links become alternating forms or identity maps, with any closed chains giving constants. This requires no assertion of linear independence of such pairings. No two indices within a symmetric group can pair in a nonzero term. At least **two** of the five indices of $\chi$ must pair directly with the four of $\Psi$. The two groups have nine indices in total and the complement has only five. At least four of the nine therefore pair within those two groups, necessarily across them.

### 1b. Converting the two pairs to a divergence

Here are details of the tensor conversion, including the derivative placement. By the just-proved symmetry put the selected two pairs on slots $A,B$ of $\Psi_{ABCD}$ and of $\chi^{AB}{}_{EFG E'}$. Use a remaining symmetric slot of $\chi$ as the covariant derivative index. This is legitimate **before** differentiating in (5), since the vacuum Bianchi equation on the first derivative gives exactly the symmetric tensor just described. The two paired slots become a spacetime two-form contraction. In local spinor notation,
$$
 W^+_{aa'bb'cc'dd'} U^{dd'}
   =\bar\epsilon_{a'b'}\Psi_{abcd}U^d{}_{c'},\qquad
 \nabla_{ee'} W^{+\,aa'bb'}{}_{ff'gg'}
   =\bar\epsilon^{a'b'}\bar\epsilon_{f'g'}\chi^{ab}{}_{efg e'}
$$
up to the index convention signs. Contracting the first two vector slots supplies the two specified alternating pairings times a nonzero numerical factor. On the first tensor use the invertible $U$ link to restore the remaining $d$ index. On the second strip off the primed alternating factor in the last pair by contraction with its inverse. All other slots can consequently be paired in precisely the original pattern. Replacing $W^+$ in the first tensor by the real $W$ changes nothing, since the opposite two-form chirality is orthogonal for the complex bilinear contraction. In particular, using ordinary vector indices again, the scalar has the form
$$
 (W_{ab c d}U^d) P^{ab c},\qquad
 P^{ab c}=(\nabla_e W^{+\,ab}{}_{fg})\,
                 \mathcal B^{c e f g}(U,W), \tag{6}
$$
where $\mathcal B$ is algebraic, linear in the remaining curvature (or its chiral projection), and contains **neither** of the two indices $a,b$ in the first curvature pair.

For an explicit check fix $\epsilon_{01}=1$ and the convention $\mathbf g_{AA'BB'}=-\epsilon_{AB}\bar\epsilon_{A'B'}$. Define $M^D{}_{C'}=\bar\epsilon_{C'D'} U^{DD'}$ and $N^{C'}{}_D=(M^{-1})^{C'}{}_D$. Since $\det M=-\mathbf g(U,U)/2=1/2$, we have $N=2\operatorname{adj}M$, linear in $U$. Let $\bar E^{A'B'}=\bar\epsilon^{A'D'}\bar\epsilon^{B'E'}\bar\epsilon_{D'E'}$ denote the raised alternating tensor, so $\bar E^{A'B'}\bar\epsilon_{A'B'}=2$. Write the target contraction as
$$
 \Psi_{ABCD}\,\chi^{AB}{}_{EFG E'}\,R^{CD\,EE'\,FG}.
$$
Here both $A,B$ on $\chi$ are raised by the inverse alternating tensor, and every residual pairing including the other curvature is in $R$. Take
$$
 \mathcal B^{CC'\, EE'\, FF'\, GG'}
  =\tfrac14 N^{C'}{}_D\,\bar E^{F'G'}\, R^{CD\,EE'\,FG}.
$$
Indeed in (6) the contraction on the raised first pair gives $\bar E^{A'B'}\bar\epsilon_{A'B'}=2$, the last primed pair gives another 2, and $MN$ is the identity. The two minus signs from raising two vector indices cancel. This writes down the coefficient without either Maxwell index, including when the remaining slots of $\chi$ pair with $U$ links in $R$. It gives an invariant expression since $M$ and its inverse are maps of the two spin spaces. The conjugate construction interchanges the two types of slot. Thus
$$
 |P|\le C ZY,\qquad
 |\nabla_a P^{ab c}|\le C(Z^3+Y^2+H ZY).
$$
In the second estimate the apparently second-order term differentiates the exposed Maxwell pair:
$$
 \nabla_a\nabla_e W^{+\,ab}{}_{fg}
   =[\nabla_a,\nabla_e] W^{+\,ab}{}_{fg}=O(Z^2).
$$
This uses the divergence-free equation for the chiral part, which follows from the parallel Hodge star and Bianchi. Differentiating $\mathcal B$ costs at most $C(Y+HZ)$. This is why merely factoring out some component of the curvature with a $U$ slot would not suffice.

Finally $W_{ab c d}U^d=\pm2\nabla_{[a}\nabla_{b]}U_c$. With $P$ skew in $a,b$ integrate this identity by the product rule:
$$
 (W_{ab c d}U^d)P^{ab c}
  =\pm2\nabla_a\big((\nabla_b U_c)P^{ab c}\big)
       \mp2(\nabla_b U_c)\nabla_a P^{ab c}.
$$
This is (5), including the term quadratic in $H$. All the spinor expressions with contracted spinor indices are invariant under the change of spin frame, including its central sign. Hence they define tensors without a choice of global spin frame. Take the real part after summation, and if necessary average the construction over the two orientations. Equivalently work on the orientation cover and descend by averaging. This proves (3).


## 2. Spatial bounds before recovering a lower lapse

Now use $U=T$ on the prescribed foliation. In estimates below $B(t)$ denotes an increasing bound of the form $C_{\rm data} e^{C Q(t)}$, allowed to increase by finitely many fixed powers and numerical exponent changes. In particular a factor $B$ multiplying the highest energy inside a Gronwall exponent is **not** permitted. We check that this convention works on the whole time interval, including when $Q$ grows arbitrarily fast.

Write $m=\operatorname{tr}k=t$, $V=|k|^2$ and $c_0=1$. The equation $(-\Delta_g+V)n=c_0$ gives $0<n\le3/t^2$ by the maximum principle since $V\ge t^2/3$. The spatial metric and inverse are comparable to their initial values with factors $e^{2Q}$. Indeed differentiate the norm of a fixed vector using $\partial_tg=-2nk$. Thus scalar inhomogeneous $H^1\to L^6$ and $W^{1,6}\to L^\infty$ constants cost at most $B$ by changing norms and volume in the inequalities of the fixed initial metric. Only fixed powers of these comparison factors occur. The volume is increasing and bounded on this interval since $\partial_t d\mu_g=-nt\,d\mu_g$.

The uncommuted Maxwell estimate gives $\|Z\|_2\le B$, and Codazzi and Gauss give
$$
 \|\mathcal D k\|_2+\|k\|_4+\|\mathrm{Ric}(g)\|_2\le B .
$$
For the latter use $\operatorname{div}k=0$ and $\mathcal D_i k_{jl}-\mathcal D_j k_{il}=\pm W_{ij l T}$. Integrating the cross term of the squared antisymmetric derivative by parts with Ricci commutation gives the integral of $|\mathcal D k|^2$ plus the algebraic curvature term, with right side bounded by $C\int Z^2$. In an eigenframe the curvature term is $\sum_{i<j}\sec_{ij}(\lambda_i-\lambda_j)^2$, with extrinsic part $|k|^4-m\sum_i\lambda_i^3$. Absorb the cubic by Young and use the bounded $\int m^4$, the magnetic curvature norm and the bound $C\|Z\|_2\|k\|_4^2$ for the ambient part.

On a single slice integration by parts gives
$$
 \|\mathcal D n\|_4^2\le C\|n\|_\infty\|\mathcal D^2 n\|_2.
$$
Indeed integrate $\operatorname{div}(n|\mathcal Dn|^2\mathcal D n)$ on the closed slice. Thus by Bochner
$$
 X^2=\|\mathcal D^2 n\|_2^2\le \|\Delta n\|_2^2+\|\mathrm{Ric}\|_2\|\mathcal D n\|_4^2
 \le B^2+B X .
$$
The volume bound and the $L^4$ estimate give $\|k\|_2\le B$. Testing the lapse equation by $n$ gives $\|\mathcal D n\|_2\le B$. Consequently $\|k\|_6+\|\mathcal D n\|_6\le B$.

We require $H$ itself in $L^6$, not just $nH$. To make this step explicit, let $q=\log n$, $w=|\mathcal D q|^2$. Then $\Delta q=V-c_0/n-w$. Integration gives $\|\mathcal D q\|_2\le B$ and $\int n^{-1}\le B$, since $\int(V-w-1/n)=0$. The Bochner formula is
$$
 \tfrac12\Delta w=|\mathcal D^2 q|^2+\mathcal D q\cdot\mathcal D V+
 (c_0/n)w-\mathcal D q\cdot\mathcal D w+\mathrm{Ric}(\mathcal D q,\mathcal D q).
$$
Multiply by $w^3$. The drift gives $\frac14\int w^4(V-c_0/n-w)$ and the Hessian square is at least $(7/24)(w+c_0/n)^2-(7/3)V^2$. Thus the $w^5$ coefficient is at least $1/24$ and all adverse $c_0/n$ terms are absorbed. With $u=\sqrt{w}$ this gives
$$
 \|\mathcal D(w^2)\|_2^2\le C\int (V^2 w^3+|\mathcal D V|w^{7/2}+|\mathrm{Ric}|w^4),
\qquad
 \|u\|_{24}^8\le B\big(\|u\|_{18}^6+\|u\|_{21}^7+\|u\|_{16}^8+\|u\|_8^8\big).
$$
Use $V\in L^3$, $\mathcal D V\in L^{3/2}$ and Sobolev on $w^2$. Interpolating each norm between 2 and 24 strictly lowers the top exponent on the right. This proves $\|H\|_6\le B$. All computations are on individual compact slices where the smooth lapse has a positive minimum. The resulting estimates are independent of this minimum.

## 3. Closing the energy in first time power

Let $y=\|Y\|_2$. The spatial scalar norm derivative yields
$$
 \|Z\|_6\le B(1+y),\qquad
 \|Z\|_3\le B(1+y)^{1/2}.
$$
Indeed $|\mathcal D Z|\le C(Y+H Z)$, and $\|H Z\|_2\le B\|Z\|_3$ is absorbed by interpolation with $\|Z\|_2$. Regularize the norm by $\sqrt{Z^2+\delta^2}-\delta$ if needed to apply scalar Sobolev. In particular
$$
 \int (Z^3+H ZY)\le B(1+y)^{3/2}. \tag{7}
$$
This strictly subquadratic estimate applies to the correction on each time slice. For the bulk error in (3), the lapse comes from spacetime volume. Extract one factor $nH$ in supremum and use (7) on what remains:
$$
 \int n|\operatorname{div}(J+K)|\le C L\left[y^2+B(1+y)^{3/2}\right]
                                      \le C L y^2+L B_1 .
$$
Here $B_1$ again has the allowed form, and the first coefficient is numerical. Neither $\dot n$ nor a time square of $L$ occurs. There are no spatial boundary terms because the slices are closed.

Integrating (3), then bounding the terminal correction by a small fraction of the principal flux plus $B_1$ using (7), gives
$$
 y(t)^2\le B_2(t)+ C\int_{t_0}^t L(s) y(s)^2\,ds ,
$$
since $\int L B_1\le Q(t)B_1(t)$. Gronwall yields $y\le B$. This is an estimate on **all** proper intervals with the same numerical exponent. The correction need not furnish a positive boundary density on any timelike or null lateral face.

For clarity, the last elliptic steps to (1) are as follows. For any covariant tensor $D$ with a designated one-form slot, integration by parts in that slot gives
$$
 \|\mathcal D D\|_2^2\le C\big(\|\operatorname{curl}D\|_2^2+
    \|\operatorname{div}D\|_2^2+\int|\mathrm{Rm}(g)|\,|D|^2\big).
$$
Indeed $\|\mathrm{Rm}(g)\|_2\le B$ by Gauss, and $\|D\|_4^2\le\|D\|_2^{1/2}\|D\|_6^{3/2}$, where $\|D\|_6\le B(\|\mathcal D D\|_2+\|D\|_2)$ by the scalar norm inequality. Thus the last term can be absorbed into half the left side plus $B\|D\|_2^2$ by Young. First take $D_{ajl}=\mathcal D_a k_{jl}$ with designated slot $j$. The curl and divergence follow by differentiating Codazzi and $\operatorname{div}k=0$, with leading term bounded in $L^2$ by $Cy\le B$ from differentiating the ambient curvature, and with projection and commutation errors bounded in $L^2$ by $C(\|k Z\|_2+\|\mathrm{Rm}(g) k\|_2)\le B$ by Gauss. Hence $\|\mathcal D^2k\|_2+\|k\|_\infty\le B$ by the $L^2$ bound on $\mathcal D k$, the div-curl inequality, Sobolev on $|\mathcal D k|$ and then $W^{1,6}$ embedding on $|k|$. Next take $D_{aj}=\mathcal D_a\mathcal D_j n$. The new terms are bounded by the $L^2$ norms of $\mathcal D(nV)$ and $\mathrm{Rm}(g)\mathcal D n$, bounded by the preceding estimates and $\|\mathrm{Rm}(g)\|_3\le B$ from Gauss. Thus $\|\mathcal D n\|_\infty\le B$. This proves (1).

## 4. A necessary logarithmic rate

If $Q$ were bounded at $t_*$ then (1) gives uniform bounds for $|k|$ and $|\mathcal D n|$. At a spatial minimum of $n$, $1=-\Delta n+Vn\le \|k\|_\infty^2\,\min n$, so the lapse has a uniform positive lower bound. Thus $|k|+|\mathcal D\log n|$ is uniformly bounded on a finite time interval. This gives condition (1.11) of Wang Theorem 1.1, which extends the spacetime together with the negative CMC foliation. We use this smooth continuation theorem directly, without inferring a smooth conclusion from a finite-regularity extension. Thus breakdown forces $Q\to\infty$.

By the upper lapse bound and (1), $Q'=L\le C_{\rm data}e^{A Q}$, with a numerical $A>0$. Integrating $-(e^{-A Q})'\le A C_{\rm data}$ from $t$ to $t_*$ gives $e^{-A Q(t)}\le A C_{\rm data}(t_*-t)$. The fixed-trace comparison $L\le C P+C_{\rm data}$ now proves (2). No passage from a subsequence of good times to a regular slice at the endpoint was assumed.

**Scope.** The spinor algebra is special to four-dimensional vacuum. The correction in (3) has indefinite sign on null boundaries, so simply running this proof on a shrinking cone is not justified. The logarithmic conclusion controls a prescribed closed negative CMC foliation. The use of the smooth continuation theorem on paper is not a formal verification of it.
