# Curvature in a parallel frame

This is the passage from the smooth vacuum equations to [the estimate](Estimate.md). We distinguish the stationary field $T$ and the candidate generator $U=\partial_u$. At this stage $U$ is only known to be Killing to infinite order. Throughout the proof we work near a full compact cut and in the [normalized coordinates](Preparation.md).

## 1. A tensor with no invariant mode

Use the bundle $E=\mathbb R\oplus\mathbb R\oplus TM$ over the section $M$. Identify it with the spacetime tangent spaces at $(u,0,x)$ by $U,\partial_\rho$ and the cut inclusion. Transport this identification parallel to $\partial_\rho$ on the transverse geodesics. Call the images of a local coordinate frame $e_+, e_-, e_i$. In particular $e_-=\partial_\rho$. For $\rho\ne0$ use the rescaled identification $F$ with images
$$
 F_+=\rho^{-1}e_+,\qquad F_-=\rho e_-,\qquad F_i=e_i .
$$
Write $\mathcal R=F^*\mathrm{Rm}$, pulling back all four covariant slots, and $W=\partial_u\mathcal R$, differentiating on the fixed bundle. The fiber metric pulled back by $F$ is independent of $u,\rho$. Its only nonzero entries are $g_{+-}=\Gamma$, its transpose, and the cut metric in the spatial block. This fiber metric is used in the curvature equations. For inequalities use a fixed positive definite bundle metric as in the estimate.

All these constructions are natural under the isometries of $T$. In particular the cut indices transform by the differential of the flow of $S$, with the other two initial directions fixed as labeled directions. Thus on the bundle
$$
 (\partial_u+\mathcal L_S)\mathcal R=0,\qquad
 W=-\mathcal L_S\mathcal R,\qquad (\partial_u+\mathcal L_S)W=0 .
$$
It follows that $\Pi W=0$ exactly at every radius, where $\Pi$ averages over the closure torus on the cut. This is why we vary the entire parallel-frame curvature. A contraction using a moving metric need not preserve zero average.

## 2. Regular coefficients

On either side put $s=-\log|\rho|$ and use the differential operators
$$
 D=\partial_s=-\rho\partial_\rho,\qquad J=\rho^{-1}\partial_u,\qquad \partial_i .
$$
Write $\mathcal D$ for this list. Its only nontrivial commutator in each cut coordinate chart is $[D,J]=J$. The metric in this list of vector fields has smooth coefficients through zero, with determinant nonzero there. Its $u$ derivative is flat. All finite $\mathcal D$ derivatives of its coefficients stay bounded and have flat $u$ derivative, since applying $\partial_u$ gives a smooth function divisible by every power of $\rho$. The same holds for its inverse and its connection coefficients in this frame by the Koszul formula.

Let $M_A{}^a$ be the coefficients of $F_A$ in this list. They and their inverses are smooth in the original coordinates through zero and have flat $u$ derivative. Here are details concerning the negative powers. The unscaled parallel transport in the original coordinate frame is a regular smooth ODE with coefficients whose $u$ derivatives are flat, and with $u$-independent initial entries. Hence its $u$ variation is flat. Since $g(\partial_\rho,\cdot)=\Gamma\,du$ and $\partial_\rho$ is parallel on each geodesic, $e_+^u=1$ and $e_i^u=0$. The angular coefficients of $e_+$ and the radial coefficients of $e_i$ are $O(\rho)$. Also $e_+^\rho=O(\rho^2)$ because $\Gamma^\rho_{\rho u}|_0=0$ by the normalized metric. These are exactly the divisibilities needed for the change of frame. Invertibility through zero follows from the two nonsingular metric matrices. Thus the same boundedness and flatness statements hold for $M$, the connection coefficients $G_{AB}{}^C$ given by $\nabla_{F_A}F_B=G_{AB}{}^C F_C$ and $\mathcal R$, including every fixed number of $\mathcal D$ derivatives.

## 3. Transport and the tensor wave equation

We give the closed derivative count. A dot denotes $\partial_u$ at fixed $\rho,x$. In each of finitely many relatively compact cut charts, collect
$$
 Q=(\dot M,\dot G,\mathcal D\dot M,\mathcal D\dot G).
$$
These arrays may be estimated on each chart separately, with a subordinate partition depending only on the cut when summing the squared inequalities. All subsequent estimates can be taken at $u=0$.

Put $L=F_-=-D$ and assign the weights $\nu_+=-1$, $\nu_-=1$, $\nu_i=0$. By construction $\nabla_L F_A=\nu_A F_A$. Define $B_A{}^C=\nu_A\delta_A^C-G_{A-}{}^C$. Then
$$
 [L,F_A]=B_A{}^C F_C,\qquad
 L G_{AB}{}^C=(R(L,F_A)F_B)^C+
       (\nu_B-\nu_C)G_{AB}{}^C+B_A{}^E G_{EB}{}^C .
$$
The second identity uses $R(V,W)=[\nabla_V,\nabla_W]-\nabla_{[V,W]}$. The first controls $L M$ algebraically by $M,G$ and the fixed commutators of the differential list. Raising the last curvature index uses only the fixed fiber metric. Differentiate in $u$, then also by one member of $\mathcal D$, using the bounded commutators with $L$. This gives
$$
 |D Q|\le C\big(|Q|+|W|+|\mathcal D W|\big). \tag{1}
$$

In vacuum the rough wave operator on $\mathrm{Rm}$ is a sum of contractions of two curvatures. This follows by differentiating differential Bianchi, using contracted Bianchi and commuting derivatives. For a covariant tensor in the frame $F$, a first covariant derivative has components $F_A$ acting on the components plus connection actions on the slots. After taking a second derivative and tracing, its component operator has the scalar wave operator on each component, with corrections consisting of connection times first derivatives, and first derivatives of connection or products of two connections times undifferentiated components. Differentiate the resulting equation in $u$. In the leading term with differentiated scalar wave operator, derivatives of the coefficients involve only the dotted frame and its first derivatives or dotted connection. One can check this by writing the scalar operator as the fiber trace of $F_A F_B-G_{AB}{}^C F_C$. The undifferentiated background with up to two derivatives is bounded in the rescaled frame. Therefore, with $\Box_g$ acting componentwise in each chart,
$$
 |\Box_g W|\le C\big(|Q|+|W|+|\mathcal D W|\big). \tag{2}
$$
In particular no second derivatives of $Q$ occur. The chartwise quantities involving $W$ on the right of (1)–(2) are bounded by
$$
 C\big(|W|+|DW|+|\nabla W|+|HW|\big),
 \qquad H=\rho^{-1}\mathcal L_S/c,
$$
where $\nabla$ is now the fixed cut connection. Indeed $JW=-c HW$ exactly on the curvature bundle.

## 4. Matching the principal part

Use $\gamma_\rho=\gamma(\rho,0,x)$ and evaluate $f,b$ at $u=0$ as well. In the spacetime inverse, $g^{uu}=g^{ui}=0$,
$$
 g^{u\rho}=\Gamma^{-1},\quad
 g^{\rho\rho}=\rho^2(|b|_{\gamma_\rho}^2-f)/\Gamma^2,\quad
 g^{\rho i}=-\rho b^i/\Gamma,\quad g^{ij}=\gamma_\rho^{ij}.
$$
Define
$$
 d=(|b|_{\gamma_\rho}^2-f)/(c\Gamma),\qquad
 v=(b^{\sharp_{\gamma_\rho}}-K)/c,\qquad
 a^{ij}=\Gamma\gamma_\rho^{ij}/c .
$$
They satisfy the assumptions in [Estimate §1](Estimate.md) by the horizon identities and flatness of all $u$ derivatives, using stationarity to identify $\mathcal L_S$ on the coefficients. On $W$, after multiplication by $\Gamma/c$, the second derivative terms are
$$
 d D^2 W + 2 H D W + 2(b^i/c)\partial_i D W + a^{ij}\partial_i\partial_j W
$$
up to terms bounded by $C(|W|+|DW|+|HW|+|\nabla W|)$. The mixed term in $u,\rho$ uses the full $-\mathcal L_S$ for $\partial_u$, including its action on the cut indices. Discarding its order-zero part before scaling would produce an uncontrolled factor $1/\rho$. All the remaining first derivatives have bounded coefficients in the list $\mathcal D$ by §2. Thus (2) gives exactly
$$
 |P W|\le C\big(|Q|+|W|+|DW|+|\nabla W|+|HW|\big) \tag{3}
$$
for the symmetric operator of Estimate (3). On overlapping charts one may square and sum with a partition of unity, treating $Q$ with the same sum of squared local norms.

## 5. Absorption and conclusion

Take a radial cutoff $\chi$ zero below $s_0$, one above $s_0+1$, with transition in the interior of this interval. At first also cut off sufficiently far towards infinity. The estimate applies to $\chi W$ since $\Pi W=0$. For $\chi Q$ use
$$
 \int e^{2\Phi}\ell^2 |\chi Q|^2
 \le\int e^{2\Phi}|D(\chi Q)|^2 .
$$
This follows by squaring $D-\ell$ and using $\ell'\ge0$. Apply (1), (3) with the product rule. Commuting either cutoff costs at most bounded multiples of $W,Q$ and first derivatives of $W$ in the displayed list, on its transition band. At fixed weight the far cutoff can be sent to infinity by flatness. In fact $\Phi$ grows only linearly there. The rate floor can be made arbitrarily large, so the right sides from (1), (3) without cutoff derivatives are absorbed after summation. This gives a bound by $C e^{2\Phi(s_0+1)}$ for the sum of the weighted left sides, with $C$ independent of the chosen member of the sequence. For any fixed compact subinterval above $s_0+1$ the ratio of its minimum weight to that boundary weight tends to infinity. Hence $W,Q$ vanish for $s>s_0+1$.

In particular $\partial_u M=0$. The rescaled differential frame itself is independent of $u$ and the Gram matrix of $F$ is independent of $u$, so $\partial_u g=0$ on this collar at the chosen cut time. The stationary transport by $T$ propagates this to every cut time in the coordinate development. The argument applies on either sign of $\rho$ whenever the metric is defined on that side. It follows that $U$ is Killing there, and so is $S=T-U$. The closure torus acts by isometries, since it preserves all metric coefficients by continuity. Its action on the section is effective by definition. Each primitive circle has period $2\pi$ in its integral normalization and commutes with $T$.
