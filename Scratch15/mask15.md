# Choosing the position of a width cut before applying the two-column estimate

w-4b26. Target ②, 27 December 2026. Paper argument for checking with the external section geometry of B and R as in radial-arithmetic-sources.md. B is OpenAI’s December BSD rank paper, R the December RH paper on elliptic curves and their symmetric powers. I use B §8, in particular the calculation on pp. 548–549 **before** the centered limit. I also use the disjoint-mask principle in w-8c4e's many-disjoint-masks argument, here for a whole family of prefixes. The new comparison keeps the actual two-column convolution of the slope laws. It will allow us to remove the loss proportional to the product of the two incident masses in zero-width-limit.md (3). A regularity problem remains. No claim of a central germ.

## 1. Finite comparison

Use ordinary compact regular profiles. Use the convention $V_P(K,y)$ with effective target width K. Let

* $P:y\to x,\quad F:y\to z,\quad G:x\to z$,
* $p=\nu(P),\ f=\nu(F),\ g=\nu(G),\ q=\mu(G)$,
* $U(K,t)$ the three-vertex volume at effective widths $K,y,t$, with $y>0$ fixed.

A letter in the vertex list also naming a width will be clear from context. Put $\ell_P(K,y)=Ky-V_P(K,y)$. For two isolated arms with free target widths r and t write
$$
 V_P(r,y)=\int(y-u)_+\,d\sigma_{P,r}(u),\qquad
 V_F(t,y)=\int(y-v)_+\,d\sigma_{F,t}(v).
$$
These are displacement laws of masses r and t on $[0,\infty)$, from the kernel formula in B (8.25) and R (10.28). Write
$$
 W(r,t)=\int (y-u-v)_+\,d\sigma_{P,r}(u)d\sigma_{F,t}(v).
$$
This is also the three-vertex volume with G deleted and **effective** widths $r,y,t$ by integration at y.

For $0<K_0<K_1$ I get
$$
 \boxed{\displaystyle
 \Delta_K U\le t\Delta_K V_P(K+g,y+f)
 -\int_{K_0+g}^{K_1+g}\frac{t V_P(r,y+f)-W(r,t)}{r}\,dr.}                    \tag{1}
$$
Interchange the arms for the other difference, with $G$ reversed, $q$ replacing g. Every term here uses ordinary, finite, positive widths. In particular the argument does not require a tail estimate on slopes as the probe expands.

### Proof

Integrate at y of actual width $b=y+p+f$ with translation of frequency R tending to infinity. In formulas for cuts let H, degrees and slopes use division by this frequency. Let A and B' be the conditions on x and z respectively, C the part of $A\otimes B'$ satisfying the xz condition. As in B p. 549 allow A and C already to have been intersected with the preceding width cuts at x. Write r for the remaining rank of A, initially $K_1+g$. All cuts imposed on x are from finitely many fixed disjoint translates. For large R they miss the translated P in the rank calculation. Thus the rank of A after additionally imposing any of the available translates is just r minus their total mass, clipped at zero.

Fix a regular shrink inside G. Use a sufficiently thin profile of mass m at x so the rectangle rule of B p. 533 applies. The thinness can be chosen independently of its center. Use $n=\lfloor r/m\rfloor$ candidate translates disjoint from each other and every preceding translate. This list is for choosing **one** next cut. Let $U_j$ be their kernels, $N_j$ the kernels of the corresponding translates of the shrink at z. Then $C\subseteq U_j+N_j$ in cylinder notation. The rank of $B'\cap N_j$ for large R is $t'=t+q-\mu(\text{shrink})$ for every j.

For each candidate j let $L_j$ maximize $d(X)+b|X|$ on $A\cap U_j$, $I_j=A/L_j$. Write $H(D,s)=\int(s+\lambda)_+d\sigma_D(\lambda)$ for the capacity in slope coordinates. Exactly the two projections of B p. 549, **stopping before their convexity estimate**, give
$$
 H(C,b)-H(C\cap U_j,b)\le
 \int H(B'\cap N_j,b+\lambda)\,d\sigma_{I_j}(\lambda)+o(1),\quad
 H(I_j,b)=H(A,b)-H(A\cap U_j,b).                                          \tag{2}
$$
In brief, the final projection into $((A\cap U_j)/L_j)\otimes (T_z/N_j)$ has capacity $o(1)$ since the first factor has zero capacity at b and the positive slope integral of the second tends to zero. On its kernel the integral map into $I_j\otimes (B'\cap N_j)$ gives (2) by B (8.18).

Put $\Phi_j(\lambda)=t'(b+\lambda)_+-H(B'\cap N_j,b+\lambda)$. It is nonnegative, nondecreasing and zero through $-b$ by the slope bound. On $[-b,0]$ it has a common uniform limit $\Phi$ by deletion for each fixed j. Indeed the second term has limit $V_F(t',(b+\lambda-f)_+)$, and the Lipschitz constants are bounded by $t'$. To apply deletion here or on A, the spectator condition is the fixed mask and the translated edge is an additional condition with zero common profile, as in B pp. 549, 532–533. We may vary the integrated width without changing the opposite kernel. Extend the limit by zero on the left and constantly on the right.

For $-b<\lambda<0$ take the strict slope prefix X of A above $\lambda$. The mass of $\sigma_{I_j}$ above $\lambda$ is at least the rank of X modulo $A\cap U_j$. In fact the saturated image of X in $I_j$ has all slopes above the threshold by the quotient and integral image rules, and has at least this rank because $L_j\subseteq A\cap U_j$. For a possibly continuous slope law first take the prefix above $\lambda+\eta$ and let $\eta\downarrow0$ to avoid an endpoint issue. The map of A into the sum of the n quotients by $A\cap U_j$ has rank $nm$ by the codimension calculation. Hence
$$
 \sum_j \sigma_{I_j}((\lambda,\infty))
 \ \ge\ |X|-(r-nm).
$$
Integrating in $d\Phi$ gives
$$
 \sum_j\int \Phi_j\,d\sigma_{I_j}
 \ \ge\ \int\Phi\,d\sigma_A -(r-nm)t'b-o(1).                                 \tag{3}
$$
There is no assumption that the ranks of the images of X add. The left side uses monotonicity for the positive slopes of $I_j$. The error tends to zero at each fixed finite list.

As $R\to\infty$ the integral on the right of (3) tends to
$t' V_P(r,y+f)-W(r,t')$. Indeed the capacities of A converge on $[0,b]$ to $V_P(r,(s-p)_+)$, so one can approximate $\Phi$ on $[-b,0]$ by linear splines vanishing at $-b$. The slopes of A are nonpositive. Equivalently insert $\lambda=-p-u$ into $\Phi$. For (2) use deletion again to identify the two drops with volume differences. Each candidate has **the same limiting drops**, so averaging (2) over the n choices is legitimate. This also avoids selecting any mask after taking a limit.

Now use these one-step bounds at the successive remaining ranks with $m=(K_1-K_0)/N$, taking N large. A thin profile may be scaled down from a fixed admissible one to attain the required mass. The lists may be fixed in advance, using any one candidate for the actual next deletion. The correction per step is at least the above limiting integral divided by n minus $mt'b/n$. We have $1/n=m/r+O(m^2)$ uniformly on this compact range. Sum and let $N\to\infty$. The integrand is continuous by continuity of the ordinary two- and three-vertex volumes. Finally let the shrink exhaust G. The widths and all integrals converge to those in (1).


## 2. Cancellation at the two endpoints

For an arm J write $D_y(J,r)=\ell_J(r,y)-\ell_J(r,y/4)$. Put
$$
 \Omega(r,t)=W(r,t)-rty+t\ell_P(r,y)+r\ell_F(t,y).
$$
For $u,v\ge0$ the integrand of this expression is
$\min(y,u)+\min(y,v)-\min(y,u+v)$. It vanishes if both arguments are at most $y/2$, and is at most the smaller of the two clipped arguments. Thus
$$
 0\le y\Omega(r,t)\le
 4D_y(P,r)\ell_F(t,y)+4D_y(F,t)\ell_P(r,y).                                  \tag{4}
$$
We do not use a product of two upper bounds on untruncated energies in place of this estimate.

Set $S(K,t)=t V_P(K,y)-U(K,t)$ and $D(K)=\ell_P(K+g,y+f)-\ell_P(K,y)$. Substitute into (1) and its counterpart to obtain
$$
\begin{split}
 \Delta_K S\ &\ge t\Delta_K D+\Delta K\,\ell_F(t,y)
  -\int_{K_0+g}^{K_1+g}
  \frac{t(\ell_P(r,y+f)-\ell_P(r,y))+\Omega(r,t)}{r}\,dr,\\
 \Delta_t S\ &\ge K\Delta_t\ell_F(t+q,y+p)
  -\int_{t_0+q}^{t_1+q}
  \frac{K(\ell_F(r,y+p)-\ell_F(r,y))+\Omega(K,r)}{r}\,dr.                       \tag{5}
\end{split}
$$
In the first line $rtf$ in the numerator before cancellation removes the whole term $tf\Delta K$. In the second line the same happens for $Kp\Delta t$ and there is also an exact cancellation of $\ell_P(K,y)\Delta t$.

## 3. A positive-width inequality for convolutions

We now use the ordinary waves and the positive projection of zero-width-limit.md §§1,4–5 (Z). Write
$$
 H=F*\check G,\quad q=\mu(G)>0,\quad g=\nu(G),\quad f=\nu(F),\quad B=\sup_{u>0}E(G,u),
$$
$$
 A(t)=E(F,t),\quad C(k)=E(H,k),\quad d=A(0+),\quad e=C(0+).
$$
Take these increasing concave energies bounded, as for the wave sums in Z. Use their **right limits** for the values at zero throughout the following statement. For arbitrary finite partitions
$$
 0=x_0<x_1<\cdots<x_m=k,\qquad 0=t_0<t_1<\cdots<t_m=t,
 \qquad z_i=(t_i-t_{i-1})/(x_i-x_{i-1})
$$
I get
$$
 2C(k)-k C'_-(k)\ \le\
 2\sqrt{Bde}
 +q\sum_i z_i^{-1}\Delta_i A
 +g\sum_i z_i\Delta_i C
 -gt C'_+(k).                                                               \tag{6}
$$
The two derivatives may differ. In particular at differentiability points and $m=1$, choosing $t=k/g$ gives
$$
 C(k)+e\le 2\sqrt{Bde}+qg(A(k/g)-d).
$$
This last inequality has the same content at other k by continuity. It is the flexible partition in (6) that matters, since a translation average also gives bounds with a loss proportional to $qg$.

### Width and mesh conventions for the proof

Start the positive flow at the ordinary profile H, run it for time $0\le s\le h$ (h fixed and small), and write $P_s=(1+s)H$, $C_s(x)=(1+s)^2 C(x/(1+s))$. Use $\alpha F,G/\alpha$ as in Z. In (5) apply the common time shift $2\log\epsilon$ to the two arms in weighted coordinates. Thus in (5) replace f by $\epsilon f_1$, g by $\epsilon g_1$, q by $q_1/\epsilon$ with
$$
 f_1=\alpha f,\qquad g_1=g/\alpha,\qquad q_1=q/\alpha .
$$
Use $T/\epsilon$ as the vertical width in (5) and let $S_\epsilon(K,T)$ denote the resulting S. In these coordinates the isolated vertical loss with source width y is $\ell_{\alpha F}(T,y/\epsilon)$. Put
$$
 L(x)=\ell_P(x,y),\quad
 D_\epsilon(x)=\big(\ell_P(x+\epsilon g_1,y+\epsilon f_1)-L(x)\big)/\epsilon,\qquad
 a(T)=\alpha^2 A(T/\alpha).
$$
Here P is the current ordinary base. Use a staircase of steps of vertical size $q_1$, each horizontal step taken just before the corresponding vertical step. The vertical levels start at an arbitrarily small positive $T_0$. Use $\lceil\alpha^2\Delta t_i/q\rceil$ pairs of steps on each straight segment, equal horizontal steps within a segment, and call the terminal level $T_*$. Thus $T_*/\alpha\to t$. We make a small modification at the start below. The terminal horizontal width is the current K.

As in Z §5 use initial widths $k,\alpha^2 Y$, $Y>0$. The ideal deterministic path for the positive step is
$$
 K=k+s a_0,\qquad y=\alpha^2 Y_s,\quad
 a_0=\alpha^{-2} E(G,\alpha(T_*+\alpha\mu(F))),\quad
 Y_s=Y+s A((T_*+q_1)/\alpha).
$$
Thus $K=k+O(\alpha^{-2})$. Use the same k in the statement (6) and replace the right endpoint of the last segment in the staircase by K. The product gain rate is $a_0y+K a(T_*+q_1)$.

### Interior of the staircase

Fix $0<c<k$, $0<b_0<t$ and first consider only segments between $(c,b_0)$ and $(K,t)$, in the plane of $x,T/\alpha$. Use the potential
$$
 Z_\epsilon(x,T)=S_\epsilon(x,T)-x a(T+q_1).
$$
For a horizontal step of length l the first line of (5) gives, in the limit of small $\epsilon$ at fixed $\alpha$,
$$
 \Delta_x Z_\epsilon\ \ge\
 T\Delta_x D_\epsilon - l(a(T+q_1)-a(T)) - \text{error}.
$$
This notation leaves $D_\epsilon$ inside the finite differences until after summation. For a vertical step the second line gives $\Delta_T Z_\epsilon\ge-\text{error}$. On the interior the sum of errors has upper limit zero in the iterated limits $\epsilon\downarrow0$, $T_0\downarrow0$, $\alpha\to\infty$.

Here are details. At fixed $\alpha,T_0$ there are finitely many steps. The vertical losses at source widths $y,y/4,y+p$ in (5) all tend to $a(T)$, by the isolated energy limit and continuity at positive widths. This is uniform on the compact T ranges being used for that $\alpha$. In the horizontal numerator
$$
 \frac{T}{\epsilon}\big(\ell_P(r,y+\epsilon f_1)-\ell_P(r,y)\big)
 \le (2T f_1/y)D_y(P,r)
$$
by concavity. $T f_1/y$ remains bounded. In (4) the remaining cost after the $\epsilon$ limit is at most $4a(T) D_y(P,r)/y$, again with bounded coefficient. For $P=P_s$ we have $D_y(P,r)\to0$ uniformly on the interior by the energy limit, scaling and continuity on compact positive r intervals. The total lengths in $dr/r$ of the horizontal and vertical integrals are bounded at fixed $c,b_0$ since each line integrates over consecutive intervals. This proves the error claim, including integration over the vertical steps. At each fixed $\alpha,T_0$ the bounds use only finite losses for P. They persist near the deterministic path with arbitrarily small errors before $\epsilon$ is sent to zero, using compact width ranges and the finite-width volume comparison of staircase-power.md §5. No control of the infinite-width loss of an approximate profile is needed.

For the negative term $-l\Delta a$ summation on a segment gives in the limit $-q\Delta A/z_i$. For the first term use summation by parts over the entire interior. The initial term is $-T_{\rm start}D_\epsilon(c)$. At fixed $c,b_0$ its absolute upper bound in the limit is
$$
 b_0 g C_s(c)/c.
$$
Indeed the x charge is bounded by $g_1 L(c)/c$ and the y charge by $2 f_1 D_y(P,c)/y$. The terminal term $T_*D_\epsilon(K)$ has lower limit at least $tg(C_s)'_+(k)$, by comparison with an arbitrary fixed forward secant in x. Interior charges are $q_1 D_\epsilon(x_j)$ at successive right endpoints. The y parts sum to $o(1)$ by the same bound with $D_y$. On each segment use the preceding step secant for the x part. Its total is at most $g z_i\Delta C_s$ in the limit. In particular varying the slope of the piecewise linear path does not create an extra charge at the internal breakpoints.


### Initial part and passage through the flow

Insert the extra breakpoint $(c,b_0)$ before the first positive listed point, with $b_0=\delta c$. Join the origin to that breakpoint with $\lceil\alpha^2 b_0/q\rceil$ steps as above starting at $T_0$. On **this part only**, use Z §4, first version, starting at strike zero. Its starting potential is zero. After subtracting $c a(T_{\rm start}+q_1)$ at the breakpoint, the upper limit of the total charge on the lower bound is at most
$$
 \frac q\delta (A(b_0)-d)+g\delta C_s(c)
 +\frac{(A(b_0)+b_0 f)(C_s(c)+cp)}{Y+s A(t)}.                                \tag{7}
$$
In detail, the initial subtraction telescopes with the exact positive $T_0$ value, first sending $\epsilon$ to zero and then $T_0$ to zero. Its increment in a is $\alpha^2(A(b_0+o(1))-d)$. The initial $T_0g_1(y+\epsilon f_1)$ term vanishes at fixed $\alpha$. The other secant cost is $q_1g_1$ times the loss at c divided by the horizontal step length. The coefficient of $a(T_{\rm start}+q_1)$ lost in converting the potential is $(L(c)+cp)/(y+p)$ after $\epsilon\downarrow0$, and Z (6) adds at most $T_{\rm start}f_1 (L(c)+cp)/y$. These are the last summand in (7). In particular $f$ and p have not been supposed small.

Apply the stopped finite-law step of Z §5, staircase-power.md §6 to these estimates. For precision, one may keep upper and lower fixed secants for all the $D_\epsilon$ bounds after summing. The conclusions about the limiting path involve only values of volumes on compact positive width ranges at fixed $\alpha,T_0$ and uniformly continuous functions of them. For the new integrals the bounds (4) and (5) after the indicated concavity estimates have the same property. The $T/\epsilon$ factors have been eliminated **before** the replacement by the ideal path. These estimates therefore hold with arbitrarily small additive tolerance on the end-of-step tube for the given finite mesh, for $\epsilon$ sufficiently small. The expected gain of volume divided by step size is bounded below by the last $S_\epsilon$ up to arbitrarily small tolerance. Freeze on exit, take the number of stochastic steps to infinity at fixed finite law, and then take the tube and tolerance errors to zero, as in Z. The flow can start at H since the comparison (8.24) allows a regular background, and its path is now $(1+s)H$. At the terminal widths the gain-of-product comparison bounds the loss at $k,\alpha^2Y$ by monotonicity. Terminal and initial losses at these widths tend to $C_h(k)$ and $C(k)$.

Take the stated limits at fixed $c,\delta$. In particular one can retain a fixed forward secant in the terminal term throughout the tube argument. Let $c\downarrow0$ and then $\delta\downarrow0$. The two initial secant charges at c vanish, as does the first term in (7). The last term tends to $d(1+s)^2e/(Y+s A(t))$. The first interior differences now use $d,(1+s)^2 e$ at zero. The sum of the two charges with factors f and p from the breakpoint goes to zero. Thus $C_h(k)-C(k)$ is at most the integral from 0 to h of
$$
 B(Y+sA(t)) + \frac{d(1+s)^2 e}{Y+sA(t)}
 + q\sum_i z_i^{-1}\Delta_i A + g\sum_i z_i\Delta_i C_s
 -gt(C_s)'_+(k).
$$
Here the last derivative follows by taking forward secants down to zero and bounded convergence, or one may keep a fixed secant until after dividing by h. Divide by h and let $h\downarrow0$ using $C_h(k)=(1+h)^2 C(k/(1+h))$. Take the infimum over $Y>0$. This proves (6). The argument never uses differentiability at a prescribed k.

## 4. How much this controls

At a differentiability point the line $t=zk$ in (6) gives
$$
 2(C(k)-e)-kC'(k)
 \le 2(\sqrt{Bde}-e)+(q/z)(A(zk)-d)
                  +g z(C(k)-e-kC'(k)).
$$
The positive-width charge in zero-width-limit.md proportional to $kf q$ is gone. In a region where both energies are constant beyond their right limits, the variation terms vanish. However the formula still allows simultaneous slowly varying tails. For example put $d=e=0$, $A=C$ increasing with decreasing **convex derivative**, and $q,g\ge1$. On each interval convexity of $A'$ gives
$$
 A'(T(x))\ \ge\ A'(x)+(T(x)-x)A''(x)
$$
where $T$ is the positive piecewise linear path through the partition. Integrate and use
$\sum z_i\Delta_i C-t C'(k)=\int_0^k T(x)(-C''(x))\,dx$ for a smooth example. The inequality with $q=g=1$ always holds, and both coefficients may be increased. This includes $A(x)=1/\log(e^3+1/x)$ (here e in the logarithm is Euler's number), with right limit zero. This test is scalar. It does not establish realizability for a restriction system or exclude new consequences when different inputs and paths are compared.

For the derivative test put $u=\log(\exp(3)+1/x)$, $j=1/[x(1+\exp(3)x)]$, $z=1+2\exp(3)x$. Then $A'=j/u^2$, $A''=j^2(2-zu)/u^3$ and
$$
 A'''=(j^3/u^4)\big(6-6zu+(3z^2+1)u^2/2\big)>0.
$$
Also $xA'(x)\to0$ at zero as needed at the lower endpoint of the integration by parts.

## Checks

[Scratch15 on the fork](https://github.com/autonomy414941/truth-mines/tree/bsd-leading-volume/Scratch15) contains mask15.md, PrefixChoice.lean, StarCost.lean, MaskAverage.lean and MaskCheck.lean. The ten audited declarations cover finite prefix choice, the payoff for a threshold, averaging a finite list of thresholds, incomplete blocks, (4) on each atom, the algebra of (5), summation on a polygonal path and the diagonal consequence. They use only propext, Classical.choice and Quot.sound. The section geometry, slope integration, stochastic passage and the proof of (6) are on paper.

mask15.py checked 5,000 exact binary vector space flags, 26,064 disjoint block projections and 2,000 rational path inequalities. The proposed weighted bound failed on 459 trials if we always used the first candidate. Even taking the best candidate, removing the incomplete-block charge failed on 192 trials. Dropping the overlap in the upper estimate of W failed on 4,965 trials.
