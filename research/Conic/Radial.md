# Reduction by the three radial equations

Here both metrics are independent of $u$ on an actual collar. They are smooth vacuum metrics in the **same** Gaussian null form as in [Indicial](../IntrinsicJets/Indicial.md), with identical full transverse jets. Work on one side of zero. Use subscripts $0$ on evolving quantities of the second metric, a star for their common value at zero, and no subscript on the first. Let
$$
  E=r\partial_r,\qquad b=\gamma-\gamma_0,\quad w=h-h_0,\quad z=F-F_0,
  \qquad Q=|h|_\gamma^2-F.
$$
A difference (first minus second) is denoted by $\delta$. Use $D$ for the fixed section connection of $\gamma_*$ at fixed $r$ and $D^\gamma$ for the evolving section connection, also at fixed $r$. Write $\operatorname{div}_\gamma$ with the evolving metric. Contractions without further specification in evolving expressions use $\gamma$. In particular $h^\sharp=\gamma^{-1}h$ and $h_0^\sharp=\gamma_0^{-1}h_0$.

## 1. Scaled equations

Set
$$
 A=\tfrac12 E\gamma,\quad \theta=\operatorname{tr}_\gamma A,\quad
 p=(1+E)h-(E\gamma)(h^\sharp,\cdot),\qquad
 J=(2+E)F-h^\sharp\cdot(1+E)h .
$$
These variables absorb the factors of $r$, with $p$ twice the $p$ of [Indicial (2)](../IntrinsicJets/Indicial.md). Multiplying the equations there by the respective powers of $r$ gives exactly
$$
\begin{aligned}
 (E-1)\theta&=-|A|^2,\\
 (E+\theta)p&=-\operatorname{div}_\gamma E\gamma+2d\theta,\\
 (1+E+\theta)J&=-\operatorname{div}_\gamma((1+E)h),\\
 0={}&\operatorname{Ric}^\gamma+(1+E+\theta)(\mathrm{sym}\,D^\gamma h-Q A)
     +\operatorname{div}_\gamma(h^\sharp\otimes A)\\
     &-\tfrac12p\otimes p-2 D^\gamma_d h_{(a} A_{b)}{}^d+2Q A_{ad}A_b{}^d .
\end{aligned} \tag{1}
$$
The free indices on the last line are $a,b$ throughout. In particular $A,\theta$ and all their $E,D$ derivatives are $O(|r|)$.

Use $\rho=r/\Gamma$, $s=-\log|\rho|$. Thus $E=-\partial_s$, and $D_i$ at fixed $r$ equals $\nabla_i-(\partial_i\log\Gamma)E$ in product variables with $\nabla$ at fixed $s$. These two lists of derivatives $(E,D)$ and $\mathcal D=(\partial_s,\nabla)$ give equivalent sums of norms through any fixed order, including lower derivatives. The connection on section slots is fixed in both lists. Write $O_i(f)$ for a linear combination of derivatives through order $i$ with smooth bounded coefficients, including at zero. We use $O(f)$ for $O_0(f)$ and display a separate factor $r$ for coefficients vanishing at zero. Coefficients may depend on either fixed metric. All fixed derivatives of an $r\,O_i$ coefficient by $E,D$ remain $O(|r|)$.

## 2. Transport estimates

For the weight in [Estimate](Estimate.md) use
$$
 \|f\|_a=\|e^{\tau\phi-s/2-as}\eta(s)f\|_{L^2},\qquad
 B_i=\sum_{k\le i}\|\mathcal D^k b\|_1 ,
$$
where $\eta=0$ near $s_0$ and $\eta=1$ for $s\ge s_1>s_0$. In the bounds below allow an additive $C e^{\tau\phi(s_1)}$, abbreviated by $O_\partial$. The bound is for a fixed pair of metrics. For any fixed $a$ used here and $(E+C)f=g$ with a bounded matrix $C$ and flat $f$, we have
$$
 \tau\|f\|_a\le C'\|g\|_a+O_\partial. \tag{2}
$$
Indeed on the weighted unknown the derivative is $-\partial_s+\tau\phi'-1/2-a$, whose real pairing controls the zeroth order norm times $\tau$ by integration by parts. The cutoff commutator is supported below $s_1$. This proof works for differentiated equations as well. All unknown differences here are flat. In particular factors $r$ on a right-hand side measured in $\|\cdot\|_0$ give $\|\cdot\|_1$ up to bounded factors.

Set
$$
          t=\delta\theta,\quad \chi=\operatorname{tr}_\gamma b,\qquad
          l=\delta p,\quad L=l+\operatorname{div}_\gamma b.
$$
We claim
$$
\begin{aligned}
 \sum_{k=0}^i\|D^k t\|_0 &\le C B_i+O_\partial &&(0\le i\le2),\\
 \sum_{k=0}^i\|D^k\chi\|_0 &\le C B_i/\tau+O_\partial &&(0\le i\le2),\\
 \sum_{k=0}^i\|D^k L\|_0 &\le C B_{i+1}/\tau+O_\partial &&(0\le i\le1). \tag{3}
\end{aligned}
$$
For the first, $(E-1)t=-\delta |A|^2=M(Eb)+r^2 O(b)$ with a tensor coefficient $M=O(|r|)$, since $\delta A=Eb/2$ and the variation of the inverse metrics contracts two $A_0$ factors. Thus
$$
                 (E-1)(t-Mb)=r\,O(b).
$$
This subtraction avoids any third derivative of $b$ when applying $D^2$. Apply $D^k$ (commuting with $E$) and (2), then restore $Mb$. Next $E\chi=2t+r\,O(b)$ by differentiating the trace. This proves the second bound. Subtraction of the second equation of (1) gives
$$
 (E+\theta)L=2dt-tp_0+\theta\operatorname{div}_\gamma b+
 [E,\operatorname{div}_\gamma]b
       -(\operatorname{div}_\gamma-\operatorname{div}_{\gamma_0})E\gamma_0 .
$$
The last three terms are $r\,O_1(b)$, using $E\gamma,E\gamma_0=O(|r|)$ and the connection difference formula. Differentiating at most once and using (2) gives the third bound, since the commutator with $\theta$ costs just the previous order.

For the remaining quantities we need only
$$
  \|w\|_1+\|\mathcal D w\|_1+\|z\|_1+\|Ez\|_1
             \le C(B_1+B_2/\tau)+O_\partial . \tag{4}
$$
Indeed
$$
  (1+E) w= l+(Eb)(h^\sharp,\cdot)+(E\gamma_0)(\delta h^\sharp,\cdot),
       \qquad \delta h^\sharp=O(b,w). \tag{5}
$$
Substitute $l=L-\operatorname{div}_\gamma b$ and use (2) also after one $D$. This gives $\|w\|_1\le C B_1/\tau+O_\partial$ and $\|Dw\|_1\le C B_2/\tau+O_\partial$. Bounded terms in $w,Dw$ are absorbed for large $\tau$. Equation (5) itself gives $\|Ew\|_1\le C B_1+O_\partial$ and, differentiated once tangentially, $\|D(1+E)w\|_1\le C B_2+O_\partial$. Here one can always pass from $\|\cdot\|_0$ to $\|\cdot\|_1$ on this end. Now
$$
 (1+E+\theta)\delta J=-tJ_0-\operatorname{div}_\gamma((1+E)w)
       -(\operatorname{div}_\gamma-\operatorname{div}_{\gamma_0})((1+E)h_0).
$$
Hence $\|\delta J\|_1\le C B_2/\tau+O_\partial$. The definition gives
$(2+E)z=\delta J+h^\sharp\cdot(1+E)w+\delta h^\sharp\cdot(1+E)h_0$.
One last application of (2) and this identity prove (4).

## 3. Principal derivatives and the exact limiting first-order terms

Let $P_E^*$ denote the polynomial in [Indicial (5)](../IntrinsicJets/Indicial.md) with $j$ replaced by $E$ and all coefficients frozen at zero. The star here denotes freezing. Take $\Lambda=0$ and use this polynomial on **all** symmetric two-tensors. Write
$$
 T(\gamma,h,F)b=-\tfrac12\gamma^{ij}D_iD_j b+
             h^\sharp\cdot D E b-\tfrac12 Q E^2 b .
$$
Subtract the two angular equations in (1). We obtain
$$
 \big(P_E^*+T(\gamma,h,F)-T(\gamma_*,h_*,F_*)\big)b=\mathcal E,\qquad
                 \|\mathcal E\|_0\le C(B_1+B_2/\tau)+O_\partial . \tag{6}
$$

Here are details ensuring the claimed derivative count. In this calculation we can discard
$$
  r\,O_1(b,w),\quad r\,O(z,Ez),\quad O(t),\quad
       O(L,DL),\quad O(\chi,D\chi,D^2\chi), \tag{7}
$$
by (3)–(4). We may therefore freeze coefficients on derivatives through first order of $b$, but **retain the evolving scalar principal part**. In the next displays equality modulo (7) is indicated by $\equiv$. Put $\mathcal C_* b=\operatorname{Ric}^{\gamma_*}_{(a}{}^d b_{b)d}-R^{\gamma_*}_{a d b e}b^{de}$.
Then
$$
 \delta\operatorname{Ric}^\gamma
 \equiv -\tfrac12\gamma^{ij}D_iD_j b+\mathcal C_* b+
                D_{(a}(\operatorname{div}_\gamma b)_{b)} . \tag{8}
$$
In fact the second angular derivatives in section Ricci are linear with inverse-metric coefficients. Subtract first using $\gamma$ in this part on $b$ and put the difference of the coefficients acting on the second metric in order zero. All remaining terms have order at most one in the difference, with smooth coefficients. At zero these are exactly the lower-order terms of the linearization at $\gamma_*$, by the product rule or interpolation of smooth coefficients along the segment of metrics. The linearization is $\Delta_L b+D_{(a}(\operatorname{div} b)_{b)}-D_aD_b\operatorname{tr} b/2$. The Hessian of the trace at the evolving metric is discarded as $D^2\chi$. Replacing an evolving outer connection here by $D$ costs $r\,O_1(b)$.

For the term with $D^\gamma h$, vary the connection and commute $E$ with the fixed $D$. With $H=h^\sharp$ this gives
$$
 \delta\big((1+E+\theta)\mathrm{sym}\, D^\gamma h\big)
 \equiv D_{(a}((1+E)w)_{b)}
             -H^dD_{(a}(1+E)b_{b)d}
             +\tfrac12 H\cdot D(1+E)b_{ab}. \tag{9}
$$
For example, differentiating the connection difference uses $D b$ contracted against $H$ and corrections $r\,O(b)$. Terms with $E H$, or $\theta$, or the angular connection difference from $D$ multiplying $Ew$, are covered by (7). Use (5) inside the first term. The derivative of $l$ cancels the divergence term of (8) modulo $DL$. In differentiating $(Eb)H$, the second derivatives cancel the $D_{(a}Eb_{b)d}$ term, leaving $(D_{(a} H^d) Eb_{b)d}$. The derivative of $(E\gamma_0)\delta H$ is in (7).

The other terms of (1) give, respectively,
$$
\begin{aligned}
 -\delta((1+E+\theta)Q A)&\equiv -\tfrac12 Q(E^2+E)b,\\
 \delta(\operatorname{div}_\gamma(H\otimes A))&\equiv
            \tfrac12 H\cdot D E b+\tfrac12(\operatorname{div}_{\gamma_*}h_*)Eb,\\
 -\tfrac12\delta(p\otimes p)&\equiv (h_*)_{(a}(\operatorname{div}_{\gamma_*} b)_{b)},\\
 -2\delta(D^\gamma_d h_{(a} A_{b)}{}^d)&\equiv -D_d(h_*)_{(a} (Eb)_{b)}{}^d,\\
 2\delta(Q A_{ad} A_b{}^d)&\equiv 0 .
\end{aligned} \tag{10}
$$
In the first line $E\delta Q$ occurs only with a factor $A_0$, so (4) is sufficient. In the third line $p,p_0$ both equal $h_*+O(|r|)$. In the fourth line the remaining index on $Eb$ is raised with $\gamma_*$. Combining with (9) gives $dh_*\cdot E b$ and the first-order angular coupling of [Indicial (4)](../IntrinsicJets/Indicial.md). Equations (8)–(10) prove (6). No estimate of $D z$ or a third derivative of $b$ is involved.

## 4. Applying the weighted estimate

The substitution $r=\Gamma\rho$ in $P_E^*$ gives the exact operator identity
$$
  \frac{2\Gamma}{c}P_E^*
    =\frac2c\mathcal H-E(E+1)+(2E+1)Z
    =-R^2+R+Z^2+\frac2c\mathcal H ,
$$
using [Indicial (7)](../IntrinsicJets/Indicial.md). Indeed in this change each fixed-$r$ angular derivative is replaced by $\nabla_i-(\partial_i\log\Gamma)E$. Equivalently test on $\rho^j C(x)$ for arbitrary smooth tensors $C$ and compare polynomials in $j$. The conjugation uses no trace condition. Put $u=e^{-s/2} b$. Then $e^{-s/2}R e^{s/2}=R+1/2$, so the limiting operator becomes $-R^2+Z^2+2\mathcal H/c+1/4$. Since $\mathcal L_S u=0$, add $-\lambda\mathcal L_S^2$ as in [Estimate §1](Estimate.md#1-the-limiting-operator).

The remaining principal part in (6) transforms to a scalar symmetric perturbation with all coefficients $O(e^{-s})$ and the same decay for each fixed number of derivatives. Writing its second derivatives in divergence form with the fixed connection costs only $e^{-s}O_1(b)$ inside the conjugation. Thus for the operator $P$ of [Estimate](Estimate.md),
$$
     \| e^{\tau\phi}P(\eta u)\|_2
                  \le C(B_1+B_2/\tau)+O_\partial . \tag{11}
$$
The cutoff commutator uses just the fixed smooth solution on the transition region. By (1) of Estimate, the left side controls
$$
 \sum_{i=0}^2\tau^{3/2-i}
   \|e^{\tau\phi-s/2}\omega^{1/2}\eta\,\mathcal D^i b\|_2
$$
up to a fixed constant and $O_\partial$. This follows by differentiating $\eta u$ and using the lower orders to restore the half-density factor. Since $e^{-s}\le\omega^{1/2}$, the contribution of $B_1+B_2/\tau$ costs at most $C\tau^{-1/2}$ times this sum. Absorb it for large $\tau$. Letting $\tau$ tend to infinity on every compact subinterval of $s>s_1$, where $\phi>\phi(s_1)$, gives $b=0$. Then (3)–(4) with $B_i$ now supported at $s\le s_1$ give $w=z=0$ on $s>s_1$ by the same argument. This proves smooth equality on the end.
