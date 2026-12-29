# Angular inequalities and the first exponential bound

Use $H=i\chi$, $Z=i n$ on one nontrivial character, with $\chi=e^s m$, $m=m_j\ne0$, $n=n_j$. Unlike the situation before averaging, all the remaining angular coefficients and operators preserve the characters exactly. Use $x=e^{s/2}$. Constants in the angular estimates can be chosen uniformly for $S=\Lambda S_0$, $\Lambda\ge1$, for fixed data as in the [statement](README.md). We can increase the lower cutoff in $s$ depending on the full solution.

## 1. Signed angular form

For $1/2\le\sigma\le3/2$ use $C=[R,\mathcal Q]$ from [Forms](../Critical/Forms.md). For some $\beta>0$ and $B_0<\infty$, on each fixed cut,
$$
\begin{aligned}
 \langle(\sigma\mathcal Q-C)v,v\rangle \ge {}&
   \beta\left(\rho\|\nabla v\|^2+
                    (\chi^2+\rho n^2)\|v\|^2\right)\\
   &+\left(2(1-\sigma)\chi n - B_0(1+|n|)\right)\|v\|^2 . \tag{1}
\end{aligned}
$$
Here and below pairings are real parts. In particular the lower order loss is linear in $|n|$, without loss in the other angular derivative.

To verify (1), write $Y=H+Z+\rho V_1$ up to an error acting on $v$ of size $O(\rho^2)(|\nabla v|+|v|)+O(\rho)|\chi v|$. The corresponding expansion for $Y'$ is $H-\rho V_1$ to this accuracy. In the notation of Forms the expression $-\sigma\|Yv\|^2+2\langle Yv,Y'v\rangle$ has the terms
$$
 (2-\sigma)\chi^2\|v\|^2+2(1-\sigma)\chi n\|v\|^2
      -\sigma\|Zv\|^2-2(1+\sigma)\rho\langle Zv,V_1v\rangle
$$
up to errors of type (6) there, using $\|Hv\|=|\chi|\|v\|$. Combining with $\sigma\mathcal A-\mathcal A'-[Y,\mathcal A]$ leaves the first two terms and the angular gradient form
$$
             \sigma q_*+\rho((1+\sigma)q_1-\mathcal L_{z_1}a_*).
$$
In particular $[Z,\mathcal A]=[H,\mathcal A]=0$. In the term with $p=d^{-1}-1$, $[pH,\mathcal A]=[p,\mathcal A]H$ has the same bound as in Forms. All constants in these bounds can use just the limiting coefficients and first transverse derivatives, with $O(\rho^2)$ remainders absorbed by taking $s$ sufficiently large. Terms multiplying $\chi$ are estimated relative to $|\chi|$ itself. No bound on the size of $S$ enters.

Uniformly in $\sigma$, by (1)–(2) of Forms this gradient form has a lower bound by a positive multiple of $\rho\|\nabla v\|^2$ up to
$$
       C_0(\rho|\chi|+1)\|v\|\|\nabla v\|.
$$
Indeed one projects to the annihilator of $S_0$, nowhere zero in the dense case, using $|\nabla_{S_0}v|\le C(1+\rho|\chi|)|v|$. There is a second lower bound for the same gradient form by
$$
        c_0\|\nabla v\|^2-C_0(1+n^2)\|v\|^2,\qquad c_0>0,
$$
since $a_*$ is positive, $\nabla_{z_*}v=Zv+O(v)$, and the first correction is bounded times $\rho$. Take a fraction $1/(2+2|n|)$ of this second bound and the rest of the first. This absorbs the errors $C\|v\|\|\nabla v\|$ at cost $O(1+|n|)\|v\|^2$. The terms $O(\rho|\chi|)\|v\|\|\nabla v\|$ are absorbed by the positive $\chi^2$ and $\rho$ gradient terms for large $s$. Retain part of the latter also as a multiple of $\rho n^2\|v\|^2$. This proves (1).

## 2. Common radial identity

Use (1) and (2) of [Critical, Estimate](../Critical/Estimate.md) with $p=\sigma l$. They apply to each character, since $\sigma$ here is constant on a given character. With $v=e^\Phi y$ they give
$$
\begin{aligned}
 \|e^\Phi\mathcal P y\|^2\ge{}&
  \int(4l'+2\sigma l)|Rv|^2
      +2\langle l(\sigma\mathcal Q-C)v,v\rangle\\
 &+\int 2 l (2ll'-\sigma l^2)|v|^2
                         -\int C_1 l^2 |v|^2 . \tag{2}
\end{aligned}
$$
Here $C_1$ is fixed for $l\ge1$ with $l'\ge0$ and uniform bounds on $|l^{(i)}|/l$ through order three. This inequality includes the cost of the extra pairing and is integrated in $s$.

## 3. A common capped weight

We obtain any prescribed fixed sufficiently large rate parameter $A$ provided the arithmetic lower bound is sufficiently large. Use $\sigma=1/2$ for $\chi n\ge0$, $\sigma=3/2$ otherwise. Complete a square using part of $\beta\rho n^2$ in (1) to pay $B_0(1+|n|)$ up to $B_1 x^2$, where $B_1$ is independent of $A,\Lambda$. Thus the angular term in (1) controls a positive multiple of $\rho\|\nabla v\|^2+\chi^2\|v\|^2$, and in addition
$$
           (\tfrac{\beta}{2}\chi^2+|\chi n|-B_1 x^2)\|v\|^2 . \tag{3}
$$
If the liminf in the [statement](README.md) exceeds $D_0=B_1+10(1+A^2)$, then on all characters, for sufficiently large $s$,
$$
             \tfrac{\beta}{2}\chi^2+|\chi n|
                          \ge D_0 x^2 .
$$
Indeed for $0<|m|<\epsilon$ use the product bound, and for $|m|\ge\epsilon$ use $\chi^2=e^{2s}m^2$. This is why a lower bound on **near** resonances suffices.

Use $l=A x$ through $s=b$ and taper its logarithmic derivative smoothly from $1/2$ to zero on $[b,b+1]$, staying within that interval of derivative values. Keep $l$ constant thereafter, and normalize $\Phi=2A x$ below $b$. We have $l\le A x$ and absolute bounds on its first three derivatives relative to $l$, uniformly for $b\ge s_2$. The extra term in (3) therefore absorbs the negative mass in (2) and leaves control of $l^2 |v|^2$ in that integral, for large $s$. This proves (4) of [Projection](Projection.md#3-converting-an-angular-estimate-to-a-bound-for-the-metric). The rate floor for the radial estimates can be made arbitrarily large by increasing the lower cutoff.

Sum (5) there in squared norms. This is a common weight, giving
$$
   X_\Phi:=\|e^{\Phi-2s}U\|_{s\ge s_r}
            \le C_A+C\|e^\Phi F\|_{s\ge s_r}.
$$
All quantities are finite at fixed $b$, since $U$ and $\mathcal N$ are flat and the weight is capped. The constant $C_A$ includes the fixed initial region and does not depend on $b$. Since $e^{\Phi(s)}W(s)\le X_\Phi$, (2) of Projection bounds the last term above $s_3$ by
$$
        C X_\Phi\left(\int_{s_3}^\infty e^{2Ls}W(s)\,ds\right)^{1/2}.
$$
Take a fixed $s_3$ large enough to absorb it. On the remaining bounded region the weight is uniformly bounded in $b$ by $e^{2A x(s_3)}$. Fatou's lemma as $b\to\infty$ proves
$$
                       \|e^{2A x-2s}U\|_{s\ge s_r}<\infty . \tag{4}
$$
Only the constants in the angular estimates and the desired $A$ enter $D_0$. In particular $s_3$ may depend on the actual metric. The size of the rate we will use is fixed in [Improvement](Improvement.md).
