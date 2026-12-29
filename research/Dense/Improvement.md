# Increasing the exponential rate and proving exact invariance

Set $x=e^{s/2}$, $\rho=e^{-s}$, and retain the notation of [Projection](Projection.md) and [Characters](Characters.md). No lower bound on small divisors will be used here. We prove that one finite bound
$$
             X(A)=\|e^{2A x-2s}U\|_{L^2(s\ge s_r)}<\infty \tag{1}
$$
with $A$ sufficiently large gives exact invariance. The second hypothesis of the theorem implies (1) for $A_0=2A$. The first gives it by [Characters §3](Characters.md#3-a-common-capped-weight).

## 1. A weight for each character

Use $\sigma=1$ in (1)–(2) of Characters. The loss in the angular form is $B_0 N$, where $N=1+|n|$ on the character. Choose constants $P,J>0$ below, and for $\lambda\ge 2J+1$ put
$$
   y_0=\rho N,\qquad B(y_0)=\frac{P}{1+y_0},\qquad
   l=x\sqrt{\lambda^2+B(y_0)}-J,\qquad
   \Phi(s)=2\lambda+\int_0^s l(t)\,dt .
$$
Here $s\ge0$. Then
$$
 \begin{aligned}
      2ll'-l^2 &= J l+\frac{l}{l+J}\frac{P N}{(1+y_0)^2},\\
      2\lambda x-Js&\le\Phi(s)\le 2\sqrt{\lambda^2+P}\, x .
 \end{aligned} \tag{2}
$$
The first identity uses $\partial_s y_0=-y_0$. We have $l\ge J$, $l'\ge0$ and uniform bounds on the first three relative derivatives, independent even of $P,J$ in this range. In fact the derivatives of $B$ to these orders have modulus at most an absolute constant times $B$, and $l+J\le 2l$.

Take $J>C_1+2$, with $C_1$ of (2) in Characters, enlarged to include the smooth capping below. If $y_0\ge M$ with $M>2$ large enough, $\beta\rho n^2/2\ge B_0 N$ since $|n|\ge N/2$. If $y_0\le M$, take $P>2 B_0(1+M)^2$, so the second term on the right in (2) pays the loss. The term $Jl$ pays the pairing cost. Thus the lower bound (2) of Characters implies [Projection (4)](Projection.md#3-converting-an-angular-estimate-to-a-bound-for-the-metric).

To justify this for the solution **before** knowing the new exponential bound, cap $l$ separately on each character. Keep it unchanged to a threshold $b$, then multiply the formula for $(\log l)'$ by a fixed translated smooth cutoff from one to zero on $[b,b+1]$ and continue the new rate constantly. This preserves $l'\ge0$, the upper bound on $\Phi$ and the absolute relative derivative bounds. With $m\ne0$ and $n,\lambda$ fixed, take $b\ge s_2$ so large that for every $s\ge b$
$$
        \beta\chi^2/2\ge B_0 N+(\lambda^2+P)x^2
                      +(C_1+2)\sqrt{\lambda^2+P}\,x.
$$
This is possible since $\chi^2=m^2 x^4$. Above $b$ this pays all the losses directly, using $l\le\sqrt{\lambda^2+P}\,x$. Consequently the estimate has uniform constants for all these caps. No common $b$ is needed.

## 2. Summation and iteration

Apply [Projection (5)](Projection.md#3-converting-an-angular-estimate-to-a-bound-for-the-metric) with the capped weights. Send the threshold to infinity on each fixed character by Fatou's lemma, bounding the right side by the upper weight of (2). Only then use the lower weight on the left and sum in squared norms. We obtain
$$
  Z(\lambda):=\|e^{2\lambda x-(2+J)s}U\|_{s\ge s_r}
   \le C(1+\lambda)e^{2\sqrt{\lambda^2+P}\,x(s_2)}
                +C\|e^{2\sqrt{\lambda^2+P}\,x}F\|_{s\ge s_r}. \tag{3}
$$
The constants $s_r,s_1,s_2$ may be chosen once for all large $\lambda$, since the rate floor in the relevant region can be made as large as necessary by increasing $s_r$. The inequality is useful when the last term is finite. We have not estimated a nonlinear convolution in the individual character weights.

Choose $A\ge\max(2\sqrt P,2J+1,1)$. Given $X(a)<\infty$ for $a\ge A$, (2) of Projection gives
$$
       W(s)\le e^{-2a x}X(a),\qquad
       F(s)\le C e^{L s-3a x} X(a)^{3/2}.
$$
Put $\lambda=5a/4$. Since $P\le a^2/4$ we have $2\sqrt{\lambda^2+P}<3a$. Then $Z(\lambda)<\infty$, and the spare exponential pays for $e^{Js}$ to give $X(6a/5)<\infty$. Iterating from (1) gives $X(a)<\infty$ at **every** finite $a>0$. Constants in these qualitative bounds need not be uniform.

## 3. Vanishing

Use (3) again with $\lambda\ge A$. Since $2\lambda x-Js$ is nondecreasing for $s\ge0$,
$$
            W(s)\le e^{-2\lambda x+Js}Z(\lambda).
$$
In the extra factor $W(s)^{1/2}$ in (2) of Projection use (1) alone. As $2(\sqrt{\lambda^2+P}-\lambda)\le P/\lambda\le A/4$, we get
$$
     e^{2\sqrt{\lambda^2+P}\,x} F(s)
             \le C X(A)^{1/2} e^{(L+J)s-3A x/4} Z(\lambda).
$$
This has arbitrarily small $L^2$ tail relative to $Z(\lambda)$, uniformly in $\lambda$. Choose a fixed $s_3>s_2$ to absorb that tail in (3), legitimate by finiteness just proved. On the remaining interval bound $F$ by its fixed norm to conclude
$$
           Z(\lambda)\le C'(1+\lambda)e^{2\sqrt{\lambda^2+P}\,x(s_3)} .
$$
Let $\lambda$ tend to infinity on each compact interval strictly above $s_3$. The gap in $x$ gives $U=0$ there. This proves exact invariance at $u=0$ and thus on the stationary development by the transport by $T$. The final estimate used both the quadratic source and the fact that the difference between the two exponential rates in (2) tends to zero. Treating the source as an arbitrary flat potential would not give (2) of Projection.
