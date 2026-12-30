# From a small rate to exact symmetry

Let $A_*$ be a sufficiently large fixed threshold for (1)
in [Dense, Improvement](../Dense/Improvement.md), determined
by the angular estimates there. We may take $A_*>1$. If
$X(A_*)<\infty$, that argument applies without arithmetic input
and gives exact invariance on a smaller collar. We prove this
bound. In this step $D$ in the statement can be increased in
advance in terms of $A_*$ and (4)–(5), independently of $p$.
We choose $\alpha$ as in [First](First.md) after fixing $p$.

## 1. The small correction for a range of rates

Assume $X(a_0)<\infty$ for some
$\alpha\le a_0<A_*$. Our next rate will be $6a_0/5$. Use
$\lambda=5a_0/4$ and
$$
   B(y)=\frac{P_1\delta}{1+y/\delta},\qquad
   l=x\sqrt{\lambda^2+B(y)}-J,\qquad
   \Phi=2\lambda+\int_0^s l(t)\,dt .                               \tag{17}
$$
Here $J,P_1$ are fixed large constants and then $\delta>0$
is small enough that $P_1\delta\le\alpha^2/4$.
Use sufficiently large $s_r$ that $l\ge J$ and the rate floor
is as large as needed. The relevant identities and bounds are
$$
 \begin{split}
      (l^2)'-l^2
           &= Jl+\frac{l}{l+J}\frac{P_1 v}{(1+y/\delta)^2},\\
     2\lambda x-Js &\le \Phi\le 2\sqrt{\lambda^2+P_1\delta}\,x,
          \qquad \lambda x/2\le l\le 2 A_* x .                   \tag{18}
 \end{split}
$$
Indeed $y'=-y$, and the integrand defining $\Phi$ has the
bounds from (17) even on the initial finite interval where a
positive floor is unnecessary. Relative derivative bounds on
$l$ through order three are absolute on the tail, since those
of $B$ are absolute. Take $\delta<1$.

## 2. Which characters need an extra bound

We use (6)–(8) of [Forms](Forms.md). First discuss the weights
before the eventual cap.

* With $mn\ge0$ use (4), $\sigma=M_0\rho$, and (18).
  The mass from $(l^2)'-\sigma l^2$ is at least $l^2/2$
  on the tail. The same proof works if $0<P<\alpha^2/64$,
  since then $2|\chi n|\le l^2/8$.
* With $P>D$ use (5) and $\sigma=3/2$. As in (10) in First,
  $P x^2$ pays for the loss from the multiplier and the order-$v$
  error by retaining part of $b\rho v^2$. It suffices to take
  $D$ larger than a fixed multiple of
  $1+A_*^2+B_0^2/b$. With $v<v_0$ the $\chi^2$ term suffices,
  increasing $s_r$ as in First.
* It remains to consider $\alpha^2/64\le P\le D$ with
  $v\ge v_0$. Use (5) with $\sigma=1$. By (18) choose $J$
  sufficiently large to pay the $O(l^2)$ error in (6) with
  a surplus of $l^2$. This is stronger than the required
  $l^3\rho$ on the tail. For $y\le\delta$ choose $P_1>16 B_0$
  so the last term in the first line of (18) pays $B_0(1+v)$.
  For $y\ge M$ the term $b\rho v^2$ pays that cost.
  Thus the only required band error in (7) is
  $B_j=C v$ on
  $$
                   \alpha^2/64\le P\le D,\qquad
                                      \delta\le y\le M.           \tag{19}
  $$

The base choices $J,P_1$ in this step are independent of the
iteration index. Fix $d$ in (3) positive and at most both
$\delta$ and $d_1$ of First, taking $M$ as large as required
there. The last term in (8) is uniformly square summable. In
fact on (19), $\Phi\le C A_* \sqrt{v/\delta}$ and $l\le C A_*
\sqrt{v/\delta}$. In the part where $P<p$,
$$
           \min(x\sqrt P,v)
               \ \ge\ \min(\alpha/(8\sqrt M),1)\sqrt v .
$$
Both lines of (3) therefore pay the entire cost with room for
summation if $a$ is sufficiently large in terms of the fixed
choices. The earlier thresholds for $a$ in First can be met
at the same time. This step is the reason for testing a band
with a lower cutoff that may be small when the allowed product
floor is small.

## 3. Legitimacy of the weights and iteration

For each character separately, use (17) to a sufficiently large
position $b_j'$ and taper the logarithmic derivative of the slope
smoothly to zero over a unit interval, using a translated
nonincreasing cutoff as in [Dense, Improvement §1](../Dense/Improvement.md).
After that use the constant slope. The new slope is positive
nondecreasing with uniform relative derivative bounds. It and
the phase do not exceed the originals on the tail. We may take
$b_j'$ large enough that throughout the taper and beyond,
$\chi^2=m^2 x^4$ is larger than any prescribed fixed multiple
of $1+v+|\chi n|+A_*^2 x^2$. This uses only $m\ne0$. Thus
(4) or (5) with the already chosen multiplier still proves (7)
in that region with the same constants, by retention of $\chi^2$.
For every fixed character (8) applies. Taking $b_j'\to\infty$
first on that character gives the lower weight of (18) on
the left by Fatou's lemma and the common upper weight on the
right. There is no uniform assertion of an admissible cap
position for all frequencies together.

Now sum squared norms. The fixed strip is harmless and the
band error has just been checked. With
$\lambda_+=\sqrt{\lambda^2+P_1\delta}$ we obtain
$$
  \|e^{2\lambda x-(2+J)s}U\|_{s\ge s_r}
            \le C + C\|e^{2\lambda_+ x+Ls}W(s)^{3/2}\|_{s\ge s_r}.
$$
Here (14) of First applies and
$W(s)\le e^{-2a_0 x} X(a_0)$. By construction
$2\lambda_+\le 2a_0\sqrt{25/16+1/4}<3a_0$. Hence the right
side is finite. On the left $\lambda>6a_0/5$ absorbs the
fixed $Js$ cost at infinity. We have $X(6a_0/5)<\infty$,
as claimed. Iterating finitely many times gives $X(A_*)<\infty$.
Increasing $s_r$ during these estimates does not affect finiteness
of any fixed-rate bound.

Apply the rate increase and final vanishing estimate in
[Dense, Improvement §§2–3](../Dense/Improvement.md). It uses
the **same** average and projected source, and (1) of the present
statement. This proves $U=0$ on a tail. At $u=0$ the coefficients
are torus invariant, hence by stationarity they are independent
of $u$ on the stationary development of a smaller collar and
remain torus invariant. As in [Degenerate collar](../DegenerateCollar/README.md)
the stationary saturation gives the collar assertion. The
geometric constants used in (4)–(5) and those in Dense determining
$A_*$ can be chosen uniformly for $\Lambda\ge1$ as stated. The
location at which estimates start is allowed to depend on the
smooth solution. Since (2) in the statement removes both
sectors of (3) for $v$ large, it now follows as well.
