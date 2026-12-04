# When cycles save a phase in three-moment matching

A phase-type (PH) law is the time to absorption in a finite continuous-time Markov chain. Its order here counts transient states. An acyclic PH law (APH) admits a representation with no directed cycle among reachable transient states. Its acyclic order is the least number of states in such a representation. We consider proper laws of positive mean and their first three **raw** moments. An initial probability of absorption creates an atom at zero. In the atom-free convention the initial distribution is supported on transient states.

**Theorem.** Let a triple have minimal PH order $n$. Its minimal APH order is $n$ or $n+1$, under either common convention for initial absorption. For every $n\ge3$ there are atom-free cyclic examples of order $n$ whose moments require $n+1$ acyclic phases even when the competitor may start at absorption. At the smallest separating order, one example has moments $(4,24,200)$. For $n=1,2$ the same-order APH suffices.

For input and output subject to *different* atom conventions, the answer changes. If an input of order $n$ may have an initial atom and the output must be atom-free, $n+2$ phases always suffice and can be necessary at every $n\ge1$. Below we identify the entire boundary on which the extra phase is necessary.

Osogami and Harchol-Balter ask on p. 526 whether a three-moment match of minimum order can require a cycle. Their Definition 6 allows the acyclic competitor to start at absorption. The witnesses answer their question affirmatively and disprove the numerical coincidence of the two order-three regions reported in §6.3.1 of Horváth and Telek. The order comparison concerns equality of the first three moments. [Osogami and Harchol-Balter (2006)](https://www.cs.cmu.edu/~harchol/Papers/quasi-minimal-PH.pdf), [Horváth and Telek (2009)](https://doi.org/10.1016/j.peva.2008.11.002).

## Two inequalities for general PH laws

Write $m_j=E[X^j]$, $x=m_2/m_1^2$, $r=m_1m_3/m_2^2$, $b_n=(n+1)/n$ and $c_n=(n+2)/(n+1)$. Scaling time preserves $x,r$. For at most $n$ states,
$$
 x\ge b_n,\qquad r\ge c_n.
$$
Equality in the first inequality characterizes the ordinary Erlang law of order $n$ up to scale. Equality in the second characterizes an Erlang law of order $n$ conditional on being positive. The first inequality is the Aldous–Shepp variance theorem. The second appears as Theorem 4.2 of Yu, Zhu and Weng and Theorem 7 of Gottlieb et al. We give the first-return argument and its equality conditions here. [Aldous and Shepp (1987)](https://doi.org/10.1080/15326348708807067), [Gottlieb et al. (2026)](https://arxiv.org/html/2611.07981v1#S4), [Yu, Zhu and Weng (2026), Theorem 4.2](https://arxiv.org/abs/2610.37425).

Start with a single transient initial state, rescaling to $E X=1$. The one-state case is exponential. For $n\ge2$ let $a>0$ be the mean holding time there. After departure let $p$ be the probability of returning before absorption and $q=1-p>0$. Let $U,V$ be the excursion durations conditional on return and on absorption, respectively, excluding the initial holding time and stopping on the first hit of the starting state or absorption. Take $U=0$ if $p=0$. Each excursion has at most $n-1$ transient states and may be zero. Indeed, for the embedded chain on the other states, conditioning on a specified exit multiplies each transition probability from $i$ to $j$ by $h_j/h_i$, where $h_i$ is the exit probability from $i$, with boundary values one and zero. The first destination is reweighted likewise. States with $h_i=0$ are discarded. Holding times are unchanged because the event depends only on the jump chain. Finite proper chains on reachable states have exponential tails, so the transforms below exist near zero.

With $G_Y(s)=E[e^{sY}]$, first-step conditioning gives
$$
 (1-as-pG_U(s))G_X(s)=qG_V(s).
$$
Write $w=EV, d=1-w=(a+pEU)/q>0, u=pEU^2/q, B=EV^2, m=m_2$, where $EU^j=E[U^j]$. Differentiation gives
$$
 m=2d+u+B,\qquad m_3=3dm+3u+(p/q)EU^3+EV^3.
$$
Induction gives $B\ge nw^2/(n-1)$, hence
$$
 m\ge M_0=2d+nw^2/(n-1)=b_n+\frac{n}{n-1}\left(w-\frac{n-1}{n}\right)^2 .
$$
For the third moment put $C=c_{n-1}=(n+1)/n$. By induction $(p/q)EU^3\ge Cu^2/d$ and $EV^3\ge CB^2/w$, using $pEU/q<d$ and the convention $0/0=0$ for vanishing excursions. Cauchy's inequality applied to $(u+d)^2/d+B^2/w$ gives $u^2/d+B^2/w\ge(m-d)^2-2u-d$. Substituting yields
$$
 m_3-c_nm^2\ge F(m,u)=\frac{m^2}{n(n+1)}+\frac{n-2}{n}(dm+u)-Cdw .
$$
This is strictly increasing in $m>0$ at fixed $u,d$, and nondecreasing in $u$. Its minimum at the lower bounds factors as
$$
 F(M_0,0)=\frac{(nw-(n-1))^2}{n(n+1)}
 \left(\frac{w^2}{(n-1)^2}-w+\frac{2n}{n-1}\right).
$$
The parenthesis is positive for $0\le w<1$. Equality in either moment bound forces $m=M_0, w=(n-1)/n, u=0, B=nw^2/(n-1)$. Actual returns require a positive excursion (the embedded chain has no self jumps), so $p=0$. By induction $V$ is an Erlang of order $n-1$ with per-phase mean $1/n$, independent of the initial exponential of the same mean. This proves the fixed-start equality case.

At each induction step include arbitrary initial mixtures before proceeding to the next order. For the variance bound use $m_2\ge b_n\sum_i\alpha_i m_{1i}^2\ge b_nm_1^2$, including the initial absorbing state with zero mean. For the ratio use $m_3\ge c_n\sum_{i:m_{1i}>0}\alpha_i m_{2i}^2/m_{1i}\ge c_nm_2^2/m_1$. Equality in the latter requires all positive-weight transient starts to have Erlang laws of order $n$ and the same $m_{2i}/m_{1i}$, hence the same scale. Equality in the former also excludes initial absorption. The converse follows from the Erlang moments.

## Exact atom-free realization in one extra phase

Normalize the mean to one, so the desired third moment is $y=rx^2$. For **every** $x>b_n, y>c_n x^2$ the following construction gives an atom-free APH with at most $n+1$ phases and exactly those moments. It uses the Erlang-plus-exponential structures of Bobbio, Horváth and Telek. The argument supplies the required range at fixed $x$. [Bobbio, Horváth and Telek (2005)](https://people.unipmn.it/bobbio/ab-bibliography/130-139/131/published-version.pdf).

First take an exponential of mean $b\in(0,1)$, followed with probability $q_A$ by $n$ independent exponentials of mean $a$. Take all choices independent. Matching mean and second moment gives
$$
 a=\frac{x-2b}{(n+1)(1-b)},\qquad q_A=\frac{1-b}{na},\qquad
 M_A(b)=3bx+c_n\frac{(x-2b)^2}{1-b}
$$
for the third moment. For $0<b<1$ feasibility is exactly $f(b)=2b+b_n(1-b)^2\le x$. In particular $M_A(b)\to c_nx^2$ as $b\downarrow0$. When $x>2$, convexity of $f$ and its endpoint values $b_n,2$ give feasibility throughout, and $M_A\to\infty$ at the other end.

For $b_n<x<2$, there is a unique $b_*\in(0,1)$ with $f(b_*)=x$, and $0<b\le b_*$ is feasible. At $b_*$ every phase is mandatory. Now use $n$ mandatory exponential phases of total mean $z$ and equal means $z/n$, followed by an optional exponential of mean $h$ with probability $q_B$, where
$$
 h=\frac{x-2z+(1-1/n)z^2}{2(1-z)},\qquad q_B=(1-z)/h .
$$
These match the same first two moments. Feasibility is $f(1-z)\le x$. At $z=1-b_*$ they give the same sum of mandatory exponentials, independent of their order. As $z\uparrow1$, $h\to\infty$, and the optional phase alone contributes $6(1-z)h^2\to\infty$ to the third moment. For $x=2>b_n$ the families join through the single exponential of mean one. The third moment of A tends to 6 as $b\uparrow1$, and B tends in moments to that exponential as $z\downarrow0$. At $x=2,y=6$ take that single exponential itself. For the other strict targets continuity and the intermediate value theorem give finite parameters. Time rescaling restores the original mean.

When $x=b_n$, the input is already Erlang. At $r=c_n$, conditioning on positivity gives an Erlang and hence an exact acyclic realization with the same initial atom, using $n$ phases. An atom-free input on this boundary is itself Erlang. These observations prove the upper bound $n+1$ under either common convention.

## The sharp acyclic upper bound with or without an atom

We prove the finite upper bound in Theorems 3.1(c) and 3.2 of Bobbio, Horváth and Telek, including its endpoint. Fix $n\ge2$. Let $\mathcal S_n$ consist of all mixtures obtained by choosing a random subset of $n$ fixed positive holding means and summing independent exponentials with the selected means. Conditional on the subset, the holding times have their original exponential laws. Every APH with at most $n$ phases belongs to this class by conditioning on its path in the embedded chain. The empty subset represents initial absorption. The inequality $x\ge b_n$ holds throughout $\mathcal S_n$ by applying the PH variance inequality on each nonempty subset and then the mixture argument above.

On the strip $b_n\le x\le n/(n-1)$ normalize the mean to one and put
$$
 t=\sqrt{1+n(x-2)/(n-1)},\quad A=(1+(n-1)t)/n,\quad B=(1-t)/n .
$$
We claim that the maximum third moment in $\mathcal S_n$ is attained by the sum of independent exponentials of means $A,B,\ldots,B$. At $n=2,t=1$ a zero holding mean denotes an omitted phase. This sum has mean one, variance $x-1$, and third cumulant $2(A^3+(n-1)B^3)$.

First, among **sums of independent exponentials** with $n$ nonnegative means, this extremizer follows from a cubic inequality. Center the means by $1/n$, calling them $z_i$, and set $S=\sum z_i^2=x-1-1/n$ and $M=\sqrt{(n-1)S/n}$. Since $\sum z_i=0$, Cauchy's inequality on the other $n-1$ terms gives $z_i\le M$. Expanding
$$
 \sum_i (M-z_i)(z_i+M/(n-1))^2\ge0
$$
bounds $\sum z_i^3$ above by its value at $(M,-M/(n-1),\ldots,-M/(n-1))$, where every summand vanishes and the first two power sums are unchanged. With the same mean and variance, maximizing the raw third moment amounts to maximizing the sum of the cubes of the holding means. Adding $1/n$ to these optimal centered means gives precisely $A,B,\ldots,B$.

Next, extract one common exponential from any **atom-free subset mixture**. Select a smallest holding mean $b$ among the reachable stages. Paths visiting the selected stage already have an independent factor $E_b$ of that mean. Each path omitting it contains some other stage of mean $a\ge b$. The Laplace identity
$$
 (1+as)^{-1}=(1+bs)^{-1}\bigl[b/a+(1-b/a)/(1+as)\bigr]
$$
extracts $E_b$ by retaining that other stage with probability $1-b/a$. Consequently $X$ has the law of an independent sum $E_b+Z$, where $Z\in\mathcal S_{n-1}$ uses only the remaining fixed means. This works after mixing because the extracted factor has the same law for every path. Unused stages may be added if fewer than $n$ are reachable. Write $m_1=1$. If $b=1$ the residual vanishes and $X$ is exponential. Otherwise $0<b<1$, $EZ=1-b$, $EZ^2=x-2b$, and $EX^3=3bx+EZ^3$.

For the base $n=2$, the residual is an optional exponential. It attains its ratio bound $c_1=3/2$, so $EX^3=M_A(b)$ from family A at $n=1$. Its feasibility condition is $x\ge2b+2(1-b)^2$. Direct factorization gives
$$
 (1-b)(EX^3-6x+6)=\tfrac32(x-2)\,[x-2b-2(1-b)^2]\le0.
$$
The two exponentials of means $A,B$ attain $6x-6$, including the exponential endpoint. This proves the atom-free assertion at $n=2$.

For $n\ge3$, suppose the full assertion, including the empty subset, holds at $n-1$. The normalized second moment $x_Z=(x-2b)/(1-b)^2$ of the residual satisfies
$$
 b_{n-1}\le x_Z\le\frac1{2-x}\le\frac{n-1}{n-2}.
$$
The middle inequality is precisely $(1-b)^2-(2-x)(x-2b)=(x-1-b)^2\ge0$. The upper endpoint of the original strip is less than two, so the residual has positive mean. The induction hypothesis replaces $Z$ by a sum of $n-1$ independent exponentials with the same mean and second moment and at least its third moment. Adding back $E_b$ leaves the first two moments of $X$ unchanged and can only increase its third. The cubic inequality then gives the atom-free assertion at order $n$.

To finish **each** induction step, include the empty subset. With $D=n+1+(n-1)t^2=nx$, the pure extremizer gives the following cap on $r$:
$$
 R(t)=N(t)/D^2,\qquad
 N(t)=(n+1)(n+2)+3(n-1)(n+2)t^2+2(n-1)(n-2)t^3 .
$$
Its derivative on $0\le t\le1/(n-1)$ is
$$
 R'(t)=\frac{2(n-1)t(1-t)}{D^3}
 [(n+1)(n+2)+4(n+1)(n-1)t+(n-1)(n-2)t^2]\ge0 .
$$
If the probability of positivity is $s$, then conditioning on positivity gives coordinates $sx,r$, with $b_n\le sx\le x$. Thus $r$ still satisfies the cap. This step includes the base $n=2$ and completes the induction. If the atom is required to be strictly positive and $x>b_n$ is in the strip, the cap is a strict supremum because $R$ is strictly increasing in $x$ there. Taking the conditional extremizer at $sx$ with $s\uparrow1$ and rescaling its mean realizes the limiting cap at the fixed first two moments. At $x=b_n$ an atom is impossible. In the published normalization $m_3/(m_1m_2)=rx$, the bound is exactly equation (5) of Bobbio, Horváth and Telek. Using subset mixtures lets the induction proceed without constructing a Markov representation for the residual. [Bobbio, Horváth and Telek (2005), Theorems 3.1–3.2](https://people.unipmn.it/bobbio/ab-bibliography/130-139/131/published-version.pdf).

## A cyclic witness in every order

For $n\ge3$, start in the first of $n$ serial rate-one phases. At the end return to the first phase with probability $p=t^2$, where $0<t\le1/(n-1)$, and absorb otherwise. The Laplace transform is $(1-p)/((1+s)^n-p)$. Its mean, squared coefficient of variation, and third cumulant divided by the cube of the mean are
$$
 m_1=\frac{n}{1-p},\qquad v=\frac{1+(n-1)p}{n},\qquad
 K=\frac{2(1-p)^2}{n^2}+\frac{3p(1-p)}n+p(1+p).
$$

At the feedback law's $x=1+v$ the radical above is exactly $\sqrt p$. As $K=m_3/m_1^3-3x+2$, its excess in normalized raw third moment is
$$
 K-2(A^3+(n-1)B^3)=\frac{(n-1)(n-2)}{n^2}p(1-\sqrt p)^2>0.
$$
For interior $t$, $x<b_{n-1}$ rules out any PH of order $n-1$. At the endpoint $x=b_{n-1}$ such a law would be Erlang and so acyclic, contradicting the cap. This proves the exact pair of minimal orders. For $n=1$ there is no cycle. An atom-free two-state PH has Laplace transform $(d s+\rho\sigma)/((s+\rho)(s+\sigma))$, where $\rho\ge\sigma>0$ are the eigenvalues of minus the transient generator and $d$ is the initial mean exit rate to absorption. Indeed the transform $\alpha(sI-T)^{-1}(-T\mathbf1)$ has this denominator, unit value at zero and leading term $d/s$ at infinity. The discriminant is $(T_{11}-T_{22})^2+4T_{12}T_{21}$. The quadratic formula gives $\rho\ge\max_i(-T_{ii})\ge d\ge0$. A mandatory exponential of rate $\rho$ followed with probability $1-d/\rho$ by one of rate $\sigma$ has this transform. A possible initial atom can be restored separately.

With $n=3,p=1/4$ the raw moments are $(4,24,200)$, and the sharp raw acyclic cap at the first two moments is $1792/9$, a deficit of $8/9$. A rational atom-free four-phase match begins with an exponential of mean $116/43$. With probability $128/129$ it continues through two phases of mean $1/2$. After those phases it continues through a final phase of mean $1/2$ with probability $5/8$. Thus the number of half-mean phases has probabilities $(1,0,48,80)/129$ at $0,1,2,3$. The first three moments obtained by convolution are exactly $(4,24,200)$. Family A gives another match at unit mean with $b=(\sqrt{41}-1)/8$ before scaling time by four. With $n=3,p=7/40$ the pair $(x,rx)=(29/20,2281/1160)$ also lies above the approximate PH(3) upper endpoint $1.9573$ reported for this slice in §4.2 of the numerical study. [Horváth, Rácz and Telek (2009)](https://doi.org/10.1007/978-3-642-02205-0_13).

## Removing an initial atom

For any PH input of order $n$ the strict inequalities $x>b_{n+1}, r>c_{n+1}$ give an exact atom-free APH of order at most $n+2$ by the construction above. Only $r=c_n, x>b_n$ remains to decide if $n+1$ suffices. Put
$$
 x_* =4-3/c_n=(n+5)/(n+2).
$$
On this boundary the minimal atom-free APH order is $n+1$ for $b_n<x<x_*$, and $n+2$ for $x>b_n, x\ge x_*$. For $x=b_n$ it is $n$.

To prove necessity, extract the independent fastest exponential as above from any atom-free APH of order at most $n+1$. At unit mean, $b=1$ gives the exponential law, which satisfies $r=c_n$ only at $n=1,x=b_1$. Otherwise $0<b<1$. The ratio inequality applies to each residual path and then to the mixture by Cauchy's inequality. Using $EZ=1-b, EZ^2=x-2b$ gives $m_3\ge M_A(b)$. The exact difference satisfies
$$
 (1-b)(M_A(b)-c_nx^2)=b\left[x(c_nx+3-4c_n)+b(4c_n-3x)\right].
$$
The bracket is affine in $b$, with values $x c_n(x-x_*)$ at zero and $c_n(x-2)^2$ at one. For $x\ge x_*$ both are nonnegative and at least one is positive except at $n=1,x=2$, already excluded. Thus the target cannot occur with $n+1$ atom-free phases, including at the crossover itself. Conversely, for $b_n<x<x_*$, family A has $M_A(b)<c_n x^2$ at small positive $b$, and the joined families reach arbitrarily large thirds. They attain equality exactly. An atom-free representation of order $n$ would have to be ordinary Erlang, contradicting $x>b_n$. For all $x>b_n$, family A with $b\downarrow0$ gives atom-free approximants with the first two moments fixed even where exact matching needs $n+2$.

Every boundary triple is realized by a zero-modified Erlang with probability $b_n/x$ of positivity, and the ratio inequality at order $n-1$ proves its PH order is $n$ (positive mean suffices at $n=1$). For an example below the crossover, take $n=2$ and a probability $15/16$ of starting two mandatory phases of mean $8/15$, with absorption at zero otherwise. Its moments $(1,8/5,256/75)$ are also realized by an atom-free exponential of mean $3/5$ followed with probability $3/5$ by two phases of mean $1/3$. Here $x=8/5$ lies strictly between $3/2$ and $7/4$, so three atom-free phases are minimal. At the other extreme, a half-zero, half-unit-exponential law has moments $(1/2,1,3)$, $x=4,r=3/2$. It requires exactly three atom-free acyclic phases.

## Reproduction

Run the exact arithmetic verifiers with the Python standard library. The checks run with optimization enabled.

```sh
python3 -B -O gate.py
python3 -B -O verify.py
python3 -B -O independent.py
python3 -B -O rational_example.py
```

The [prior-art search](prior-work.md) preserves the original search output. The [audit](audit.md) describes independent checks and the scope of the literature comparison.
