# Two squareful summands and a k-full sum

For each integer $k\ge 2$, let $N_k(B)$ count ordered positive integer
triples $u+v=w\le B$ with $\gcd(u,v)=1$, both $u,v$ squareful and $w$
$k$-full. An integer is $k$-full if every prime dividing it occurs with
exponent at least $k$. The integer 1 is allowed.

[Asymptotic.lean](Asymptotic.lean) proves

$$
N_k(B)=C_k B^{1/k}+O_{k,\delta}(B^{1/k-\delta}),\qquad C_k>0,
$$

for every $0<\delta<1/(k(k+1)H_k)$, where
$H_k=4k(2k^2+13k+21)$. The Lean declarations are
`DihedralPoints.power_saving`, `constant_pos` and `asymptotic`.
The proof bounds the total absolute error in a decomposition by
three canonical coefficients before summing the main terms.

This is the $(2,2,k)$ family in
[Browning and Verzobio, equation (1.1) and the discussion on pages 1–3](https://arxiv.org/pdf/2608.24512#page=1).
The exponent is $1/2+1/2+1/k-1$. The order of the exponents matters
here. The $k$-full entry is the sum. For $k=2$,
[SquarefulTriples](../../SquarefulTriples/README.md) also determines the
predicted local factors and a negative secondary term.

## A finite descent with bounds uniform in the coefficients

Each $j$-full positive integer has a unique factorization $a x^j$ with
$x>0$ and all nonzero prime exponents of $a$ strictly between $j$ and
$2j$. Thus the three entries give a canonical label $f=(a,b,c)$.
The problem at a fixed label becomes

$$
a x^2+b y^2=c z^k,\qquad \gcd(a x^2,b y^2)=1,\qquad cz^k\le B.
$$

Allow both signs for $x,y$ and include the axes temporarily. Put
$m=ab$, $t^2=-m$ and $\alpha=ax+ty$ in the order $\mathbb Z[t]$.
Its norm is $ac z^k$.

1. [Grid](Grid.lean) and [Descent](Descent.lean) construct a nonzero
   $w=h\alpha+zq$ whose two coordinates have absolute value at most
   $\sqrt z$. The grid argument uses $\gcd(y,z)=1$.
   Write $Nw=zA$, so $1\le A\le 1+m$.
   Then $F=\alpha\bar w^k/z^k$ is integral. Indeed
   $\bar w^k-(z\bar q)^k$ is divisible by $\bar\alpha$.
   Consequently $NF=ac A^k$ and $\alpha=F(w/A)^k$.
2. Keep one multiplier for each distinct image on the order.
   [Representatives](Representatives.lean) proves disjointness away
   from zero. For any expression $\alpha=F\theta^k$ in $\mathbb Q(t)$,
   $NF\cdot\theta$ is integral over $\mathbb Z$.
   [IntegralLift](IntegralLift.lean) uses two traces to put
   $v=D\theta$ in the order for $D=2m\,NF$.
   [Multiplicity](Multiplicity.lean) proves that each represented
   point has exactly $|\mu_k(\mathbb Q(t))|$ such lifts.
3. The content $d$ of $v$ divides $D$. Away from $D$, the reduction of
   a primitive parameter cannot be nilpotent, by the trace and norm
   calculation in [Unramified](Unramified.lean).
   [Parameters](Parameters.lean) shows that the arithmetic conditions
   on the primitive pair $v/d$ depend only on its residue modulo
   $D^{k+2}$. The norm identity $A\,Nv=D^2 z$ gives a full ellipse.
4. [SampleCount](SampleCount.lean) and [ChartMass](ChartMass.lean)
   apply the primitive lattice estimate in each quadrant and bound the
   axes separately. The residue class of even one axial solution has
   positive density in an open quadrant. For $a=b=c=1$ the solution
   $(1,0,1)$ thus proves $C_k>0$ for every $k$.

With $W=abc$, $e_k=2k^2+13k+17$ and $B=X^{2k}$,
[SliceEstimate](SliceEstimate.lean) gives each label's positive count
$N_{k,f}(B)$ in the form $c_{k,f}X^2+O((2W)^{e_k}X^{3/2})$.
[PointBijection](PointBijection.lean) accounts for the four signs.

## Summing the infinite family

The residual exponents save a factor of $W$ in
[Radical](Radical.lean). Writing $R=\operatorname{rad}(uvw)$ and
$I=k(k+1)$ gives

$$
W R^I\le w^I w^{k+1}.
$$

In particular $W\ge T$ implies $R/w\le B^{1/k}T^{-1/I}$.
The uniform [abc ratio count](../../Core/NumberTheory/AbcCounting/RatioCount.lean) therefore
bounds the combined contribution of these labels by
$O_\epsilon(B^{1/k+\epsilon} T^{-1/I})$.
This bound applies at every auxiliary height too. Compare each block
$T\le W\le 2T$ at height $(2T)^{H_k}$, where summing the fixed-label
errors costs $O_k(1/T)$ after normalization. The resulting geometric
series proves [weighted total variation](Variation.lean)

$$
\sum_f W^\sigma |N_{k,f}(B)-c_{k,f} B^{1/k}|
 \ll_{k,\sigma,\delta} B^{1/k-\delta}
$$

for $\sigma\ge0$, $\delta>0$ and $\sigma+H_k\delta<1/I$.
[Constant](Constant.lean) proves absolute convergence of
$C_k=\sum_f c_{k,f}$ and of its moments for $0\le \sigma<1/I$.
