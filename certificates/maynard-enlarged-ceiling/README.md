# A certificate for the enlarged Maynard constant at 49

The claim is `PairCertificate ε` for every $0\le\varepsilon<1$ as defined in [Statement.lean](../../TruthMines/Results/MaynardEnlargedCeiling/Statement.lean) (and reduced in [PairBound.lean](../../TruthMines/Results/MaynardEnlargedCeiling/PairBound.lean) / [Solution.lean](../../TruthMines/Results/MaynardEnlargedCeiling/Solution.lean)). The resulting upper bound is $19999/5000$ simultaneously for $2\le k\le49$. The [statement and prior work](../../TruthMines/Results/MaynardEnlargedCeiling/README.md) explain the significance of the threshold.

## 1. What the Lean theorem needs

Write $\Delta^k_a=\{t\ge0:\sum t_i\le a\}$, $B=1-\varepsilon>0$, $d=2\varepsilon/B$ and $\sigma=9999/10000$. The numerator is the sum, over $i$, of the integrals over $\Delta^{k-1}_B$ of the squared fiber integrals of $F$ on $\Delta^k_{1+\varepsilon}$. The denominator is the integral of $F^2$ on the latter simplex. This is [Polymath8b, Theorem 3.12](https://arxiv.org/pdf/1407.4897#page=15), with the ordinary simplex included at $\varepsilon=0$.

It is convenient to express lengths in units of $B$. Put $f(x)=x/(x+1/50)$. The parameters of the one-variable problem satisfy

$$0\le R\le1,\qquad f(1-R)\le S\le\frac{47(1-R)}{1-R+47/50},\qquad 0\le x\le R. \tag{1}$$

Here $R$ is the length left after fixing the coordinates other than a pair. Their sum is $1-R$ and the sum of their $f$-values is $S$. The lower bound follows by replacing each denominator by $1-R+1/50$. The upper bound follows from concavity after padding with zeros up to 47 entries. Lean proves both inequalities directly.

Let $l=R-x$ and $s=S+f(x)$. We specify two scalar functions $A(l,s)$ and $C(l,s)$, depending also on $d$. Define

$$ W(x)=4x+\frac{3l+d}{48}
 + \left(x-\frac{1-l}{48}\right)A(l,s)
 + \left(f(x)-\frac{s}{48}\right)C(l,s). \tag{2}$$

The dependence of $W$ on $R,S,d$ is implicit. For each fixed $d$ we need a positive Borel function $h(R,S,x)$ satisfying

$$\int_0^{\min(R,R+d-x)} h(R,S,y)\,dy \le \sigma W(x)h(R,S,x) . \tag{3}$$

The choice must work for every $x$ in (1), with the same function throughout each fiber. All the constructions below give bounded functions of $x$ for fixed admissible $R,S,d$.

**Binding to Lean.** In the notation of `PairCertificate`, take

$$p(L,s)=A(L/B,s),\qquad q(L,s)=B C(L/B,s),\qquad
g(r,S,X)=h(r/B,S,X/B).$$

Extend $g$ by 1 outside the domain in (1). Then `share B X` is $f(X/B)$. With $r=BR$ and $X=Bx$, the Lean allowance is $B\sigma W(x)$. In the integral of `row` the indicator cuts the endpoint from $r+2\varepsilon-X$ to its minimum with $r$. Substitution $Y=By$ and division by $h(R,S,x)>0$ give exactly (3). This specifies every field of the certificate.

### Why the scalar inequality suffices

This paragraph summarizes the part proved in Lean. At each point of the enlarged simplex call coordinate $i$ active when its complementary sum is at most $B$. For each active pair use the ratio $r_{ij}=h(R,S,t_i/B)/h(R,S,t_j/B)$ and put $r_{ii}=1$. Write $G_i=\sum_{j\ \mathrm{active}}r_{ij}$. The reciprocal relation $r_{ij}r_{ji}=1$ gives $\sum_{i\ \mathrm{active}}G_i^{-1}\le1$. Indeed for $z_i=1/G_i$, summing $2z_iz_j\le r_{ij}z_i^2+r_{ji}z_j^2$ gives $(\sum z_i)^2\le\sum z_i$.

Fix the complementary coordinates of $i$ and pad them to 48 with zeros. Now $l$ and $s$ are fixed and the sum of (2) over the 48 positions is $4+d-l$. Both corrections cancel. Dummy positions contribute nonnegatively by (3). The diagonal fiber has length $B(l+d)$ and each other contribution to the integral of $G_i$ is at most $B\sigma W(x)$. Thus

$$\int G_i \le B\{l+d+\sigma(4+d-l)\}
  =4-(1-\sigma)B(4+d-l)\le 4-2(1-\sigma).$$

The last inequality uses $l\le1$ and $B(2+d)=2$. Weighted Cauchy–Schwarz bounds the square of the fiber integral by $(\int G_i)(\int F^2/G_i)$. Fubini and the reciprocal row-sum inequality complete the proof for every admissible $F$.

## 2. The two exterior ranges

### Small dilation, $0\le d\le3/125$

Take $A=-d$ and $C=0$, giving $W(x)=(4-d)x+((3-d)l+2d)/48$. For $R>0$ rescale $x=Rt$ and put $v=\min(1,d/R)$. Then

$$W(Rt)/R \ge w_v(t)=\frac{372+250v+23484t}{6000}.$$

The kernel condition becomes $t+u\le1+v$ on the unit square. Let $N$ be the grid size, $j/N\le v\le(j+1)/N$ and $a_i=372N+250j+23484i$. In panel $i$ the mass of $du/w_v(u)$ is at most either of

$$3000(1/a_i+1/a_{i+1}),\qquad 6000/\sqrt{a_i a_{i+1}}.$$

The first is the trapezoidal bound for a convex function. For the second apply Cauchy–Schwarz on the rescaled unit panel to the reciprocal of the linear interpolant of $a_i,a_{i+1}$. Its mean square is $1/(a_i a_{i+1})$.

For $t$ in panel $i$, at most the first $\min(N,N+j+1-i)$ panels can meet the integration interval in positive length. `exterior.py` sums these prefix masses times a positive integer vector, rounding each summand upwards. The square-root version uses one plus the integer square root of the floored squared term. Starting at the constant vector $10^{12}$, it checks the final vector is strictly below $\sigma$ times the preceding one in every component, on every $j$. The two runs use $(N,\text{passes})=(400,6),(352,7)$. If $U_i$ denotes the penultimate vector, use $h(R,S,Rt)=U_i/w_v(t)$. The checked inequality gives (3). At endpoints use the panel on the right, except at 1, where the last panel applies.

### Large dilation, $d\ge21/100$

Set $A=21/100$ and $C=0$. For $R>0$,

$$ W(Rt)/R\ge (107+6629t)/1600.$$

This follows from the nonnegative remainder $(d-21/100)/48$ in (2). On the entire unit interval the integral of the reciprocal of the displayed affine bound is

$$\frac{1600}{6629}\log\frac{6736}{107}<\sigma.$$

`exterior.py` checks the exponential inequality by the degree-16 positive Taylor sum at $\sigma\,6629/1600$. It also checks a 4096-panel upper trapezoid sum by integer rounding. Use $h(R,S,x)=1/(\sigma W(x))$. For $R=0$ in either exterior range take $h=1$. The integral vanishes and $W(0)\ge0$.

## 3. A rational weight in the central range

Use $3/125\le d\le21/100$. Either choice is valid at a common endpoint. Set

$$u=\frac{l-3/20}{l+3/20},\qquad z=\frac{49}{600}s-1,\qquad e=10d-9/10.$$

Read the 60 integers in `coefficients.txt` in order $c_{ijk}$, with $0\le i<4$, $0\le j<5$, $0\le k<3$ and $k$ varying fastest. With the Chebyshev polynomials $T_0=1,T_1=X,T_{j+1}=2XT_j-T_{j-1}$ set

$$P_i=\frac{1}{10^8}\sum_{j=0}^4\sum_{k=0}^2 c_{ijk}T_j(u)T_k(z),\qquad
A=P_0+e P_2,\qquad C=(P_1+eP_3)/48.$$

The dependence on the share statistic allows a different correction for two configurations with the same total length. Equation (2) makes this extra freedom compatible with an exact sum over coordinates. No optimizer or floating-point search is part of the verification.

Both verifiers establish $W>0$ and work with the measure $d\mu=dx/(\sigma W(x))$. It suffices to give a positive step function $U$ with

$$ \int_0^{\min(R,R+d-x)} U(y)\,d\mu(y) \le U(x). \tag{4}$$

Then $h=U/(\sigma W)$ gives (3).

### Full square, $R\le d$

Here $U=1$ works if $\mu([0,R])\le1$. For fixed $R,S,x$, $W$ is affine in $d$. Positivity at the two endpoints of $[\max(R,3/125),21/100]$ proves positivity in between. Convexity of $1/W$ then gives the mass bound throughout the interval. Both programs check $d=3/125$ for $0\le R\le3/125$ and $d=21/100$ for $0\le R\le21/100$. The remaining endpoint $d=R$ belongs to the next check, including equality. Even on a zero-length panel both programs check positivity before taking a reciprocal.

### Clipped square, $d\le R$

Take a low block $L_0=[0,d]$. Partition $[d,(R+d)/2]$ at increasing endpoints into blocks $L_1,\ldots,L_m$ and reflect them by $x\mapsto R+d-x$ to obtain $H_1,\ldots,H_m$. Let $a_j=\mu(L_j)$ and $b_j=\mu(H_j)$ for $j\ge1$ and let $a_0=\mu(L_0)$.

Two low blocks interact fully. Two high blocks meet the kernel only on a null set. A point of $L_i$ can interact with $H_j$ only for $i\le j$, up to endpoints. Include the entire boundary block when $i=j$. This is a pointwise upper bound on each row integral. Assign shared endpoints to either adjacent block, using the low side at the central point. For $d=R$ only $L_0$ is needed.

Compute

$$P_0^*=1,\quad Q_0^*=a_0,\qquad
Q_j^*=Q_{j-1}^*+a_jP_{j-1}^*,\qquad
P_j^*=P_{j-1}^*-b_jQ_j^*.$$

`forward.cpp` verifies $P_j^*>0$ throughout and $P_m^*>Q_m^*$. Set $U=1$ on $L_0$, $U=P_{j-1}^*$ on $L_j$ and $U=Q_j^*$ on $H_j$. The high row $j$ has integral at most $Q_j^*$. The low row $i\ge1$ has integral at most

$$Q_m^*+\sum_{j=i}^m b_j Q_j^*
    = Q_m^*+P_{i-1}^*-P_m^*\le P_{i-1}^*.$$

The same calculation with the high sum starting at 1 handles $L_0$.

`reverse.c` uses a different partition and sets $P_m^*=Q_m^*=1$. It computes $P_{j-1}^*=P_j^*+b_jQ_j^*$ and $Q_{j-1}^*=Q_j^*-a_jP_{j-1}^*$ backwards. It verifies positivity of every $Q_j^*$ and $Q_0^*>a_0P_0^*$. Use the same block values with $U=P_0^*$ on $L_0$. In this case the actual low prefix through index $j$ is at most $Q_j^*$, so the same argument proves (4). Either calculation alone suffices in this range.

### Choice of functions

Use the first enclosing cell in the small range and, for the central construction, the first successful leaf of the forward cover containing the parameters. Break ties by the fixed traversal order. Finite box membership and panel selection are Borel. For each fixed panel count the exact masses depend continuously on the parameters on its valid positive-weight domain, by rescaling the panel to $[0,1]$ and using continuity and local strict positivity of the denominator. Thus the recurrences define Borel functions. The entire construction gives a jointly Borel $h$. For each fixed admissible set of parameters there are finitely many panels and any positive continuous denominator on the compact fiber has a positive minimum. This gives the stated boundedness and interval integrability. The full-square interpolation uses $U=1$ and requires no measurable selection.

## 4. How the continuum is checked

No sampled maximum enters a proof decision. Every leaf either lies outside the parameter set or proves positive lower bounds over its whole closed box. A failed enclosure causes subdivision or a nonzero exit. A successful run covers the initial domain because every split visits both halves.

| Feature | `forward.cpp` | `reverse.c` |
| --- | --- | --- |
| Parameter cover | Dyadic boxes in $R,d,Z=49S/600-1$ with exact exclusions | Maps of the full unit cube |
| Arithmetic | Grid $2^{-42}$, downward coefficient rounding | Grid $2^{-40}$, nearest rounding |
| Evaluation | Direct Chebyshev, scaled $48\sigma W$ | Horner conversion in $u$, unscaled $\sigma W$ |
| Local partition of a unit interval | $i^2/N^2$ | $i(6i+N)/(7N^2)$ |
| Reciprocal | Geometric expansion with a bounded residual | Formal polynomial division with an independently computed residual |
| Row comparison | From ends to middle | From middle to ends |

For the forward cover, $0\le R\le1$, $0\le d\le1/4$ and $-1\le Z\le1$ contain all the clipped parameters in (1). Indeed $S\le47/(1+47/50)<1200/49$. The tests in `Box::outside` use the monotone endpoints of (1) and integer cross-multiplication. Evaluating outside the domain in a boundary box is harmless since its lower bound holds throughout. The full-square passes use the same share tests at fixed $d$. The centered share in (2) obeys $z=Z+49 f(x)/600$ and $s/48=25(z+1)/98$.

The reverse cover sets $d=3/125+(93/500)y$ and $R=d+(1-d)t$ for $0\le t,y\le1$. It sweeps all of (1) by linear interpolation between the lower and upper bounds on $S$ with the third cube coordinate. Each square pass uses $R=td$ at one fixed endpoint. These maps need no exclusions.

### Enclosure invariant

Each arithmetic value is a polynomial $P$ of total degree at most two in four independent variables on $[-1,1]$, plus an arbitrary error of absolute value at most $E$. Three variables describe the parameter box and one describes a panel. The sum of absolute coefficients plus $E$ bounds the absolute value. A lower bound subtracts the absolute nonconstant coefficients and $E$ from the constant term.

* Addition and subtraction add the error radii. Both products explicitly retain all 15 coefficients through degree two. For linear and quadratic coefficient norms $L_i,H_i$ the missing polynomial terms have norm at most $L_1H_2+H_1L_2+H_1H_2$. The error also pays for both input remainders times the other polynomial and their product. The reverse program pays for the remainder product twice. Rounding costs at most 15 last-place units forward and 8 in reverse.
* For a positive lower bound $x_{\min}$ and a constant reciprocal approximation $y$, the forward formula uses $D=1-xy$. Its enclosure for $y(1+D+D^2)$ is enlarged by $\|D\|^3/x_{\min}$, because the exact remainder is $D^3/x$. The reverse verifier makes a polynomial $Y$ by matching coefficients and adds $\|1-xY\|/x_{\min}$ from a fresh product. Both require a strictly positive denominator enclosure.
* To integrate on a panel, substitute its affine map from $[-1,1]$ and multiply by the panel length. Take the average by dropping odd terms in the local variable and replacing its square by $1/3$. Keep the full error radius and pay for rounding the average. The forward and reverse programs use the last and first variable respectively. This encloses each exact panel mass as a function of the remaining three variables.
* The recurrences operate on these enclosures. The comparison uses a lower bound for the final difference, including nonconstant terms and errors. All mesh choices are heuristics. A coarse mesh can only prevent certification.

### Integer safety and controls

The programs use signed 64-bit grid units and signed 128-bit products under GCC. They guard coefficient magnitudes and the sum of absolute polynomial coefficients plus remainder by $2^{57}$ units. Before the norm test, any 16-term sum of newly bounded components, including a small rounding allowance, is below $2^{63}$. Addition of two valid inputs has norm at most $2^{58}$. A convolution coefficient uses at most four products of size $2^{114}$. The tail bounds use products of subnorms with the same limit. Reciprocals and quotient bounds use widened numerators before division. The subdivision depths and grid lengths are bounded in the code. No floating-point decisions, transcendental libraries or untrusted stored acceptance flags enter either cover.

The standard-tier manifest builds both programs and runs seven checks. The first, `bind.py`, verifies the SHA-256 digests of `Statement.lean`, `Solution.lean`, `PairBound.lean`, and the entire project import chain `TruthMines/Results/TwinPrimeActiveTubeBounds/ActiveTubeReduction.lean`, `TruthMines/Results/TwinPrimeActiveTubeBounds/Statement.lean`, and `TruthMines/Core/NumberTheory/Sieve/MaynardVariational.lean`. This pins the admissible tests, marginal integrals and enlarged constant as well as the row hypothesis. If one of these files changes, re-audit the correspondence in section 1 and the project imports before updating any digest. The digest test detects source drift. The mathematical justification for (3) is the construction above.

The remaining checks verify the exterior ranges, require both covers to finish, and check three deliberate failures. The two nontrivial cover rejections use the same dimensionally valid file with the first numerator replaced by $400000000$. The exterior control tests an excessive contraction of $99/100$. Each control requires exit code 1 and a diagnostic from a failed inequality. Parser and timeout failures do not count as successful controls.

The two programs certify millions of parameter-dependent panel integrals using signed wide-integer arithmetic. Replaying the full subdivision and all coefficient convolutions by direct kernel reduction would be impractical. The external proof boundary consists of this explicit construction and the arithmetic programs. `PairBound.lean` checks the reduction from `PairCertificate` to the statement for arbitrary signed simplex tests. It does not declare the certificate as an axiom.
