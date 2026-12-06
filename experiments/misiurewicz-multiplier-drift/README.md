# Multiplier drift and the location of hyperbolic components at Misiurewicz parameters

For the complex family $f_c(z)=z^d+c$ of integer degree $d\ge2$, fix a strictly preperiodic critical orbit and a preimage of $0$ close to its eventual repelling cycle. The classical return construction gives a sequence of superattracting centers $c_n$. In degree two, the geometric progression tangent to these centers misses the corresponding components by a distance asymptotic to **a positive constant times $n$ component diameters**. We identify the constant through the derivative of the repelling multiplier, prove it never vanishes on the marked quadratic cycle, and give the correction that puts the prescribed parameters inside the components. In every degree $d\ge3$, the uncorrected progression itself lies inside the marked components for all sufficiently large $n$.

## Reusable core & next barrier

The exact center equation is $H(c_n)=\lambda(c_n)^{-n}$. Its two small variables are $t=\lambda_*^{-n}$ and $nt$. Finite-field reduction proves $\lambda'_*/2^r$ is a unit above $2$ for the quadratic landing cycle of period $r$. These two facts turn a known upper bound for the error into a sharp displacement law. The full quadratic Mandelbrot copy and the inverse multiplier chart of its central component have a common relative correction with coefficient $-3\alpha\lambda'_*/\lambda_*$. A real change of coordinate with derivative modulus $O(h\log(1/h))$ straightens the centers exactly, and this modulus is optimal.

All constants concern a fixed landing and a fixed return branch. Extending control to recurrent critical orbits would require estimates as the landing and branch vary. These results leave density of hyperbolicity for the complex quadratic family and for general rational maps open. Primary comparisons and independent reviews are in [the audit](audit.md).

## Marking a sequence of centers

Write $c_*$ for the base parameter, $k$ for the exact preperiod of $0$, $r$ for the least period of its eventual cycle, and $a_*=f_{c_*}^k(0)$. Continue $a_*$ as $a(c)$ and write $\lambda(c)=(f_c^r)'(a(c))$, $\lambda_*=\lambda(c_*)$. The cycle is repelling. Choose its local Koenigs coordinate $\phi_c$ with $\phi_c(a(c))=0$, $\phi_c'(a(c))=1$, and inverse $\psi_c$. These charts depend holomorphically on $c$, as follows also by linearizing the contracting inverse branch. Use a fixed small disk about zero in the linearizing coordinate, with the intermediate $r$ images of its dynamical neighborhood disjoint from $0$ up to the return.

Choose any $b_*\ne a_*$ in this neighborhood with $f_{c_*}^h(b_*)=0$. Choose the first hitting time $h$ and put $b(c_*)=b_*$. Such points occur arbitrarily near $a_*$: the backward orbit of the nonexceptional point $0$ accumulates on the Julia set (equivalently, apply Montel's theorem to a neighborhood of the repeller omitting the backward orbit). No intermediate iterate of $b_*$ equals $0$, so the finite inverse branch $b(c)$ is holomorphic. Put

$$
 A(c)=\phi_c(f_c^k(0)),\quad B(c)=\phi_c(b(c)),\quad
 H(c)=A(c)/B(c),\quad s=A'(c_*),\quad \alpha=B(c_*)/s .
$$

Here $s\ne0$. Indeed, the critical relation $f_c^{k+r}(0)-f_c^k(0)$ has a simple zero at this exact portrait by unicritical transversality. In the dynatomic formula of Hutz and Towsley all relations with preperiod $k-1$ or with a proper divisor of $r$ in place of $r$ are nonzero here by minimality. The periodic-critical factors are nonzero as well, so the full relation has the same order of vanishing as their exact-portrait polynomial. In a neighborhood of $a(c)$ the function $f_c^r(z)-z$ has simple zero $a(c)$ and its complementary factor takes value $\lambda_*-1$. This gives simplicity of $A$ and $H$. [Hutz–Towsley, Theorem 1.1 and its proof](https://arxiv.org/pdf/1309.4048)

For all large $n$ let $t=\lambda_*^{-n}$, $N=k+rn+h$. We will construct a center $c_n$ at which $0$ makes $n$ turns in the linearizing chart between entry and exit at $b(c_n)$. Denote its hyperbolic component by $\Omega_n$. Define $\ell=\lambda'(c_*)/\lambda_*$ and $\beta=[w^2](H^{-1}(w)-c_*)$, where $[w^j]$ denotes a Taylor coefficient.

## The center and its arithmetic coefficient

**Center expansion.** There is a holomorphic germ $X(t,u)$ at $(0,0)$, with $X(0,0)=\alpha$, such that $c_n=c_*+tX(t,nt)$. In particular,

$$
 c_n=c_*+\alpha t+(\beta-n\ell\alpha^2)t^2+O(n^2|t|^3).
 \tag{1}
$$

The absolutely convergent expansion $c_n=c_*+\sum_{j\ge0}P_j(n)t^{j+1}$ has $\deg P_j\le j$, with

$$
 [n^j]P_j(n)=\frac{(-1)^j(j+1)^j}{(j+1)!}\alpha^{j+1}\ell^j .
 \tag{2}
$$

The degree is exactly $j$ whenever $\ell\ne0$.

**Proof.** In the chosen chart the return condition is precisely $\lambda(c)^n A(c)=B(c)$. Put $z=c-c_*$, $h_0(z)=H(c_*+z)/z$ and $L(z)=\log(\lambda(c_*+z)/\lambda_*)/z$, using the logarithm zero at the base. After removing the singularities, $h_0(0)=1/\alpha$, $L(0)=\ell$. The equation for $x=z/t$ becomes

$$
 x h_0(tx)=\exp[-u x L(tx)],\qquad u=nt .
$$

The derivative with respect to $x$ at $(x,t,u)=(\alpha,0,0)$ is $1/\alpha$. The implicit function theorem supplies $X$ and uniqueness near $x=\alpha$. At $u=0$ it gives the inverse series of $H$. At $t=0$ it gives $X=\alpha\exp(-u\ell X)$, whose coefficients follow by Lagrange inversion applied to $uX$. Grouping the convergent Taylor series by total degree gives (1) and (2). On a smaller bidisk the error after total degree $J$ in $X$ is $O((|t|+|u|)^{J+1})$. With $J=1$, multiplying by $t$ gives the remainder in (1).

At this solution all intermediate coordinates $\lambda(c_n)^{j-n}B(c_n)$, $0\le j\le n$, stay in the chart. The entry orbit before time $k$ avoids a return to $0$ by continuity of the finitely many nonzero orbit points. The middle segment avoids $0$ by construction, and the finite exit itinerary first visits $0$ at its last step. Thus $N$ is the exact period.

**Multiplier derivative in prime-power degree.** If $d=p^e$ and $v$ is any valuation of $\mathbb Q(c_*)$ above $p$, normalized by $v(p)=1$, put $Q(c)=\prod_{j=0}^{r-1}f_c^j(a(c))$. Then

$$
 v(Q(c_*))>0,\qquad v(Q'(c_*))=0,\qquad
 v(\lambda'(c_*))=er+(d-2)v(Q(c_*)),\qquad
 v(\ell)=-v(Q(c_*)).
 \tag{3}
$$

In particular $v(\lambda'(c_*)/2^r)=0$ in degree two. The derivative here follows the periodic cycle under variation of $c$, including off the critical relation.

**Proof.** The parameter is integral by the monic critical relation, and its cycle points $z_j=f_{c_*}^{k+j}(0)$ are integral. Reduction of $z^d+c_*$ is a permutation of the finite residue field (a Frobenius power followed by translation). The reduced cycle therefore contains the reduction of $0$. Two distinct periodic points in this cycle cannot have the same residue. If $x\equiv y$ then the divided difference of $x^d-y^d$ reduces to $d\bar x^{d-1}=0$. A nonzero difference would gain valuation on iteration, contradicting periodicity. Thus exactly one cycle point has positive valuation, and none is zero in characteristic zero. Differentiating along the cycle gives $z'_{j+1}=1+d z_j^{d-1}z'_j$. Solving around the circle divides by $1-\lambda_*$, a unit, so each $z'_j$ is integral and reduces to $1$. In the derivative of the product only the term omitting the unique zero residue survives. Differentiating $\lambda=d^rQ^{d-1}$ now proves (3).

**A quadratic entry derivative.** The same local computation also gives $v(s)=2+v(f_{c_*}^{k-1}(0))$ for every $v$ above $2$. In particular, the two derivatives used in (1) can both be certified within the quadratic family. To see this, $k\ge2$ since the only preimage of the critical value is $0$. Write $u(c)=f_c^{k-1}(0)$ and let $b_-(c)$ be the point immediately preceding $a(c)$ on the periodic cycle. At the base, $u=-b_-\ne0$, since $k$ is minimal. Thus $s=2u(u'+b_-')$. Write $w(c)=f_c^{k-2}(0)$ and let $y(c)$ be the periodic predecessor of $b_-(c)$. The reduced map is injective and the two images have the same residue, so $\bar w=\bar y$. We have $(u'+b_-')/2=1+w w'+y y'$. For $k>2$ both input derivatives are $1$ modulo the prime. For $k=2$ both input values reduce to zero. In either case the right hand side is a unit, proving the valuation.

## Comparing the displacement to the component width

Write $E=[w^d]\phi_{c_*}(f_{c_*}^k(w))$, $U_c(y)=f_c^h(\psi_c(y))$, $D=U_{c_*}'(B(c_*))$, $a_0=DE$, and $b_0=Ds$. These constants are nonzero. In fact $f_c^k(w)=f_c^{k-1}(c+w^d)$ and the marked entry orbit avoids $0$ after its initial step. The exit inverse is regular as well.

**Window theorem.** For $d=2$ the inverse multiplier parametrization $\chi_n:\mathbb D\to\Omega_n$, $\chi_n(0)=c_n$, satisfies

$$
 \frac{\chi_n(\mu)-c_n}{t^2}
 =
 \frac{\mu/2-\mu^2/4}{a_0b_0}
       (1-3\alpha\ell\,nt)+O(|t|).
 \tag{4}
$$

Here $\chi_n$ extends holomorphically to a fixed neighborhood of the closed unit disk. The error for this extension is uniform there and on a slightly smaller neighborhood for its first derivative. For every $d\ge3$ there exists $\epsilon>0$ such that

$$
 B(c_*+\alpha t,\epsilon |t|^{d/(d-1)})\ \subset\ \Omega_n
 \quad(n\ \text{sufficiently large}).
 \tag{5}
$$

**Proof.** Choose any $\tau^{d-1}=t$ and write $c=c_n+t\tau v$, $w=\tau\xi$. For bounded $(v,\xi)$ all the middle iterates stay in the chart. Indeed their last linearizing coordinate differs from $B(c_n)$ by $O(|\tau|+n|t\tau|)$ and their predecessors contract. The scaled return is exactly

$$
 T_{n,v}(\xi)=\tau^{-1}U_c\!\left(\lambda(c)^n
          \big(A(c)+E(c)w^d+O(w^{2d})\big)\right),
 \tag{6}
$$

where $E(c_*)=E$. Subtract the identity $U_c(B(c))=0$ before expanding. Since $t\lambda(c_n)^n\to1$, the phase term divided by $\tau$ tends to $E\xi^d$. The parameter term $(\lambda(c)^n A(c)-B(c))/\tau$ tends to $s v$: the additional derivative $n(\lambda'/\lambda)B(c_n)$ contributes $O(n|t|)$ after scaling. Taylor expansion, or Cauchy estimates on larger compact sets, gives local uniform convergence, with derivatives, to $a_0\xi^d+b_0v$. For small fixed radii in $\xi$ and $v$ this limit is a strict contraction in $\xi$ mapping the phase disk into its interior, uniformly for $v$ in its disk. This persists for the scaled return, giving an attracting cycle throughout a disk about $c_n$ of radius a fixed multiple of $|t|^{d/(d-1)}$. These parameters are in $\Omega_n$ by connectedness and persistence. For $d>2$, (1) gives $n|t|^2=o(|t|^{d/(d-1)})$, proving (5).

In degree two take $\tau=t$, $M_n=\lambda(c_n)^n$, $m_n=\lambda'(c_n)/\lambda(c_n)$, $D_n=U'_{c_n}(B(c_n))$. Expansion of (6) on bounded sets gives

$$
 T_{n,v}(\xi)=a_n\xi^2+b_n v+O(|t|),\qquad
 a_n=tD_n M_n E(c_n),\quad
 b_n=tD_n\{M_n A'(c_n)+n m_n B(c_n)-B'(c_n)\}.
$$

For the error bound, $\lambda(c)^n/\lambda(c_n)^n=1+O(n|t|^2)$ and the second $c$ derivative of $\lambda(c)^n A(c)-B(c)$ in this window is $O((n+1)/|t|+n^2)$. The argument of $U_c$ differs from $B(c)$ by $O(|t|)$, so the quadratic Taylor remainder there contributes $O(|t|)$ to the scaled return. The phase Taylor remainder and the variations of $E(c)$ and $U'_c(B(c))$ also fit this bound. Cauchy estimates give the same error order after differentiation on smaller compact sets. By (1),

$$
 tM_n=1+\alpha\ell\,nt+O(|t|),\quad
 a_n/a_0=1+\alpha\ell\,nt+O(|t|),\quad
 b_n/b_0=1+2\alpha\ell\,nt+O(|t|).
$$

For the quadratic model $a_n\xi^2+b_nv$, solving the fixed point and multiplier equations gives $\xi=\mu/(2a_n)$ and $v=(\mu/2-\mu^2/4)/(a_nb_n)$. The Jacobian of the two equations with respect to $(v,\xi)$ has determinant $2a_nb_n$, even at $\mu=1$. The uniform implicit function theorem continues this graph for (6) over, for instance, $|\mu|\le 3/2$, with an $O(|t|)$ error on that disk. Concretely, the inverse model Jacobians are uniformly bounded there, and the perturbed equations and their derivatives are uniformly close on a fixed tube. The local graphs glue by uniqueness in the tube. At $\mu=0$ the solution is $(0,0)$. Near zero the solution therefore gives the inverse of the exact period-$N$ multiplier. The global quadratic multiplier parametrization and the identity theorem identify it on the full open unit disk. Inverting $a_nb_n$ proves (4). [Quadratic multiplier parametrization, §3.3, Definition 3.11](https://d-nb.info/964996537/34)

Let $K$ be the image of the closed unit disk by $(\mu/2-\mu^2/4)/(a_0 b_0)$, and $\Delta=\operatorname{diam}K>0$. Uniform convergence gives $\operatorname{diam}(\Omega_n)/|t|^2\to\Delta$. Consequently (1) and (3) give the sharp geometric obstruction

$$
 \lim_{n\to\infty}
 \frac{\operatorname{dist}(c_*+\alpha t,\Omega_n)}
      {n\,\operatorname{diam}(\Omega_n)}
 =\frac{|\ell\alpha^2|}{\Delta}>0 .
 \tag{7}
$$

The same limit holds for every holomorphic predictor $g(t)=c_*+\alpha t+O(t^2)$. Including the full quadratic term $(\beta-n\ell\alpha^2)t^2$ instead puts the predictor inside the component by the trapping disk proved above. Equation (7) addresses the marked component only. From (4), the area satisfies

$$
 \frac{\operatorname{area}(\Omega_n)}{|t|^4}
 =\frac{3\pi}{8|a_0b_0|^2}
       \big(1-6\operatorname{Re}(\alpha\ell\,nt)+O(|t|)\big).
$$

Indeed integrate the squared modulus of the chart derivative on the unit disk. For nonreal $t$ the displayed real correction may vanish along a subsequence.

## The entire small Mandelbrot copy

The same correction locates every point in a marked small Mandelbrot set simultaneously, including parameters on its boundary. Let $\mathcal M$ be the quadratic Mandelbrot set. For each large $n$ there is a straightening parametrization $\Phi_n:\mathcal M\to\mathcal M_n$ of the return copy, with $\Phi_n(0)=c_n$, such that

$$
 \sup_{\eta\in\mathcal M}
 \left|\frac{\Phi_n(\eta)-c_n}{t^2}
      - \frac{\eta}{a_0b_0}(1-3\alpha\ell\,nt)\right|=O(|t|).
 \tag{8}
$$

It extends to a quasiconformal map of the plane of dilatation $1+O(|t|)$. Thus the logarithmic change in size and rotation is common to the full copy. The straightening sends every superattracting parameter of the model to the corresponding superattracting parameter of the return. This includes a uniform position estimate over unbounded internal periods. For the entire copy the limit in (7), with both occurrences of the component replaced by $\mathcal M_n$, is $|a_0b_0\ell\alpha^2|/\operatorname{diam}(\mathcal M)$. Indeed (8) gives the limiting diameter, and the distance to the copy differs from the distance to its center by at most that diameter.

To prove (8), apply the affine changes $\zeta=a_n\xi$, $\eta=a_nb_n v$ to (6) in degree two. On any fixed bidisk the resulting family is $\zeta^2+\eta+O(|t|)$, holomorphic in both variables, with derivative zero at the marked point $\zeta=0$ for every parameter. Choose the radius larger than ten. McMullen's perturbation lemma gives a homeomorphism $\eta\mapsto\widetilde\Phi_n(\eta)$ from $\mathcal M$ to the connectedness locus of the quadratic-like restrictions. It moves each point by $O(|t|)$, gives the hybrid equivalences, and extends to the plane with dilatation $1+O(|t|)$. Returning to the original parameter gives $\Phi_n=c_n+t^2\widetilde\Phi_n/(a_nb_n)$, proving (8). The model parameter zero corresponds uniquely to the return with its marked critical point fixed, at $\eta=0$. Indeed $\widetilde\Phi_n(0)=O(|t|)$ and the normalized critical value has parameter derivative $1+O(|t|)$ near zero, so this zero is locally unique on a uniform disk. The bounded critical orbit of each restriction gives a bounded orbit under $f_c$, hence its parameter lies in $\mathcal M$. All constants are uniform in $\eta$ for this fixed marking. [McMullen, Lemma 4.2 and the proof of Theorem 4.1](https://people.math.harvard.edu/~ctm/home/text/papers/muniv/muniv.pdf)

## Optimal regularity of an exact change of coordinates

For each marked branch there is a real $C^1$ local coordinate at $c_*$ sending every sufficiently late center $c_n$ exactly to $t$. Its derivative has modulus of continuity $O(h\log(1/h))$. In degree two no local real $C^1$ diffeomorphism with derivative modulus $o(h\log(1/h))$ can bring $F(c_n)$ within $O(|t|^2)$ of $F(c_*)+DF(c_*)[\alpha t]$, where $F$ denotes the coordinate.

Indeed put $y=H(c)$ and $\Lambda(y)=\lambda(H^{-1}(y))$. The explicit coordinate in the $y$ plane is

$$
 S(y)=y\exp\!\left[-\log|y|\,
          \frac{\log(\Lambda(y)/\lambda_*)}{\log|\Lambda(y)|}\right],
 \qquad S(0)=0 .
$$

At a center $\log|y|=-n\log|\Lambda(y)|$, giving $S(y)=t$ exactly. The smooth quotient in the exponent is $O(|y|)$ and has bounded first and second derivatives near zero. Differentiation gives $DS(0)=I$, $DS(y)-I=O(|y|\log(1/|y|))$ and $D^2S(y)=O(1+\log(1/|y|))$ off zero. For two points at distance $h$, use the bound relative to zero when either lies within $2h$ of zero, and integrate the Hessian along their segment otherwise. This proves the asserted modulus and the inverse function theorem gives a local diffeomorphism. Conversely, a coordinate $F$ with the smaller modulus has remainder $o(|z|^2\log(1/|z|))$ after its real differential at $c_*$. In (1) the distance between $F(c_n)$ and $F(c_*)+DF(c_*)[\alpha t]$ is bounded below by a positive multiple of $n|t|^2$, since the real differential has positive least singular value and $\ell\alpha^2\ne0$. This proves the lower bound even for a nonconformal differential.

## A check at the real endpoint

At $c_*=-2$ the landing fixed point is $2$, $\lambda_*=4$, $\ell=-1/6$, $s=-8/3$ and $E=-4$. Here $\psi(z)=2\cosh\sqrt z$ is entire in $z$. On the positive-real preimage branch of $0$, take $B=-\pi^2/(4\cdot4^h)$ for large $h$. Then $U_{c_*}(y)=\psi(4^h y)$ and $D=2\cdot4^h/\pi$. Writing $N=n+h+2$, $q=4^{-N}$ and $J=3\pi^2/2$, the formulas for this fixed $h$ become

$$
 c_n=-2+Jq+(N J^2/6+O(1))q^2,\qquad
 \chi_n'(0)=3\pi^2 q^2(1+(N J/2+O(1))q).
$$

The real interval verifier encloses roots and their inverse multiplier derivatives directly from iterates. The algebra verifier checks the residue computation and the coefficient recurrence independently. See [verification details](audit.md).
