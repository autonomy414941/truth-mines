# Locating all subextremal crossings

Use the notation of [Separation](Separation.md), with $0<q<1$, $k>0$ and $l=-hk$ integral. The indices $i$ and $j$ always start at zero. All statements below concern the stationary scalar equation.

## 1. Reduction to a short parameter interval

From (2) in the original divergence form, a nontrivial locked solution requires $U+W<0$ somewhere. Otherwise the energy pairing would give zero base gradient, which suffices by decay. The horizon phase is regular and the same boundary estimates as in Separation apply. In view of the angular inverse in (2), this sign test is precisely the geometric test in the [statement](README.md).

Set $L=a+1/a>2$. We have
$$
 z=\frac{b-a^3}{a(1-ab)},\qquad -q^2<z<1-2q,\qquad
 h^2=\frac{L^2p}{(1+z)^2}=1+\frac{(L^2-4)z}{(1+z)^2}.
$$
As $W\ge-p$, it suffices for exclusion to show $U>p$.

* If $z\le0$, then $q+zX\ge |z|(1-qX)$. Indeed the minimum of the difference is at $X=1$ and is $q+z(2-q)>q(1-q)^2$. Hence $U\ge(1-qX)/(1-X^2)>1/2$, while $p\le\min(q^2,(1-q)^2)\le1/4$.
* If $0\le z\le3/4$, then
$$
   U\ge \left(1-\frac{z^2}{(1+z)^2}\right)
                  \frac{1+\sqrt{1-q^2}}2,\qquad
   p\le (1+z)^2/4 .
$$
The first estimate uses the minimum of $(1-qX)/(1-X^2)$. For $0\le z\le1/2$ use $q\le1/2$ and $p\le9/16$. For $1/2\le z\le3/4$ use $q\le1/4$ and $p\le49/64$. In both cases $U>p$.

This proves $z>3/4$ and $h>1$ as necessary conditions. For fixed $h>1$ one has the one-to-one parametrization
$$
 L=\sqrt{4+(h^2-1)(1+z)^2/z},\qquad
 q=(1-z)/L,\quad a+1/a=L,\quad b=(a-q)/(1-aq),\qquad 0<z<1.        \tag{6}
$$
Choose $a<1$. Then $q<1/L<a$ so $0<b<a$. These formulas and their smooth inverse also give coordinates when $h$ varies.

## 2. Spectral domains

For the pure angular problem use the closure of the quadratic form on compactly supported smooth functions, with the bounded lower-order part added back. Precisely the same convention is used for the radial problem. At a simple zero of $P$ or $Q$ the kinetic energy is equivalent to $\int t|u'|^2 dt$ in distance $t$ to the endpoint. Substitution $t=r^2$ gives the radial $H^1$ and $L^2$ norms on a plane disc. The only additional unbounded terms at these endpoints are nonnegative multiples of $1/t$ up to bounded additions. Hence both form domains embed compactly in $L^2$ by Rellich compactness. The closures give the finite-energy branches. For clarity, bounded functions in the finite-energy domain can be cut off at cost tending to zero by a linear cutoff in $\log t$ on $[\epsilon^2,\epsilon]$, and truncation approximates general finite-energy functions. Endpoints with shrinking axial angle have Frobenius exponents $\pm |k|/2$ in $1\mp X$ and $\pm |l|/2$ in $1-v$. The bounded branch is the positive power times an analytic function. At a zero label, or at $v=0$ for the locked problem, the repeated exponent zero has one analytic branch and the logarithmic solution has infinite energy. These assertions follow by the indicial equation and reduction of order using reciprocal leading coefficient. In particular they justify the angular projection for arbitrary labels in Separation. The eigenspaces are simple by the endpoint condition and the constant Wronskian. The eigenfunction of index $j$ has $j$ interior zeros. Here is a direct oscillation argument. Zeros are simple in the interior and finite in number by the endpoint expansions. The pieces on the nodal intervals, extended by zero, give a trial space of dimension one more than the number of interior zeros, with constant Rayleigh quotient. Min-max and simplicity give at most $j$ zeros. A higher eigenfunction must have a zero in every open nodal interval of the preceding function. Otherwise take both real and positive there. The Wronskian $P(f g'-f'g)$, using $Q$ instead in the radial case and $g$ for the higher eigenfunction, decreases strictly. It is nonpositive at the left endpoint and nonnegative at the right, by the interior zeros or vanishing endpoint Wronskian. This is impossible. Induction gives the lower bound.

A smooth decaying scalar in (1) gives a bounded $f$ even at the missing corner $X=-1,v=1$, since $F$ is comparable to $\rho^{-2}$ there. To verify the tensor product form domain, set $t=1+X+1-v$. Test (5) against $\eta^2\bar f$ where $\eta=0$ on $t\le\epsilon$ and $\eta=1$ on $t\ge2\epsilon$ with derivative $O(1/\epsilon)$. At the other boundaries ordinary smoothness gives the regular branches or smooth polar behavior. The potential is bounded below and $P,Q=O(t)$ in the transition. The integral of $(P+Q)|\eta'|^2|f|^2$ is $O(\epsilon)$. Cauchy's inequality on the cross terms proves finite form energy. The same cutoff then converges in form norm. The bounded branch and axial powers admit the one-variable cutoffs above, so $f$ is in the closure of compactly supported functions in the rectangle for the sum of the forms. Its weak equation extends to the whole form domain. The products of the two orthonormal bases diagonalize this sum, by applying the one-variable forms to slices or by integration by parts on tests followed by density.

Conversely any product with $A_i+B_j=0$ produces a smooth solution using $F$ and the angular character. The regular endpoint expansions are convergent in the squared polar radii after removal of the indicated axial powers. They match smooth Cartesian functions with their Fourier factors, also at corners. At the horizon the radial branch extends analytically and has nonzero constant term, and no singular stationary angular phase occurs. At infinity the field is $O(\rho^{-2-|k|-|l|})$. There are only finitely many pairs for fixed labels and fixed subextremal parameters, by compactness and lower bounds.

At $z=3/4$ all eigenvalue sums are strictly positive. To see this directly on compactly supported tests, undo the factor $F$ in (2). The unweighted quadratic form for (5) becomes the nonnegative weighted kinetic energy of $u=F f$ plus $k^2\int(U+W)|f|^2$. Use the uniform positive gap of §1 and pass to the form closure.

## 3. Monotonicity at fixed $h$

Divide each of the two operators by $p$. For $3/4\le z<1$, $0<q\le1/8$ and
$$
 0<s=-dq/dz\le1/2,\qquad dp/dz=1-2qs>0 .
$$
Indeed $L'/L=-(1-4/L^2)(1-z)/(2z(1+z))$ and (6) gives the bounds. The form of $B/p$ decreases since $q$ decreases, $p$ increases and the negative term $-k^2v/(v+q)$ decreases. For $A/p$ define
$$
 Df=(1-2qs)f-p(\partial_z f-s\partial_q f),\qquad w=1-qX .
$$
The required polynomial signs are
$$
      Dw>1/4,\qquad DU>1/2,\qquad D(U-qX)>1/2 .                    \tag{7}
$$
Here and only here $D$ denotes this operator. For reproducibility the following finite calculation certifies (7).

1. Subtract the right sides. For the last two expressions multiply by $(1+z)^3 w^2(1-X^2)$ and cancel. This is positive in the open angular interval.
2. Take $s=0,1/2$ since dependence on $s$ is affine. Use boxes $q\in[0,1/8]$, $z\in[3/4,1]$, and $X\in[-1,0],[0,1]$, with the whole $[-1,1]$ for the first expression.
3. In each variable of degree $n$ on $[c,d]$ replace its monomial of degree $i$ by the vector with entries
$$
      \sum_{r=0}^{\min(i,j)}
            \binom{i}{r}\frac{\binom{j}{r}}{\binom nr} c^{i-r}(d-c)^r ,
                     \qquad 0\le j\le n .
$$
These are the Bernstein coefficients, by binomial expansion and degree elevation. The resulting 1,312 tensor entries have minimum $1/128$ by the exact [calculation](check.py). Thus (7) holds, including the sign required for $k=1$.

As $D(k^2U-qX)>k^2/2$, the derivative of $A/p$ is bounded above in form sense by $-k^2/(2p^2)$ times the identity. At any interior parameter the form domains are fixed on its neighborhood and the coefficients are analytic as bounded forms there. For instance, use the graph norm of a fixed form with a large constant added, and invert the shifted form by a Neumann series. The resulting compact resolvent is analytic and its simple eigenvalues vary analytically by the spectral projections. Thus
$$
          \frac{d}{dz}\frac{A_i(z)+B_j(z)}{p}
                          \le -\frac{k^2}{2p^2} .                  \tag{8}
$$
One can also use min-max directly for the integrated version. In particular each zero is transverse.

## 4. Limits at extremality

As $z\to1$, $q\to0$, $p\to1$ and the angular form stays on the same domain. The coefficients differ from those at the limit by $O(q)$ relative to the form with a fixed positive shift. Thus $A_i=\Lambda_i(k)+O_i(q)$ for fixed labels. For the radial part,
$$
                    \lim_{z\to1} B_j=1/4-k^2
                       \qquad\text{for every fixed }j.              \tag{9}
$$
Indeed $Q\ge v^2(1-v^2)$ and $W\ge-p$. On compactly supported tests,
$$
 \int \big(v^2(1-v^2)|f'|^2+2v^2|f|^2\big)\,dv
   =\int\left((1-v^2)|vf'+f/2|^2+(1/4+3v^2/4)|f|^2\right)\,dv .
$$
This gives the lower bound by closure. For the upper bound put $s_0=-\log v$, $f=v^{-1/2}g(s_0)$. This substitution preserves $L^2$. On the middle third of $[0,\log(1/q)]$ the radial kinetic form becomes $\int(1+o(1))|g'+g/2|^2 ds_0$ and its potential is $-k^2+o(1)$ uniformly. Use $j+1$ disjoint, smoothly dilated bumps of widths tending to infinity in this interval and min-max. This proves (9).

Combining the two limits with (8) proves existence and uniqueness exactly when $\Delta_i>0$, including exclusion at equality. The strict order in $j$ follows from simplicity, and $z_{ij}\to1$ since at every smaller fixed parameter the radial eigenvalues tend to infinity. Only finitely many $i$ qualify by angular compactness. For the first eigenvalue the function $(1-X^2)^{k/2}$ is the positive ground state of the angular limit with the last term $-k^2(1-X^2)/4$ omitted, with eigenvalue $k(k+1)$. Its mean of $X^2$ in squared amplitude is $1/(2k+3)$ by integration of $\partial_X[X(1-X^2)^{k+1}]$. Hence
$$
       k(k+1)-k^2/4\ \le\ \Lambda_0(k)\
                   \le k(k+1)-k^2/4+k^2/(4(2k+3)).
$$
The left bound excludes $k\le4$. For $k=5+r$, $r\ge0$, multiplying the gap from the right bound up to $k^2-1/4$ by $4(2k+3)$ gives $2r^3+24r^2+76r+27>0$. This proves the exact threshold and the countability assertion.
