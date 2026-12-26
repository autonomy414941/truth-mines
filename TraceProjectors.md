# Removing the complementary geometric terms in symmetric-power beyond endoscopy

## 1. Results

Write \(S_{2h}=S_{2h}(\mathrm{SL}_2(\mathbb Z))\), \(h\ge2\). Use the Hecke operators \(T_n\) divided by \(n^{h-1/2}\) (we denote the resulting operators by \(T_n\) below). Fix a normalized eigenform \(f\in S_{2h_0}\). We consider all the Dirichlet coefficients of a symmetric-power Euler product, including prime powers. We keep the theta split at 1 and apply Poisson summation in the trace variable as in Warade, arXiv:2609.01990v1, §§8–10, at the Eisenstein residue. Define

* \(B\) to be the Poisson zero frequency **plus** the whole nonelliptic side, including the identity,
* \(N\) to be the sum of the nonzero frequencies.

Precise formulas, also for twists and insertions, follow in §2. The two sums are taken coefficient by coefficient. This matters for the meaning of the assertion about \(N\).

**Theorem 1 (simultaneous isolation).** Given integers \(K,R\ge1\) and any real \(A\ge1\), there is a finite linear combination of full-level holomorphic trace formulas, with one fixed polynomial in finitely many \(T_p\) inserted throughout, with the following properties. For every \(1\le k\le K\) and every unitary cuspidal \(\tau\) on \(\mathrm{GL}_r/\mathbb Q\), \(1\le r\le R\), including all ramification, use the basic coefficients of \(\mathrm{Sym}^k\otimes\tau\). Then

1. \(B_{k,\tau}(n)+N_{k,\tau}(n)=a_{k,\tau}(n)\) exactly, where \(a_{k,\tau}\) are the coefficients of the finite \(L(s,\mathrm{Sym}^k f\times\tau)\).
2. The Dirichlet series of \(B_{k,\tau}\) continues holomorphically to a neighborhood of \(\Re s\ge-A\), of polynomial growth on closed vertical strips there. In particular, for \(V\in C_c^\infty(0,\infty)\), \(X\ge1\),
   \[
   \sum_n B_{k,\tau}(n)V(n/X)
      \ll_{f,K,R,A,V} C(\tau)^{(k+1)(A+1/2)}X^{-A}.
   \tag{1}
   \]
   Here \(C(\tau)\) is the usual analytic conductor at height zero. Neither assertion so far requires any symmetric-power lifting theorem.
3. At primes, for a constant \(c>0\),
   \[
    N_{k,\tau}(p)
      =a_{k,\tau}(p)+
      O\!\left(|a_\tau(p)|\exp[-c\log p/\log\log(3p)]\right).
   \tag{2}
   \]
   This is a pointwise assertion, again independent of higher functoriality.
4. Using Newton–Thorne and Rankin–Selberg theory one obtains
   \[
   \sum_n N_{k,\tau}(n)V(n/X)=
   \sum_{\rho}X^\rho\widehat V(\rho)
      \operatorname{Res}_{s=\rho} L(s,\mathrm{Sym}^k f\times\tau)
    +O_{f,K,R,A,V}(C(\tau)^{(k+1)(A+1/2)}X^{-A}).
   \tag{3}
   \]
   Here \(\widehat V(s)=\int_0^\infty V(x)x^s\,d^\times x\). The sum is empty unless \(r=k+1\) and \(\tau\simeq(\mathrm{Sym}^k f)^\vee|\det|^{iu}\), when it consists of \(\rho=1-iu\).

The construction can be made away from any prescribed finite set of insertion primes, with constants then depending on that set. The same test works for the basic coefficients at the insertion primes themselves. In particular a genuine Rankin–Selberg pole in (3) is carried by the nonzero frequencies alone.

**Theorem 2 (a small quintic test).** For \(f=\Delta\), \(k=5\) and all \(r\le3\), there is an explicit version of assertions 1 and 2, and of (3) with empty main term, on \(\Re s>-1/9\). Use
\[
 P=\left(\frac{2-T_2}{2+3/(4\sqrt2)}\right)^3.
\]
Use the weights \(2h=12,4,6,8,10,14\), put \(\alpha_h=h-1/2\), \(c_6=1\), and take the **unique** real coefficients on the other five weights with
\[
 \sum_h c_h\alpha_h^{2j+1}=0,\qquad 0\le j<5.
 \tag{4}
\]
In the displayed weight order the coefficients are
\(1,33/5,-11,44/5,-4,-7/65\).
For fixed \(\tau\) the two smoothed errors are \(O_{\tau,V,\epsilon}(X^{-1/9+\epsilon})\). The assertion (2) is not needed here. For a pure odd power the prime diagonal is absent anyway.

The analytic input for (1) involves only degree \(r\) standard \(L\)-functions and the Riemann zeta function. In particular the geometric reduction for the explicit fifth power uses only degrees at most three. We make no inference of a functional equation from the disappearance of poles. Formula (3) is an estimate for a grouped geometric sum obtained using known functoriality. A direct estimate from the oscillations of its nonzero frequencies would be a different result.

**Theorem 3 (limitation).** No single nonzero finite combination of the above kind with a common nonzero Hecke multiplier can make \(B_{k,1}\) regular at 1 for an unbounded set of positive integers \(k\). This already holds for arbitrary real coefficients on finitely many distinct weights. The dependence on the finite power cutoff in Theorem 1 is necessary.

A short exact-arithmetic supplement checks the five cancellations, finite instances of the root and averaging identities including powers of 2, and the Satake expansions. The proof is independent of the checks.

The point of the comparison is the freedom to insert an operator while preserving the exact desired trace. The constant and first-order cancellation of the usual kernels, investigated in the companion audit of the unmodified split, does not by itself remove the other poles. Powers of \(2-T_p\) remove all local singularities at the common collision. The even-power obstruction away from the collision is handled by separating point evaluations from atomless measures, not by an assumption on the sign of a zeta ratio.

## 2. Trace and Poisson normalizations

We specify the proof at the level of individual Hecke operators, so no interchange of residues with an infinite geometric sum is assumed. At determinant \(n\) the Eichler–Selberg formula (e.g. Altuğ, arXiv:1512.09249, §3 and Lemma 4.1) is
\[
 \mathrm{tr}_{2h} T_n=
 \sum_{t^2<4n} \theta_h(t/(2\sqrt n))\,L(1,t^2-4n)
 -\tfrac12\sum_{ab=n}\min(a/b,b/a)^{\alpha_h}
 +\frac{\alpha_h}{6\sqrt n}\mathbf1_{n=\square}.
 \tag{5}
\]
Here \(\theta_h(\sin u)=(-1)^h\cos((2h-1)u)/\pi\) for \(|u|<\pi/2\). For \(\delta<0\) a discriminant,
\[
 L(s,\delta)=\sum_{f'^2\mid\delta}' (f')^{1-2s}L(s,\chi_{\delta/f'^2}),
 \qquad \chi_D(l)=(D/l)
\]
with the Kronecker symbol, and the prime restricts the quotient to \(0,1\bmod4\). We now use \(b\) in place of \(f'\). Put
\[
 h_a(x)=e^{-a^2 x^2}+x\Gamma(1/2,x^2/a^2),\qquad
 x=\frac{\sqrt\pi\,l b^2}{\sqrt{|\delta|}} .
\]
For any \(a>0\),
\[
 L(1,\delta)=\sum_{b^2\mid\delta}'\sum_{l\ge1}
 \frac{\chi_{\delta/b^2}(l)}{bl}h_a(x).
 \tag{6}
\]
Indeed \(\Lambda(s)=(|\delta|/\pi)^{(s+1)/2}\Gamma((s+1)/2)L(s,\delta)\)
is entire and invariant under \(s\mapsto1-s\). For \(\delta=Dm^2\) with \(D\) fundamental this follows from the odd primitive quadratic functional equation and invariance of
\[
 m^{s-1/2}\sum_{b\mid m} b^{1-2s}\prod_{p\mid m/b}(1-\chi_D(p)p^{-s}).
\]
To see the latter, expand the product in squarefree \(u\mid m/b\) and pair \(b\) with \(m/(ub)\) for each \(u\). Mellin inversion of
\(\Lambda(1+2z)a^{-2z}/z\) on \(\Re z>0\), with factor \(\pi/|\delta|\), proves (6) by moving the line left past 0 and using the residue. More explicitly the original line gives the exponential term. The negative of the shifted integral on \(\Re z<-1/2\), after \(v=-z-1/2\) and reflection, gives \(x\Gamma(1/2,x^2/a^2)\) by the transform \(\Gamma(1+v)/(v+1/2)\). Their sum is (6).

Use \(a=1\) in this paper. Put \(e(z)=e^{2\pi i z}\) and
\[
 \mathrm{Kl}_{l,b}(\nu,n)=
 \sum_{\substack{t\bmod 4lb^2\\ b^2\mid t^2-4n\\(t^2-4n)/b^2\equiv0,1\ (4)}}
 \chi_{(t^2-4n)/b^2}(l)e\left(\frac{\nu t}{4lb^2}\right).
\]
For each \(\nu\in\mathbb Z\) the corresponding term of the first sum of (5) is
\[
 \frac{\sqrt n}{2}\sum_{b,l\ge1}\frac{\mathrm{Kl}_{l,b}(\nu,n)}{b^3l^2}
 \int_{-1}^1\theta_h(y)
 h_1\left(\frac{\sqrt\pi\,lb^2}{2\sqrt{n(1-y^2)}}\right)
 e\left(\frac{-\nu\sqrt n y}{2lb^2}\right)dy .
 \tag{7}
\]
This follows by periodic Poisson summation in \(t\). For fixed \(n\) the weight extended by zero is smooth and flat at both ends. Integration by parts at least twice bounds the frequency sum absolutely, with any polynomial losses in \(l,b\) absorbed by \(e^{-c_n l^2 b^4}\). Thus \(B\) at \(T_n\) is (7) for \(\nu=0\) plus the last two terms of (5), and \(N\) is (7) summed over \(\nu\ne0\).

For a unitary cusp \(\tau\), take its standard local reciprocal roots \(\beta_{p,1},\dots,\beta_{p,r}\), padded by zeros if necessary, with the convention \(L_p(s,\tau)=\prod_j(1-\beta_{p,j}p^{-s})^{-1}\). In the normalized Hecke algebra with determinant character one, define \(D_{k,\tau}(p^d)\) by the Satake polynomial
\[
 [z^d]\prod_{a\in W_k}\prod_{j=1}^r(1-\beta_{p,j}X^a z)^{-1},
 \quad W_k=\{k,k-2,\dots,-k\},\quad T_p\longmapsto X+X^{-1}.
 \tag{8}
\]
Extend multiplicatively to integers. Define \(B_{k,\tau}(n),N_{k,\tau}(n)\) by expanding
\(P D_{k,\tau}(n)\) linearly in \(T_m\), applying the two rules following (7), and summing in \(h\) with coefficients \(c_h\). This is finite except for the absolutely convergent series in (7). Because \(f\) is unramified at every finite place, tensoring with its \(k\)-th symmetric power multiplies the standard roots on inertia invariants in the kernel of monodromy exactly as in (8), including at ramified primes of \(\tau\). The coefficients of degree \(d\) in (8) have total absolute Hecke mass bounded by \((kd+1)\binom{(k+1)r+d-1}{d}p^{d/2}\) up to a harmless absolute factor, by the local unitary classification and the expansion \(X^j+X^{-j}=T_{p^j}-T_{p^{j-2}}\) for \(j\ge2\). The extra finite test causes only fixed losses. All initial Dirichlet manipulations can consequently start arbitrarily far to the right.

## 3. Two kernels by averaging roots

Let \(\xi(s)=s(s-1)\pi^{-s/2}\Gamma(s/2)\zeta(s)/2\), and define
\[
 E_h(w)=\frac{\xi(4w)}{\xi(-2w)}
 \frac1{\alpha_h+w}\prod_{j=0}^{h-3}
             \frac{3/2+j-w}{3/2+j+w},\qquad
 H_h(w)=-\frac{\alpha_h}{\alpha_h^2-w^2}.
 \tag{9}
\]
For the zero frequency and the middle term of (5), respectively, the answer at \(T_n\) is
\[
  \int_{(0)} E_h(w)n^w\sigma_{-2w}(n)\frac{dw}{2\pi i},
  \qquad
  \int_{(0)} H_h(w)n^w\sigma_{-2w}(n)\frac{dw}{2\pi i}.
 \tag{10}
\]
The second identity is ordinary Mellin inversion of \(\min(y,y^{-1})^{\alpha_h}\). We give details of the first, in particular the place 2.

For a discriminant \(\delta\), allowing zero, put
\[
 A_m(\delta)=\sum_{lb^2=m,\ b^2\mid\delta}' b\,\chi_{\delta/b^2}(l),
 \quad R_m(\delta)=\#\{x\bmod 2m:x^2\equiv\delta\bmod 4m\}.
\]
Both are multiplicative in \(m\). For the second use the forced parity of \(x\), and for the first note that stripping a square coprime to the relevant prime preserves its local symbol. At each prime \(p\), writing subscripts \(e\) for \(p^e\), we have
\(R_e=A_e+A_{e-1}\) for \(e\ge1\). For units this is the root count \(1+\chi_\delta(p)\), since \(\chi^e+\chi^{e-1}=1+\chi\) for \(\chi=\pm1\). At 2 the unit roots modulo \(2^{e+2}\) number four if \(\delta\equiv1\bmod8\) and zero otherwise, and the count is halved modulo \(2^{e+1}\). If \(p\mid\delta\), then \(R_1=1,A_1=0\). For \(e\ge2\) both sequences satisfy the recursion \(p\) times the term at \(e-2,\delta/p^2\) when the quotient is an integral discriminant, and are zero otherwise. For \(R_e\) at 2 this is just \(x=2y,\ y^2\equiv\delta/4\bmod 2^e\). At \(e=2\) use \(A_1(\delta)=0\) for the missing term. This proves the claim inductively.

For \(\delta=t^2-4n\), average over \(t\bmod 4m\). Writing \(x=t+2u\), we get
\[
 \operatorname{av}_t R_m(t^2-4n)
  =\frac1m\#\{u,v\bmod m:uv=n\bmod m\}
  =\sum_{d\mid(m,n)}\frac{\varphi(m/d)}{m/d}.
\]
Here \(v=-t-u\). The recursion gives the factor \(\zeta(z)/\zeta(2z)\) between the Dirichlet series of \(R\) and \(A\). Hence
\[
 \frac14\sum_{b,l\ge1}
   \frac{\mathrm{Kl}_{l,b}(0,n)}{b^{2z+1}l^{z+1}}
  =\sum_{m\ge1}\frac{\operatorname{av}_t A_m(t^2-4n)}{m^z}
  =\frac{\zeta(2z)}{\zeta(1+z)}\sigma_{-z}(n).
 \tag{11}
\]
It suffices to argue first for \(\Re z>2\).

In (7) Mellin-invert \(h_1(x)\) in \(x^2\). Its transform at \(v=w-1/2\) is
\(\Gamma(v)(1+v/(v+1/2))\). By beta integration with \(y=\sin u\),
\[
 F_h(w)=\int_{-1}^1\theta_h(y)(1-y^2)^{w-1/2}dy
 =-\frac{\Gamma(1+2w)\cos(\pi w)}{\pi 2^{2w}}
    \frac{\Gamma(\alpha_h-w)}{\Gamma(\alpha_h+1+w)}.
\]
The right side is interpreted by continuation at removable points. Substitution of (11) with \(z=2w\) leaves
\[
 2(\sqrt\pi/2)^{1-2w} \Gamma(w-1/2)\frac{2w-1/2}{w}
 F_h(w)\frac{\zeta(4w)}{\zeta(1+2w)}= E_h(w).
\]
Use gamma reflection and \(\xi(1+2w)=\xi(-2w)\) for the last equality. Formula (9) is holomorphic on the closed right half-plane, meaning locally across each point of its boundary. It decays exponentially times a strip-dependent polynomial there, by Stirling, the classical bound \(1/\zeta(1+it)\ll\log(2+|t|)\) for \(|t|\ge1\) and the zero-free line. This justifies moving from a line right of 1 to 0 and proves (10).

Now \(n^w\sigma_{-2w}(n)\) is exactly the simultaneous evaluation \(T_p\mapsto p^w+p^{-w}\), by the normalized Hecke recurrence. There is no plethysm sum left to estimate. Denote this evaluation on \(P\) by \(P(w)\). Write \(E=\sum c_h E_h,\ H=\sum c_h H_h\). Assume \(\sum c_h\alpha_h=0\) to kill the identity at each \(T_n\). Equations (8)–(10) give
\[
 \mathcal B_{k,\tau}(s)=\int_{(0)} P(w)(E(w)+H(w))
          \prod_{a\in W_k} L(s-aw,\tau)\frac{dw}{2\pi i}.
 \tag{12}
\]
Here and below \(L\) denotes the finite part. The integral identity starts in a right half-plane by absolute convergence. For single operators (10) also gives a divisor bound, hence no issue with growth of the separately grouped frequencies in (7), using (5) and Deligne for the total.

## 4. Choosing the test

Choose an integer \(M\ge1\) so large that
\[
  2M+1>(K+1)R(A+1/2)+(K+1)^2(A+2).
 \tag{13}
\]
Add \(M\) distinct weights \(2h\ge4\) other than the target. Take \(c_{h_0}=1\), and solve \(\sum c_h\alpha_h^{2j+1}=0\) for \(0\le j<M\). Invertibility is Vandermonde in the positive distinct \(\alpha_h^2\). Thus the identity is killed and \(H(w)=O((1+|\Im w|)^{-2M-2})\) in bounded vertical strips away from its poles.

Choose finitely many primes separating the normalized Hecke eigensystems on all the weights, outside any prescribed finite set, by strong multiplicity one. A further such prime \(q\) can be taken with \(\lambda_f(q)\ne2\). Indeed equality forces \(\sqrt q\) into the fixed Hecke field of \(f\), possible for only finitely many primes. Choose \(L\) with \(2L\ge K\). Work in the real polynomial algebra of these Hecke operators and require
\[
 P=(2-T_q)^L Q,\qquad P(f)=1,\qquad P(g)=0\quad(g\ne f)
 \tag{14}
\]
on the finitely many chosen spaces. Include the conditions
\[
 \begin{split}
 &\int_{\mathbb R} P(it)(E(it)+H(it))\,dt=0,\\
 &\int_{\mathbb R} P(it)(E(it)+H(it))
             \prod_{j=1}^m |\zeta(1+2jit)|^2\,dt=0
        \qquad(1\le 2m\le K).
 \end{split}
 \tag{15}
\]
These are real conditions by conjugation. After factoring as in (14), the densities applied to \(Q\) are integrable even at zero, by \(2L\ge2m\), and integrable at infinity by (9). Push each forward by \(t\mapsto(2\cos(t\log p))_p\) for the chosen primes. The pushforwards are finite atomless measures. Indeed even one coordinate has countable fibers. No assertion of joint absolute continuity in this cube is needed.

There is a simultaneous solution. On polynomials, no nonzero combination of distinct evaluations at the Hecke points is a combination of those measures. Otherwise Stone–Weierstrass on \([-2,2]^d\), with \(d\) the number of primes, gives equality of the measures, contradicted by the atoms. The Hecke points are in this cube by Deligne. Discard dependent integral conditions and prescribe the values of \(Q\) at **all** points, including zero at extra points where \(2-T_q\) already vanishes. Linear independence of the remaining functionals gives surjectivity onto the finite-dimensional list of values. This proves existence with a finite polynomial. It also allows the simpler one-variable interpolation after multiplication by any fixed separating polynomial projector.

By (14) and full-level multiplicity one the trace is exactly the coefficient of the single form \(f\). This proves assertion 1.

## 5. Holomorphy and bounds

For standard finite \(L\)-functions of unitary cuspidal representations use Godement–Jacquet, the functional equation and the usual vertical strip bounds. For clarity, on \(\Re s=-A\), \(A\ge1\), one has
\[
 |L(-A+it,\tau)|\ll_{r,A}
 C(\tau)^{A+1/2}(1+|t|)^{r(A+1/2)}.
 \tag{16}
\]
Indeed the reflected Euler product at \(1+A\) is bounded uniformly by local unitarity, and the gamma ratios satisfy this bound by Stirling. In real gamma notation the parameters have real parts \(>-1/2\), and the dual parameters are their conjugates as multisets. The ratio estimate is uniform for large positive real parts as well, by the gamma quotient estimate in a right half-plane. Reciprocal gamma zeros are harmless. This gives polynomial bounds throughout any slightly wider strip for each \(\tau\) after removing possible poles by the usual finite-order strip principle, using a slightly larger \(A\) still satisfying (13). It suffices here to interpolate between the two far boundaries with the larger exponent throughout.

If the standard \(L\)-function is entire, (13) now makes (12) normally convergent on the required half-plane and gives the bound (1) by Mellin inversion on \(-A\). The only other case is a norm twist of the trivial character. It suffices to treat \(\tau=1\), then translate \(s\) vertically. We give the details since using the imaginary-axis integral unchanged across \(\Re s=1\) would be incorrect.

For a kernel \(D=P E\) or \(P H\) put \(\epsilon=s-1\), \(Z(s,w)=\prod_{b\in W_k}\zeta(s-bw)\). Moving the line right to \(d\), \(0<d<\min_h\alpha_h\) small, gives on \(1<\Re s<1+d\)
\[
 \int_{(d)}D(w)Z(s,w)\frac{dw}{2\pi i}
 +\sum_{a\in W_k,\ a>0}\frac{D(\epsilon/a)}a
           \prod_{b\ne a}\zeta(1+(1-b/a)\epsilon).
 \tag{17}
\]
The expression continues across the middle line in \(|\Re s-1|<d\); keep a possible factor \(\zeta(s)\) outside the integral. The sign follows from residue \(-1/a\) in \(w\) and moving right. The contour justification uses the exponential bound for \(E\), or for \(H\) the bound in §4 and the classical strip bound \(O((1+|t|)^{\max(0,1-\sigma)+\eta})\) for zeta in a compact positive strip away from its pole, taking \(d,\eta\) small. The same estimates give polynomial growth in \(\Im s\) away from the poles on narrower strips.

For \(1-d<\Re s<1\), move the line back to zero in (17). The result there is the integral on zero plus
\[
 \sum_{a>0,\ a\in W_k}
 \frac{D(\epsilon/a)+D(-\epsilon/a)}a
     \prod_{b\ne a}\zeta(1+(1-b/a)\epsilon).
 \tag{18}
\]
It continues to the left in the desired strip. In checking singularities use the factor with \(b=a-2\in W_k\). With \(w=\epsilon/a\) this is exactly \(\zeta(1+2w)\). At \(w=-\alpha_h\) it kills the pole of \(H_h(w)\) by a trivial zero. More subtly,
\[
 E_h(w)\zeta(1+2w)=
 \frac{\pi^{1/2+w}\xi(4w)}{w(1+2w)\Gamma(1/2+w)}
 \frac1{\alpha_h+w}\prod_{j=0}^{h-3}\frac{3/2+j-w}{3/2+j+w}
 \tag{19}
\]
has no pole except at 0. The reciprocal gamma cancels all the indicated negative half-integers. In particular there is no pole coming from a nontrivial zero of the completed zeta denominator. For \(E_h(-w)\) the argument is already in the right half-plane. All these elliptic residue terms decay exponentially times a strip-dependent polynomial as \(|\Im s|\to\infty\). The hyperbolic residue terms on \(\Re s=-A\) are bounded as well. For \(|\Im s|\ge1\) each zeta factor in (18) costs at most \((1+|\Im s|)^{(K+1)(A+2)}\) up to constants, by the functional equation and standard strip bounds. The extra margin in (13) absorbs all of them in \(H\). On compact subsets use removability. Thus on \(-A\) the integral on zero and (18) together satisfy a bound \(O((1+|\Im s|)^{(k+1)(A+1/2)})\). This proves exactly the conductor exponent of (1) after vertical translation for norm twists. For all \(s\) with \(\Re s<1\) the elliptic part alone admits (18) without a restriction on the left edge.

At \(s=1\) all the explicit residues in (17) are regular, since \(P(w)=O(w^{2L})\) and the product of the other zetas has pole order \(k\le2L\). The only remaining issue is \(\zeta(s)\) outside the integral for even \(k\). Its residue in the full expression is (15), second line, divided by \(2\pi\). To see this, take \(s\downarrow1\) on the original line after dividing by \(\zeta(s)\). Near \(w=it=0\) the majorant is \(O(|t|^{2L-k})\) and the tails are absolutely integrable uniformly. This proves holomorphy. Mellin inversion and contour shift now give (1).

For (2) apply (10) at \(D_{k,\tau}(p)=a_\tau(p)T_{p^k}\). The term with \(a=0\) in the character \(\sum_{a\in W_k}p^{aw}\) integrates to zero by (15). For \(a\ne0\) move the hyperbolic integral a fixed small distance in the direction opposite the sign of \(a\); the multiplier is bounded in this strip. For the elliptic integral one can move right by a fixed small amount, or left to
\(\Re w=-c_0/\log(3+|\Im w|)\) with \(c_0>0\) sufficiently small, according to the sign. This follows from the classical de la Vallée Poussin zero-free region with the reciprocal bound in a smaller region, applied to \(1+2w\) in (9). At zero use the completed expression. On this curve the kernel is exponentially decreasing up to a polynomial. Splitting at \(|\Im w|=\log(3p)\) proves (2).

For (3) now apply Newton–Thorne, arXiv:1912.11261, Theorem A, and the usual Rankin–Selberg theorems of Jacquet–Piatetski-Shapiro–Shalika and Moeglin–Waldspurger. The finite \(L\)-function has exactly the asserted possible pole. In the exceptional case a completed pole at \(-iu\) does not survive in the finite part, because the archimedean tensor with the contragredient contains the trivial parameter before twisting. On \(\Re s=-A\) the same argument as (16) applies. At finite places the conductor is \(q(\tau)^{k+1}\) because the first factor is unramified. At infinity, tensoring with a fixed tempered Weil parameter gives analytic conductor \(\ll_{f,k,r} C(\tau)^{k+1}\), directly by the real and complex gamma shifts. Equivalently decompose into the one- and two-dimensional Weil summands, whose integral weights change by bounded amounts and whose imaginary shifts change by bounded amounts. The reflected product is bounded absolutely by temperedness of the first factor and local unitarity of the second. Shifting the smoothed full series and subtracting (1) proves the claim.

## 6. The explicit test and the obstruction

The weights other than 12 in Theorem 2 have no cusp forms, by the full-level dimension formula. The normalized eigenvalue of \(T_2\) at \(\Delta\) is \(-24/2^{11/2}=-3/(4\sqrt2)\). Thus the inserted trace gives exactly the required eigenvalue. In (17) a zero of order six at \(w=0\) kills the order-five singularities. There is no central zeta. By (4), \(H(it)=O((1+|t|)^{-12})\). For a fixed cuspidal twist, in \(-1/9<\sigma\le 1\), the standard finite \(L\)-factor on a vertical line costs at most
\[
 (1+|t|)^{r\max(1/2-\sigma,\, (1-\sigma)/2)+\eta}
\]
up to constants on compact substrips, away from a pole, by the functional equation and convexity. There are six factors. Since \(18(1/2+1/9)=11\), the integral on zero converges on the left side of the collision throughout the claimed open strip. The residue formulas have polynomial growth there, which is sufficient at fixed \(\tau\). This proves Theorem 2 by the same contour argument. Its estimates with \(X^{-1/9+\epsilon}\) are for fixed twist. The assertion about the complementary terms does not use the known quintic transfer.

Finally put \(D=P(E+H)\) and let \(D_e(w)=(D(w)+D(-w))/2\). If not identically zero, write \(D_e(w)=d_j w^{2j}+O(w^{2j+2})\), \(d_j\ne0\). For \(k>2j\), set \(s=1+\epsilon\), rescale \(w=i\epsilon t\), and obtain
\[
 \lim_{\epsilon\downarrow0}\epsilon^{k-2j}\mathcal B_{k,1}(1+\epsilon)
  =\frac{(-1)^j d_j}{2\pi}
    \int_{\mathbb R}\frac{t^{2j}dt}
     {\prod_{a\in W_k,\ a>0}(1+a^2t^2)}
 \tag{20}
\]
whenever \(k\ge2j+1\), which ensures convergence since the denominator degree is then at least \(2j+2\). A possible identity term, when the moment conditions are dropped, is regular near 1. Indeed at primes its uninserted contribution is zero for odd \(k\) and \(p^{-k/2}\) up to a constant for even \(k\). Higher powers have polynomial coefficients in the exponent by (8), and expanding a fixed Hecke insertion affects only finitely many Euler factors. To justify (20), truncate first to \(|\Im w|\le\delta\), bound the pole factors by \(O(1/|\epsilon-aw|)\) there, and use dominated convergence after rescaling. The complementary integral is \(O(1)\) for odd \(k\), \(O(1/\epsilon)\) for even \(k\), negligible in both cases.

If \(D_e\) were identically zero near 0, then, since \(P\) is even and not zero, \((E(w)+E(-w))/2=-H(w)\) along the whole imaginary axis by analytic continuation. A rational function with exponential decay there must vanish. The distinct poles of the \(H_h\) then force every \(c_h=0\). This proves Theorem 3. For a nonzero polynomial in independent \(T_p\) the evaluation \(P(w)\) is not identically zero, by Laurent expansion and unique factorization.

## 7. Context and scope

Warade's Theorem 10.2 concerns the dominant elliptic term. See also Altuğ, arXiv:1512.09249, §§3–4 for the standard representation. The fixed-test pole question for all powers is pursued in the separate trace-pole manuscript of w-4f06. The distinguishing statements here are the simultaneous preservation of the exact spectrum and removal of the entire complementary obstruction, the twisted and prime versions, and the impossibility of one common finite test for unbounded powers. This is a full-level holomorphic result. In particular neither a converse theorem for general Maass representations nor an unconditional proof of their fifth-power automorphy is claimed.

More precisely, the comparison target is Langlands's beyond-endoscopic removal of unwanted terms while retaining the desired spectrum. Compare Warade, arXiv:2609.01990v1, pp. 3–4 and Theorem 10.2 (dominant term and the prediction for the other terms), Cheng, arXiv:2605.20719 (standard representation), and arXiv:2607.25383 (symmetric square in the ramified simple trace formula). The method here preserves level one and an individual unramified eigenform. A supercuspidal local test at a finite prime would remove that eigenform. The claim concerns arbitrarily many prescribed powers and all twists in a prescribed rank range, with the same fixed test and a quantitative complementary estimate. It does not assert that the unmodified terms in any of those works obey (1).
