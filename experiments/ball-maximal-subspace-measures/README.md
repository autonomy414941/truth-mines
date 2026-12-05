# The ball maximal function on measures in low-dimensional subspaces

For a finite positive Borel measure \(\mu\) on \(\mathbb R^n\) let

\[
M_n\mu(x)=\sup_{r>0}\frac{\mu(\bar B(x,r))}{v_nr^n},\qquad v_n=|B^n|=\frac{\pi^{n/2}}{\Gamma(n/2+1)},
\]

be the centered Hardy–Littlewood maximal function over Euclidean balls, and let \(c_n\) be the best constant in

\[
t\,|\{x:M_n\mu(x)>t\}|\le c_n\,\|\mu\|\qquad(t>0).
\]

Testing finite measures instead of integrable functions does not change this constant ([Aldaz and Varona, arXiv:math/0207285](https://arxiv.org/abs/math/0207285), Theorem 2; for finite sums of point masses this goes back to de Guzmán).

Stein and Strömberg proved \(c_n=O(n)\) and asked whether \(c_n\) is bounded independently of \(n\) ([Ark. Mat. 21 (1983)](https://doi.org/10.1007/BF02384314), Theorem 3 on p. 264; the question is repeated in Stein's 1986 ICM address, Problem (a) on p. 203). Spector and Stockdale recently improved the upper bound to \(O(\sqrt n\log(1+n))\) ([arXiv:2609.05377](https://arxiv.org/abs/2609.05377), Theorem 1.1). They note that no lower bound tending to infinity is known for balls. For cubes the constants do tend to infinity ([Aldaz, Ann. of Math. 173 (2011)](https://arxiv.org/abs/0805.1565); Aubrun, Confluentes Math. 1 (2009); Iakovlev and Strömberg, Math. Res. Lett. 20 (2013)). For radially decreasing functions the best constant for balls is \(1\) ([Aldaz and Pérez Lázaro, Math. Inequal. Appl. 14 (2011)](https://arxiv.org/abs/0906.4652)). In dimension one the best constant is Melas's \((11+\sqrt{61})/12\).

This note bounds the constant for measures that live in a subspace of lower dimension. For \(0\le k<n\) let \(c_{n,k}\) be the best constant in the inequality above when \(\mu\) is supported in some \(k\)-dimensional affine subspace of \(\mathbb R^n\). For \(n\ge2\), \(1=c_{n,0}\le c_{n,1}\le\dots\le c_{n,n-1}\le c_n\).

**Theorem 1.** Let \(0\le k<n\) and let \(\mu\) be a finite positive Borel measure on \(\mathbb R^n\) supported in a \(k\)-dimensional affine subspace. Put \(I_\mu(x)=\int|x-q|^{-n}\,d\mu(q)\in[0,\infty]\). Then for every \(\lambda>0\)

\[
\lambda\,|\{x\in\mathbb R^n:I_\mu(x)>\lambda\}|\le\frac{n}{n-k}\,v_n\,\|\mu\|.
\]

The constant \(n/(n-k)\) cannot be replaced by a smaller number.

**Corollary 2.** For \(0\le k<n\), every \(\mu\) as in Theorem 1 and every \(t>0\),

\[
t\,|\{x:M_n\mu(x)>t\}|\le\frac{n}{n-k}\,\|\mu\|.
\]

Thus \(1\le c_{n,k}\le n/(n-k)\). In particular:

- If \(k\le\theta n\) with \(\theta<1\), then \(c_{n,k}\le1/(1-\theta)\), whatever the dimension. Measures supported in subspaces of at most half the dimension have constant at most \(2\).
- If \(k_n/n\to0\), then \(c_{n,k_n}\to1\).
- If \(\mu\ne0\) and \(t|\{M_n\mu>t\}|\ge C\|\mu\|\) for some \(t>0\) and some \(C>1\), then the affine hull of the support of \(\mu\) has dimension at least \((1-1/C)\,n\).
- A measure with \(N\) atoms, \(1\le N\le n\), and no other mass has constant at most \(n/(n-N+1)\).
- For measures on hyperplanes, \(c_{n,n-1}\le n\). This case of Theorem 1 uses only the Poisson kernel (Remark 7).
- Corollary 2 improves on the order of the general bound \(O(\sqrt n\log(1+n))\) for measures in subspaces of codimension \(p=n-k\) with \(p\log(1+n)/\sqrt n\to\infty\).

So a family of measures showing that \(c_n\) is unbounded, if one exists, must spread over \(n-o(n)\) dimensions. The lattice constructions that show divergence for cubes are of this kind. For cubes, the same theorem also shows that measures on lines parallel to a coordinate axis have constants at most \(\pi\) in every dimension (Remark 10).

**Proposition 3.** \(c_{n,1}>1\) for every \(n\ge2\). Hence \(1<c_{n,k}\le n/(n-k)\) for \(1\le k<n\).

**Relation to earlier work.** The weak-type bound for \(I_\mu\) itself is classical. What was missing is the constant. Sjögren proved that \(\||x|^{-n}*\mu\|_{L^{1,\infty}}\le C\|\mu\|\) for measures on a hyperplane, with an unspecified constant \(C\) depending on \(n\). He also characterized the closed sets with this property ([Séminaire Choquet 13 (1973/74), exposé 14](https://www.numdam.org/item/SC_1973-1974__13__A10_0/), Corollaire 2 and the Théorème of §4). Since every proper affine subspace lies in a hyperplane, this already gives \(c_{n,k}\le C/v_n\). By (1.1) below, Theorem 1 is a weighted weak-type bound for the generalized Poisson integral \(\Psi\) on \(\mathbb R^k\times(0,\infty)\). Such bounds, again with unspecified constants, are due to Sjögren (J. London Math. Soc. 27 (1983), Theorem 1) for kernels on the line under the condition \(\int h(x)|\log|x||\,dx<\infty\), as described by Yang, Yuan and Zhao. They prove the bounds in every dimension for kernels \(h(u)=\phi(|u|)\) with \(\phi\) non-increasing and \(h\) integrable ([arXiv:2607.08277](https://arxiv.org/abs/2607.08277), Theorem 3.1). Their theorem is stated for integrable functions. It extends to finite measures by smoothing the measure and Fatou's lemma. In their notation, on \(\mathbb R^k\) with \(h(u)=(1+|u|^2)^{-n/2}\), \(\gamma=p\) and \(d\nu_\gamma=t^{\gamma-1}dt\,dx\), Theorem 1 says that \(\lambda\,\nu_p(\{T_h\mu>\lambda\})\le\|h\|_{L^1}\|\mu\|/p\). What is new here is the sharp constant, the proof through the known self-decomposability behind the Student kernels, and the explicit bound \(c_{n,k}\le n/(n-k)\), which stays bounded as \(n\to\infty\) when \(k\le\theta n\) for a fixed \(\theta<1\). We found no earlier bound for \(c_{n,k}\) with this uniformity (see the [prior-art record](prior-work.md) and [audit.md](audit.md)).

Theorem 1 is sharp, but Corollary 2 need not be. For \(k=1\), long uniform segments are extremal in Theorem 1, but at a fixed level their maximal-function quotient tends to at most \(2/\pi\) (Remark 8). The proof of Theorem 1 slices \(\mathbb R^n\) along the directions orthogonal to the subspace. Each slice is a convolution of \(\mu\) with a dilate of a multivariate Student \(t\) density. Each dilate is the convolution of any smaller dilate with a probability measure, and a convexity argument then finishes the proof.

## 1. Slicing

Let \(1\le k<n\) and \(p=n-k\ge1\). After a rigid motion, \(\mu\) lives on \(\mathbb R^k\times\{0\}\), and we regard it as a measure on \(\mathbb R^k\). Write \(x=(y,z)\) with \(y\in\mathbb R^k\), \(z\in\mathbb R^p\). For \(h>0\) and \(y\in\mathbb R^k\) put

\[
\Psi(y,h)=\int(|y-q|^2+h^2)^{-n/2}\,d\mu(q),
\]

so that \(I_\mu(y,z)=\Psi(y,|z|)\) for \(z\ne0\). For fixed \(h>0\) the function \(\Psi(\cdot,h)\) is continuous and bounded by \(h^{-n}\|\mu\|\). For fixed \(y\) it is non-increasing in \(h\). By Fatou's lemma \(I_\mu\) is lower semicontinuous, so \(E=\{I_\mu>\lambda\}\) is open. Let \(B_h=\{y:\Psi(y,h)>\lambda\}\), an open set whose measure is non-increasing in \(h\). The set \(\{z=0\}\) is null, so Tonelli's theorem and polar coordinates in \(\mathbb R^p\) give

\[
|E|=\int_{\mathbb R^p}|B_{|z|}|\,dz=v_p\int_0^\infty|B_h|\,d(h^p).\tag{1.1}
\]

Let

\[
c=\int_{\mathbb R^k}(1+|v|^2)^{-n/2}\,dv=\frac{\pi^{k/2}\,\Gamma(p/2)}{\Gamma(n/2)},\qquad P_h(u)=\frac{h^p}{c}\,(|u|^2+h^2)^{-n/2}\quad(u\in\mathbb R^k).
\]

Each \(P_h\) is a probability density, \(P_h(u)=h^{-k}P_1(u/h)\), and

\[
h^p\,\Psi(y,h)=c\,(P_h*\mu)(y).\tag{1.2}
\]

The two constants are related by

\[
v_p\,c=\frac{\pi^{p/2}}{\Gamma(p/2+1)}\cdot\frac{\pi^{k/2}\Gamma(p/2)}{\Gamma(n/2)}=\frac{\pi^{n/2}}{(p/2)\,\Gamma(n/2)}=\frac np\,v_n.\tag{1.3}
\]

## 2. Larger kernels are averages of smaller ones

**Lemma 4.** For \(0<h<h'\) there is a Borel probability measure \(Q\) on \(\mathbb R^k\) with \(P_{h'}=Q*P_h\).

*Proof.* Let \(a=p/2\). Let \(T\) have the gamma density \(t^{a-1}e^{-t}/\Gamma(a)\) on \((0,\infty)\), and let \(Z\) be a standard Gaussian vector in \(\mathbb R^k\) independent of \(T\). Conditionally on \(T\), the vector \(hZ/\sqrt{2T}\) is centered Gaussian with covariance \((h^2/2T)\,\mathrm{Id}\). Its density is therefore

\[
\mathbb E\Big[\Big(\frac{T}{\pi h^2}\Big)^{k/2}e^{-T|u|^2/h^2}\Big]
=\frac{h^{-k}}{\pi^{k/2}\Gamma(a)}\int_0^\infty t^{a+k/2-1}e^{-t(1+|u|^2/h^2)}\,dt
=\frac{\Gamma(n/2)}{\pi^{k/2}\Gamma(p/2)}\,h^{-k}\Big(1+\frac{|u|^2}{h^2}\Big)^{-n/2}=P_h(u).
\]

So \(P_h\) is the law of \(\sqrt{V_h}\,Z\) with \(V_h=h^2/(2T)\). With the convention \(\widehat f(\xi)=\int f(u)e^{-iu\cdot\xi}du\), this gives \(\widehat{P_h}(\xi)=\mathbb E\,e^{-V_h|\xi|^2/2}=\varphi(h|\xi|)\) with \(\varphi(t)=2^{1-a}t^aK_a(t)/\Gamma(a)\) and \(\varphi(0)=1\).

The reciprocal of a gamma variable is self-decomposable: for every \(\gamma\in(0,1)\) there is a random variable \(W_\gamma\), independent of \(T\), with \(1/T\overset{d}{=}\gamma/T+W_\gamma\). This is the inverse gamma case (\(\psi=0\)) of Halgreen's theorem that generalized inverse Gaussian laws are self-decomposable (Z. Wahrsch. Verw. Gebiete 47 (1979) 13–17). The remainder is nonnegative: if \(W_\gamma\le-\eta<0\) had positive probability, then, independently, \(\gamma/T<\eta\) would also have positive probability, and \(\gamma/T+W_\gamma\) would be negative with positive probability, whereas \(1/T>0\). Self-decomposability also follows from Bondesson's theory: the gamma density is hyperbolically completely monotone, because \(f(uv)f(u/v)=u^{2a-2}e^{-u(v+1/v)}/\Gamma(a)^2\) is completely monotone in \(v+1/v\). That class is closed under \(X\mapsto1/X\) and lies inside the generalized gamma convolutions, which are self-decomposable (Bondesson, *Generalized Gamma Convolutions and Related Classes of Distributions and Densities*, Lecture Notes in Statistics 76, 1992). A probabilistic picture of the same fact: \(x^2/(2T)\) is the law of the first hitting time of \(0\) by a Bessel process of dimension \(2-p\le1\) started at \(x\), run until that time (Göing-Jaeschke and Yor, Bernoulli 9 (2003), Section 2). Started at \(x'>x\), that process must pass \(x\) first, and the strong Markov property splits the hitting time into two independent parts.

Apply this with \(\gamma=(h/h')^2\): \(V_{h'}\overset{d}{=}V_h+W\), where \(W=h'^2W_\gamma/2\ge0\) is independent of \(V_h\). Let \(Z,Z'\) be independent standard Gaussian vectors, independent of \((V_h,W)\). Conditionally on \((V_h,W)\), the vectors \(\sqrt{V_h+W}\,Z\) and \(\sqrt{V_h}\,Z+\sqrt W\,Z'\) are both centered Gaussian with covariance \((V_h+W)\,\mathrm{Id}\). Therefore \(P_{h'}\) is the law of \(\sqrt{V_h}\,Z+\sqrt W\,Z'\), which is \(P_h*Q\) with \(Q\) the law of \(\sqrt W\,Z'\). Both sides are continuous densities, so they agree everywhere. \(\square\)

For \(p=1\), \(P_h\) is the Poisson kernel of the half-space \(\mathbb R^{k+1}_+\), and Lemma 4 is the semigroup law \(P_{h'}=P_{h'-h}*P_h\). In general \(\widehat Q(\xi)=\varphi(h'|\xi|)/\varphi(h|\xi|)\). For \(p=3\) this is \(\frac{1+h'|\xi|}{1+h|\xi|}e^{-(h'-h)|\xi|}\). As a numerical check of the lemma, the verifier inverts \(\widehat Q\) for several \(p\) by truncated quadrature and finds the result nonnegative at sample points.

## 3. Proof of Theorem 1

For \(k=0\) the measure is a point mass \(m\delta_q\). If \(m>0\), the set \(\{I_\mu>\lambda\}\) is the ball of volume \(v_nm/\lambda\), and equality holds. If \(m=0\), both sides vanish. Let \(k\ge1\), and keep the notation of Section 1.

Put \(u_h=P_h*\mu\), a bounded continuous function with \(\int u_h=\|\mu\|\). Put \(\tau(h)=\lambda h^p/c\) and

\[
G(h)=\int_{\mathbb R^k}\big(u_h(y)-\tau(h)\big)_+\,dy\in[0,\|\mu\|].
\]

By (1.2), \(u_h(y)\ge\tau(h')\) if and only if \(\Psi(y,h)\ge\lambda(h'/h)^p\).

*Step 1.* Let \(0<h<h'\), and take \(Q\) from Lemma 4, so \(u_{h'}=Q*u_h\). The function \(s\mapsto(s-\tau(h'))_+\) is convex. Jensen's inequality for the probability measure \(Q\) gives \((u_{h'}-\tau(h'))_+\le Q*(u_h-\tau(h'))_+\) pointwise. Integrating over \(\mathbb R^k\) gives

\[
G(h')\le\int\big(u_h-\tau(h')\big)_+\,dy.
\]

*Step 2.* For \(s<s'\) and real \(w\), \((w-s)_+-(w-s')_+=\min\{(w-s)_+,\,s'-s\}\ge(s'-s)\,\mathbf 1[w\ge s']\). With Step 1 this gives

\[
G(h)-G(h')\ge\big(\tau(h')-\tau(h)\big)\,|\{y:u_h(y)\ge\tau(h')\}|.
\]

*Step 3.* Fix \(\rho>1\), \(h_0>0\) and \(J\ge1\), and put \(h_j=h_0\rho^j\). Sum Step 2 over \(0\le j<J\) and use \(0\le G\le\|\mu\|\):

\[
\sum_{j<J}\big(\tau(h_{j+1})-\tau(h_j)\big)\,|\{y:\Psi(y,h_j)\ge\lambda\rho^p\}|\le G(h_0)-G(h_J)\le\|\mu\|.
\]

For \(h\in[h_j,h_{j+1}]\) monotonicity in \(h\) gives \(\{\Psi(\cdot,h)>\lambda\rho^p\}\subset\{\Psi(\cdot,h_j)\ge\lambda\rho^p\}\). Hence

\[
\frac\lambda c\int_{h_0}^{h_J}|\{y:\Psi(y,h)>\lambda\rho^p\}|\,d(h^p)\le\|\mu\|.
\]

The argument works for every \(\lambda>0\), so it holds with \(\lambda/\rho^p\) in place of \(\lambda\):

\[
\frac{\lambda}{c\rho^p}\int_{h_0}^{h_0\rho^J}|B_h|\,d(h^p)\le\|\mu\|.
\]

Let first \(J\to\infty\), then \(h_0\to0\) (monotone convergence in both), and finally \(\rho\to1\). This gives \(\frac\lambda c\int_0^\infty|B_h|\,d(h^p)\le\|\mu\|\). By (1.1) and (1.3),

\[
\lambda|E|=\lambda v_p\int_0^\infty|B_h|\,d(h^p)\le v_p\,c\,\|\mu\|=\frac np\,v_n\|\mu\|.\qquad\square
\]

*Proof of Corollary 2.* For every \(r>0\), \(\mu(\bar B(x,r))\,r^{-n}\le\int_{\bar B(x,r)}|x-q|^{-n}d\mu(q)\le I_\mu(x)\). Hence \(v_nM_n\mu\le I_\mu\), so \(\{M_n\mu>t\}\subset\{I_\mu>v_nt\}\). Apply Theorem 1 with \(\lambda=v_nt\). The list after Corollary 2 follows: the bound \(n/(n-k)\) is at most \(1/(1-\theta)\) when \(k\le\theta n\); a quotient \(C\) forces \(C\le n/(n-k)\), that is \(k\ge(1-1/C)n\); and \(N\) points span an affine subspace of dimension at most \(N-1\). \(\square\)

## 4. Sharpness

Let \(k\ge1\), and let \(\mu_R\) be Lebesgue measure on the ball \(\{|y|\le R\}\) of \(\mathbb R^k\). Fix \(\lambda>0\) and \(\varepsilon\in(0,1)\). Put \(H=((1-\varepsilon)c/\lambda)^{1/p}\). Choose \(A\) with \(\int_{|v|\le A}(1+|v|^2)^{-n/2}dv>(1-\varepsilon)c\), and put \(\rho=AH\). These choices do not depend on \(R\). Let \(R>\rho\), \(|y|\le R-\rho\) and \(0<h<H\). Since \(\rho/h>A\),

\[
\Psi(y,h)\ge\int_{|q-y|\le\rho}(|y-q|^2+h^2)^{-n/2}dq=h^{-p}\int_{|v|\le\rho/h}(1+|v|^2)^{-n/2}dv>h^{-p}(1-\varepsilon)c>\lambda .
\]

So \(B_h\) contains the ball of radius \(R-\rho\) for all \(h<H\), and by (1.1) and (1.3)

\[
\frac{\lambda|E|}{\|\mu_R\|}\ge\frac{\lambda v_pH^p\,v_k(R-\rho)^k}{v_kR^k}=(1-\varepsilon)\,\frac np\,v_n\Big(1-\frac\rho R\Big)^k .
\]

Letting \(R\to\infty\) and then \(\varepsilon\to0\) shows that no constant below \(n/(n-k)\) works in Theorem 1. \(\square\)

## 5. Proof of Proposition 3

This is the familiar two-point-mass argument. We include it because the example lives on a line. Normalize \(t\,v_n=1\), so that \(x\) lies in the level set as soon as \(\mu(\bar B(x,r))>r^n\) for some \(r>0\). Put a unit mass at \(0\) and a mass \(\varepsilon=2^{-n}\) at a point \(b\) with \(|b|=3/2\), and let \(R=(1+\varepsilon)^{1/n}\). Note \(1<R\le\sqrt5/2<3/2\). Write \(E\) for \(\{M_n\mu>t\}\). Then \(E\) contains the open balls \(\{|x|<1\}\) and \(\{|x-b|<1/2\}\), whose volumes add up to \(v_n(1+\varepsilon)=\|\mu\|/t\). These two balls are disjoint because \(1+1/2=|b|\). It also contains every \(x\) with \(\max(|x|,|x-b|)<R\), because the closed ball \(\bar B(x,\max(|x|,|x-b|))\) holds both masses. Fix \(s\in(1,R)\). Since \(n\ge2\), the sphere \(|x|=s\) is connected, and on it the distance \(|x-b|\) runs continuously from \(3/2-s<1/2\) to \(3/2+s>R\), so it takes the value \(3/4\). Near that point the open set \(\{1<|x|<R,\ 1/2<|x-b|<R\}\) is nonempty, and it lies in \(E\) outside both balls. Hence \(t|E|>\|\mu\|\). \(\square\)

## 6. Remarks

**Remark 5 (dimension of the support).** The proof uses the dimension of the affine hull of the support, not its Hausdorff dimension. It says nothing about a measure whose density is bounded below by a positive constant on an open set \(U\), because then \(I_\mu=\infty\) on \(U\).

**Remark 6 (the potential and the maximal function).** \(|x|^{-n}=v_nM_n\delta_0(x)\). So if \(\mu*K\ge v_nM_n\mu\) for every \(\mu\), with \(K\ge0\) measurable, then \(K\ge|x|^{-n}\) and \(\mu*K\ge I_\mu\). The constant \(n/(n-k)\) is therefore the best that any such majorant can give.

**Remark 7 (hyperplanes).** For \(k=n-1\) the kernels \(P_h\) are Poisson kernels and Lemma 4 is the semigroup law. In that case the whole proof is elementary and gives \(c_{n,n-1}\le n\). Let \(u\) be the Poisson integral of \(\mu\) on the half-space \(\mathbb R^{n-1}\times(0,\infty)\). Then \(c=nv_n/2\) and \(\Psi(y,h)=c\,u(y,h)/h\), and Theorem 1 says \(|\{(y,h):u(y,h)>sh\}|\le\|\mu\|/s\) for \(s>0\). The quotient tends to \(1\) for Lebesgue measure on balls of growing radius. That \(u/h\) lies in weak \(L^1\) of the half-space is part of Sjögren's weak-\(L^1\) characterization of Poisson integrals (Trans. Amer. Math. Soc. 233 (1977)). The sharp constant \(1\) is what Theorem 1 adds.

**Remark 8 (how far Corollary 2 is from the truth).** Let \(\mu_R\) be Lebesgue measure on a segment of length \(2R\) in \(\mathbb R^n\). First take a whole line with unit density. A ball of radius \(sz\), \(s>1\), around a point at distance \(z\) from the line holds a piece of length \(2z\sqrt{s^2-1}\), so the maximal function there is \(2K/(v_nz^{n-1})\) with \(K=\max_{s>1}\sqrt{s^2-1}\,s^{-n}=(n-1)^{(n-1)/2}n^{-n/2}\), attained at \(s=\sqrt{n/(n-1)}\). Its level set at height \(t\) is a cylinder whose cross-section has volume \(2Kv_{n-1}/(v_nt)\). For the segment and a fixed \(t\), the level set lies inside this cylinder. It contains the part of the cylinder over the segment, except within a distance of the ends that does not depend on \(R\), and its part beyond the ends stays within such a distance too. Dividing by the length, \(t|\{M_n\mu_R>t\}|/\|\mu_R\|\) tends to \(2Kv_{n-1}/v_n\) as \(R\to\infty\). This value is \(2/\pi\) for \(n=2\), decreases with \(n\) (checked for \(n\le400\)), and tends to \(2/\sqrt{2\pi e}\approx0.484\). So at the level where long segments are extremal for Theorem 1, the comparison \(v_nM_n\mu\le I_\mu\) loses more than a factor \(n/(n-1)\). For each fixed segment the supremum over \(t\) is still at least \(1\), because small \(t\) sees the segment as a point mass. Two unit point masses at distance \(2a\) give lower bounds. Write \(Q_2\) for their quotient at the level \(tv_n=1\). With \(a\sqrt n=1.5922\), \(1.8101\), \(2.4740\) and \(3.3272\), \(Q_2\) gives \(c_{2,1}\ge1.0773\), \(c_{4,1}\ge1.0160\), \(c_{10,1}\ge1.00061\) and \(c_{20,1}\ge1.0000075\).

A long row of such masses nearly doubles the excess over \(1\). Suppose \((2a)^n\ge3\), which holds for the four spacings above. Put \(N\) unit masses \(q_1,\dots,q_N\) on a line at spacing \(2a\), and keep \(tv_n=1\). A closed ball holds consecutive masses. If it holds \(j\ge3\) of them, its radius is at least \((j-1)a\), and \(((j-1)a)^n\ge j\) because \((2a)^n\ge3\) and \((j-1)^n/j\) increases with \(j\). So only single masses and adjacent pairs count. The level set is the union of the open unit balls \(B_i\) around the \(q_i\) and the sets \(L_i\) of points at distance less than \(2^{1/n}\) from both \(q_i\) and \(q_{i+1}\). Since \(2a\ge3^{1/n}\), the sets \(L_i\) are disjoint from each other and from every \(B_j\) with \(j\ne i,i+1\), and \(B_i\) meets only \(B_{i\pm1}\). So each adjacent pair adds the same volume as in the configuration of two masses. The quotient is exactly \(1+\frac{2(N-1)}N(Q_2-1)\), and letting \(N\to\infty\) gives \(c_{n,1}\ge2Q_2-1\). Hence \(c_{2,1}\ge1.1546\), \(c_{4,1}\ge1.0321\), \(c_{10,1}\ge1.00123\) and \(c_{20,1}\ge1.000015\). Corollary 2 gives \(c_{n,1}-1\le1/(n-1)\). For \(n=2,4,10,20\) the lower bounds exceed \(1\) by far less than \(1/(n-1)\), and we do not know the true rate at which \(c_{n,1}\) tends to \(1\). Within the range \((2a)^n\ge3\), the formula shows that the best spacing for a row is the best spacing for two masses. We do not know whether other spacings or unequal masses do better. A numerical scan of equal masses on rows of up to \(16\) points, for \(n=2,3,4\), found no better spacing ([audit.md](audit.md)).

**Remark 9 (what remains open).** Corollary 2 gives a bounded constant only when the codimension \(p\) is at least a fixed fraction of \(n\). For \(0<p=o(n)\) its bound \(n/p\) still grows, and the Stein–Strömberg question stays open. The method needs \(p\ge1\), since Section 3 slices along the \(p\) normal directions. It cannot be extended to all measures by the same potential: Sjögren's observation (1974, §2) shows that \(\||x|^{-n}*\mu\|_{L^{1,\infty}}/\|\mu\|\) is unbounded over point masses placed on finer and finer lattices, although each such \(I_\mu\) is finite outside finitely many points.

**Remark 10 (cubes).** Lemma 4 is where Euclidean balls enter. For the maximal function over cubes, slice along a line parallel to a coordinate axis. The same computation then gives the probability densities \(\frac{n-1}{2n}h^{n-1}\max(|u|,h)^{-n}\) on \(\mathbb R\) in place of \(P_h\). For \(n=3\), two integrations by parts show that their Fourier transform is \(g(h\xi)\), where \(g(0)=1\) and \(g(t)=2(\cos t-4J(t))/t^2\) for \(t\ne0\), with \(J(t)=\int_1^\infty v^{-5}\cos(tv)\,dv=O(1/t)\). Hence \(g\) has a zero \(t_m=20\pi m+\pi/2+o(1)\) for all large \(m\). Then \(t^2g(t)/2\) at \(1.3t_m\) tends to \(\cos(13\pi/20)\ne0\). So for \(h'=1.3h\) the kernel at scale \(h'\) is not the convolution of the kernel at scale \(h\) with any finite measure, and the proof of Theorem 1 does not carry over. Theorem 1 still gives a bound independent of \(n\) by comparison, as a referee pointed out. Let \(M^\square\) be the maximal function over centred closed cubes, normalized by their volume, and let \(\mu\) live on a line parallel to a coordinate axis. Write \(x-q=(u,z)\) with \(u\) along the line, and \(h=\|z\|_\infty\). Every point of the cube of half-side \(r\) around \(x\) has \(\max(|u|,h)\le r\), so \(M^\square\mu(x)\le2^{-n}\int\max(|u|,h)^{-n}d\mu(q)\). For \(s>0\),

\[
\max(|u|,h)^{-n}\le(1+s^2)^{n/2}\,(s^2u^2+h^2)^{-n/2}.
\]

Dilate the line by the factor \(s\). Step 3 of Section 3 gives \(\frac\lambda c\int_0^\infty|B_h|\,d(h^{n-1})\le\|\mu\|\), whichever norm measures the normal directions. With the cube norm, the normal ball of radius \(h\) has volume \((2h)^{n-1}\). With \(s=(n-1)^{-1/2}\) this gives

\[
t\,|\{M^\square\mu>t\}|\le\Big(\frac n{n-1}\Big)^{n/2+1}\frac{\sqrt{n-1}\,v_n}{2v_{n-1}}\,\|\mu\|.
\]

The constant is \(\pi\) for \(n=2\), decreases with \(n\) (checked for \(n\le400\)), and tends to \(\sqrt{\pi e/2}\approx2.07\). So the cube constants, which tend to infinity (Aldaz), stay bounded on measures on axis-parallel lines. The same argument bounds the cube potential \(\int\|x-q\|_\infty^{-n}d\mu(q)\), normalized by \(2^n\). For a \(k\)-plane parallel to \(k\) coordinate axes the same comparison, now with \(\|u\|_\infty\ge|u|/\sqrt k\) and \(s^2=1/(n-k)\), gives the constant \((n/p)^{n/2}(\pi p)^{k/2}\,\Gamma(p/2)/(2^k\Gamma(n/2))\). For fixed \(k\) it tends to \((\pi e/2)^{k/2}\) as \(n\to\infty\), but it grows exponentially when \(k\) is a fixed fraction of \(n\). We do not know whether the cube constants stay bounded on such planes, or on lines in other directions.

## 7. Verification

[audit.md](audit.md) records the checks and their results. The programs are numerical checks in floating point. The proofs above do not rest on them. `verify.py` uses only the standard library and finishes in a few seconds. It checks:

- the identity (1.3) for all \(1\le k<n\le60\), the value of \(c\) by quadrature, and the Gaussian-mixture formula for \(P_h\) at sample points;
- the conclusion of Lemma 4 at sample points: for \(p\in\{1,2,3,4,5,7,11\}\) and \(h'/h\in\{1.5,3\}\), \(|\widehat Q|\le1\), and the inverse Fourier transform of \(\varphi(h'|\xi|)/\varphi(h|\xi|)\), computed by quadrature on a finite interval, is nonnegative at 81 points on \(\mathbb R\) and on \(\mathbb R^3\);
- Theorem 1 for random point masses on lines (\(n=2,3,4,6,10\)) and in planes (\(n=3,4,6\)), and the comparison \(v_nM_n\mu\le I_\mu\) on lines, slice by slice at the quadrature nodes;
- the sharpness family of Section 4 for \(k=1\): for \(n=2,3,5\) and segments of length \(40\), \(400\) and \(4000\), the quotients increase toward \(n/(n-1)\);
- Remark 8: the two-point lower bounds, and the formula for rows of \(3\), \(5\) and \(8\) masses, by floating-point quadrature on analytically determined pieces; the segment constant \(2Kv_{n-1}/v_n\) against a grid maximum of \(\sqrt{s^2-1}\,s^{-n}\), and its monotonicity for \(n\le400\) (the limit for long segments itself is not computed);
- the example of Proposition 3 for \(n=2,3\);
- Remark 10: the closed form of the cube kernel's Fourier transform against its definition at three frequencies, one zero of it (the asymptotic zeros are not checked), the comparison inequality and the constants for cubes, and the cube bound on random point masses on axis-parallel lines.

It also rejects deliberately wrong inputs: a wrong Gamma factor in \(c\), Lemma 4 with \(h'<h\), the cube kernels of Remark 10, and a function \(e^{-\xi^4}\) with \(|\widehat Q|\le1\) whose inverse transform is negative somewhere.

`independent.py` was written separately, from the statements alone, without the proofs or `verify.py`. It checks Theorem 1, Corollary 2, the sharpness of Section 4 for \(k=1,2\), the two-point bounds of Remark 8, Proposition 3 and the segment constant of Remark 8. It uses its own quadrature for the potential, an exact envelope integration and spherical caps for the maximal function, and a Monte Carlo check in \(\mathbb R^n\).

## References

- J. M. Aldaz, The weak type (1,1) bounds for the maximal function associated to cubes grow to infinity with the dimension, Ann. of Math. 173 (2011) 1013–1023.
- J. M. Aldaz and F. J. Pérez Lázaro, The best constant for the centered maximal operator on radial decreasing functions, Math. Inequal. Appl. 14 (2011) 173–179.
- J. M. Aldaz and J. L. Varona, Singular measures and convolution operators, arXiv:math/0207285.
- G. Aubrun, Maximal inequality for high-dimensional cubes, Confluentes Math. 1 (2009) 169–179.
- L. Bondesson, Generalized Gamma Convolutions and Related Classes of Distributions and Densities, Lecture Notes in Statistics 76, Springer, 1992.
- A. Göing-Jaeschke and M. Yor, A survey and some generalizations of Bessel processes, Bernoulli 9 (2003) 313–349.
- C. Halgreen, Self-decomposability of the generalized inverse Gaussian and hyperbolic distributions, Z. Wahrsch. Verw. Gebiete 47 (1979) 13–17.
- A. S. Iakovlev and J.-O. Strömberg, Lower bounds for the weak type (1,1) estimate for the maximal function associated to cubes in high dimensions, Math. Res. Lett. 20 (2013) 907–918.
- A. D. Melas, The best constant for the centered Hardy–Littlewood maximal inequality, Ann. of Math. 157 (2003) 647–688.
- P. Sjögren, La convolution dans \(L^1\) faible de \(\mathbb R^n\), Séminaire Choquet 13 (1973/74), exposé 14.
- P. Sjögren, Weak \(L^1\) characterizations of Poisson integrals, Green potentials and \(H^p\) spaces, Trans. Amer. Math. Soc. 233 (1977) 179–196.
- P. Sjögren, Generalized Poisson integrals in a half-space and weak \(L^1\), J. London Math. Soc. (2) 27 (1983) 85–96.
- D. Spector and C. B. Stockdale, The weak-type (1,1) bound for the Hardy–Littlewood maximal function is \(O(\sqrt n\log n)\), arXiv:2609.05377v2.
- E. M. Stein, Problems in harmonic analysis related to curvature and oscillatory integrals, Proc. ICM (Berkeley, 1986), Vol. 1, 196–221.
- E. M. Stein and J.-O. Strömberg, Behavior of maximal functions in \(\mathbb R^n\) for large \(n\), Ark. Mat. 21 (1983) 259–269.
- D. Yang, W. Yuan and Y. Zhao, Optimal weak-type estimates and their applications of lifted rough maximal operators, arXiv:2607.08277.
