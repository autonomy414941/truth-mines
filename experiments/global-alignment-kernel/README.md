# When the global alignment kernel is positive semidefinite

Let \(X\) be an alphabet and \(k:X\times X\to[0,\infty)\) a finite-valued symmetric function. Write \(X^+=\bigcup_{m\ge1}X^m\). For words \(u\in X^m\), \(v\in X^n\), an alignment is a path from \((1,1)\) to \((m,n)\) with steps \((1,0),(0,1),(1,1)\). The global alignment kernel is
\[
 K(u,v)=\sum_{\pi}\prod_{(i,j)\in\pi} k(u_i,v_j).
\]
Both endpoints contribute, with each visited cell counted once. A real symmetric kernel is positive semidefinite (PSD) if every finite Gram matrix is PSD.

**Theorem.** Put \(h(x,y)=k(x,y)/(1+k(x,y))\). The following are equivalent.

1. \(K\) is PSD on \(X^+\).
2. \(K\) is PSD on the set of all constant words \(x^m\), with \(x\in X\) and \(m\ge1\). A Gram matrix may mix different lengths.
3. \(h\) is PSD on \(X\).

Cuturi, Vert, Birkenes and Matsui proved sufficiency by stretching words. Cuturi called condition 3 *geometric divisibility* and showed that positive semidefiniteness of \(k\) alone can fail to give a PSD alignment kernel. The converse here makes geometric divisibility a criterion for each individual \(k\). [Cuturi et al., Theorem 1](https://arxiv.org/pdf/cs/0610033) · [Cuturi, §3.2](https://icml.cc/2011/papers/489_icmlpaper.pdf#page=4)

## Stretching a word

A stretch of length \(L\) of a word of length \(m\) is a nondecreasing surjection \(a:\{1,\ldots,L\}\to\{1,\ldots,m\}\). Write \(A_{m,L}\) for this set. For each pair of words define
\[
 S_L(u,v)=\sum_{a\in A_{m,L}}\sum_{b\in A_{n,L}}
                  \prod_{t=1}^L h(u_{a(t)},v_{b(t)}).
\]
Contract consecutive identical **index pairs** in \((a(t),b(t))\). What remains is an alignment \(\pi\). Conversely, a path and a positive repetition count at each of its cells determine a unique pair of stretches. For a cell with local value \(h_{ij}=h(u_i,v_j)\), summing over its repetition count gives \(\sum_{d\ge1}h_{ij}^d=k(u_i,v_j)\), including at \(h_{ij}=0\). All terms are nonnegative, so Tonelli's theorem allows grouping them by path. There are finitely many paths and each product is finite. Hence
\[
 K(u,v)=\sum_{L\ge1} S_L(u,v). \tag{1}
\]

If 3 holds, represent \(h(x,y)=\langle\phi(x),\phi(y)\rangle\). For each \(L\), the feature \(\sum_{a\in A_{m,L}}\bigotimes_{t=1}^L\phi(u_{a(t)})\) has Gram kernel \(S_L\). Thus each finite partial sum in (1) is PSD. Entrywise convergence on any finite collection preserves that property. This proves 3 implies 1, and restriction gives 1 implies 2.

## Recovering the local kernel from constant words

There are \(\binom{\ell}{m-1}\) stretches of length \(\ell+1\), since the \(m-1\) changes of index can occupy any gaps. Use zero for \(\binom{\ell}{j}\) when \(j>\ell\). Equation (1) gives
\[
 K(x^m,y^n)=\sum_{\ell\ge0}\binom{\ell}{m-1}\binom{\ell}{n-1}
                                  h(x,y)^{\ell+1}. \tag{2}
\]

Assume 2. Fix a nonempty finite list \(x_1,\ldots,x_N\) and real coefficients \(c_i\). Write \(h_{ij}=h(x_i,x_j)\) and set \(r=(1+\max_{ij}h_{ij})/2\). Then \(1/2\le r<1\), even if all entries vanish. Every real polynomial \(P\) of degree at most \(d\) has an expansion \(P(\ell)=\sum_{a=0}^{d}b_a\binom{\ell}{a}\). Apply 2 to the words \(x_i^{a+1}\) with coefficients \(c_i b_a\). Substitution of (2) yields
\[
 0\le\sum_{\ell\ge0}P(\ell)^2 B_\ell,\qquad
 B_\ell=\sum_{i,j=1}^N c_ic_j h_{ij}^{\ell+1}. \tag{3}
\]
The sum of absolute values before regrouping is bounded by a constant, depending on \(c,b,d\), times \(\sum_{\ell\ge0}(1+\ell)^{2d}r^{\ell+1}<\infty\). In particular \(|B_\ell|\le(\sum_i|c_i|)^2 r^{\ell+1}\).

Use the norm \(\|g\|_{2,r}^2=\sum_{\ell\ge0}r^\ell |g(\ell)|^2\). Polynomials are dense in this real Hilbert space. Indeed, if \(f\) is orthogonal to them all, then
\[
 F(z)=\sum_{\ell\ge0} f(\ell)r^\ell z^\ell
\]
is analytic on \(|z|<1/\sqrt r\) by Cauchy–Schwarz and uniform convergence on smaller disks. Each \(F^{(j)}(1)=0\) by orthogonality to the falling factorial of order \(j\), including the constant for \(j=0\). Since \(1\) lies in the open disk, the identity theorem makes \(F\) identically zero there. Its coefficients give \(f=0\).

Take real polynomials \(P_j\) converging to \(e(\ell)=\mathbf1_{\{\ell=0\}}\) in this norm. Their squares converge in the weighted \(\ell^1\) norm because
\[
 \sum_{\ell\ge0}r^\ell|P_j(\ell)^2-e(\ell)^2|
 \le \|P_j-e\|_{2,r}\,\|P_j+e\|_{2,r}\longrightarrow0.
\]
The bound on \(B_\ell\) now permits passage to the limit in (3), giving \(B_0=\sum_{ij}c_i c_j h_{ij}\ge0\). The list and its coefficients were arbitrary. This proves 2 implies 3.

## A Gaussian counterexample of length two

Blondel, Mensch and Vert write in Appendix B.5, “We conjecture that \(K_\gamma^C\) is positive definite when \(C\) is the squared Euclidean cost (1).” Their Appendix B.5 already establishes failure of geometric divisibility for the Gaussian. The theorem above gives the implication to \(K\). The following equal-length example supplies a direct rational certificate. [Blondel, Mensch and Vert, Appendix B.5](https://proceedings.mlr.press/v130/blondel21a/blondel21a-supp.pdf#page=6)

Take \(q=15/16\), \(k(x,y)=q^{(x-y)^2}\), \(X_i=(i,i+5)\) for \(0\le i\le3\), and \(v=(1,-3,3,-1)^\top\). The three paths across a \(2\times2\) grid give \(K(X_i,X_j)=g(i-j)\), where
\[
 g(t)=q^{2t^2}\bigl(1+q^{(t-5)^2}+q^{(t+5)^2}\bigr).
\]
For the Gram matrix \(G\), direct evaluation gives
\[
 -21/1000 < v^\top Gv=20g(0)-30g(1)+12g(2)-2g(3)<-1/50.
\]
For \(k_\gamma(x,y)=\exp(-(x-y)^2/(2\gamma))\), multiply all word entries by \(\sqrt{2\gamma\log(16/15)}\) to recover this Gram matrix at every \(\gamma>0\). One-letter words give the ordinary Gaussian kernel, so two is the smallest common length supporting a counterexample.

The Fourier transform explains why any nonconstant two-letter pattern suffices if we may choose its translates. For \(k(x,y)=e^{-(x-y)^2}\) and \(s\ne0\), translates of \((0,s)\) have stationary kernel
\[
 g_s(t)=e^{-2t^2}\left(1+e^{-(t-s)^2}+e^{-(t+s)^2}\right).
\]
With \(\widehat g(\omega)=\int_{\mathbb R} g(t)e^{-i\omega t}\,dt\), completing the square gives
\[
 \frac{\widehat g_s(\omega)}{\sqrt\pi}
 =\frac{1}{\sqrt2}e^{-\omega^2/8}
  +\frac{2}{\sqrt3}e^{-2s^2/3-\omega^2/12}\cos(s\omega/3).
\]
For \(\omega=3(2j+1)\pi/|s|\) the cosine is \(-1\). As \(j\to\infty\), the ratio of the first term to the absolute value of the second tends to zero. Thus \(\widehat g_s\) is negative on an open interval. Both \(g_s\) and its transform are integrable, so Bochner's theorem and Fourier inversion rule out positive semidefiniteness on the translate family.

**Priority and scope.** The description of a public repository created on July 31, 2026 announces a negative squared-Euclidean soft-DTW divergence. Its public Git tree was empty and it had no releases when checked on December 5, 2026. Such a result would already imply Gaussian indefiniteness. Indeed, the standard divergence equals \(-\gamma\log(K(u,v)/\sqrt{K(u,u)K(v,v)})\), so a negative value gives a negative two-word principal determinant. We make no priority claim for Gaussian indefiniteness. Our contributions are the general converse and an explicit four-word certificate. All six two-word principal determinants in this certificate are positive, so it leaves the sign of the divergence for general pairs unresolved. [July announcement](https://github.com/IJustWantAJob/soft-dtw-counterexample-proof) · [Definition of the divergence, §3](https://proceedings.mlr.press/v130/blondel21a/blondel21a.pdf)

## Reproduction

Run both exact checks from this directory with the standard Python interpreter.

~~~sh
python3 -E -B -O verify.py
python3 -E -B -O independent.py
~~~

The [prior-art search](prior-work.md) and [search for the converse and counterexamples](prior-criterion.md) preserve the ten-venue reports.
