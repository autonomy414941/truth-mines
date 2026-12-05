# Circular Gaussian spectral estimates

The variable-confidence bound (5) and Theorem 1 hold for complex Gaussian entries of density \(\pi^{-1}e^{-|z|^2}\). GEPP here selects a pivot of maximum Euclidean modulus \(|z|\). The growing-block construction and its disk-volume proof work over both fields in the [main proof](README.md#a-localized-growing-pivot-block). This appendix supplies the upper probability estimate through the [spectral recursion](confidence.md), using absolute constants throughout. Gaussian standard deviations below refer to \(\mathbb E|z|^2=1\).

**Small singular values.** For a standard \(m\times(m+v)\) complex Gaussian matrix \(G\), the unordered eigenvalues of \(GG^*\) on the positive orthant have density
\[
 Z_{m,v}^{-1}\prod_{i<j}(x_i-x_j)^2\prod_i x_i^v e^{-x_i},\quad
 Z_{m,v}=m!\prod_{j=0}^{m-1}j!(j+v)! .
\]
Use \(Z_{0,v}=1\). [Kumar, Sambasivam and Anand, equations (2)–(3)](https://arxiv.org/pdf/1701.07402)

For \(v=0,\ m=s\), distinguish the \(l\) smallest eigenvalues when they are all in \([0,a]\). The Vandermonde squared on these coordinates is at most \(a^{l(l-1)}\). Each remaining coordinate \(y\) contributes at most \(y^{2l}\) from cross terms, since it exceeds all the distinguished ones. Enlarge the two integration regions to the cube and the full remaining orthant. The probability is at most \(a^{l^2}\) times
\[
 \binom{s}{l}\frac{Z_{s-l,2l}}{Z_{s,0}}
 =\frac{\prod_{j=0}^{l-1}(s+j)!/(s-l+j)!}
 {l!\prod_{j=0}^{2l-1}j!}
 \le (Cs/l^2)^{l^2}.
\]
Indeed the numerator is at most \((2s)^{l^2}\). For the denominator use \(\log(j!)\ge j\log j-j\), \(u\log u\ge-1/e\), and \(\sum_{j<2l} j=2l^2-l\) to obtain \(\sum_{j<2l}\log(j!)\ge 2l^2\log l-Cl^2\). With \(l=j+1\), this proves \(\mathbb P\{\sigma_{s-j}\le cj\theta/\sqrt s\}\le\theta^{2(j+1)^2}\) for \(1\le j<s,\ 0<\theta\le1\). This supplies the square-matrix estimate used for the row-set union and for the base case.

For \(1\le m\le q\), \(m+v=4q\), distinguish only the smallest eigenvalue and integrate it with its weight \(x^v\). The same argument gives
\[
 \mathbb P\{\sigma_m^2\le a\}
 \le \frac{m Z_{m-1,v+2}}{(v+1)Z_{m,v}}a^{v+1}
 =\frac{(m+v)!}{(m-1)!((v+1)!)^2}a^{v+1}
 \le (Ca/q)^{v+1}.
\]
Indeed the factorial ratio is \(\binom{4q}{m-1}/(v+1)!\le 2^{4q}(e/(v+1))^{v+1}\le (2^{4/3}e/(3q))^{v+1}\), since \(v+1>3q\). Taking \(a=cq e^{-2x/q}\) gives failure at most \(e^{-x}\) for every \(x\ge1\). Use \(q=k\) for a block extension and \(q=r\) for rank removal.

**Gaussian products.** If \(G\) has \(s\) rows and \(M\) is fixed, \(\mathbb E\|GM\|_F\le\sqrt s\,\|M\|_F\). Also \(\mathbb E\|GM\|\le C(\|M\|_F+\sqrt s\,\|M\|)\). To see this, diagonalize \(M\) by singular value decomposition and use unitary invariance on the right of \(G\). The resulting product with the real diagonal is the sum of its real and imaginary Gaussian products. Apply the real expected operator norm estimate used in Urschel's Lemma 4.1 to each. The functions \(\|GM\|_F\) and \((\sum_{i\le j}\sigma_i(GM)^2)^{1/2}\) are \(\|M\|\)-Lipschitz in the Frobenius metric. The latter has expectation at most \(\sqrt j\,\mathbb E\|GM\|\). Ordinary real Gaussian concentration on the real and imaginary coordinates gives, except with probability \(2e^{-x}\),
\[
 \|GM\|_F\le \sqrt s\,\|M\|_F+C\sqrt x\,\|M\|,\quad
 \sigma_j(GM)\le C\{\|M\|_F+(\sqrt s+\sqrt{x/j})\|M\|\}.
\]

**Extension and conditioning.** For the wide block \([T,G]\) in (6), diagonalize \(T\) with its \(k\) smallest singular values first. Let \(X,Y\) be the top \(k\) and remaining rows of \(G\), and let \(F\) be the diagonal of the other singular values. Set \(Q=X^*(XX^*)^{-1/2}\). Retaining the columns of \(T\) corresponding to \(F\), and compressing \(G\) on the right by \(Q\), gives a square block with diagonal blocks \(XQ,F\) and lower block \(YQ\). Its row Gram is bounded above by the original row Gram. The inverse has lower block \(-F^{-1}YQ(XQ)^{-1}\). The wide estimate gives \(\|(XQ)^{-1}\|\le C e^{Cx/k}/\sqrt k\). Conditional on \(X\), \(YQ\) is standard circular Gaussian. The product estimates applied to \((YQ)^*F^{-1}\) bound the operator and Frobenius norms of \(F^{-1}YQ\) by \(C\mu^{-1}(\sqrt k+\sqrt x)\) and \(C\mu^{-1}(k+\sqrt x)\), respectively. The inequalities \(\|F^{-1}\|\le1/\mu,\ \|F^{-1}\|_F\le\sqrt{2k}/\mu,\ \mu\le\sqrt k\) now give both wide-block bounds in (6)'s proof, with failure \(Ce^{-x}\). The stacked-matrix bound there is deterministic. The proof of Urschel's Lemma 4.6 uses orthogonal complements of singular spaces and a right inverse, which hold with Hermitian adjoints.

Conditional on the selected pivot block \(T=\widehat L\widehat U\) and its ordered indices, the remaining original rows on the exposed columns are independent, each with Gaussian law restricted to \(\{z:\|z\widehat U^{-1}\|_\infty\le1\}\). This follows by testing the pivot inequalities in the prescribed order on each remaining row. The set is centrally symmetric and convex in the real coordinates. Under realification, multiplication by a complex matrix keeps its operator norm and multiplies its Frobenius norm by \(\sqrt2\). Rescaling the real Gaussian coordinates (variance \(1/2\)) and applying the centered case of Urschel's Lemma 4.4 therefore bounds the row norm times the truncated inverse exactly as needed in Lemma 5.2, up to absolute constants. Explicitly, write \(T^{-1}=Z+HV^*\) with \(Z\) retaining the smallest \(t-r\) singular values of \(T^{-1}\). An active row has pivot coordinates \(-zT^{-1}\) and its own unpivoted coordinate 1. The bad component \(-zHV^*\) lies in the common \(r\)-dimensional row space. The remaining part has squared norm \(1+\|zZ\|^2\le1+C(1+x)\Sigma_r(T)\) except with conditional probability \(e^{-x}\). For \(t\le r\) use \(Z=0\).

These estimates give (6), the truncated-inverse induction and the final rank removal with the same exponents, using \(Q^*\) throughout. The selected row applied to a fresh column is circular Gaussian of the corresponding scale. The scalar tail at \(4\sqrt L\) is \(e^{-16L}\), and the probability that the original maximum is below 1 equals \((1-e^{-1})^{n^2}\). This proves (5) over \(\mathbb C\). For any fixed nonsingular complex \(B\), use the complex QR decompositions of \(B\) and of the Gaussian input with positive real diagonals. The flag argument gives the same upper bound for \(OB\) with \(O\) Haar unitary. For \(B=I\), \((PO)^{-1}=(PO)^*\) supplies the same deterministic lower bound. Each entry has law \(Z_1/\|Z\|_2\) with \(|Z_1|^2\) exponential of mean one and \(\|Z\|_2^2\) gamma with shape \(n\). The union bound gives the stated growth exponent.
