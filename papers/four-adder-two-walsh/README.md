# Two Walsh modes in fourfold binary sums

**Scope.** Let $u$ be uniform on the binary $n$-cube and let $\chi_A(x)=(-1)^{\sum_{i\in A}x_i}$. For distinct supports $A,B$ of size at least two, the law $p=u(1+w\chi_A+v\chi_B)$ is nonnegative exactly when $|w|+|v|\le1$. For four iid summands and Rényi order $3/2$, the output entropy is strictly lower than that of the uniform input unless $w=v=0$. All dimensions are included. This is a restricted case of [Gu, Conjecture 5.4](https://arxiv.org/pdf/1809.07364#page=21), not a proof of the conjecture. Gu's Proposition 3.8 treats order two, and [ManyAdder](../../TruthMines/ManyAdder/README.md) treats orders below one. The repository's [AdderCube](../../TruthMines/AdderCube/README.md) treats three summands. [Ajjanagadde and Polyanskiy](https://gajjanag.github.io/doc/allerton15_renyi.pdf) concern two summands.

**Reduction.** Write $P=p^{*4}$, $Q=u^{*4}$, $R=P/Q$, and tilt the independent fair columns of $Q$ by $Q^{3/2}$. Given the count $k$ in one column, write $M_j(k)$ for the conditional average product of $j$ distinct row signs. For $k=0,\ldots,4$ the rows $(6M_j)_{j=0}^4$, in order, are
\[
(6,6,6,6,6),\quad(6,3,0,-3,-6),\quad(6,0,-2,0,6),
\quad(6,-3,0,3,-6),\quad(6,-6,6,-6,6).
\]
In $R-1$, choosing $i$ row factors of $w\chi_A$ and $j$ of $v\chi_B$ has coefficient $4!/(i!j!(4-i-j)!)$. Its column moments are $M_i$, $M_j$, and $M_{i+j}$ on the three Venn cells, respectively. Outside the union nothing changes. The two signs of $w,v$ can be reversed independently by translating the input cube; thus only the triangle $w,v\ge0$, $w+v\le1$ matters, and odd coefficient indices vanish.

For $R\ge0$, Taylor's theorem gives
\[
R^{3/2}-1\ge(3/2)(R-1)+(3/8)(R-1)^2-(1/16)(R-1)^3.
\]
The fourth derivative is positive; the endpoint follows by continuity. Averaging the polynomial on the right under the tilt gives a degree-twelve polynomial. A monomial $w^p v^q$ has triangular Bernstein coefficient $(i)_p(j)_q/(12)_{p+q}$ at index $(i,j)$. The verifier proves positivity of every coefficient with $i\ge2$ or $j\ge2$; other coefficients are structurally zero. Therefore the lower polynomial is strictly positive except at the origin.

**Unbounded dimension.** Each coefficient is a finite sum of products of three single-column moments raised to the Venn-cell sizes. A column moment of at most three factors has a common positive denominator $216(18+6\sqrt6)$. The verifier works with integer pairs representing the numerator in $\mathbb Z[\sqrt6]$. Each size is either fixed at $0,1,2,3$, or is at least four with its parity fixed. At each of the 216 corners, aggregate terms with identical absolute bases on unbounded axes. The corner mass of every negative term is assigned to positive terms whose bases are at least as large on all such axes. That assignment continues to dominate for every even increment. A positive unassigned mass proves strictness. The three disallowed small-support conditions are tested at corners; the cut at four means these conditions cannot change within a cell.

Run `python3 -B verify_two_parity.py` in this directory. Expected counts: 3,741 fixed-cell coefficient checks and 12,006 unbounded-cell checks. No floating point or third-party library is used. The proof reduction and choice of the certificate need independent review; this is not Lean-verified. Three or more supported modes, other Rényi orders, and unrestricted inputs are not asserted.

## Analytic extension to any linearly independent Walsh family

Let \(\mathcal F\) be any finite family of binary-linearly independent supports, each of size \(r_i\ge2\). For \(p/u=1+\sum_i w_i\chi_{A_i}\), independence makes nonnegativity equivalent to \(\sum_i |w_i|\le1\). The following estimate proves strict optimality at order \(3/2\) for this entire family, including overlapping supports. The two-mode checker above remains an independent special-case test.

Write \(\nu=Q^{3/2}/\sum Q^{3/2}\), so \(\mathbb E_\nu[R^{3/2}]=\sum P^{3/2}/\sum Q^{3/2}\). With the column moments above put \(A=\mathbb E M_1^2\), \(B=\mathbb E M_2\), \(C=\mathbb E M_4\). Directly using the count weights \((1,8,6\sqrt6,8,1)/(18+6\sqrt6)\) gives
\[
 A=\frac6{18+6\sqrt6},\quad B=\frac{2-2\sqrt6}{18+6\sqrt6},
 \quad C=\frac{6\sqrt6-14}{18+6\sqrt6},\quad
 \mathbb E[M_1M_3]=-A/3.
\]
In the expansion of \(R\), odd multiplicity in a coordinate gives zero *after* taking the tilted expectation. Independence of the supports therefore permits only even multiplicity of each selected mode. Writing \(T=\sum_i w_i^2 A^{r_i}\), the contribution to \(\mathbb E_\nu(R-1)\) is
\[
 6\sum_i w_i^2 B^{r_i}
 +\sum_i w_i^4 C^{r_i}
 +6\sum_{i<j}w_i^2w_j^2 C^{|A_i\cap A_j|}B^{|A_i\triangle A_j|}.
\]
For a negative pair term attribute its bound to the unique odd-degree support \(i\). Using \(|B|/A<.49,\ C/A<.117<.49\cdot.24,\ |B|<.24,\ C>0\) gives
\[
 \mathbb E_\nu(R-1)\ge -6(.49)^3(1+(.24)^2)T.
\]

For \(U_i=\prod_{\ell\in A_i}M_1(Y_\ell)\), the functions \(U_i\) are pairwise orthogonal and mean zero, with squared norm \(A^{r_i}\). In \(\mathbb E_\nu[R U_i]\) only support \(i\) has odd multiplicity; its contributions are
\[
4w_i A^{r_i}+4w_i^3(-A/3)^{r_i}
+12 w_iA^{r_i}\sum_{j\ne i}w_j^2(-1/3)^{|A_i\cap A_j|}B^{|A_j\setminus A_i|}.
\]
Only odd \(j\) can reduce the last bracket, and then its factor has magnitude at most \(1/27\). The self-cubic has magnitude at most \(w_i^2/9\) relative to the leading coefficient. Since \(\sum_j w_j^2\le1\), Bessel's inequality gives
\[
 \mathbb E_\nu(R-1)^2\ge16(8/9)^2T.
\]
The input likelihood ratio is at most two, hence \(0\le R\le16\). Factoring out \((R-1)^2\) from \(R^{3/2}-1-\frac32(R-1)\) gives \((\sqrt R+\frac12)/(\sqrt R+1)^2\). This is at least \(2(R+2)/(R+3)^2\), which decreases on \([0,16]\) to \(36/361\). Thus the tilted power gap is at least
\[
 \left[16(8/9)^2(36/361)-9(.49)^3(1+(.24)^2)\right] T > .14T.
\]
The rational bounds can be verified by \(2.449489742783178098<\sqrt6<2.449489742783178099\) and squaring the endpoints. No numerical assumption enters the inequality.

For non-independent families, a relation such as \(A\triangle B=C\) allows odd multiplicities in several modes at once. The two expectation formulas above then acquire additional terms, so that case is not claimed here. The remaining general finite-summand conjecture is open in this draft.
