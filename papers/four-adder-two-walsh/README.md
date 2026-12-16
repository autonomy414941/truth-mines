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
