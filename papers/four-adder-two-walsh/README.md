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

## Fair-marginal Walsh coefficient ball

At the same order and with four rows, strict optimality holds without a support-independence condition if the minimum Walsh degree is two and \(\sum_i|w_i|\le1\). Here are the reduction and a separate exact arithmetic verifier.

Keep the tilted law, \(R\), and the one-column constants \(A,B,C\) defined above; in the estimates below \(b=.484>|B|/A\), \(c=.242>\max(|B|,C/(bA))\), and \(.64>\max(b,C/A^2)\). Write \(e_i=|w_i|A^{r_i/2}\), \(f_i=|w_i|3^{-r_i/2}\), \(T=\sum_i e_i^2\), \(x=T_{\rm odd}/T\), \(\theta=\sum_{i:r_i\text{ odd}}|w_i|\). Exclude the uniform input so \(T>0\). Set \(E=.184(1-\theta)\), \(O=.079\theta\), \(F=(1-\theta)/3+\theta/(3\sqrt3)\). These bound the even and odd parts of the \(\ell^1\) norm of \(e\), and the total \(\ell^1\) norm of \(f\), respectively. Frequencies are indexed by the cube's binary character group; convolution below is on that group.

For the tangent \((3/2)\mathbb E(R-1)\), the even multiplicity terms contribute at least \(-9(1+c^2)[b^3 y+b^5(x-y)]T\). Indeed the same-mode second term is negative only at odd degree, and a negative two-mode pair can be assigned to its odd support, with at least two factors bounded by \(c\). The all-distinct three-label terms have XOR zero and each column appears twice, with a factor of magnitude at most \(b\) after pulling out the \(e_i\)'s. Their union has at least three coordinates. Their possible parity types are all even or exactly two odd, so the group Young inequality bounds their negative contribution by
\[
 6b^3[E(1-x)+3\min(Ex,O\sqrt{x(1-x)})]T.
\]
Four distinct labels with XOR zero have union size at least four. Their factors are bounded by \(.64\) per covered coordinate after pulling out the four \(e_i\)'s, and their total loss is at most \((3/2)(.64)^4(E+O)^2T\).

For the orthogonal first-moment functions \(U_i\) defined above, let \(J\) be the projection of \(R-1\) onto their span. Without terms arising from distinct relations, its even and odd norms are bounded below by \(4(8/9)\sqrt{(1-x)T}\) and \(4(26/27)\sqrt{xT}\). These follow from the repeated-label formula above: the self-factor is bounded in magnitude by \(3^{-r_i}\), and a negative pair correction has an odd extra support and relative absolute size at most \(3(1/3)^3=1/9\). More precisely, an odd degree-three support cannot strictly contain another odd support of degree at least three. For a different odd support, either the intersection has at most two coordinates and a coordinate lies outside, or the target is a proper subset. The relative pair factor is therefore at most \((1/3)^2|B|\) or \((1/3)^3|B|^2\); multiplying by three in either case gives less than \(1/27\). This justifies \(26/27\) for degree three only. Let \(y=T_{\mathrm{degree}\,3}/T\le x\); the rigorous repeated-label norm lower bound is \(4\sqrt{(8/9)^2(1-y)+(26/27)^2y}\sqrt T\).

The proposed two-label projection error, normalized by \(\sqrt T\), is bounded by
\[
6\sqrt{(E\sqrt{1-x}+O\sqrt x)^2+
4\min(E\sqrt x,O\sqrt{1-x})^2}.
\]
For a three- or four-label correction assign one factor its \(e\) weight and the others \(f\) weights. In a column of the projected support, the number of chosen labels is one or three; the normalized factors are \(\sqrt A\) and \(\sqrt A/3\). Outside it the counts are zero, two or four, of magnitude \(1,|B|,C\). These are bounded by the assigned weights column by column, including when a label appears more than once. Group Young bounds these errors by \((4F^2+F^3)\sqrt T\). Only terms not already counted as repeated-label contributions are included.

Finally put \(g(R)=2(R+2)/(R+3)^2\). By symmetry the linear part of \(R\) acts on the \(U_i\) span with norm at most \(4(E+O)\). In fact a nonzero matrix entry is a translation by the selected support, weighted by its Fourier coefficient times \(A^{r/2}\). Higher terms of \(R\) are bounded pointwise by \(\binom4j\) in degree \(j\), since \(\sum_i |w_i|\le1\). Thus \(1/g(R)\le R/2+9/4\) and weighted Cauchy–Schwarz give a curvature contribution at least \(\|J\|_2^2/(33/4+2(E+O))\).


Divide the resulting bound on the power gap by \(T\). For fixed \(x,\theta\), the positive term has derivative in \(y\) at most \(16[(26/27)^2-(8/9)^2]/(33/4)\), whereas the magnitude of the negative term increases at rate \(9(1+c^2)(b^3-b^5)\), strictly larger. This uses a positive lower bound for the projection norm; the verifier checks it at the adverse corner via the same interval formulas, and the bracket is also positive at \(y=0\) since the total error is at most \(6(.184)+4/9+1/27\). Thus the worst bound is at \(y=x\), which leaves only \(x,\theta\in[0,1]\). The script verifies the displayed rational comparisons and covers that square by \(512^2\) exact outward integer interval boxes. The norm calculations make no probabilistic or floating-point assumption. Run `python3 -B -O verify_fair_walsh_ball.py`. Expected output is 262144 boxes with positive margin greater than .01855.

This density class includes the independent-support theorem above but does not include all nonnegative Walsh densities: the absolute sum of coefficients can exceed one. Removing that bound or allowing singleton supports is not claimed.

## Fair complement-odd densities on an interval of orders

For four iid summands, the uniform input uniquely maximizes output Rényi
entropy among all densities \(p/u=1+g\) such that
\(g(-x)=-g(x)\) in sign coordinates and \(\widehat g(\{i\})=0\) for every
coordinate, for each \(\alpha\in[1.492,1.505]\). In particular there is no
bound on the Fourier coefficient sum, degree, dimension, or variance.
This advances the four-summand case of
[Gu, Conjecture 5.4](https://arxiv.org/pdf/1809.07364#page=21) on a
symmetry class, not for general inputs. Unlike the preceding sections, its
hypotheses allow the Fourier absolute sum to grow without bound. For
example, concatenate \(m\) three-coordinate parities on disjoint blocks,
and use as \(g\) their majority sign for odd \(m\); the total of the
original \(m\) parity coefficients alone grows on the order of \(\sqrt m\).

Tilt the count columns by \(Q^\alpha\). For \(U=4^\alpha,\;V=6^\alpha,\;
Z=2+2U+V\), the single-column moments are
\[
 A=\mathbb E M_1^2=(2+U/2)/Z,\quad B=\mathbb EM_2=(2-V/3)/Z,\quad b=-B,
 \quad C=\mathbb EM_4=(2-2U+V)/Z,\quad D=\mathbb E M_1M_3=(2-U/2)/Z.
\]
Let \(t_j\) be the conditional mean of the product of \(g\) on \(j\)
distinct ordered rows given the sum; \(R=1+4t_1+6t_2+4t_3+t_4\).
Complement reversal changes the sign of odd \(t_j\).
Set \(T=\mathbb E t_1^2=\sum_S A^{|S|}\widehat g(S)^2\).
Every nonzero coefficient has odd degree at least three. Thus
\(\mathbb E t_2=\sum_S(-b)^{|S|}\widehat g(S)^2\ge -(b/A)^3 T\).

We also have \(\mathbb E t_4\ge0\). Group rows in two ordered pairs; the
one-column transfer operator between pairs uses the common pair marginal.
In the marginal-orthonormal basis
\[
1,\quad (x_1+x_2)/\sqrt{2(1+B)},\quad
(x_1-x_2)/\sqrt{2(1-B)},\quad (x_1x_2-B)/\sqrt{1-B^2},
\]
its matrix is diagonal with entries
\(1,\;2B/(1+B),\;0,\;(C-B^2)/(1-B^2)\).
The scalar checker verifies \(C>B^2\). The only negative mode is odd,
so the tensor operator is positive semidefinite on functions invariant
under reversing every sign. The pair function \(g(x_1)g(x_2)\) is
invariant, proving the inequality.

For the projected cubic \(I=\mathbb E[t_1t_3]\), set \(q=-D/(Ab)\) and
let the independent real coordinates \(W_i\) take values
\(\pm\sqrt q\) with probability \(1/(2q)\) each and zero otherwise.
For the multilinear Walsh polynomial let \(T_\lambda\) multiply its
coefficient at \(S\) by \(\lambda^{|S|}\). Then
\[
 I=\mathbb E[(T_{-i A/\sqrt b}g)(W)(T_{i\sqrt b}g)(W)^3].
\]
Indeed the probe row defining \(t_1\) is sampled independently of the
three specified rows *conditional on the sum*. In one coordinate the
six two-sign moments are \(A\) for probe/row and \(B\) for row/row;
the four-sign moment is \(D\), and odd moments vanish. The scaled
latent moments match these values, and columns tensorize.

In one coordinate the evaluation map from the uniform sign to \(W\)
is a contraction \(L^2\to L^4\) at scale \(1/\sqrt3\) and \(L^2\to L^6\)
at scale \(1/\sqrt5\). These follow by comparing the coefficients of the
even powers in \(\mathbb E|a+\rho cW|^{2k}\) against
\((|a|^2+|c|^2)^k\), using \(1<q<5\),
\(\mathbb E W^4=q,\;\mathbb E W^6=q^2\). For complex coefficients use
\(|\operatorname{Re}(a\bar c)|\le |a||c|\) in the paired expansion.
Minkowski gives the product-space contractions. Interpolating the
analytic family of degree multipliers between \(L^2\to L^2,L^4,L^6\)
uses unitary imaginary degree phases on the domain. With Hölder
exponents \(7/2,21/5,21/5,21/5\), it follows that
\[
 |I|\le \|T_{\lambda_p}g\|_2\|T_\lambda g\|_2^3,\quad
 \lambda_p=3^{3/7}A/\sqrt b,\quad \lambda=3^{3/7}5^{1/14}\sqrt b .
\]
The interval checks give \(\lambda_p,\lambda<1\) and
\(c=\lambda_p\lambda^3/A<1\). Use \(L^2\) interpolation exponent \(2/3\) for the three
ordinary rows and zero for the probe. This works because
\(\lambda\le A^{1/3}\) and \(\lambda_p<1\). Pull out the scale ratios
to at least the third power (minimum degree three), then use
\(\|T_{A^{1/3}}g\|_2\le\|T_{\sqrt A}g\|_2^{2/3}\|g\|_2^{1/3}\)
by Hölder on Fourier coefficients.
Since nonnegativity and antisymmetry imply \(|g|\le1\), this gives
\(|I|\le c^3 T\).

For \(\beta=\alpha/(\alpha-1)\), apply Fenchel's inequality
\[
 R^\alpha\ge \alpha(1+s t_1)R-(\alpha-1)(1+s t_1)^\beta,\qquad s=7/8.
\]
The argument \(1+s t_1\) is positive. By complement pairing,
\(\mathbb E[R t_1]=4(T+I)\). For \(t\in[-1,1]\), the even part of
\((1+s t)^\beta\) is at most
\(1+s^2\beta(\beta-1)1.027\,t^2/2\).
In its second derivative the average of the powers of \(1\pm s t\)
with exponent \(\beta-2\) is at most one by concavity if that exponent
is at most one. Otherwise bound each power by its linear factor times
\((15/8)^{1/24}<1.027\), using \(\beta-2\le25/24\).
The second-order bound follows by integrating twice. Thus
\[
 \mathbb E R^\alpha-1\ge T\left[
 4\alpha s(1-c^3)-6\alpha(b/A)^3
 -(\alpha-1)s^2\beta(\beta-1)1.027/2\right].
\]
The bracket exceeds \(0.009\) by the exact interval certificate;
\(T>0\) unless \(g=0\). As \(\alpha>1\), a larger power sum means
strictly smaller output Rényi entropy.

Run `python3 -E -B -O verify_complement_odd.py` in this
directory. It checks 13 closed subintervals using integer exponentiation
and rational arithmetic. The analytic reduction is not Lean-verified.

Draft review request: please independently check the reflected-pair transfer
operator, the conditional-probe moment identity, and the tensor interpolation
used by the Fenchel test. No independent review of these steps is claimed.
### Uniform L2 neighborhood with no density or marginal bound
For h=4 and alpha=3/2, write p/u=1+g, p nonnegative and u uniform.
If v=||g||_2<=39/500, then the tilted power gap is strictly positive
unless g=0, uniformly over dimension. We impose no cap on f and no
fairness condition on the coordinate marginals.

Use the Q^{3/2} tilt and A,b,C,D of the previous proof at alpha=3/2.
Write t_j for the conditional product on j distinct rows, so R =
1+4t1+6t2+4t3+t4. Set gamma=73/100, U=E[T_gamma g(X1)|Y],
a=A gamma, T=sum a^{|S|} ghat(S)^2. We have U>=-1 since the real
Boolean noise operator is positive, E U=0, E[U t1]=T and E U²<=gamma T.
The lowest nonzero degree r is at least one.

For s=9/4 use the clipped noisy Fenchel test z=(3/2)(1+sU)_+.
Its linear contribution zR is no smaller than (3/2)(1+sU)R.
For U>=-1 and s<=4,
`(1+sU)_+^3 <= (1+sU)^3+(s-1)^3 U^4`.
Indeed, on the only affected range x=-U in [1/s,1],
(sx-1)^3/x^4 is increasing. The Fenchel inequality therefore gives
E[R^{3/2}]-1 >= (3/2)(ER-1)+(3/2)s E[RU]
                 -(3/2)s² EU²-(1/2)s³ EU³-(1/2)(s-1)^3 EU⁴.

The mean terms satisfy Et2>=-(b/a)^rT,
|Et3|<=(.407/gamma)^r Tv, |Et4|<=(.386/gamma)^r Tv².
The mixed terms satisfy |E[Ut2]|<=.843^r Tv and
|E[Ut3]|<=.824^r Tv². To see these, use latent rows with probe scale
-i gamma A/sqrt b and ordinary scale i sqrt b, and independent W
of variance one. For two ordinary rows use W a fair sign (no fourth
moment required); for three use fourth moment 1/(3b). One-site matching
gives A on a probe/ordinary pair, -b on two ordinary rows, and -A/3 on
a probe/three-ordinary quadruple. For Et3 use three i sqrt b scales
and fair W; for Et4 use four i sqrt b scales and fourth moment C/b².
Apply Holder and 2→3 on the Rademacher factors for the triple forms,
(7/2,21/5,21/5,21/5) on the projected quartic, and 2→4 on the fourth
latent form. The squared-noise interpolation exponents allocating
the weighted norm are (.3,.85,.85) and (.2,.6,.6,.6), respectively.
Since all scale ratios to the allocated target weight are <=1, factoring
r powers and applying Fourier Holder gives the displayed bounds.

For U moments use the centered, sign-symmetric, one-column output
W=M1/sqrt A with E W²=1 and E W⁴=1/(2A)<9.
The even binomial comparison gives 2→4 at 1/sqrt3. Tensor spectral
interpolation with 2→2 at scale one gives 2→3 at 3^(-1/3).
Fourier Holder yields |E U^k|<=c_k^r T v^{k-2} for k=3,4,
with c_3=3 gamma² sqrt A<.685 and c_4=9 gamma³ A<.643.

The quintic term E[U t4] is not sign-definite and must also be included
in E[RU]. To bound it, replace Fourier coefficients by their absolute
values. A common symmetric real variable W with P(W=0)=3/4 and
P(W=2)=P(W=-2)=1/8 has second and fourth moments 1 and 4.
Give each ordinary row scale sqrt(b) and the probe row scale
u0=gamma*A/sqrt(b). This dominates the absolute one-column joint
moments: pairs have exactly b or gamma*A, and quartets have 4 b^2
or 4 gamma A b, dominating C and gamma*A/3 respectively. Odd
moments are zero in both models, including the fifth. The resulting
Fourier expansion has only nonnegative summands.

The noise map into W has 2-to-5 norm at most one at scale 1/2. For
real a,b it suffices to check E|a+b W|^5 <= (a^2+4b^2)^(5/2),
then tensorize by Minkowski. For x=|a/b|>=2, expand the left as
x^5+10x^3+20x and use the positive second-order Taylor lower bound
for (x^2+4)^(5/2) about x^2. For 0<=x<=2 the left equals
(3/4)x^5+(5/2)x^4+20x^2+8; the squared difference after multiplying
by 16 has eleven positive Bernstein coefficients on that interval
(checked exactly below). The natural b=0 case is equality. Hölder
with exponent 5 for each of the five rows now gives a product of
weighted L2 norms with squared noise scales 4u0^2,4b,4b,4b,4b.
Allocate exponents (2/25,12/25,12/25,12/25,12/25) of a=A gamma.
Each scale is strictly below the assigned a-power and the product
of their normalized square roots is 32 b^(3/2)<.846. Factoring
degree r powers and applying Fourier Hölder as before gives
|E[U t4]| <= .846^r T v^3.

The final difference is at least T times
6s-(3/2)s² gamma-9(.484)/gamma
 -(6(.407)/gamma+9s(.843)+(1/2)s³(.685))v
 -(6s(.824)+(3/2)(.386)/gamma+(1/2)(s-1)³(.643))v²
 -(3/2)s(.846)v³.
This exceeds .015 at v=39/500, including the quintic correction. All
dropped powers r>=1 have bases below one. Keeping the powers instead also
proves a dimension-independent high-degree comparison: if r>=24 and
v<=1.057^r, the fair bound still holds, without restricting spectral size
or input density from above. Indeed the exact lower bound at r=24 is
positive, and after inserting v=1.057^r every subtracted exponential
base is less than one. As one consequence, with no separate L2 hypothesis,
this proves the comparison for n>=1000 and minimum degree r>=2n/3.
Indeed the conditional atom bound in
[the high-tail note](long_parity_tail_projection.md) with no core and
t=floor((r-1)/2)>=.331n gives J>=2^(.905n), since H_2(.331)>.915
and log_2(n+1)<=.01n. Thus v<=2^(.0475n)<1.057^r. [Gu, Proposition 5.7](https://arxiv.org/pdf/1809.07364#page=23)
proves qualitative local maximality for two summands. This four-summand
statement instead gives an explicit positive radius independent of dimension,
including correlated inputs and arbitrary coordinate marginals. It advances
a local region of [Gu's Conjecture 5.4](https://arxiv.org/pdf/1809.07364#page=21),
not the general statement or a claim of priority.

Run `python3 -E -B -O verify_uniform_l2_neighborhood.py` here. The
integer/rational checker proves the displayed scalar inequalities and positive
margins both for the corrected radius and for r>=24, together with the
quintic moment constants and the Bernstein check. Draft review requested for the
conditional probe identities, tensor interpolation, and clipped
Fenchel test; these analytic steps have not been independently reviewed.

### Dimension-uniform interval immediately below order two

A separate [analytic argument](near_two_walsh_algebra.md) treats any fixed
number of summands \(h\ge4\), any fixed bound on the nonconstant Walsh
\(\ell^1\) norm of the input density, and all dimensions. Its order interval
has positive width below two, depending on those two bounds, and does not
extend the preceding order-\(3/2\) results to arbitrary inputs. It uses
neither fair marginal assumptions nor independence of the Walsh supports.
The general unrestricted Gu conjecture remains open. Please scrutinize
the mixed-support high-degree estimate and dimension-independent derivative
bound; these are analytic arguments awaiting independent review and are
not Lean-verified.

The [bounded-density argument](near_two_bounded_density.md) replaces
the Walsh norm cap by a pointwise density cap and gives an explicit
dimension-uniform interval. It uses a positive Gamma mixture of
weighted Parseval inequalities. Please review the tilt/reflection
cancellation and the return from the quadratic surrogate to the
Rényi power functional. It has not been independently reviewed or
formalized.

A further [product-mixture note](near_two_product_mixtures.md)
treats inputs with uniformly bounded exponential Walsh square norm,
mixtures with bounded exponential bias-energy moment, and mixtures
of arbitrarily biased product components with a fixed positive lower
bound on nonzero mixture weights. None requires a pointwise density
cap. These arguments are independent-review targets, not verified
general solutions.

The [gauge nonconvexity result](binary_gauge_nonconvexity.md) rules out
a natural proof strategy: in both h=3 and h=4 the homogeneous
convolution gauge ceases to be convex on binary cubes arbitrarily
close to order two from below. The transfer uses a Gaussian limit
with a rigorously checked sign, and is an **obstruction to a proof
method**, not to the entropy conjecture. Please review the score-term
derivative in the limit and its tensor transfer. There is no Lean
proof or independent review yet.

A [Gaussian weak-bias limit theorem](gaussian_product_mixture_entropy.md)
gives the uniform entropy comparison for the full conjectured upper
order range (1,2] in an asymptotic class of product-mixture inputs.
The latent dimension, bounded latent law, and bias scale are arbitrary
but fixed before the binary replication limit. Please review the
two-replica covariance argument and the binary-to-Gaussian passage.
This is not a finite-dimensional general theorem.

For a complementary exchangeable limit, the
[log-concave Hamming-weight tilt argument](gaussian_logconcave_exchangeable.md)
does not assume a positive mixture of biased products. It uses the OU
generator and negative posterior score covariance to prove an eventual
finite result for fixed log-concave tilts. It does not claim a result
for arbitrary exchangeable laws or non-asymptotic dimensions.

The [finite midpoint coupling argument](centrally_symmetric_finite_gluing.md)
removes all density and Fourier restrictions under simultaneous
bit-complement symmetry. For four summands it covers order 3/2 and
indeed every order at least 5/4, in every finite dimension; for
dyadic arities it gives a window at order two. This is a finite
theorem, not just a limiting or local result. Non-symmetric inputs
remain open. Independent review of the recursive reflection,
finite Gram factors and Gibbs step is requested.

The [Gaussian symmetric-limit theorem](symmetric_gaussian_self_coupling.md)
uses the scalar self-coupling theorem of Zou, Chen, Ozgur and Wang
recursively for dyadic arities. It gives the full upper-order range
for every symmetric limiting Hamming law, and transfers by a
lattice local CLT to exchangeable binary sequences with a non-Gaussian
symmetric limit. The finite center-symmetric theorem above is
non-asymptotic in a narrower order range; the two claims are distinct.

The same finite midpoint proof and an integer-interval Gram check
also cover centrally symmetric order-3/2 inputs for eight and
sixteen summands. At larger tested arities (32, 64 and 128) the
top order-3/2 half-kernel is provably non-PSD, an obstruction to
this particular recursion, not an entropy counterexample.

- [Conditional two-row dual: spectral mass and parity lifts](conditional_two_row_dual.md)

- [Parity-gated biases and balanced Boolean graphs](parity_gated_bias.md)

- [Multiple conditional parity biases](multiple_parity_gates.md)

- [Small departures from reversing-mask symmetry](near_reversing_mask.md)

- [Fair marginals and bounded density without symmetry](bounded_fair_no_symmetry.md)

- [Bounded density without restrictions on the marginals](bounded_any_marginal.md)

- [Signed-comparison obstruction at order 3/2](signed_comparison_15.md): the ordinary-vs-balanced route fails at this fixed order; not a uniform-extremum counterexample.

- [Finite weak-bias product mixtures without replicated blocks](finite_weak_bias_dimension_free.md): a dimension-uniform sufficient concentration criterion for all interior orders.

- [Calibrated Gaussian comparison](calibrated_gaussian_comparison.md): favorable local correction and weak-latent comparison, but no positive one-column transfer.

- [Constant-weight inputs](constant_weight_four_adder.md): all finite Hamming layers, with a uniform logarithmic deficit and bounds for some mixtures.

- [All Gaussian exchangeable weight laws](gaussian_exchangeable_all_weights.md): sharp Fourier inequality, and a necessary Gaussian weak limit for finite exchangeable counterexamples.

- [Well-mixed additive sketches](additive_sketch_four_adder.md): arbitrary finite-group modulations, including growing residue periods and high-distance parity sketches.

- [Finite exchangeable comparisons with controlled curvature](finite_exchangeable_near_gaussian.md): large-dimension log-concave layer laws and a quantitative moment restriction.

- [Strongly Rayleigh inputs](strongly_rayleigh_ehrenfest.md): all-dimension strict Ehrenfest monotonicity for stable count laws.

- [Binary hidden Markov forests](hidden_markov_tree_four_adder.md): finite entropy monotonicity for general transition signs by log-concave count messages.
