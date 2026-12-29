# A capped estimate for a compact section

The weight and use of record jumps are motivated by [the five-dimensional prescribed-shell argument](../../TruthMines/Results/FiveDimDegenerateHawkingRigidity/README.md). The estimate here works on bundles over a compact section. It will be applied to an exactly mean-zero curvature variation.

## 1. Operators

Let $(M,\gamma)$ be a smooth closed Riemannian manifold, with commuting Killing fields $S,K$ preserving a positive smooth function $\Gamma$. Let $c>0$ be a constant. Use tensor bundles built from $TM$, its dual and trivial lines by sums and tensor products. Use the fixed bundle metric, induced connection $\nabla$ and measure $ds\,d\mu_\gamma$ on the cylinder $s>s_0$. Write $D=\partial_s$ and
$$
 H=\pm e^s\mathcal L_S/c,\qquad Z=\mathcal L_K/c,\qquad Y=H+Z,\qquad
 a_0^{ij}=\Gamma\gamma^{ij}/c,\qquad
 A_0=\nabla_i(a_0^{ij}\nabla_j).
$$
The sign is fixed on each cylinder. $H,Z$ are skew-adjoint on the section, commute with one another and with $A_0$, and $[D,Y]=H$. Write $|\nabla w|_{a_0}^2=a_0^{ij}\langle\nabla_i w,\nabla_j w\rangle$.

Assume the closure of the flow of $S$ is a torus of rank one or two. Assume also
$$
 |\xi(K)|^2<c\Gamma|\xi|_\gamma^2
 \quad\text{for every nonzero covector with }\xi(S)=0. \tag{1}
$$
This includes the fibers at any zeros of $S$. On the unit cosphere the zero set of $\xi(S)$ is compact. By (1) and continuity, for some $0\le\kappa<1$ we have
$$
 |Zw|\le\kappa|\nabla w|_{a_0}
                   +C e^{-s}|Hw|+C|w|. \tag{2}
$$
Indeed use the strict bound near that zero set and add a fixed multiple of $|\xi(S)|$ outside it. Apply the resulting estimate to each scalar component of the covariant derivative and use the triangle inequality in the fiber. Lie derivatives differ from covariant derivatives by bounded endomorphisms before multiplication by $e^s$.

Consider a formally symmetric operator
$$
 P=D d D + (Y+V)D+D(Y+V)+\nabla_i(a^{ij}\nabla_j), \tag{3}
$$
where products denote composition. The scalar $d$ is real, $a$ is real symmetric, and the angular drift $V=\nabla_v+\tfrac12\operatorname{div}_\gamma v$ is skew-adjoint. The quantities $d-1$, $a-a_0$, $v$ are $O(e^{-s})$ with all fixed finite cylinder derivatives, and their $\mathcal L_S$ derivatives are $O(e^{-Ns})$ for every fixed $N$, also with derivatives. Only finitely many such orders are needed.

## 2. Weight and estimate

For some fixed $0<\beta<\alpha<1/2$ we have
$$
 4\beta(1-\beta)>\kappa^2 .
$$
For example, choose $\beta=\tfrac12-\tfrac14(1-\kappa)$ and $\alpha=(\tfrac12+\beta)/2$. Then $\alpha-\beta=(1-\kappa)/8$ and
$$
 (1-\beta)y^2-\kappa x y+\beta x^2
 =\tfrac{\kappa}{2}(x-y)^2+\tfrac{1-\kappa}{4}(x^2+3y^2).
$$
We use smooth positive rates $\ell=\Phi'$ with $0\le\ell'/\ell\le\alpha$, $\ell^{(j)}=O(\ell)$ for $1\le j\le3$. Below a threshold $b$ we have $\ell'/\ell=\alpha$. Above $b+1$ the rate is constant. We will choose a sequence of such weights depending on the torus frequencies, with $\inf_{s\ge s_0}\ell\to\infty$ and the following property. Given any fixed $\epsilon>0$, we can arrange for $s\ge b$ and every section $w$ of torus average zero that
$$
 \ell^2\|w\|^2_{M}\le\epsilon
       \big(\|Hw\|^2_{M}+\|\nabla w\|^2_{M}\big). \tag{4}
$$
All constants in the derivative bounds are independent of $\epsilon$.

**Estimate.** For sufficiently large $s_0$, a sufficiently small fixed $\epsilon$ and all large members of this sequence, every smooth compactly supported section $u$ of torus average zero at each $s$ satisfies
$$
 \int\ell e^{2\Phi}
 \left(|Du|^2+|Hu|^2+|\nabla u|^2+\ell^2|u|^2\right)
 \le C\int e^{2\Phi}|Pu|^2. \tag{5}
$$
We do not require $P$ to preserve the zero-average subspace.

## 3. The commutator

Put $w=e^\Phi u$. Denote the symmetric and skew parts of $e^\Phi P e^{-\Phi}$ by $L$ and $B$. They are
$$
 L=P+d\ell^2,\qquad B=-2d\ell D-(d\ell)'-2\ell(Y+V).
$$
First put $d=1$, $a=a_0$, $V=0$, and use subscripts zero for these operators. Then $R=D+Y$ is skew-adjoint and
$$
 L_0=R^2-Y^2+A_0+\ell^2,\qquad B_0=-2\ell R-\ell'.
$$
Integrate by parts to obtain
$$
 \langle[L_0,B_0]w,w\rangle
 =4\int\left(\ell'|Rw|^2+\ell\langle Hw,Yw\rangle+\ell^2\ell'|w|^2\right)
 -\int\ell'''|w|^2 . \tag{6}
$$
For complexified sections all pairings in these formulas take real parts. Indeed $[R^2,B_0]=-4\ell'R^2-4\ell''R-\ell'''$, and $[R,-Y^2+A_0+\ell^2]=-HY-YH+2\ell\ell'$. The second multiplier is
$$
 -\langle L_0 w,\ell w\rangle=
 \int\ell\left(|Rw|^2-|Yw|^2+|\nabla w|_{a_0}^2-\ell^2|w|^2\right)
 -\tfrac12\int\ell''|w|^2 .
$$
Subtracting $4\beta\langle L_0 w,\ell w\rangle$ in (6) gives, up to an error bounded by $C\int\ell |w|^2$, four times the integral of $\ell$ times
$$
 (\ell'/\ell+\beta)|Rw|^2+(1-\beta)|Yw|^2-\langle Zw,Yw\rangle
  +\beta|\nabla w|_{a_0}^2+(\ell'/\ell-\beta)\ell^2|w|^2. \tag{7}
$$
By (2) and the choice of $\beta$, the quadratic form in $Yw,\nabla w$ controls both with a fixed positive margin, up to small $e^{-s}$ errors and $C|w|^2$. To see this explicitly first solve $|Hw|\le |Yw|+|Zw|$ using (2) for large $s_0$. This bounds $|Hw|$ by $C(|Yw|+|\nabla w|+|w|)$. Substitute back in (2), and use Young's inequality on the term $C|w|\,|Yw|$. Also $Dw=Rw-Yw$. The last term in (7) has positive coefficient $\alpha-\beta$ below $b$. On the rest use (4) with $\epsilon$ small enough to absorb the negative part and to retain control of $\ell^2|w|^2$. Thus after integration we have a positive multiple of
$$
 \mathcal E(w)=\int\ell\big(|Dw|^2+|Hw|^2+|\nabla w|^2+\ell^2|w|^2\big).
$$
Here the lower order error is absorbed by taking the minimum rate sufficiently large.

We detail the stability under (3), since treating a change in the principal symbol as a zeroth order perturbation would not suffice. Write
$$
 L-L_0=D(d-1)D+VD+DV+\nabla_i((a-a_0)^{ij}\nabla_j)+(d-1)\ell^2,
$$
$$
 B-B_0=-2\ell(d-1)D-((d-1)\ell)'-2\ell V.
$$
Then
$$
 |\langle([L,B]-[L_0,B_0])w,w\rangle|
   +|\langle(L-L_0)w,\ell w\rangle|
      \le C e^{-s_0}\mathcal E(w). \tag{8}
$$
Here is an order-by-order justification. Expand each commutator before integrating. For the ordinary $D$ and $\nabla$ terms the third derivatives cancel by scalar principal symbols. Moving covariant derivatives past one another contributes only smooth bounded curvature and its derivatives. Each remaining derivative term through order two has a coefficient $O(e^{-s}\ell)$ with its first derivatives, since each difference includes a small coefficient. The potential $\ell^2 d$ contributes only multiplication of size $O(e^{-s}\ell^3)$ in the difference. For terms involving $H$, use $[D,H]=H$ and commute Lie derivatives through natural covariant differentiation, with the derivative index included. Thus the commutator of $H$ with an angular operator from a small coefficient differentiates just that coefficient by $\pm e^s\mathcal L_S/c$, still $O(e^{-s})$ by the hypotheses. The same holds for multiplication operators. The surviving terms with explicit $H$ have at most one other derivative and a coefficient $O(e^{-s}\ell)$. This can also be seen directly from $2HD+H$ in $L_0$ and $-2\ell H$ in $B_0$. Place $H$ rightmost using the same rules, then integrate the other derivative once. Only ordinary first derivatives of the small coefficients are needed in this integration. These bounds and a single integration by parts for the second multiplier give (8).

Finally,
$$
 \|e^\Phi Pu\|^2=\|Lw\|^2+\|Bw\|^2+\langle[L,B]w,w\rangle .
$$
The cost of the second multiplier is at most $\tfrac12\|Lw\|^2+C\int\ell^2|w|^2$. Absorb the latter by the large minimum rate and (8) by the choice of $s_0$. Returning to $u$ costs only the included mass term because $e^\Phi Du=Dw-\ell w$. This proves (5).

## 4. Choice of the capped rates

Take angular generators $S_i$ of the torus with period $2\pi$ and write $S=\sum\omega_i S_i$. There are unbounded integers $N$ for which
$$
 \min_{0<|m|_\infty\le N}|m\cdot\omega|\ge c_1/N. \tag{9}
$$
In rank one there is a fixed gap. In rank two take the integer radii just before each strict new record of the minimum. There are infinitely many records by the pigeonhole principle for an irrational ratio. A minimizing vector $p$ at radius $N$ and the new one $q$ at $N+1$ are independent, since the strictly improved value could not come from a longer collinear multiple. For either index with $\omega_i\ne0$, expansion of the determinant gives
$$
 |\omega_i|\le|\det(p,q)\omega_i|\le(2N+1)|p\cdot\omega|.
$$
This proves (9) with no arithmetic hypothesis other than using the actual closure torus.

Set $b=2\log N$ and take $\ell(s)=\delta N\exp(\alpha(s-b))$ for $s\le b$. Continue the logarithmic derivative by a fixed smooth transition from $\alpha$ to zero on $[b,b+1]$, valued in $[0,\alpha]$. Then the minimum rate for fixed $s_0$ grows like $N^{1-2\alpha}$ and $\ell\le e^\alpha\delta N$. On characters with $0<|m|_\infty\le N$, $H$ has modulus at least $c_1 N/c$ when $s\ge b$. On the higher characters use
$$
 \sum_i\|\mathcal L_{S_i} w\|_M^2
       \le C(\|\nabla w\|_M^2+\|w\|_M^2).
$$
Orthogonal character decomposition, including for tensor fields, gives
$N^2\|w\|_M^2\le C(\|Hw\|_M^2+\|\nabla w\|_M^2)$ for large $N$ when the invariant part vanishes. Choose the fixed positive $\delta$ small enough for (4). This argument makes no freeness assumption about the torus action.
