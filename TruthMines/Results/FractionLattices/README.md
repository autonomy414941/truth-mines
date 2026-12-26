# Row quotients and the perturbation conjecture

[Buys, Polak and Zuiddam, Section 5, *Perturbations*](https://arxiv.org/abs/2506.14654)
ask whether their perturbed matrix gives a subgroup construction and a
principal-minor certificate for the family of
[Bohman, Theorem 1.4](https://doi.org/10.1090/S0002-9939-04-07470-2).
They checked dimensions 3 through 10. **Both conjectures hold in all
dimensions**. The same proof gives a construction for general fraction
graphs and improves odd-cycle bounds on an infinite progression.

## The construction

For positive integers $b,t$, a nonnegative integer $a$, and $n=bt+a$,
put $h_i=\lfloor t/b^i\rfloor$ and $r_i=t\bmod b^i$. Define

$$p_0=1,\qquad p_{i+1}=h_i n^i+r_i p_i.$$

In dimension $d$, there is a subgroup of $(\mathbb Z/p_d\mathbb Z)^d$
of order $p_d$ with minimum normalized cyclic sup distance at least $b/n$.
Consequently

$$\alpha(E_{n/b}^{\boxtimes d})\ge p_d.$$

Here $E_{n/b}$ has $n$ vertices with distinct residues adjacent at
cyclic distances less than $b$. The subgroup lives at modulus $p_d$.
Rounding each coordinate $x$ to $\lfloor nx/p_d\rfloor$ preserves the
required separation and the cardinality, but can lose the group structure.
The Lean theorems are `subgroup`, `fraction_code` and `fraction_bound`
in `TruthMines.Results.FractionLattices`.

Use the integral matrix $B$ with zero-based entries

$$B_{ij}=\begin{cases}
 t & i=j,\\
 -a b^{j-i-1}&i<j,\\
 h_i b^j&i>j.
\end{cases}$$

The row-dependent quotients are essential to the construction. Set
$D_{ij}=b^{i+1}B_{ij}b^{-j}$. Then $D=L-aJ$ for the all-ones matrix
$J$ and a lower triangular $L$ with diagonal $n$ and strict lower entries
$n-br_i$ in row $i$. To compute the determinant put
$F_i=1-(b/n)^ip_i$. The recurrence is $nF_{i+1}=a+br_i F_i$.
The vector of first differences of $F$ maps under $L$ to the constant
vector $a$. A rank-one determinant update gives
$\det D=n^d(1-F_d)$, hence $\det B=p_d$.

For $v=Dy$ write $U_i=\sum_{j<i} y_j$ and $T=U_d$. Then

$$v_i=nU_{i+1}-br_iU_i-aT,\qquad
ny_i-v_i=aT-(n-br_i)U_i.$$

Suppose $v_i(ny_i-v_i)<0$ whenever $v_i\ne0$. Negate the input if
necessary so $T\ge0$. Since $r_i$ is nondecreasing, induction keeps
$(n-br_i)U_i\le aT$. Indeed this forces $v_i\le0$, and the first equation
propagates the inequality. If $T>0$ the same induction keeps $U_i<T$
even at $i=d$, a contradiction. If $T=0$ all prefixes vanish.

Writing $A=\operatorname{adj} B=p_d B^{-1}$ and undoing the scaling gives
a sign witness for $A-(bp_d/n)I$ on every nonzero real input. This
property passes to all principal submatrices $Q$. The determinant of
$(1-s)I+sQ$ cannot vanish for $0\le s<1$, hence $\det Q\ge0$.
On a nonzero integer input the witness supplies a coordinate of the
lattice image of magnitude at least $bp_d/n$. The kernel of reduction
of $A$ modulo $p_d$ is $B\mathbb Z^d$, giving the subgroup order.

## Exact specialization

For $d=k+3$, $\ell\ge0$, $b=2$, $a=1$ and
$t=2^{d-2}(2\ell+1)$, `Bohman.perturbed_eq` identifies $B$ with the
matrix $B_{d,\ell}+2^{d-2}\widetilde C(I-C)^{-1}$ of Section 5,
including the deleted bottom entry of the shift. Here $m=2t+1$ and

$$p_d=p'=\ell m^{d-1}+m^{d-2}(m-1)/2,\qquad q'=2p'/m.$$

`Bohman.perturbation` proves integrality, the determinant and product
identities, the nonnegativity of every principal minor of $A-q'I$,
and the exact lattice minimum $q'$. The equation
$B(2,-1,0,\ldots)^T=m e_0$ supplies a vector attaining it.
`Bohman.independent_subgroup` gives the subgroup at modulus $p'$.
Bohman's ordinary independence bound was already known.

## Odd cycles

For $n=32j+41$, $j\ge0$, the fifth power gives
$\Theta(C_n)>n/2-1/8$ (`progression`). With $M=(n^2-n-8)/16$,
`comparison` checks that even $(M^4+6M^2+14)n^8$ is below
$(n/2-1/8)^{16}$. This strictly improves the sixteenth-root bound with
$M^4+6M^2-16M+14$ in
[Donahue, Theorem 1, December 15, 2026](https://github.com/0thernes/erdos-142-odd-cycle-infinite-family/releases/tag/v1.0.0)
on this whole subprogression. Theorems `cycle41` and `cycle73` also
improve the stronger individual bounds in Theorems 3 and 5 there.

| $n$ | $d$ | $p_d$ | Strict lower bound | Earlier bound (approx.) |
|---:|---:|---:|---:|---:|
| 41 | 5 | 3,511,609 | 20.3751695 | 20.3569250 |
| 73 | 6 | 2,328,224,113 | 36.4058182 | 36.3648732 |

The proofs use the repository's strong powers of `SimpleGraph.cycleGraph`
and `shannonCapacity`. The exact capacities remain open.
