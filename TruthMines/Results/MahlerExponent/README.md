# The growth exponent for counting polynomials of bounded Mahler measure

Let $N_T(D)$ count the nonzero integer polynomials of degree at most $D$
with Mahler measure at most $T$. Let $A_m(D)$ count integer polynomials of
degree exactly $D$ with Mahler measure exactly $m$. Both counts allow either
sign, repeated factors, arbitrary content and roots at zero.

For every fixed real $T\ge1$ and every fixed positive integer $m$,

$$
\lim_{D\to\infty}\frac{\log\log N_T(D)}{\log D}
=\lim_{D\to\infty}\frac{\log\log A_m(D)}{\log D}
=\frac12 .
$$

[Statement.lean](Statement.lean) and [Solution.lean](Solution.lean) state and prove these limits as `growth_exponent`
and `level_exponent` (proved in [Exponent.lean](Exponent.lean)). The finite estimates in [Levels](Levels.lean) and
[Upper](Upper.lean) give, for $1\le m\le T$,

$$
2^{\lfloor\sqrt D\rfloor} \le A_m(D) \le N_T(D)
\le \exp\!\left(760T^3\sqrt{2(1+e^2)(D+1)(1+4\log T+\log(D+2))}\right).
$$

This determines the power of $D$ in the logarithm of each count. A factor
of order $\sqrt{\log D}$ remains between the bounds for that logarithm.

## Comparison

* [Dubickas and Konyagin (1998), pp. 327–328](https://matwbn.icm.edu.pl/ksiazki/aa/aa86/aa8643.pdf#page=3)
  prove exponential bounds for fixed $T>1$, with degree exact, constant
  term nonzero and leading coefficient positive. The degree-at-most version
  appears in [Dubickas (2024), (3)](https://nyjm.albany.edu/j/2024/30-37p.pdf#page=2).
* [Dubickas (2024), Theorem 1.1 and the discussion on p. 830](https://nyjm.albany.edu/j/2024/30-37p.pdf#page=3)
  gives $\log A_m(D)=O_m(D^{2/3}(\log D)^{4/3})$ and explains why no
  exponent below $1/2$ can work. The bounds here attain the limiting
  exponent $1/2$ even for the full sublevel set. At $T=1$, the classical
  asymptotic for cyclotomic products by Boyd and Montgomery is sharper.
* [The earlier subexponential bound](../MahlerCount/README.md) shows
  $\log N_T(D)=o(D)$. It counts approximations to exceptional roots and
  gives no fixed power saving. The proof below needs no net of roots.
  It uses the reflection identity and first-coefficient arithmetic from
  that work and logarithmic energies from [SparseLehmer](../../SparseLehmer/Energy.lean).

## Proof

### A bound on the loss of a filter

Start with a separable polynomial of degree $d\le D$ and write $U_n$ for
its power sums for $n>0$, with $U_0=0$. Regard the sequence as a formal
series. For a series $v$ write
$E_n(v)=\sum_{j=0}^n|v_j|^2$ and $H_n(v)=\sum_{j=0}^n |v_j|^2/(j+1)$.

Reflect every root $z$ outside the unit circle to $1/\overline z$ and
denote the resulting power sums by $V$. Let $B$ be the product of the
Blaschke factors at $1/z$ over the reflected roots. Then
$B(U-V)=-XB'$, $|B_0|\ge1/T$, and multiplication by $B$ contracts both
$E_n$ and $H_n$. In particular $H_d(XB')\le d$.

The resultant of the polynomial with its derivative, computed with both
degree bounds $d$, is a nonzero integer. This bounds the sum over ordered
pairs of distinct roots of $\log |z_i-z_j|$ below by $-2d\log T$.
Move the reflected points radially inward by a factor $\exp(-1/(d+1))$.
Expanding the logarithmic kernel as a sum of squares and bounding its
diagonal by $\log(d+2)$ gives
$H_d(V)\le e^2 d(1+4\log T+\log(d+2))$.
See [Spacing](Spacing.lean), [Potential](Potential.lean) and
[Damping](Damping.lean).

Let $L=2(1+e^2)(D+1)(1+4\log T+\log(D+2))$. For each prefix form the infimum

$$
I_n(U)=\inf_{b_0=1} J_n(b,bU),\qquad
J_n(b,y)=L E_n(b)+H_n(y).
$$

It is nondecreasing. Using $b=B/B_0$ gives $I_d(U)\le2T^2 L$
by [Allowance](Allowance.lean).

### Only increases in the infimum need to be recorded

Suppose two inputs of degree $d$ and common leading coefficient $a$
first differ at coefficient $d-n$, by an integer $\Delta$. Their series
$U,W$ agree below $n$ and $|U_n-W_n|=n|\Delta|/|a|$.
Write $q_n(U)=I_n(U)-I_{n-1}(U)+1$.

Choose filters $b,c$ within one of the respective infima at $n$. Below
$n$ the midpoint of $(b,bU)$ and $(c,cW)$ is a valid fit to the common
prefix. Hence the parallelogram law gives

$$
J_n(b-c,bU-cW) \le 2(q_n(U)+q_n(W)).
$$

The determinant of this difference with $(b,bU)$ equals $-bc(U-W)$.
Its coefficient at $n$ has modulus $|U_n-W_n|$. Cauchy–Schwarz bounds
its square by $2(n+1)/L$ times the product of the two losses. Consequently

$$
n |\Delta|^2 \le 24 T^4(q_n(U)+q_n(W)).
$$

This estimate uses only the common prefix and upper bounds on total loss.
See [Midpoint](Midpoint.lean), [Determinant](Determinant.lean) and
[Decode](Decode.lean).

Record $a$, the widths $w_n=\lfloor48 T^4 q_n(U)/n\rfloor$ and each
coefficient modulo $w_n+1$. If both records agree then the displayed
bound gives $|\Delta|^2<w_n+1$, contradicting the nonzero multiple of
$w_n+1$ required by equal residues. Both the widths and the least
nonnegative residues form partitions of weight at most $144T^6 L$ by
telescoping. [EulerProduct](EulerProduct.lean) bounds the logarithm
of the partition generating function at $e^{-t}$ by $2/t$.
[Budget](Budget.lean) concludes the count for a fixed degree.

### Multiplicities and the lower bound

Write $P=A B^2$ over the integers with $A$ separable, using Gauss's lemma.
Each factor still has measure at most $T$. Counting $A$ and repeating on
$B$ halves the degree bound at each step. [Halving](Halving.lean) and
[Upper](Upper.lean) sum the resulting geometric bound.

For the other direction, take any subset of the first $\lfloor\sqrt D\rfloor$
cyclotomic polynomials, form its product, pad to degree $D$ with a power
of $X$, and multiply by $m$. Primitive roots of unity recover the subset.
See [Examples](Examples.lean) and [Levels](Levels.lean).

The iteration on quadratic loss was inspired by the
[Alpöge–Anonymous–Claude proof suite](https://math.mit.edu/~drew/alpoge-anon-claude/),
particularly the checked [Hilbert space energy argument](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/98801d9fb66bbd7396f1bdd4aa67e463b75541a5/Edition/P/Arithmetic/A/ApproximateFixedPointIteration.lean#L120).
Here the comparison uses a midpoint of two different fits. All steps are
proved with existing dependencies. Counting does not by itself give a
uniform Lehmer gap for a single polynomial.
