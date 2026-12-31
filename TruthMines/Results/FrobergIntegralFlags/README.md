# Integral Fröberg flags in five and six variables

For each row of the table there is one ordered list of **integer forms**
$F_1,\ldots,F_N$, beginning with $x_1^d,\ldots,x_n^d$. Extend it by zeros.
Over **every field** $K$, simultaneously for every $r\ge 0$, the Hilbert
series of $K[x_1,\ldots,x_n]/(F_1,\ldots,F_r)$ is

$$
\left[\frac{(1-t^d)^r}{(1-t)^n}\right]_+ .
$$

The brackets discard the first nonpositive coefficient and all later
coefficients. The entries of the list are independent of the field and the
length of the prefix. In particular these are witnesses over the prime
fields themselves, including $\mathbb F_2$.

| Variables $n$ | Degree $d$ | $N=\binom{n+d-1}{d}$ | First vanishing degree for $r=n+1$ | Flag |
|---:|---:|---:|---:|---|
| 5 | 6 | 210 | 16 | [sextics](../../../certificates/froberg-integral-flags/sextics.json) |
| 5 | 7 | 330 | 19 | [septics](../../../certificates/froberg-integral-flags/septics.json) |
| 6 | 5 | 252 | 15 | [quintics](../../../certificates/froberg-integral-flags/quintics.json) |

There is also a **single principal open over the integers** for each row.
Its defining polynomial in the coefficient variables has value 1 at the
displayed flag. Every field-valued point on that open has the stated
Hilbert series for every prefix. Fixing the later coefficients at the
integer flag gives the corresponding principal open in the ordinary
coefficient space of exactly $r$ forms. This proves the generic statement
over infinite fields and supplies a point over every finite field.

This is a hybrid proof. [Solution.lean](Solution.lean) (claims in [Statement.lean](Statement.lean)) proves the implications from
finite integer predicates `BlockTests` in Lean. The [certificate package](../../../certificates/froberg-integral-flags/)
checks those predicates independently. The three closed numerical matrix
computations run outside the Lean kernel.

## Relation to the conjecture

[Fröberg (1985)](https://doi.org/10.7146/math.scand.a-12092) predicts the
truncated Hilbert series for general homogeneous forms. The sextic and
quintic rows answer the characteristic-zero questions
[`FrobergConjectureFiveVariableSexticsCharZero`](../FrobergFiveVariableQuintics/Statement.lean)
and [`FrobergConjectureSixVariableQuinticsCharZero`](../FrobergSixVariableQuartics/Statement.lean).
The definition of `hilbert` uses the same quotient of the homogeneous
submodule by the degree piece of the ideal span as those questions.

* The adjacent [five-variable quintic](../FrobergFiveVariableQuintics/)
  and [six-variable quartic](../FrobergSixVariableQuartics/) results in
  this repository prove their all-count statements in characteristics
  zero and two. The present results change the degrees and establish
  simultaneous integral witnesses in arbitrary characteristic.
* [Boij, Dannetun and Lundqvist, Theorems 1 and 2](https://arxiv.org/abs/2605.03872)
  treat degree through $d+2$ for $d>2$, and through $2d-1$ for sufficiently
  many variables. [The subsequent bound through $2d$](https://aixiv.online/abs/2610.02461)
  also assumes sufficiently many variables. All three rows here require
  information beyond $2d$. For example, eight quintics in six variables
  give dimensions 440, 0 in degrees 12, 13.
* [Zhang and Wang's four-variable endpoint computation](https://zenodo.org/records/22092795)
  treats quintics and septics in characteristic zero.
  [Vojdanovski's four-variable preprint](https://hexagonmath.org/2612.00504v3)
  treats arbitrary degrees in characteristic zero. The claims here concern
  five and six variables, with a different uniformity requirement on the
  witnesses.

The remaining cases of the conjecture, including mixed degrees, are outside
the claim.

## Why so few matrices suffice

Write $H_r(j)$ for the dimension of the degree-$j$ quotient and $U_r(j)$
for the untruncated coefficient. Multiplication by $F_{r+1}$ on the quotient
by the first $r$ generators gives, for $j\ge d$,

$$
H_{r+1}(j) \ge H_r(j)-H_r(j-d),\qquad
U_{r+1}(j) = U_r(j)-U_r(j-d).
$$

Fix $j$ and choose a prefix length $p$ with all coefficients $U_p(i)$
nonnegative up to $j$. Deleting factors $1-t^d$ preserves this property,
so the result in lower degrees gives $H_r(j-d)\le U_r(j-d)$ for $r\le p$.
Consequently $H_r(j)-U_r(j)$ is nondecreasing from $r=0$ to $r=p$.
It starts at zero. One upper bound $H_p(j)\le U_p(j)$ proves equality
throughout this interval. If truncation occurred earlier, both functions
vanish there by propagation of zero quotient pieces.

For the remaining prefixes the plan verifies truncation by $j$ at $p+1$
and vanishing at a prefix of length at most $p+1$ in degree at most $j$.
These tests can coincide. For example, at $n=5,d=6,j=8$ a single square
block with determinant $\pm1$ at $p=33$ handles all $r$.

The final degree checked is $n(d-1)+1$, with $p=n$. The polynomial
$(1+t+\cdots+t^{d-1})^n$ then supplies the entire tail of the untruncated
series at $p$. This argument works with relations of arbitrary order.

## Proof map

| File | Role |
|---|---|
| [Graded](Graded.lean) | Macaulay image, dimensions, propagation of vanishing and the one-generator inequality |
| [Propagation](Propagation.lean) | Power series identity, monotonicity of the difference and the all-prefix theorem |
| [Plans](Plans.lean) | All 92 arithmetic targets and coverage checks by kernel reduction |
| [Integral](Integral.lean) | Lift Bézout combinations of minors to a principal open, specialize and restrict to finite tuples |
| [Determinant](Determinant.lean) | Squared Hadamard bound over the integers with triangular column operations |
| [Blocks](Blocks.lean) | Primitive relations, integral inverses, and lifting through an identity block |
| [Main](Main.lean) | Specializations to the three lists of tests and the fixed-length witness formulation |

The proof reuses [Core graded/Artinian engine](../../Core/Algebra/ArtinianMinorEngine/README.md)
for the predictions, formal series, exponent enumeration, homogeneous pieces, graded Hilbert functions, Macaulay maps, and the link
between minors and the actual homogeneous ideal. See the [verification
instructions](../../../certificates/froberg-integral-flags/README.md) to
replay both parts of the proof.
