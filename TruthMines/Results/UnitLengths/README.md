# A single log-unit length identifies a prime-degree number field

Let $F$ and $L$ be number fields of prime degree. The two primes may
differ. Choose a place $v$ of $\mathbb Q$. For a global unit $u$ of $F$
write

$$
Q_{F,v}(u)=\sum_{w\mid v}
\frac{\ell_v(N_{F_w/\mathbb Q_v}u)^2}{[F_w:\mathbb Q_v]}.
$$

Here $\ell_\infty(x)=\log|x|$ and $\ell_p$ is the $p$-adic logarithm
normalized by $\ell_p(p)=0$. These are squared lengths in the sense of
quadratic forms. At a finite prime the value belongs to $\mathbb Q_p$.

**Theorem.** If the two fields share even one nonzero value of $Q_v$
on global units, then $F\simeq_{\mathbb Q} L$. There is no normality,
signature or splitting assumption. At a finite prime, the nonzero
condition holds for **every** nontorsion unit of $F$ as soon as there
are at least two primes of $F$ above $p$.

At infinity the value is the squared Euclidean length

$$
\sum_{\sigma:F\hookrightarrow\mathbb C}\log^2|\sigma u|.
$$

In particular, for totally real fields the entire nonzero length spectra
of the log-unit lattices of two nonisomorphic prime-degree fields are
disjoint. An isometry into the second lattice suffices for isomorphism,
even allowing a translation. The proof uses the distance between just two
points. The source has such a pair by Dirichlet's unit theorem.

## External problem and comparison

[José Cruz, §1.1.2, p. 3](https://arxiv.org/pdf/2512.03432#page=3)
conjectures that isometric log-unit lattices of totally real fields
determine isomorphic fields. This proves the prime-degree case. Theorem D
there treats similarity for real **Galois** fields of degree greater than
three under weak Schanuel. Corollary C recovers arithmetic equivalence
and the class number from an isometry under the same hypothesis.
[Example 6.2, p. 18](https://arxiv.org/pdf/2512.03432#page=18)
exhibits two totally real septic fields with equal zeta functions and
regulators, distinguished there by computing the minima. The theorem
here separates **all** the positive lengths for any such nonisomorphic
pair, with no case computation.

[OpenAI, *The conjectures of Leopoldt and Gross–Kuz'min*, §§10, 15](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-conjectures-of-Leopoldt-and-Gross-Kuzmin-December-11-2026/paper.pdf)
supplies logarithm independence and proves regulator results including
the independence for distinct zeta functions in Cruz's Theorem B. The
determinant factorization in §15.3 records permutation multiplicities.
[Arithmetic equivalence](https://math.mit.edu/`drew/ArithmeticEquivalenceLectureNotes.pdf#page=3)
only recovers a rational permutation module in general. Our extra
information is the **rational isometry** forced on the relevant
representations by one length. In prime degree it recovers a point
stabilizer even in the doubly transitive case.

The local formula uses the trace pairing after projecting the logarithm
at each place to its scalar average. When $p$ splits completely this is
the diagonal of the unit pairing in
[Kuz'min, Conjecture 3, p. 7](https://arxiv.org/pdf/1402.1504#page=7).
For a nonsplit place the projection matters. In particular with just
one place above $p$ the value is always zero by the global norm formula.
We make no claim here about a determinant of fundamental units.

## Formal statements

All entry points are in `TruthMines.Results.UnitLengths` (specified as `Claim.*` in [Statement.lean](Statement.lean) and proved in [Solution.lean](Solution.lean)). They take number
fields, actual units of their rings of integers and, in the finite
case, a rational prime. The conclusion `Nonempty (F ≃ₐ[ℚ] L)` is a
field isomorphism fixing the rationals.

| Claim ([Statement.lean](Statement.lean)) | Proof ([Solution.lean](Solution.lean)) |
| --- | --- |
| `Claim.single_length` | `single_length` for one common nonzero value at infinity (via [Infinite](Infinite.lean)) |
| `Claim.isometry` | `isometry` for any distance-preserving map out of a totally real log-unit lattice |
| `Claim.single_local_length`, `Claim.local_recognition` | `single_local_length` for one common nonzero value at a single prime and `local_recognition` with nontorsion and two or more places |
| `Claim.local_nonzero` | `local_nonzero`, used in `local_recognition` (via [Vanishing](Vanishing.lean)) |

The lattice is the range of `logVector` in Euclidean space indexed by
all embeddings. In the totally real case this agrees with
[Cruz, Definition 3.4](https://arxiv.org/pdf/2512.03432#page=7).
For a complex pair we use two equal coordinates, so the pair contributes
$2\log^2|\sigma u|$. The convention of doubling a single coordinate
before squaring would instead give $4\log^2|\sigma u|$. The target of
`isometry` can have any signature with our convention. No assertion
about general composite degrees or similarity is made here.

At a finite prime `localLengthSq` in [Statement.lean](Statement.lean)
sums over the actual prime ideals over $p$. The imported
[local norm comparison](../../Core/NumberTheory/Transcendence/PadicLogarithms/Regulators.lean)
identifies the logarithm for each ideal with the sum over its embedding
fiber. This also verifies existence for the choice in `localNormLog`.
The local degree is the size of that fiber, including ramification.

## How a length gives a matrix coefficient

Embed both fields into a common finite normal envelope $E$ in
$\mathbb C$ or $\mathbb C_p$. Write $G=\mathrm{Gal}(E/\mathbb Q)$
and let $X,Y$ be the two transitive sets of embeddings. At infinity
use the labels $a_\sigma=\log|\sigma u|$. At $p$ use

$$
a_\sigma=\sum_{\delta\in D}\log_p(\delta\sigma u)
$$

for the decomposition group $D$ of the chosen embedding of $E$.
The sum of these labels vanishes by the unit norm. Each fiber is one
$D$-orbit, so $\sum a_\sigma^2=|D|^2 Q_{F,p}(u)$. The same factor
occurs on the second side. See [FinitePlace](FinitePlace.lean) and
[LocalLength](LocalLength.lean).

Choose a rational basis amongst the logarithms. By the complex or
$p$-adic logarithm theorem this basis is algebraically independent.
Consequently equality of squared lengths is an identity of rational
quadratics. [Specialize](Specialize.lean) polarizes after substituting
arbitrary rational linear functionals $f,f'$ for the logs. Both sides
give the same $\sum_\sigma f(a_\sigma) f'(a_\sigma)$.

There is a subtlety in moving the second slot by $g\in G$. A modulus
need not retain all multiplicative information. At infinity,
$\log|z|=0$ implies $z\overline z=1$. Thus
$\log|gz|+\log|g\overline z|$ factors additively through $\log|z|$,
as proved in [Reflection](Reflection.lean). At $p$, first transport
individual logarithms using [FiniteLogs](FiniteLogs.lean), then sum
over $D$. In both cases $f'$ can be chosen to send each label to

$$
\sum_{\delta} f(a_{g\delta\sigma})
$$

simultaneously for both fields. The local list is identity and complex
conjugation at infinity, and $D$ at $p$. The first slot is invariant
under that list. Reindexing cancels its cardinality. Choose $f$ so that
$x=f\circ a$ is nonzero and let $y$ be the vector on the second side.
[Rational](Rational.lean) gives centered **rational** vectors with

$$
\sum_i x_i x_{gi}=\sum_j y_j y_{gj}\qquad(g\in G).
$$

## Recovering the actual transitive sets

[Rigidity](Rigidity.lean) proves that a single such coefficient forces
equal point stabilizers. [Envelope](Envelope.lean) then applies Galois
correspondence. Here are the two parts of the finite group argument.

Form $A_{ik}=\sum_g x_{gi}x_{gk}$ and $B_{ij}=\sum_g x_{gi}y_{gj}$.
The coefficient identity gives $BB^t=AA^t$. Both matrices are equivariant
and centered. A positive diagonal entry of $A$ gives a nonconstant row
of $B$. Double-counting a proper nonempty level set gives $pk=q l$ for
the degrees $p,q$ with $0<k<q$, so $p=q$.

* **Doubly transitive action on $X$.** Here $A=tI+bJ$ with $t\ne0$
  and $t+pb=0$. Thus $(B-bJ)/t$ is a rational orthogonal intertwiner
  preserving constants. Take a nonempty level in a nonconstant row $i$
  of $B$ of size $k\le p/2$. Its indicator on $Y$ transports to
  $s e_i+c\mathbf 1$ on $X$ by invariance under the stabilizer of $i$.
  Comparing its norm and its inner product with a translate to a
  different point gives $s^2=k-l$ where $l$ is an intersection size.
  Hence $s^2=r^2$ for a natural number $r\le k$. The sum and norm
  identities give $k(p-k)=(p-1)r^2$. Reduction modulo $p$ forces $r=k$,
  so $k=1$. The singleton gives a fixed point on $Y$.
  See [SmallOrbit](SmallOrbit.lean) and [Design](Design.lean).
* **Other actions.** We prove the affine alternative of Burnside's
  prime-degree theorem directly. A prime cycle supplies additive
  coordinates over $\mathbb F_p$. A small off-diagonal orbit gives a
  translation graph with steps $S$, $0<2|S|<p$. Consider the functions
  for which $\sum_{d\in S}(f(x+d)-f(x))$ is a constant multiple of
  $\sum_{d\in S}d$. This space contains constants and the coordinate
  function. It excludes $\prod_{d\in S}(X-d)$ if the step sum vanishes,
  and $X^2$ otherwise. Taking successive differences shows that among
  polynomials of degree below $p$ the space consists exactly of those
  below a cutoff $r$ with $2r\le p+1$. A symmetry of degree $m>1$
  would preserve this space while carrying $X^i$ to a polynomial of
  degree $im$ with $i<r\le im<p$ for the least such $i$. Thus the action
  is affine. The centroid of a proper nonempty level of a nonconstant
  column gives a fixed point on $X$. See [Neighbors](Neighbors.lean),
  [Affine](Affine.lean) and [Centroid](Centroid.lean).

In both cases equal orders of the two point stabilizers turn inclusion
into equality. The argument permits kernels in both actions.

## Why the finite-place test is nonvacuous

If the sum of squares is zero, every rational specialization of the
label vector has squared norm zero, so every label vanishes. When there
are at least two primes above $p$, take any embedding fiber. It is
nonempty and proper. Its log sum vanishes, and linear transport of the
individual logarithms gives vanishing on all its translates. Under a
prime cycle these translates detect every centered vector. Indeed,
after placing zero outside the fiber, its shifted indicator polynomial
is nonzero of degree at most $[F:\mathbb Q]-2$. It is coprime to the
prime cyclotomic polynomial, which annihilates centered vectors under
the shift. [Cyclotomic](Cyclotomic.lean) applies Bézout. Every individual
logarithm now vanishes. A power of the unit is then a rational power
of $p$ with integral exponent, and its norm is $\pm1$. This forces
torsion. No positivity over a $p$-adic field is used.
