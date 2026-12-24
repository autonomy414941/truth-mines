# Rosser–Iwaniec beta-sieve fundamental lemma (MIT)

This original formalization supplies the two-sided fundamental lemma on the
actual finite prime set, without any hypothesis about the distribution of
primes beyond the standard Euler-product dimension condition.

Let $\mathcal P$ be a finite set of primes below $z\ge2$, $s\ge1$,
$D=z^s$, and $g$ a multiplicative arithmetic function with
$0\le g(p)<1$. Write $V(t)=\prod_{p\in\mathcal P,\ p<t}(1-g(p))$.
For a dimension $\kappa\ge0$, assume only the endpoint inequality
$V(w)\le K(\log z/\log w)^\kappa V(z)$ for $2\le w\le z$, where $K\ge1$.

The theorem constructs an integer beta depending only on the dimension and
explicit upper and lower weights depending only on beta, the prime set and
cutoffs. They are either zero or the native arithmetic Möbius coefficient,
supported on squarefree divisors $d\le D$. Their divisor sums sandwich the
indicator of $n=1$ for every divisor $n$ of the prime product. Both
multiplicative weighted means differ from $V(z)$ by at most
$C(K,\kappa)e^{-s}V(z)$, with a uniform explicit choice of the positive
constant. No density or endpoint-constant dependence enters the weights.
The theorem covers the entire range $s\ge1$, including the reduced-cutoff
branch at small $s$.

The weighted-sequence theorem gives
$$
 |S-XV(z)|\le C(K,\kappa)e^{-s}XV(z)
       +\sum_{d\mid \prod\mathcal P,\ d\le D}|R(d)|.
$$
Here $S$ is the mass avoiding all the sieving events, $X\ge0$ is the
approximate unsifted mass, and $A_d=Xg(d)+R(d)$ is the actual mass in the
divisibility event. It applies directly to Mathlib's `BoundingSieve` and
the existing Core integer linear-forms sieve, with the latter's
congruence-root remainder majorant.

## Entry points

| Module | Main material |
| --- | --- |
| [Combinatorial.lean](Combinatorial.lean) | Exact stopped-prefix inclusion-exclusion |
| [Weights.lean](Weights.lean) | Native Möbius weights, exact first-failure formula and pointwise sandwiches |
| [Geometry.lean](Geometry.lean) | Support and exponential least-prime geometry |
| [Error.lean](Error.lean) | Endpoint dimension, elementary symmetric estimates, and exponentially summable error |
| [Fundamental.lean](Fundamental.lean) | `rosserIwaniec_fundamental_lemma`, `upperWeight`, `lowerWeight` |
| [Weighted.lean](Weighted.lean) | `weighted_fundamental_lemma`, `rosserIwaniec_boundingSieve` |
| [LinearForms.lean](LinearForms.lean) | `rosserIwaniec_linearForms` (native Core integer-argument count with congruence-root error) |

The proof follows Terence Tao, [254A Notes 4: Some sieve theory](https://terrytao.wordpress.com/2015/01/21/254a-notes-4-some-sieve-theory/),
Proposition 14, Lemma 17 and Corollary 19. See also Iwaniec–Kowalski,
*Analytic Number Theory*, Lemma 6.3, and Friedlander–Iwaniec, *Opera de
Cribro*, Chapter 6. The large-beta fundamental lemma is distinct from the
sharp small-parameter Jurkat–Richert linear-sieve functions $f,F$; the
latter are not claimed here.
