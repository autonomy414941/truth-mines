# Where a finite-table approach to Gaussian Hecke characters stops

This is a research checkpoint on one failed route to an infinite-type
extension of Family 384. The Riemann hypothesis for these characters
remains open here.

## The attempted extension

In the December 12 [openai/math solution](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis)
the definition `HeckeCharacter` in `LFunction/EulerFactors.lean` requires
a single positive exponent killing every value. The arithmetic comparison
uses one fixed finite Galois field. The prime weights in `Primes/Frob.lean`
record a finite Frobenius test. A proposed extension is to let the field
vary with the scale, approximate the angular information by a table
on its Galois group, and pay the error by the triangle inequality.

For a split prime in the Gaussian field write $p=a^2+b^2$ and
$z=a+ib$. Consider the two local angular factors $z/\sqrt p$ and
$\bar z/\sqrt p$. Their quotient $u=z/\bar z$ is unaffected by any common
nonzero norm twist. The choice of associate and conjugate can vary at
every prime. This formulation concerns the ratio of the two factors.
It does not assume that taking an arbitrary generator defines a Hecke
character.

## The checked obstruction

* [Gaussian.lean](Gaussian.lean) gives $|u_p-u_q|\ge 2/X$ whenever the
  rational primes are distinct and at most $X$. Their defining integer
  vectors have nonzero determinant since $pq$ is not a square.
  `no_finite_table` rules out exact encoding through any fixed finite set.
* [Packing.lean](Packing.lean) and [Schedule.lean](Schedule.lean) give
  $N\le 8d(4XE+1)$ for $N$ such primes fitted to $d$ complex values
  with mean absolute error at most $E>0$. Labels may be assigned freely.
* [Primes.lean](Primes.lean) uses divergence of the sum of
  $(\log p)/p$ over primes $p\equiv1\pmod4$ in Mathlib.
  [Table.lean](Table.lean), theorem `frequently_large_error`, proves
  that, for any integer $B>1$, $D>0$, $0<r<1$, and
  $1\le t<\min(B,1/r)$, there are arbitrarily large $k$ such that
  **every** table with at most $D(k+1)t^k$ entries has mean absolute
  error greater than $r^k$ on the split primes in $[B^k,B^{k+1})$.
  One may choose the table, the labels and the generators anew on
  every shell.

In `Activation/High/ScheduleProof.lean`, the lemma `eventually_middle`
uses a gain $g\ge2$ satisfying

$$
 C\sqrt{L}+g+2\le AL/d,\qquad
 L=\log m,\quad A=(\mathrm{radius}\ P).\mathrm{inner}\cdot P.c .
$$

For fixed $C>0$, this implies $Cd\le A\sqrt{L}$.
Theorem `middle_obstruction` combines this precise constraint with the
shell result when $L\le R(k+1)$. For instance the numerical scales
$b=q^k$, $m=b^J$, $X=m^2 b^{100}$, $b/m$ in `Primes/Scale.lean` give
$B=q^{2J+100}$, $X=B^k$, $r=q^{1-J}$ and $L=kJ\log q$.

## Scope

The argument excludes a scheme that fits the ratio in mean absolute
error on **every** sufficiently large full shell at this accuracy with
one label per group element and the indicated budget. Family 384 itself
uses selected windows, weighted prime sums and an arithmetic comparison.
Neither the entire-shell fit nor this way of extending the comparison is
a necessary condition for GRH. A different activation schedule, estimates
on a subsequence, cancellation in signed sums, or a more economical
representation of the angular variable could evade the obstruction.

The Lean proofs use Mathlib alone and can be checked with

```sh
lake build TruthMines.HeckeBoundary.Table
python3 -B tools/verify_lean.py --compiled --require-compiled --allow-no-theorems \
  TruthMines/HeckeBoundary/*.lean
```
