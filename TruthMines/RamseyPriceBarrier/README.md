# A 2.692 barrier for local pivot prices

For [Erdős #77](https://www.erdosproblems.com/77), a line of work on
diagonal Ramsey numbers certifies upper bounds with exponential base
$\exp(2F(1/2))$. The theorem `profile_barrier` in [Main.lean](Main.lean)
proves that this base **must exceed 2.692** under the profile criterion
and price tests below. It gives no lower bound for $R(k,k)$.
Both the existence of the limiting rate and its value remain open.

## Which part of the proof is constrained?

[Sukhatankar, §§2–3](https://github.com/wamlat/swarm-math/blob/f1ae579423838533405f9c3c84d616667760427a/diagonal-ramsey-2.9921/RamseyLean/Paper/ramsey-proof.tex#L260-L481)
and [Grenfell, v3, pp. 2–3](https://hexagonmath.org/pdf/2612.04268v3#page=2)
use a profile $F$ to bound $\log(R(k,\ell)-1)$ by
$(k+\ell)F(\ell/(k+\ell))+O(1)$. The latter paper reports a base below
2.982453. Its [support and budget conditions](https://github.com/macklpgr/ramsey-pooled-prices/blob/7d6658d7ac5511deeae0b3347d764a5555c1f050/revision3/Heat/Profile.lean#L29-L62)
are precisely the two linear majorants and strict inequality in
`Plan`, with the first column mass normalized to 1. Supports checked
at knots extend by affine interpolation. Prices remain free to vary
with both degree and ratio. No fixed list of previously computed prices or
uniform lower bound on slack is required.

The scope of the price test matters. Admissibility is defined by a
statement about graphs. The proof route studied here establishes it by
excluding certain probability laws, or by the one-column formulas.
We impose only the following consequences, explicit in [Prices.lean](Prices.lean).

* **Law exclusion.** With weights $w,1,u$, prices $a,c$ and calibrated
  degrees $r,s$, the caps are
  $D_R=\exp(-(a+\log r)/w)$ and
  $D_B=\exp(-(c+u\log s)/w)$.
  Take all scores to be zero, the point process empty and the random
  colour to be a single coin. Every positive-order tuple test vanishes.
  At order zero the costs are nonnegative, the ordinary bound on the
  combined score is at least one, and it suffices to keep the two
  colour probabilities below the caps. See the upstream
  [neutral law and proof](https://github.com/wamlat/swarm-math/blob/f1ae579423838533405f9c3c84d616667760427a/diagonal-ramsey-2.9921/RamseyLean/Checks/RamseyFurther.lean#L52-L163).
  If $D_R+D_B>1$, probabilities proportional to the caps are strictly
  below them. This still works with any larger caps. The condition
  `LawTest` only asks for exclusion of such coins for **one** choice of
  calibration between thresholds and actual degrees. It includes a test
  of all degrees above the thresholds, and a test at the actual degrees
  with cap overestimates as in Sukhatankar's finite cover. When $u=0$,
  take $s=1$, even if the blue threshold exceeds the blue degree. Its
  cap is then independent of degree. Monotonicity transfers the inequality
  to the actual degrees.
* **One column.** In §3 the regular entry $R=0$ is allowed, so a uniform
  lower bound $U$ on the expectation of $\min(e^R,e^{sR+\zeta})$ satisfies
  $U\le 1$ and $U\le e^\zeta$. Also $J-w\Delta=(1-\alpha)J+\alpha K\ge0$.
  Substitution in the two prices bounds the two caps by $1-\xi$ and
  $\xi$. `OneTest.bound` proves this directly, including price inflation.

The argument covers extended tests as long as they still have to
exclude this zero-score law or imply the same cap inequality. It does
not assume that the law can be realized by any graph, or that every
combinatorially admissible price must pass the test. The external
probability models and their reductions from graphs are not imported.

[Profile.lean](Profile.lean) translates the resulting `ProfileCriterion`
to the more permissive `Cover` used in `price_barrier`. At ratio $x$
for the smaller order, let $p$ be its colour's degree. A direct plan
uses $(\lambda,d)=(x,1-p)$ and swaps the columns in `Offer`. A reversed
plan uses $(1-x,p)$ and keeps their order. When neither neighbourhood
gives a saving, the left derivative $M$ gives
$\log p\le -(F(x)+(1-x)M)$. Thus the gate with the smaller adjacent
slope also applies at a knot. The proof handles the second half by
reflection. `Cover` itself requires neither symmetry nor concavity of
$F$, allows arbitrary nonnegative column masses and only requires
$F(x),F(1-x)\ge 4.5x$ for $0\le x\le 0.01$.

Both predicates are inhabited. For example $F=1$ has slope zero, so
the gate requires $d\ge 1-e^{-1}>1/2$. Choose $w=10$, $u=0$,
$a=c=8$, $b=1$, $e=0$, both thresholds and calibrations $1/2$, and
both cap overestimates $1/2$. Both exact caps are less than $1/2$
since $11\log 2<8$. The budget costs at most 9 against 11.

## The comparison

The earlier [2.256 obstruction](https://github.com/wamlat/swarm-math/blob/f1ae579423838533405f9c3c84d616667760427a/diagonal-ramsey-2.9921/RamseyLean/Checks/Further.md)
uses a 400-step profile and only retains supports at 0.15. We retain
the full supports from the descent and remove the mesh restriction.
The two abstract relaxations need not be nested. For the actual descent
with these tests, the new obstruction is larger and persists under
arbitrary refinement.

Extend a symmetric concave polygon $P$ homogeneously to two coordinates.
For each interior ratio $x$, put $y=1-x$ and find $0<r<x$, $0<s<y$ and
$0<p<1$ satisfying

$$
\begin{aligned}
 P(x,y)&\le (r+s)H(r/(r+s)),\\
 P(x,y)&\le P(x-r,y)-r\log p,\\
 P(x,y)&\le P(x,y-s)-s\log(1-p).
\end{aligned}
$$

Here $H$ is binary entropy in nats. A strictly negative minimum of
$F(x)-P(x,1-x)$ must lie off the boundary intervals. The last two
inequalities pass to $F$ there and, by concavity of $P$, also hold for
shorter steps. This forces an offer. Apply the two supports at the
shifted ratios and the weighted log inequality to the row price at
$r/(r+s)$. Their sum contradicts the strict budget. Hence $F$ dominates
$P$ everywhere.

[Data.lean](Data.lean) gives one boundary line and 57 intervals on
the left half. Each interval uses an affine upper estimate $Y$ on the
polygon, with $r=qY/h$, $s=(1-q)Y/h$, $0<h\le H(q)$. A second entropy
test at $z$ ensures the two upper bounds on $p$ and $1-p$ sum to at
least one. Clearing $Y$ gives the convex inequality in `Endpoint`,
so checking the ends suffices. [Checker.lean](Checker.lean) verifies
the chain of intervals, both entropy bounds, the two endpoint tests
and the centre height. All integer evaluations use kernel reduction.
No floating-point search result is trusted.
