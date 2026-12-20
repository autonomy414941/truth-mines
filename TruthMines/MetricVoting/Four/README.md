# Sharp randomized metric distortion for four candidates

For every finite electorate, one lottery chosen from the full rankings must compete with the best candidate in every consistent metric. The optimal worst-case factor $D_4$ satisfies

$$2.0495737 < D_4 \le 2.049574.$$

More precisely, **the five-order lower-bound construction of [Charikar and Ramakrishnan, §3, equation (3)](https://arxiv.org/pdf/2111.03694) is sharp**. [Sharp.lean](Sharp.lean) gives an exact variational characterization. It settles the four-candidate case of the sharpness question behind their Conjecture 1 in §7. Table 1 gives 2.04957 to five decimal places. The literal inequality $D_4\le 2.04957$ in the conjecture is false.

[Bae](https://doi.org/10.5281/zenodo.23287878) showed that normalizing an optimizer of the proposed coalition LP can give distortion at least $203/99$ with four candidates. The upper bound here uses different linear inequalities. The optimum for unrestricted candidate counts remains open.

## The exact value

Use nonnegative weights $x\ge y\ge z\ge u$ summing to one, with $t=z+u>0$ and $e=1-x$. Define

$$a=\frac{e^2+y^2+z^2+u^2}{2e},\qquad
b=\frac{t^2+z^2+u^2}{2et},\qquad c=\frac{u}{t}.$$

Keep the parameters with $a+b+c\ge1$. The ordering already implies $0\le a,b,c\le 1/2$. Write $G=ax+by+(1-a-b)z$. Then

$$D_4 = \sup \left(1+\frac{1-x^2-y^2-z^2-u^2}{1-G}\right).$$

Here $G\le x<1$. In [Statement.lean](Statement.lean), `FamilyBound D` says that $D$ bounds the displayed expression for every allowed tuple, with denominators cleared. The following theorems are in `TruthMines.MetricVoting.Four`.

* `sharp_weak D` proves that this condition is equivalent to attainability for weakly consistent pseudometrics. Voters and candidates may coincide, and ballots can break distance ties arbitrarily. The inequality compares with each candidate and includes the case of zero optimal cost.
* `sharp D` gives the same equivalence for strict rankings realized by genuine metrics on distinct labels.
* `enclosure` rules out the lower endpoint even for strict metrics and guarantees the upper endpoint in the weak model.

In each case the lottery depends on the reported rankings alone. The comparison uses the sum of distances over voters. Dividing by the electorate size gives the same guarantee for the mean distance.

## Why these weights are necessary

The five orders in [Lower.lean](Lower.lean) have the following relative frequencies, with total $a+b$.

| Order, best first | Weight |
|---|---:|
| A D C B | $a(1-c)$ |
| A C D B | $a(a+b+c-1)$ |
| B D C A | $b(1-c)$ |
| B C D A | $b(a+b+c-1)$ |
| C D B A | $(a+b)(1-a-b)$ |

Use one metric per candidate $i$, with base cost 0 for a voter who puts $i$ first and 1 otherwise. For any candidate $j$ the voter pays this base cost plus 2 if $i$ precedes $j$. For the four choices of $i$, take weights $w=(x,y,z,u)$. The weighted mean base cost is $1-G$. For every $j$ the additional cost is

$$2\sum_i w_i\Pr(i\succ j) = 1-x^2-y^2-z^2-u^2.$$

Thus a violation of the family inequality makes every candidate column strictly positive after subtracting $D$ times the benchmark. The proof rounds large multiples of the frequencies down to whole voters while preserving this common strict gap. The perturbation in [Geometry.lean](../Geometry.lean) realizes the needed violation by a strict metric for each lottery. For the numerical lower endpoint, $(x,y,z,u)=(3295,3157,2259,1289)/10000$ gives the ratio $3337193176587/1628237698192$.

## Reducing arbitrary metrics to finitely many tests

Set $\lambda=(D-1)/2$. A test has one entry for each ballot and each choice $j$. A lottery passes if the expected entry summed over voters is nonpositive. [Rows.lean](Rows.lean) defines two kinds of tests.

* For a nonempty set $S$, the binary test gives one point when $j$ comes after all of $S$. Subtract $\lambda$ if some outsider is ahead of some member of $S$.
* For distinct $i,k$, use levels 0 at $i$, 2 at $k$ and 1 elsewhere. Give one point when $i$ precedes $j$, plus a second when $j=k$ comes last. Subtract $2\lambda$ if $k$ precedes $i$, zero if $i$ is first and $k$ last, and $\lambda$ otherwise.

[Metric.lean](Metric.lean) shows that passing these tests suffices. Fix a benchmark $h$ and let $X_i$ be the distance from $h$ to $i$. For a voter $v$, the triangle inequality gives

$$d(v,j)-d(v,h)\le \min_{\ell\text{ at or after }j} X_\ell,\qquad
2d(v,h)\ge X_i-X_\ell \quad\text{if } i\succ_v\ell.$$

Sort the $X_i$ as $0,\alpha,\alpha+\beta,\alpha+\beta+\gamma$. A gap contributes to the suffix minimum exactly when $j$ follows all candidates below that gap. Two adjacent gaps with inversions always have a joint inversion, since just one candidate separates the cuts. The first and third gaps can have separate inversions. [Layers.lean](Layers.lean) charges their overlap using $\delta=\min(\alpha,\gamma)$. The binary rows for the first one, two and three names have coefficients $\alpha-\delta,\beta,\gamma-\delta$. The three-level row for the two extreme names has coefficient $\delta$. Their sum bounds $d(v,j)-D d(v,h)$ from above.

Suppose no lottery passes. [Alternatives.lean](Alternatives.lean) separates the convex hull of the candidate columns from the nonpositive orthant and reduces the positive support to at most the number of candidates. In a smallest infeasible subelection, **each candidate must be the unique zero of a supported row**. Otherwise it can be deleted. Restricting a binary row with a surviving zero only makes the test harder, and a three-level row with a surviving zero is bounded by the sum of two binary rows on the remaining three candidates. This is the deletion step of [Reduction.lean](Reduction.lean), extending the idea of Charikar and Ramakrishnan's Lemma 6.

Consequently there is exactly one supported row per candidate. To contradict strict separation we can now let a lottery depend on the *separating weights* and prove nonpositivity separately for every ballot order. The original feasible lottery exists by separation and works for all rows simultaneously.

## When all rows are singletons

Normalize and sort the separating weights as $x,y,z,u$, padding with zeros for smaller elections. For a ballot with first choice $h$ in the subelection we must find probabilities $p_i$ making

$$\sum_{i\succ j} w_i p_j+\lambda w_h\le \lambda.$$

If the ratios $p_i/w_i$ decrease, the pairs away from $h$ contribute most when larger ratios come later. [Star.lean](Star.lean) bounds the sum for each choice of $h$ using cross products, valid also at zero weights.

[Response.lean](Response.lean) takes the first two probabilities to be

$$p=x+\lambda(x-z),\qquad q=\frac{y(1-p)+\lambda(y-z)}{1-x}$$

and divides the remainder in proportion to $z,u$. The bounds for the first three choices of $h$ coincide and dominate the fourth. Their common value is $(1-x^2-y^2-z^2-u^2)/2+\lambda G$. The desired inequality is exactly the family inequality. If the remainder would be negative or a denominator vanishes, use just the first two candidates with second probability $\max(0,(1-x-\lambda(x-y))/(2-x-y))$.

What if $a+b+c<1$? [Scalar.lean](Scalar.lean) uses the stronger margin available on that region. On the entire ordered domain,

$$1.04956(1-G)-(1-x^2-y^2-z^2-u^2) \ge 0.05(1-a-b-c).$$

The rational lower example already forces $D-1>1.04956$. The numerical upper endpoint uses the same inequality with 1.049574 in place of 1.04956 and zero on the right. [Signs.lean](Signs.lean) checks both inequalities after clearing denominators and homogenizing in the variables $x-y,y-z,z-u,u$. [Quintic.lean](Quintic.lean) verifies the polynomial identities and coefficient signs on subdivisions with 6 and 174 leaves.

## When a three-level row occurs

Index each row by its unique zero $i$. Encode it by $f(i)=i$ for a singleton row, or $f(i)=k$ for a three-level row with level 2 at $k$. [Orders.lean](Orders.lean) checks that every nonidentity map is obtained by relabeling one of 18 representatives, and that the list of 24 ballot orders covers every valid rank map.

It suffices to work at $\lambda=52478/100000$, below the value forced by the rational example. Let $A$ be the matrix of test entries for a fixed representative and ballot. Start with the four coordinate rays in weight space. [Cones.lean](Cones.lean) lets us permute rays and split a cone by replacing either of two rays by their sum. Comparing their two coefficients proves coverage, including common faces.

At each leaf with rays $R_i$, [Certificates.lean](Certificates.lean) supplies four nonzero nonnegative integer vectors $P_i$. For weights $\sum_i\theta_i R_i$ with $\theta_i\ge0$, use the lottery proportional to $\sum_i\theta_i P_i$. [Frames.lean](Frames.lean) proves that the normalization is positive and it suffices to check

$$R_i^\top A P_j + R_j^\top A P_i\le 0 \qquad (i\le j).$$

These are the coefficients of a quadratic form, with the diagonal doubled. Lean checks all ten inequalities at each of 1,895 leaves for every ballot order. [Packed.lean](Packed.lean) evaluates the orders together as digits in base $2^{64}$ using arbitrary-precision naturals. It proves that the checked magnitude bound prevents carries and that the bit test implies each separate inequality. [Mixed.lean](Mixed.lean) transports the result back to the original labels.

The subdivision trees and integer lotteries are witnesses. All coverage, coefficient and sign checks run in the Lean kernel. The proof does not depend on the numerical search that found the witnesses.
