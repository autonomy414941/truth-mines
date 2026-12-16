# An upper bound for the multiscale affine singleton statistic

Sebastian Ben Daniel, [ECCC TR26-201, Appendix A.2, (A.8)–(A.9)](https://eccc.weizmann.ac.il/report/2026/201/), asks whether the maximum of the sum of singleton-intersection probabilities over uniform affine flats of dimensions 0 through d tends to the Bernoulli-phase constant 1.4427093011… when d grows and d=o(N), where N is the ambient dimension. The paper gives an upper bound of 2. We give a limsup upper bound of 2891/2000 = 1.4455. The precise constant remains open. This is not a result about circuit-reading isolation or general circuit lower bounds.

## From the published statistic to a weighted score

Set q=2, Q_j=∏_{i=1}^j(1−q^(−i)), and Q_0=1. For a finite set S in ambient dimension N, define σ(S) to be the sum over all dimensions r of the singleton-intersection probabilities weighted by Q_N/Q_(N−r). For r≤d the weights are at least 1−O(2^(d−N)), uniformly in r. Hence an upper bound on σ for all finite S gives that same limsup upper bound for (A.8). In the next section use d for the ambient dimension of a fixed S, not the truncation parameter above.

## The measure identity

Give each nonempty affine $r$-flat $A\subseteq\mathbb F_q^d$ mass
$$
 \mu_d(A)=Q_rq^{-(r+1)(d-r)}.
$$
The total mass of dimension $r$ is $Q_d/Q_{d-r}$ by the Gaussian binomial
count. The measure restricts consistently to a fixed affine hyperplane, dropping
empty intersections: a fixed $j$-flat $B$ in that hyperplane lifts either
to itself or to its $q^{d-1-j}$ one-dimensional extensions that cross the
hyperplane. Their total weight is $\mu_{d-1}(B)$, using
$q^{-j-1}Q_j+Q_{j+1}=Q_j$. Thus for any nonempty point collection $U$,
the mass on flats containing $U$ is $Q_{\dim\operatorname{aff}U}$.
As a bonus, the score is unchanged by affinely embedding $S$ into a higher
ambient dimension or replacing it by its inverse image under an affine
surjection: for the latter, a qualifying flat projects injectively, and each
projecting $r$-flat has $q^{(r+1)\dim\ker\pi}$ affine-graph lifts.

For $j\ge0$, let $P_j(S)$ be the probability of exactly one retained point
after imposing $j$ independent uniform affine equations (allowing zero
linear part and either right-hand side). The mixture with coefficients
$Q_\infty/Q_j$ has the same total mass on the event "contains $U$" for
every nonempty $U$:
$$
 Q_\infty\sum_{j\ge0}\frac{q^{-j(1+\dim\operatorname{aff}U)}}{Q_j}
 =Q_{\dim\operatorname{aff}U}.
$$
Inclusion-exclusion on finite $S$ now gives
$$
 \sigma_d(S)=Q_\infty\sum_{j\ge0}P_j(S)/Q_j\le\sum_{j\ge0}P_j(S).
$$
More explicitly, $\sigma_d(S)=\sum_{\varnothing\ne U\subseteq S}(-1)^{|U|-1}|U|Q_{\dim\operatorname{aff}U}$.

For general $q$, once the nested process first reaches one point, that point survives another independently sampled affine equation with probability $1/q$. Thus $\sum_jP_j(S)\le q/(q-1)$ and $C_q$ is finite. For example $C_3\ge761/729>1$ from the explicit 11-point configuration coded as mask 24200010 in $\mathbb F_3^3$: its counts of singleton intersections by dimension are 11, 72, 2, 0, verified in `verify_capped_existence.py`. This is not an optimality claim.


The series identity used here follows by comparing coefficients in (1−z)F(z)=F(z/q) for F(z)=Σ_(j≥0) z^j/Q_j and iterating at z=q^(−1−rank). The nested independent-equation process, once it reaches one point, remains at one for an expected two steps including the first. Consequently σ(S)≤2H(S), where H(S) is the probability of ever reaching one point. Free lifts preserve σ(S) exactly by the preceding graph-lift argument.

## Sharper two-moment bound \(C_2\le 2891/2000\)

Let \(H(S)\) be the probability of reaching one point under independent random
binary affine constraints, stopping at zero or one. As in Section 4 of the
main note, \(\sigma(S)\le2H(S)\). Write \(\gamma=2891/4000\) and \(a=1/25\).
The following superharmonic upper certificate has tail \(G(k)=\gamma-a/k\)
for \(k\ge160\). Small values \(G(k)\) for \(2\le k<160\) are constructed by an
upward-rounded exact two-moment recursion, with \(G(0)=0,G(1)=1\).
For any initial configuration, \(E G(N_1)\le G(k)\).
Together this implies the claim: freely lift any \(S\) until its cardinality
is at least 160 without changing its score; then use
\(\sigma(S)\le2H(S\times\mathbb F_2^b)\le2G(2^bk)<2\gamma\).

### Small and middle sizes

For \(k\) affine-independent points the count under one affine equation is
\(\operatorname{Bin}(k,1/2)\). Otherwise split off all \(e\) affine coloops,
leaving the core \(T\) of size \(m=k-e\ge4\) and affine dimension
\(d\in[\lceil\log_2 m\rceil,m-2]\). Every dependent point belongs to some
minimal affine dependency not using the coloops, so the core has no coloops.
The one-step count is \(N=B_e+Y\), where \(B_e\sim\operatorname{Bin}(e,1/2)\)
is independent of the core count \(Y\): in the lifted representation the
coloop vectors are jointly linearly independent modulo the core span. Let
\(D=2^{d+1}\). The law of \(Y\) is symmetric about \(m/2\); it has atom \(1/D\)
at each of \(0,m\), zero mass at \(1,m-1\), and
\(\mathbb E[(m-2Y)^2]=m\) by pairwise independence. In the remainder,
the conditional mean of \((m-2Y)^2\) is
\((mD-2m^2)/(D-2)\).

Given upper values for smaller counts, set the temporary value at \(k\) to
zero and define \(z_j=\mathbb E[G(j+B_e)]\) with this temporary value.
For the symmetric remainder, the best possible \(E[z_Y]\) is bounded by
the upper concave hull of the finite set of points
\[
 ((m-2j)^2,(z_j+z_{m-j})/2),\qquad 2\le j\le\lfloor m/2\rfloor ,
\]
evaluated at the indicated conditional mean. This relaxes to *all* symmetric
laws with those moments, so no affine representability assumption is made.
Adding the two endpoint masses and dividing by
\(1-\Pr[N=k]=1-2^{-e}/D\) returns an upper bound on the value at \(k\) sufficient
for the superharmonic inequality. The independent case uses the same
division with \(\Pr[N=k]=2^{-k}\). The standalone grid script uses integer,
upward-ceiled fixed-point binomial convolutions and rational hull
interpolation. It picks each small-state value as the maximum upper bound and
tests the exact rational tail values for all \(160\le k<512\).
The minimum verified finite margin on that latter range exceeds 0.0000769.

### Analytic tail from \(k=512\)

For \(k\ge512\) let \(p_0=2^{-(1+\dim\operatorname{aff}S)}\),
\(p_1=ep_0\), and \(p=p_0+p_1\). Freeze states 0 and 1, and write
\(b_j=\max(0,G(j)-(\gamma-a/j))\) for \(j\ge2\); set \(b_0=b_1=0\).
Cauchy--Schwarz and \(\mathbb EN=k/2\) give
\[
 G(k)-\mathbb EG(N)\ \ge\
  (\gamma-(1-\gamma)e)p_0+
  \frac{a}{k}(2(1-p)^2-1)-\mathbb E b_N .
\]
For dependent sets \(p_0\le (2^{e+1}(k-e))^{-1}\) and \(k-e\ge4\).
Therefore \(kp\le (e+1)(1+e/4)/2^{e+1}\le1\). For \(e\le20\) bound
\(k/(k-e)\le512/492\), and for \(e>20\) bound \(k/(k-e)\le1+e/4\).
The resulting termwise estimates give
\(k((1-\gamma)e-\gamma)_+p_0\le 13/1000\); in the second range the bound
decreases by comparing consecutive terms. For the independent case both
claims follow from \(p_0=2^{-k}\), \(e=k\). These comparisons are checked
exactly in the verifier.

Finally \(\Pr[N\le M]\le k/(k-2M)^2\) for \(M<k/2\), by Chebyshev and
\(\operatorname{Var}(N)=k/4\). Bound \(\mathbb E b_N\) by summing, over the
groups \([2,8],[9,32],[33,64],[65,110],[111,159]\), each group's verified maximum
\(b_j\) times that tail probability at its upper endpoint \(M\).
Multiplying by \(k\) and using \(k\ge512\) gives an upper bound independent
of \(k\). Subtracting this correction and \(13/1000\) from
\(a[2(1-1/512)^2-1]\) leaves a positive certified margin greater than 0.00921.
Thus the superharmonic test holds at every larger state, not just the grid.


## Reproduction and review

Run `python3 -B -O certificates/affine-isolation-flag-bound/verify.py`. The verifier was run successfully with 21,278,555 admissible hull evaluations. This is an independent finite arithmetic check with an analytic bridge, not a Lean proof. Early review is requested specifically on the convex-hull transition relaxation and the transfer to the precise limit in (A.8). The standard certificate manifest includes a negative control; the analytic bridge remains open to early review.
