# Compactness input for the one-primary charts

The required qualitative facts are known: see Moczurad and
Zgliczyński, [arXiv:2109.09110](https://arxiv.org/abs/2109.09110),
Theorems 6 and 8 and Lemma 10. In Theorem 8 the light masses
may tend to zero at arbitrary rates. Here is a direct argument in
the normalization used by the one-primary charts. It is a check
of a proof dependency, not a novelty claim.

Let lambda>0 be the multiplier, let M be total mass, and write the
central-configuration equation as
```
lambda (p_i-c) = sum_(j!=i) m_j (p_i-p_j)/|p_i-p_j|^3 .
```
Project along a diameter of length D; the projections have spread
D. Split the labels across a consecutive gap g>=D/(n-1). On both
sides form the mass-weighted mean of the projected equations.
Internal terms cancel. The projected mean positions differ by at
least g, whereas the two mean forces differ by at most M/g^2:
for each term the projected separation is no bigger than the
distance, and each cross distance is at least g. Therefore
D<=(n-1)(M/lambda)^(1/3), uniformly in the mass fractions.

For any cluster G of mass m and diameter d write its equations
as F(p_i)=sum_(j in G, j!=i) m_j (p_i-p_j)/|p_i-p_j|^3,
with the outside forces and multiplier absorbed into F. If L
bounds its exterior force secants on the cluster, the weighted
covariance equality is
```
sum_(i<j in G) m_i m_j / |p_i-p_j|
 = (1/m) sum_(i<j in G) m_i m_j (p_i-p_j) dot (F(p_i)-F(p_j)).
```
Using that d bounds every pair distance and canceling the common
positive sum of pair mass products gives m<=L d^3 whenever the
cluster contains at least two labels. In particular, in any
bounded convergent sequence a collision cluster containing a
mass with a positive lower bound is impossible: all outside
sources stay separated and L remains bounded.

One can make this last conclusion quantitative without a limit.
Fix a label of mass at least a>0 and list the other radii from it
as r_1<=...<=r_(n-1). Set K=1+(32 M/a)^(1/3). Stop at the first
j with r_(j+1)>=K r_j, or use j=n-1 if there is no such gap.
Take the cluster containing this label and the first j neighbours.
It has diameter at most 2r_j and mass at least a. Every outside
source is at distance at least (K-1)r_j from its convex hull.
The inverse-square vector field has derivative norm at most
twice the inverse cube of that distance. Hence
```
a <= 8 lambda r_j^3 + 16 M/(K-1)^3
  = 8 lambda r_j^3 + a/2.
```
If there are no outside sources, the same inequality holds
with its exterior term omitted. Since r_j<=K^(n-2) r_1, this
gives a lower bound
`r_1 >= (a/(16 lambda))^(1/3) K^(-(n-2))`, independent of the
small masses.

Normalize the primary mass and lambda to one. As the total
satellite mass tends to zero, the diameter bound provides a
convergent primary-centred subsequence and the lower bound
keeps every limit away from the primary. For any limiting
site, average its primary-centred residual by its normalized
within-site weights. Exactly the internal pair forces cancel,
including when individual fractions vanish. All separated
satellite forces and the common primary acceleration tend to
zero, because their source masses tend to zero and their
denominators are bounded away from zero. The limiting site
therefore satisfies q-q/|q|^3=0 and lies on the unit circle.
This justifies the initial physical compactness used by the
distinct-site and vertex scale-selection charts. It proves
neither the subsequent collision hierarchy nor finiteness
in the interior of the positive mass simplex.
