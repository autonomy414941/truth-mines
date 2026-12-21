# Optimal size of codes forbidding short overlaps

Let $S(q,k,n)$ be the largest size of a length-$n$ code over $q$ letters
in which no prefix of length $1,\ldots,k$ is a suffix of a codeword.
The two words may be the same. Put $h=n-k$ and $L=1+\lfloor\log_q k\rfloor$.
Measure the maximum as a fraction of the [finite upper bound](../ShortOverlaps/README.md),

$$
R(q,k,h)=\frac{S(q,k,k+h)}{q^{k+h}}\frac{(k+1)^{k+1}}{k^k}.
$$

[Main](Main.lean) proves the following estimates for all $q\ge2$,
$k\ge1024$ and $h\ge1$.

$$
\left|R(q,k,h)-(1-q^{-h})\right|\le 1024 L^2/k,
$$

$$
h\ge4L \quad\Longrightarrow\quad
\left|R(q,k,h)-\left(1-\frac{1}{(q-1)k}\right)\right|
\le 5000 L^3/k^2.
$$

Thus the leading factor for bounded $h$ depends on the distance to the
full non-overlap problem. For fixed $q$ and $h\ge4L$, the first
relative loss is $1/((q-1)k)$. The explicit error estimates are uniform
in $q$ and $h$. The constants can make them vacuous at small $k$.

## Comparison

[Blackburn, Nasr Esfahani, Kreher and Stinson](https://arxiv.org/abs/2211.10309v4)
study the maximum when $n\ge2k$. Their Theorem 2 gives the upper bound
$q^n/(2k)$. Their Theorems 22 and 28 give a binary construction with
a general lower bound and a subsequence reaching leading constant
$1/e$ in units of $2^n/k$. [Stanovnik](https://doi.org/10.1007/s12190-025-02441-z),
Sections 3 and 5.1, also treats $k<n<2k$ and gives a construction
attaining the finite upper bound when $k+1$ divides $q$.
The estimates here determine the leading size for every length regime,
including fixed small alphabets. At $h=1$ the more precise estimate
in [SecondOrder](../SecondOrder/README.md) applies.

## Proof

[Realization](Realization.lean) shows that each integer profile
$(l_i,r_i)$ in the recurrence for non-overlapping codes gives actual
words at every length $n\ge k$. Classify the available words at each
level in the prescribed numbers. Any forbidden overlap of survivors
would itself have survived until its own classification, which is
impossible on either side. Conversely every code is bounded by the
count for some profile. At scale $t$ set $A_i=l_it^i$, $B_i=r_it^i$.
The mass through layer $a$ is the sum of $A_iB_j$ over
$1\le i,j\le k$ and $k<i+j\le k+a$. At $t=1/q$ this gives the
density of the realized code.

* [Flow](Flow.lean) uses the first scale where either sum through
  $m=\lfloor k/2\rfloor$ reaches one. Write $y=qt-1$ and
  $X_j=1-\sum_{i\le j} A_i$, with $Y$ defined using $B$.
  At each $m<r\le k$ the identity
  $$
  y=\sum_{i,j\le m,\ i+j>r}A_iB_j+
  \sum_{m<i\le r}(A_iY_{r-i}+B_iX_{r-i})
  $$
  bounds every late coefficient by $y$. At $r=k$ the first sum vanishes.
* [Pending](Pending.lean) and [Band](Band.lean) bound the fraction
  of the second sum used in layers $1,\ldots,a$ by comparing successive
  residuals to geometric decay with ratio $1/q$. The total error is
  controlled by the excess estimate from [SecondOrder](../SecondOrder/README.md).
  Two late indices contribute at most $a^2 y^2$.
* [Tilt](Tilt.lean) transfers estimates between scales. Summing the
  missing amounts for the first few layers gives a first moment
  bound. At the root through all $k$ indices the total mass above $k$
  is $qt-1$. [Ratio](Ratio.lean), [Tangent](Tangent.lean) and
  [SharpUpper](SharpUpper.lean) control the loss from changing the
  scale and retain the geometric sum $\sum_{s\ge1} q^{-s}=1/(q-1)$
  in this moment.
* For the lower bound use greedy integer digits at $t=(1+1/k)/q$.
  [GreedyLayers](GreedyLayers.lean) bounds the mass of each early
  layer from below. [Tail](Tail.lean) shows that at a logarithmic
  cutoff the mass already reaches $1/k-4096/k^3$. [Lower](Lower.lean)
  applies the reverse first moment estimate. [Optimum](Optimum.lean)
  compares both estimates with the actual maximum over finite word sets.
