# Infinitely many optimal Gilbert–Levenshtein lengths

[Blackburn, introduction, page 3](https://arxiv.org/abs/2611.21913v3)
raises the possibility that the classical binary non-overlapping code
has maximum size for infinitely many lengths.
[Yoshida, sparsity corollary](https://doi.org/10.5281/zenodo.24690069)
shows that a length admitting such a code must be within
$O(\sqrt n)$ of a power of two.

[Main](Main.lean) proves that the possibility is realized. For each
$k\ge 10^9$ take

$$
n=2^{k+1}-1000k-1.
$$

The set of all words $0^k1w1$ in which $w$ has length $n-k-2$ and
contains no run of $k$ zeros attains the maximum among **all** binary
non-overlapping codes of length $n$. The threshold and the linear
shift were chosen for the estimates. There is no claim of sharpness.

## Proof map

[Words](Words.lean) and [Count](Count.lean) verify the code and count
its tails using compositions with parts of size at most $k$. The
upper bound uses the reduction to integer partition profiles in
[Basic](../Basic.lean). By reversal we may assign level two to the left.

* **Profiles agreeing through level k.** At the positive root $t$ of
  $t+\cdots+t^k=1$, the scaled composition counts are close to
  $1/2+(k-1)(2t-1)/2$ after the initial run. See
  [Renewal](Renewal.lean). A later coefficient can have arbitrarily
  small scaled mass. [Variation](Variation.lean), [Sign](Sign.lean)
  and [Extension](Extension.lean) prove an exact sign comparison.
  The coefficients of $(2x-1)/(1-x-\cdots-x^k)^2$ are nonpositive
  through the required distance $n-k-1$. A triangular convolution
  argument transfers this sign to the full change in the objective.
* **Earlier changes.** Scale each competing profile at the first
  positive root of either side truncated at $h=\lfloor n/2\rfloor$.
  Write $d=2t-1$ at this new scale. The product layers crossing the
  cutoff have total mass $d$. [Ratio](Ratio.lean),
  [Localization](Localization.lean) and [Reduction](Reduction.lean)
  show that an improvement requires both $nd\in[0.9,1.1]$ and a
  weighted average above
  $1/2+((k-1)/2+10^{-6}-10^{-3})d$.
* **A first right assignment at level r.** Let $X_j,Y_j$ be the
  remaining left and right masses, and $W_j$ the backward weight at
  distance $j$. [Short](Short.lean) handles $r\le16$. For longer
  runs, [Early](Early.lean) gives $W_r=(2t)^r/2-t^r$.
  [Start](Start.lean) turns this into a deficit $M-W_{r+2}$ of at
  least $X_{r+2}+d/5$ for an appropriate reference value $M$.
  If $r+22\le k$, [Propagation](Propagation.lean) preserves a
  deficit of at least $\min(X_j,Y_j)$ until both sides are small.
  [Far](Far.lean) then charges all remaining coefficients at full cost.
* **The last 22 positions.** Take $M=1/2+((k-1)/2+10^{-6})d$.
  [Surplus](Surplus.lean) preserves a positive surplus over $X_j$
  on a block of $r$ distances. If $Y_h<1/20$, [Reserve](Reserve.lean)
  forces $X_j\ge d/100$ on a long initial interval, allowing
  [Ramp](Ramp.lean) to increase the surplus to $8d$.
  [Window](Window.lean), [Block](Block.lean) and [Payment](Payment.lean)
  charge the influence of older terms to a decreasing sum of capped
  residual masses. This keeps the deficit at least $d/50$ for
  $j\ge r+2$. At smaller distances the product layers have negligible
  total mass, and the layer at distance zero vanishes by oddness.
  [Finish](Finish.lean) concludes by averaging.
