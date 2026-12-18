# Infinitely many ties for the Zero Block construction

[Blackburn, Nasr Esfahani, Kreher and Stinson](https://arxiv.org/abs/2211.10309v4),
Section VII, ask if their $m$-minimum and Zero Block constructions give
the same bound infinitely often. [Main](Main.lean) proves this for
infinitely many distinct overlap cutoffs. For each integer $z\ge 10^{16}$
take

$$
k=2^{z+1}-z-5.
$$

At every length $n\ge2k$, a block of $z$ zeros attains the best product
in both constructions. The large threshold simplifies the error bounds.
The comparison is between Constructions 14 and 15. Optimality among all
binary codes with no overlaps of lengths 1 through $k$ remains open.

## Why an exact comparison is needed

The paper's Table V records examples of ties and strict improvements.
Its Theorem 28 gives a subsequential asymptotic lower bound. Even a
sharp asymptotic estimate of the maximum allows exponentially small
relative differences between constructions. A change to the last bit
of a threshold can add just one prefix out of exponentially many.

## From words to a renewal sequence

For $1\le m\le 2^{k-1}$ the prefix set consists of the first $m$
binary words of length $k$ in big-endian order. [Constructions](Constructions.lean)
counts the suffixes which have no nonempty suffix equal to a prefix
of any such word. The middle $n-2k$ bits are free. [Block](Block.lean)
checks that choosing $m=2^{k-z}$ admits all suffixes ending in one
and avoiding a run of $z$ zeros, giving one direction of the comparison.

Write $D_i$ for the complement of bit $i$ of the length-$k$ word
representing $m-1$, starting at the most significant bit. Then
$X=1-\sum D_i2^{-i}=m/2^k$. Each allowed word exceeds the equally
long prefix of that threshold word. At the first differing position
$i$ it uses a one where the threshold has a zero. The remaining suffix
is itself allowed. Thus the number of suffixes is at most $C_k$, where

$$
C_0=1,\qquad C_j=\sum_{i=1}^j D_i C_{j-i}.
$$

See [Digits](Digits.lean) and [FirstDifference](FirstDifference.lean).
When $D$ is the initial run $I$ of $z$ ones, the composition count
$C_k$ is attained by the Zero Block suffixes. It suffices to maximize
$X C_k$ over the binary digits with $D_1=1$.

## The scale comparison

Let $u$ solve $\sum D_i u^i=1$, write $y=2u-1$, and put
$\mu=\sum iD_i u^i$. Use $t,d$ for the root and parameter of $I$.
For $y\le10^{-6}$, [Plateau](Plateau.lean) proves

$$
|\mu C_k u^k-1|\le20(4/5)^k.
$$

The residual sequence $R_j=1-\sum_{i\le j}D_i u^i$ convolved with
$C_j u^j$ is constant. Subtracting $u$ times the preceding equation
gives a recurrence with small coefficients $uR_{i-1}-R_i$.

[Price](Price.lean) compares $X/\mu$ with the classical value multiplied
by $((1+y)/(1+d))^k$. Call this comparison value $P$. For a digit at
$i$ the relevant difference from placing its mass at $z+1$ is

$$
P(i-z-1)+(1+y)^{-i}-(1+y)^{-z-1}.
$$

For $d/10^4\le y\le 10^4d$ it is nonnegative beyond $z$ and at most
$-10^6d^2$ through $z$. [Fees](Fees.lean) charges each early omission.
[ScaleGap](ScaleGap.lean) controls the remaining signed adjustment by
expanding at $d$ and retaining a quadratic lower bound. The shift in
the formula for $k$ makes the linear term favorable for $y\le d$.
If $y>d$, an early omission pays for the maximum possible gain.
[Early](Early.lean) concludes when the first change is at most $k/4$.
An elementary bound excludes scales outside this interval of $y$.

## Changes too late for the error estimate

For the remaining digits [Insertion](Insertion.lean) gives an exact
identity by separating the first newly allowed part in a composition.
A part of length $i>k/4$ leaves at most $3k/4$ to distribute between
two sequences. [Derivative](Derivative.lean) bounds the corresponding
convolution of the classical counts. The loss of prefix share pays
for this convolution at every length through $k$. [Late](Late.lean)
transfers the inequality to arbitrarily many insertions by induction.
