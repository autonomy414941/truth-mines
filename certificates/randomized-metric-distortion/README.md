# Randomized metric distortion below the optimal stability guarantee

**Theorem.** For every finite nonempty set of candidates, finite nonempty electorate
and profile of full rankings, there exists a lottery $p$ on the candidates such that
for **every** consistent pseudometric $d$ and **every** candidate $i$,

$$
 \sum_j p_j \sum_v d(v,j)
 \ \le\ 2.12437422673 \sum_v d(v,i).
$$

Consistency means that a voter ranking $j$ ahead of $k$ has $d(v,j)\le d(v,k)$.
Distances are on the union of voters and candidates. Thus the same lottery works
with ties, zero distances or a zero optimum. Choosing such a lottery from the
profile gives an ordinal randomized voting rule. No efficiency claim is needed.

[Charikar and Ramakrishnan](https://arxiv.org/abs/2111.03694) give a family
approaching $2.11263537\ldots$ from below. See also the
[two-level result](../../TruthMines/Results/MetricVoting/TwoLevel/README.md).
The gap for unrestricted metrics remains open.

[Cai et al., §6, version 2](https://arxiv.org/pdf/2609.08259v2#page=22) report
$2.12465\le\inf_g M(g)\le 2.12466$ beyond the bounds in their Theorem 7.
See their [supplementary Lean verification](https://github.com/YQL-Skorpion/stable-lotteries#optimal_g_lean_verification).
Here $g$ ranges over fixed continuous nondecreasing nonconstant activations
and $M(g)$ takes the worst case over elections and **all** $g$-stable lotteries.
The theorem above gives a smaller unrestricted upper bound than even the lower
end of this interval. This comparison leaves open what can be done by selecting
a particularly favorable stable lottery or varying the activation with the profile.

## Proof outline and verification

The rule imposes an inequality for every **group** of candidates. Its score
uses the worst member and best outsider on a ballot, together with an
additive term for the positions of all members. Supermodularity on intersecting groups reduces
existence to a statement about disjoint partitions. A rank potential adjusted
separately for each benchmark then gives the metric guarantee. This last step
builds on the biased metric and potential arguments of Cai et al., §§4–6.

[The Lean theorem](../../TruthMines/Results/MetricVoting/GroupScores/Main.lean)
`GroupScores.distortion` derives the claim from the bound on $\lambda$
and the [grid certificate specification](../../TruthMines/Results/MetricVoting/GroupScores/GridChecks.lean).
The proof covers the passage to real sizes and ranks, the
[analytic inequalities](../../TruthMines/Results/MetricVoting/GroupScores/Certificate.lean),
lottery existence using the repository's
[Brouwer theorem](../../TruthMines/Results/PPWEigenvalueSumConjecture3D/BrouwerFixedPoint5D.lean),
and the metric guarantee. The argument below starts with the analytic
inequalities.

The [independent integer verifier](verify.cpp) checks the finite tests on
[score.txt](score.txt) and [weights.txt](weights.txt).
[Verification details](Verification.md) match its computations to the
grid specification and explain the interpolation proof. This is a hybrid
proof. The numerical witness, integer enumeration and its correspondence
to the specification are outside the Lean kernel. The search procedure
and its floating-point computations play no part in verification.

To reproduce the positive check and the two rejection tests from the repository root, run

```sh
python3 -E -B -O tools/verify_certificates.py certificates/randomized-metric-distortion --tier standard
```

### 1. Scores on a ballot

Use $\lambda=0.562187113365$, so the claimed factor is $1+2\lambda$.
The certificate gives continuous nondecreasing piecewise linear functions
$A,W,T,X$ on $[0,1]$. Write

$$
 Q(x)=\int_0^x X,\qquad J(x)=-\int_0^x A,\qquad m=Q(1).
$$

They satisfy

$$
 A(0)=-\lambda,\quad A(1)=1,\quad W(0)=T(0)=0,\quad
 W(1)=\lambda,\quad T(1)=\lambda-m.
$$

Draw a ballot from **worst to best** on $[0,1]$, giving candidate $j$ an interval
of length $p_j$. Write $r_j$ for its left endpoint, the mass strictly worse
than $j$. For any nonempty group $S$ let

- $s=p(S)$ and $b=1-s$,
- $q=\min_{j\in S}r_j$,
- $z=\max_{j\notin S}(r_j+p_j)$, with empty maximum zero,
- $R$ be the union of the intervals of $S$.

Zero-length intervals still participate in the extrema. Up to endpoints,
$R$ lies in $[q,1]$ and contains $[z,1]$. We have $0\le q\le b\le z\le1$.
Set

$$
 G(S)= A(q)+\lambda-T(z)-m+\int_R X.
 \tag{1}
$$

The full set has score zero. Write $y=q+z-b$. The residual mass of $R$
below $z$ is $z-b$. Since $X$ is nondecreasing, moving this mass to
$[q,y]$ gives a lower bound. Alternatively, move all of $R$ to
$[q,q+s]$ and use $T(z)\le T(1)$. These give, respectively,

$$
 \begin{aligned}
 G(S)&\ge F(q,b,z):=A(q)+\lambda-T(z)-Q(z)+Q(y)-Q(q),\\
 G(S)&\ge F(q,b,1)=A(q)+Q(q+s)-Q(q).
 \end{aligned}
 \tag{2}
$$

### 2. Finding a lottery by uncrossing

Write $\mathbb E$ for the uniform average over voters, with ballot-dependent
quantities implicit. We will obtain a single $p$ satisfying

$$
 \mathbb E G(S)\le 0 \quad (S\ne\varnothing),\qquad
 \mathbb E A(r_i)\le 0 \quad (\text{every }i).
 \tag{3}
$$

Use the following [partition property](../../TruthMines/Results/MetricVoting/GroupScores/Partition.lean),
proved in §§4–5. For **any** disjoint family of positive-mass groups
covering the support there are nonnegative weights on the groups, at
least one positive, such that **on every ballot** the weighted sum of
their scores is nonpositive. Weights can depend on masses but are common
to all ballots.

First obtain the group inequalities. For every $i$ define
$f_i(p)=\max_{S\ni i}\mathbb E G(S)$ and let $\bar f=\sum_i p_i f_i$.
These are continuous in $p$, since each integral in (1) is a finite sum of
differences of $Q$ at linear functions of $p$. Add $(f_i-\bar f)_+$ to
each $p_i$ and normalize to sum one. At a Brouwer fixed point of this
continuous simplex map, positive total addition would imply $f_i>\bar f$
for every $i$ in the support, contradicting the definition of $\bar f$.
Thus every support candidate belongs to a group attaining the global maximum.

For intersecting groups $S,U$,

$$
 G(S\cup U)+G(S\cap U)\ \ge\ G(S)+G(U).
$$

Indeed $q$ on the union is the smaller of the two values and on the intersection
is at least the larger. The intersection has the larger $z$ and the union
has at most the smaller. The integral is additive over candidate intervals.
So two intersecting maximizers of the **average** score have a maximizing
union. The inclusion-maximal maximizers are disjoint and cover the support.
Discard the groups missing the support. All candidates of zero mass
remain on the ballots, including names outside the union. Their intervals
contribute zero to the additive terms. A positive global maximum now
contradicts the partition property after averaging. This proves the
[first half of (3)](../../TruthMines/Results/MetricVoting/GroupScores/Equilibrium.lean).

For the second half, the slope and endpoint bounds of §4 give
$X(x)\ge (52/5)A(x)$ on $[0,1]$. Thus by (2) and monotonicity of $X$,

$$
 G(\{i\})\ge A(r_i)+p_i X(r_i)\ge (1+(52/5)p_i)A(r_i).
$$

The last multiplier is positive and independent of the voter. Averaging proves
the second half of (3), including when $p_i=0$.

### 3. From group scores to arbitrary metrics

Let $\tau(q)=q+W(q)-\lambda$, $a(q)=\max(A(q),0)$, and let $a^+$ be the
linear interpolant of $a$ at multiples of $1/240$. Thus $a^+\ge a$.
Use $e=A-\tau$ through $1/2$ and $e=0$ thereafter. The data ensure
continuity, $A(1/2)<0$ and, with $D=0.0456558294\le 7/50$,

$$
 0\le e\le D\max(-A,0),\qquad
 -\tfrac7{50}\Delta A\le \Delta e\le\tfrac14\Delta A
$$

for any forward difference. For each $b$ the certificate gives multipliers
$d,c,t$ satisfying

$$
 d>0,\quad c\ge0,\quad -d\le t\le d,\quad
 c\ge-\tfrac7{50}t,\quad c\ge t/4,\qquad
 t\ge0\ \text{if }A(b)\ge0.
$$

For all $0\le q\le b\le z\le1$ the two certified estimates are

$$
 \begin{aligned}
 F(q,b,1)+cA(q)-t e(q)-D(d-t)a^+(q)&\ge d\tau(q),\\
 F(q,b,z)+cA(z)-t e(z)&\ge d(q+W(q)-W(z)).
 \end{aligned}
 \tag{4}
$$

Here $d$ denotes a multiplier only in the score estimates. Write
$\mathrm{dist}$ for the metric below.

**Adjusting the potential.** Fix a benchmark $i$ and use $r=r_i$ on each
ballot. On ballots with $A(r)<0$ put $\delta=e(r)/(-A(r))$. On all other
ballots put $\delta=\bar\delta$, the average of these ratios weighted by
$-A(r)$ on the negative ballots, or zero if there are none. Thus
$0\le\delta\le D$. For each fixed $b$, $c+t\delta\ge0$ and

$$
 \mathbb E[(c+t\delta)A(r)]=(c+t\bar\delta)\mathbb E A(r)\le0.
 \tag{5}
$$

Use the nonnegative nondecreasing potential $W_v(x)=W(x)+\delta a(x)$.
For $x\le r$,

$$
 (c+t\delta)A(r)\ge c A(x)-t e(x)+t\delta a(x).
 \tag{6}
$$

For $A(x)\ge0$ this follows by monotonicity of $A$.
For $A(x)<0$, $cA-te$ is nondecreasing by the difference bounds, and
at $r$ it either equals the left side (negative ballot) or one can use
$cA(x)-te(x)\le0\le(c+t\delta)A(r)$.

For any $S$ containing $i$ put
$B_v(S)=(G(S)+(c+t\delta)A(r))/d$. Its average is nonpositive by (3)
and (5), since $b$ is common to all ballots. Equations (2), (4) and (6)
give

$$
 \begin{aligned}
 q+W_v(q)-\lambda&\le B_v(S),\\
 q+W_v(q)-W_v(z)&\le B_v(S) \quad\text{if }z\le r.
 \end{aligned}
 \tag{7}
$$

Indeed, the first line uses $q\le r$ and
$D(d-t)a^+(q)\ge\delta(d-t)a(q)$. The second uses
$(d+t)a(z)\ge d a(q)$, since $d+t\ge0$ and $a(q)>0$ forces $t\ge0$.

**Integrating the levels.** Put $\rho_j=\mathrm{dist}(i,j)$ and
$S(u)=\{j:\rho_j\le u\}$ for $u\ge0$. This always contains $i$. For a
fixed voter write

$$
 a_v=\mathrm{dist}(v,i),\quad D_v=2a_v,\quad
 x_j=\max(0,\mathrm{dist}(v,j)-a_v),\quad
 m_v(u)=\sum_{j:x_j>u}p_j.
$$

Consistency makes $\{j:x_j>u\}$ a block at the worst end of the ballot.
Each member of $S(u)$ has $x_j\le u$ by the triangle inequality. Thus
$m_v(u)\le q$ for this group. If $u\ge D_v$, every outsider has
$\mathrm{dist}(v,j)>u-a_v$, hence $x_j>u-D_v$. It follows that
$z\le m_v(u-D_v)\le r$, since $x_i=0$.

Write $H_v(u)=W_v(m_v(u))-W_v(0)$. By (7), monotonicity and $W_v(0)\ge0$,

$$
 m_v(u)+H_v(u)\le B_v(S(u))+
 \begin{cases}
  \lambda & u<D_v,\\
  H_v(u-D_v) & u\ge D_v.
 \end{cases}
$$

Sum over voters first, so that the $B_v$ terms have nonpositive sum at
each $u$ and can be dropped. Integrate over $u\ge0$. Both potentials
have the same integral for each voter, and $\int_0^\infty m_v=\sum_j p_j x_j$.
For example, [the Lean proof](../../TruthMines/Results/MetricVoting/GroupScores/Metric.lean)
writes $H_v$ as the sum of the increments of $W_v$ on the candidate
intervals times the indicators of $[0,x_j)$, by telescoping. Its shifted
version uses $[D_v,D_v+x_j)$, giving exactly the same area.
Therefore

$$
 \sum_{v,j} p_j(\mathrm{dist}(v,j)-a_v)
 \le \sum_v\sum_j p_j x_j \le \lambda\sum_v D_v.
$$

This proves the theorem from (3), simultaneously for all metrics and
benchmarks.

### 4. Paying for small groups and for a very large group

It remains to prove the partition property used in §2. On any ballot there
is at most one group with $z<1$, called the leader. For $0\le K\le 5/52$,

$$
 B_K=A-KX \text{ is nondecreasing},\qquad C_K=J+KQ \text{ is concave}.
$$

Indeed $5\Delta X\le52\Delta A$ is checked on each linear piece.
Use $\int_R A$ as a baseline for a group of mass $s\le1/4$. Give it weight

$$
 w(s)=\frac{100s}{100+891s}\le\frac5{52}.
$$

The excess $wG(S)-\int_R A$ is largest, with $q,b,z$ fixed, when
the residual mass is placed in $[q,y]$. This follows by integrating
$-B_w$. The [small-group check](Verification.md) proves

$$
 \begin{aligned}
 I(q,b,z)&=J(q)-J(y)+J(z)-J(1),\\
 w(s)F(q,b,z)-I(q,b,z)&\le
 \begin{cases}
 0& z=1,\\
 h(s)& z<1
 \end{cases}
 \quad (s=1-b\le 1/4),
 \end{aligned}
 \tag{8}
$$

where $h$ is nonnegative, nondecreasing, piecewise linear, $h(0)=0$
and $h(1/4)\le 5T(1)/52$. Here $I$ is the integral of $A$ over
the two packed intervals. Thus only a small leader can exceed its baseline.

If a group has $s\ge4/5$, give it weight $K=5/52$. All others are small.
For this $K$, $B_K(1)\le0$, and the data give

$$
 K(A(q)+\lambda-Q(q))\le J(q)\qquad(0\le q\le 1/5).
 \tag{9}
$$

The large group's weighted score plus the other baselines is

$$
 \begin{aligned}
 K G(S)+\int_{[0,1]\setminus R}A
 &=K(A(q)+\lambda-T(z))+\int_{[0,1]\setminus R} B_K\\
 &\le K(A(q)+\lambda-T(z))+\int_0^q B_K\\
 &\le -K T(z).
 \end{aligned}
$$

Indeed the complement contains $[0,q]$ up to endpoints, $B_K\le0$
and $q\le b\le1/5$. If a different group leads, $z=1$ for the
large group, and this bound absorbs the full possible excess $h(1/4)$.
This proves the partition property in the large case.

### 5. The three largest groups

Otherwise distinguish the three largest groups, padding with empty groups
if necessary. Index them by increasing size $s_0\le s_1\le s_2<4/5$.
Use $q=z=1$ for an empty group, so its score in (1) is $A(1)=1$.
Dropping its weighted contribution can only help. All remaining groups
have mass at most $1/4$ and receive the small weights of §4. If none of
the distinguished groups leads, allow an extra

$$
 h\big(\min(1/4,s_0,1-s_0-s_1-s_2)\big)
 \tag{10}
$$

for a possible small leader, by (8). Otherwise allow zero extra.

For these sizes the certificate supplies $0\le w_i\le K\le5/52$, independent
of the ballot, for the distinguished groups. Write $\ell_i=s_i+z_i-1$
for the residual lengths after removing the top segments $[z_i,1]$,
and $y_i=q_i+\ell_i$. Order the three groups by increasing $q_i$.
Let $p_i'$ be the sum of residual lengths earlier in this order and
$x_i=\max(q_i,p_i')$.

**Packing inequality.** Let $U$ be the union of the distinguished residual
intervals. Then

$$
 \int_U B_K\ \ge\ \sum_i\int_{x_i}^{x_i+\ell_i}B_K.
 \tag{11}
$$

[Proof by induction](../../TruthMines/Results/MetricVoting/GroupScores/Packing.lean).
For a nonempty list take $i$ maximizing $q_i-p_i'$. This maximum is
nonnegative by considering the first group. All residual intervals of
the suffix starting at $i$ are to the right of $q_i$. Since $B_K$ is
nondecreasing, their integral is at least that of a single interval of
their combined length starting at $q_i$. Split this interval into
consecutive pieces of lengths $\ell_j$ in suffix order. Each such piece
starts at $q_i+p_j'-p_i'\ge\max(q_j,p_j')=x_j$. Its integral is at
least the corresponding term in (11). Apply induction to the earlier
groups, whose preceding lengths are unchanged. This works even if the
comparison intervals in (11) overlap.

**Combining the charges.** Start with the total baseline $-J(1)$.
A distinguished group contributes the following correction to it, here
suppressing $i$ and writing $w=w_i$,

$$
 wG(S)-\int_R A =
 w(A(q)+\lambda-T(z)-m)+(w-K)\int_R X-\int_R B_K .
$$

Since $w-K\le0$, bound $\int_R X$ below by
$Q(y)-Q(q)+m-Q(z)$. Integrate $-B_K$ on $[z,1]$ exactly and apply
(11) to the sum over the residuals. The resulting bound on the sum
of corrections is $\sum_i g_i$, with

$$
 \begin{aligned}
 g_i={}&w_i(A(q_i)+\lambda-T(z_i)-Q(z_i))+J(1)-J(z_i)\\
       &+(K-w_i)(Q(q_i)-Q(y_i))
        +C_K(x_i+\ell_i)-C_K(x_i).
 \end{aligned}
 \tag{12}
$$

The [partition check](Verification.md) proves, for each size triple, with
the **same** weights over all six orders, all $0\le q_i\le1-s_i$ and all
choices of at most one distinguished leader with $1-s_i\le z_i\le1$
and $z_j=1$ for the others,

$$
 -J(1)+\sum_i g_i + \text{extra from (10) if none leads} <0.
 \tag{13}
$$

This even allows the order in (12) to be unrelated to the $q_i$.
The bound gives a strictly negative weighted sum on every ballot, so the
weights on actual groups cannot all vanish. Together with §4 this proves
the partition property, completing the reduction.
