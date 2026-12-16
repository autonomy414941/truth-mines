# Erasure MAC capacity

Status: solved

[D’yachkov, Polyanskii, Vorobyev and Shchukin §III.C](https://arxiv.org/pdf/1701.06085#page=5) conjecture that C(eras)(s,q)=C(eras)(s,2) for every s,q≥2. The capacity here is the maximum iid single-letter output entropy divided by s in equation (18). The channel reports the common symbol if all s inputs agree and an erasure otherwise. For an input law p the output has masses p_i^s and 1−∑p_i^s.

## Strategy (argument to check)

Merge the two smallest positive input masses x,y into c=x+y. For s≥3 there is a third mass ≥c/2, so the erasure probability R after merging exceeds c^s. With Δ=c^s−x^s−y^s the entropy gain is at least Δ(1+ln(R/c^s))−s(x^s ln(c/x)+y^s ln(c/y)). The one-minority-letter terms of Δ alone control the negative term. For s=2 and c≤1/2 we have R≥2c², and ln u≤(u−1/u)/2 for u≥1 should suffice. This leaves s=2 and three positive masses all ≤1/2. Tangency at erasure probability 1/2 and a quadratic bound on x(1−ln 2−2ln x) give a cubic inequality related to Schur. Aim for a full Lean proof.

## Reduction completed (Lean, individual modules)

The strict merge estimate and the exceptional triangle case have passed Lean. The common estimate is x ln x ≥ (x²−1)/2 for 0≤x≤1. For three probabilities x≤y≤z≤1/2, tangency for the erasure event and this estimate give an upper bound ln 2+(1+ln 2)∑x²−2∑x³. Schur’s cubic inequality gives 6∑x³≥5∑x²−1. Since ∑x²<1/2, the output entropy is strictly less than the fair binary value.

## Strong form in progress (argument)

Characterize all maximizing product laws. For possibly different independent inputs, take the geometric mean of symbol probabilities across users. AM–GM gives a subprobability law with the same agreement masses. Complete it using an extra symbol, which splits the erasure event. This raises entropy strictly if the deficit and at least one original mass are positive. Thus every maximizer must be iid with two-point support.

For binary mass x>1/2 write y=1−x, v=x/y, m=s−1, R=1−x^s−y^s. Critical points satisfy ln R/s = ln x + ln v/(v^m−1). For m≥2 the right side is increasing, using r=v^m and r ln r−r+1≤(r−1)²/(1+√r)≤y(r−1)². The left side decreases. The center ceases to maximize at s=3. This should give a unique optimal heavier mass for every s.

## Resolution (Lean)

[PR 701](https://github.com/tomato414941/truth-mines/pull/701) proves the conjecture and the full stronger characterization above with attainment, all s,q≥2. The unique heavier mass (1/2 at s=2) for s≥3 is exactly the unique root of the displayed critical equation on (1/2,1). The left side decreases and the right side is nondecreasing. Positivity of the derivative of entropy just to the right of 1/2 follows from ln(2^s−2)>3/2≥s/(s−1). At s=2 it is strictly negative on (1/2,1). All thirteen modules passed the scoped build, compiled and axiom checks and the static gate. No claim about the zero-error rate in equation (13).
