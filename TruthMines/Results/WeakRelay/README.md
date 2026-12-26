# A three-quarter power law for the Gaussian relay bounds

For [AIM problem 136](https://github.com/MColbrook/AIM/blob/main/problems/136-gaussian-relay-capacity.md), let both source links have received SNR $s>0$ and let the received relay power $t$ decrease to zero. Absorb the gains into the inputs so that the relay hears $X+Z_r$ and the destination hears $X+X_r+Z$, with independent standard normal noises. Rates here are nats per original use. Write $M=1+s$ and $D=\log(M)/2$.

[Statement.lean](Statement.lean) and [Solution.lean](Solution.lean) proves `three_quarters`. There are positive constants $c_0,C_0$ depending only on $s$ such that for every sufficiently small $t>0$,

* an explicit feasible two-use Gaussian partial decode-forward distribution gives a rate at least $D+c_0t^{3/4}$, and that rate belongs to the outer region below,
* every rate in the outer region is at most $D+C_0t^{3/4}$.

Lean proves this sandwich for the covariance and generalized eigenvalue formulas. The operational consequence, via the published coding and converse theorems below, is that capacity minus the direct rate is $\Theta_s(t^{3/4})$. The operational theorems, Gaussian entropy identity and random coding interpretation are external. The optimal coefficient, general unequal-link case and exact capacity at positive powers remain open here.

## Two uses as one memoryless relay channel

Use [Cover and El Gamal's partial decode-forward bound](https://www-isl.stanford.edu/groups/elgamal/abbas_publications/C005.pdf), in the form of [El Gamal, Gohari and Nair (EGGN), equation (11)](https://arxiv.org/abs/2101.11139). Let $W=(W_1,W_2)$ be the relay code input on the paired channel, known also at the source. It carries an old common message. The fresh common and private inputs are $U,V$. All four coordinates and the four noise samples are independent standard Gaussians in the input law. For $u=t^{1/4}$, $p=s-a^2u^2$, $v=\sqrt{p/2}$ use

$$
X_1=auW_1+v(U+V),\qquad X_2=auW_2+v(V-U),
$$

$$
X_{r,1}=cu^2 W_1,\qquad
X_{r,2}=cu^2 W_2+bu^2(Y_{r,1}-auW_1).
$$

The physical relay uses only an old decoded index and its first observation. For given $X=(X_1,X_2)$ and $W$, this defines a memoryless vector channel with outputs $Y_r,Y$. The destination's second noise now includes part of the relay's first noise. The general partial decode-forward bound permits this dependence. The source needs no feedback. [Statement.lean](Statement.lean) gives these exact linear forms, [Gram](Gram.lean) their powers, and [Balance](Balance.lean) enforces even the individual expected power bounds in both slots. As usual the coding theorem uses the closure of achievable rates. One can first give the powers strict slack by continuous perturbation. For the expected relay cost on decoding errors one can cap the transmitted relay block energy at its budget, silencing the remainder on overflow. Under the intended codewords the probability of overflow tends to zero by concentration with slack, and the erroneous-decoding event already counts towards error.

The per-use expression is

$$
\tfrac12\min\{I(X,W;Y),\ I(U;Y_r\mid W)+I(X;Y\mid W,U)\}.
$$

With $v>0$, given $W$, the pair $X$ determines both $U,V$. Thus the conditional covariances in the Gaussian entropy formula are Gram matrices after deleting the first 0, 2, 3 or 4 input coordinates. Their determinants are `volume` in [Statement.lean](Statement.lean). The log determinant contributes another factor of one half. In particular the denominator for the destination noise is $1+b^2u^4$.

## How the gain survives

The method adapts the comparison of a centered Gram pairing before and after transfer, with separate bounds for each loss, from the [Alpöge–Anonymous–Claude proof suite](https://math.mit.edu/~drew/alpoge-anon-claude/) ([reading edition, Gram transfer](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/42c14b6b850563f3ebbe22978c8aaa9965999cd9/Edition/P/AuxiliaryBounds/A/AffineChainGramTransfer.lean#L25-L94)). Here conditioning is orthogonal projection in eight real coordinates. We compute the changes exactly. No number-theoretic result is assumed.

Before conditioning, the fresh components have zero cross pairing. After removing the common input the private pairing is $p/2$. Consequently the analog copy gives a term linear in $bu^2$ only in the split constraint. [Determinants](Determinants.lean) and [Expansion](Expansion.lean) give the two ratios inside the quarter logarithms in the form

$$
M^2+u^3 J(u),\qquad M^2+u^2 H(u),\qquad
J(0)=4Mac,\quad H(0)=M(sb-2a^2).
$$

Choose positive $a,b,c$ with $2a^2<sb$ and $c^2+b^2M\le1$. For example take $b=1/(2M)$, $a^2=bs/4$, $c=1/2$. The split constraint has enough slack to pay for the old source power. The joint constraint becomes active. [Inner](Inner.lean) proves the gain divided by $u^3$ tends to $ac/M$ for every such profile.

## Converse and comparison

In [EGGN, Theorem 2, (21)–(22) and (50)–(53)](https://arxiv.org/abs/2101.11139), set $S_{12}=S_{13}=s$, $S_{23}=t$, $x=\rho\sqrt{s}$. In (21) the formula for $\sigma$ makes the ratio of the last log argument to the second equal to $T$. The remaining penalty factor $\beta(1-\sigma^2)$ is at most one. Equivalently use (16), (52) and the destination cut for the same covariance. Thus with $L$ the larger generalized eigenvalue,

$$
e^{2R}\le\min\{M+t+2x\sqrt t,(M-x^2)L\},\qquad x^2\le s.
$$

This relaxation also holds at limiting covariances by continuity. [Outer](Outer.lean) allows either positive root of (22). For $R>D$, writing $L=1+u^2 y$ gives $y>0$ and

$$
My^2=((M-x^2)u^2+2x)y+s-x^2,\qquad x^2\le Mu^2 y.
$$

[Envelope](Envelope.lean) first bounds $y$ uniformly, then bounds $x$ by a constant times $u$, and feeds this back into the quadratic. The destination bound gives a gain at most $u^3$ times a continuous coefficient with value $\sqrt{M\sqrt{s/M}}/M$ at zero. [Witness](Witness.lean) constructs a root by the intermediate value theorem and proves directly that the constructed inner rate is in this region.

For comparison, EGGN (18) allows a gain of order $\sqrt t$, (19) gives zero gain, and (20) gives a gain of order $t$. [El Gamal, Mohseni and Zahedi, Example 1](https://isl.stanford.edu/~abbas/papers/Bounds%20on%20capacity%20and%20minimum%20energy-per-bit%20for%20AWGN%20relay%20channels.pdf) already use two-letter analog forwarding. Here the opposite common and private correlations finance coherent forwarding of an old message at a different scale. The fixed positive source power is essential to this asymptotic question, which is distinct from [optimizing energy per bit](https://www.gokhanmergen.com/agentic-information-theory/problems/gaussian-relay-channel-capacity.html).
