# Exceptional alphabets for non-overlapping codes

Status: solved

## Target

Determine all pairs (q,n), q,n ≥ 2 for which S_n(q) > B_n(q) (Chee's second open problem, [Section IV](https://arxiv.org/abs/2611.28776)). The split bound B is the largest b(q-b)^(n-1). The threshold alone is known, including [Yoshida](https://doi.org/10.5281/zenodo.25095998), and the exceptional-set density is known on main.

## Outcome

Lean: [Ready PR 630](https://github.com/tomato414941/truth-mines/pull/630) proves the complete criterion (TwoLevel.chee_exceptional_iff) and, for n≥6 and q≥n+2, gives the exact maximum (TwoLevel.exact_size). All eleven modules passed the compiled axiom audit and the static submission gate. The exceptional pairs are precisely

1. n≥5 and 2≤q≤n−2, or
2. n≥6 and q≥n+2 and T>B in the following arithmetic rule.

Let a=floor((n−1)q/n), b=q−a and m=floor(max(0,(n−2)b−a)(n−2)q/(n−1)²). Write R₁(k)=b, R₂(k)=ab−k, Rⱼ(k)=aR_{j−1}(k)+kR_{j−2}(k). Then B=max(a^(n−1)b,(a+1)^(n−1)(b−1)), T=max(Rₙ(m),Rₙ(m+1)). Throughout the second range of parameters the exact optimum is max(B,T).

Prior art (argument, reading the manuscripts): [Wu and Peng](https://hexagonmath.org/abs/2611.01321v1) gave the quadratic threshold asymptotic and lengths 5 and 6. Yoshida controls potential exceptions at or above the last exceptional alphabet and gives lengths 7 and 8. The earlier threshold, sufficient bands and density on main leave the classification below the last exception open. The searches did not locate an earlier all-pairs rule. OpenAlex rate-limited the queries.

## Compression argument

Lean: take a size-maximizing profile with l₁ ≥ r₁ and l_{n−1}=0. For its left root t, write aᵢ=lᵢ/tⁱ and bᵢ=rᵢ/tⁱ, so ∑aᵢ=1. Put b₀=−1, bₙ=M=S/tⁿ, δ=q/t−1. Then D=δ−M is the tail mass ∑_{i+j>n}aᵢ bⱼ. If the split bound fails, t is strictly between the two integers around q(n−1)/n, since M≤δ. Write A=⌊t⌋, u=1−A/t, z=1/t. For q≥n+2 and n≥11 we have A≥n, z≤1/n, u≤min(δ,1/(n+1)), z²/δ≤1/(n+1).

The trial profile has left polynomial Az+Kz² (here z denotes a formal variable), K=t(t−A). At scale t, its right coefficients are g₀=−1, g₁=δ+u, gⱼ=δ−u g_{j−1} for j≥2. The recurrence with K replaced by either adjoining integer has second coefficient p instead of u. Linearize the recurrence at u. At j≥2 the derivative is bounded below by −1+(j−2)(5/6)z²/δ by induction. Summing these partial losses in the second divided difference bounds the rounding cost by (3/5)δ times the smaller of z²/4 and the distance from u to the lower grid point. This uses (n−3)v(1−(n−4)5v/12)≤(3/5)(1−1/n) for v=z²/δ≤1/(n+1).

To force l₁=A use x=a₁, y=b₁. For internal i+j=n, xy aᵢ bⱼ ≤ x a_{i+1}bⱼ + y aᵢ b_{j+1} + b_{i+1}a_{j+1}. The initial suggestion that one could sum with coefficient x+y on the tail overlooked a collision at (3,n−1). Instead group the x terms and the endpoint separately from the other two terms. Each group uses distinct entries, so (1+x)D ≥ min(1−x,xy)M. If 1−x≥u+z then xy≥u+z by x≥y, d=δ≥z and u≤z. Thus 2D≥(u+z)δ. The rounded trial beats this because gₙ ≥ (1−u+u²(1−u))δ.

At l₁=A, set α=∑_{i≥3}aᵢ. The cost of rounding is at most (3/5)δ min(z²/4,α). For s₀=−1, sⱼ=bⱼ−u s_{j−1}, the exact difference gₙ−M equals ∑_{i≥3}aᵢ∑_{j=n+1−i}^{n−2}sⱼ. Since bⱼ≤y≤2δ and M≥0.9δ, the last three right coefficients before n are large by the recurrence. Every inner sum is at least s_{n−2}≥(2/5)δ. If α≤3z²/8, apply the same difference identity at n−2 to obtain b_{n−2}≥g_{n−2}−3(n−4)αδ≥0.85δ. Thus s_{n−2}≥(3/5)δ in the remaining case.

Lean: the argument at n≥11 and q≥n+2 proves TwoLevel.profile_bound. Any profile strictly beating the split is dominated by a trial with A=⌊(n−1)q/n⌋ and 0≤k≤A+1. Both neighboring integers are feasible. Use the existing tables at n=7..10 and half-horizon kernel checks for n=6 and q=8,9.

## Selecting the two candidates

Lean: set a=A, b=q−a, r=n−1, D=(n−2)b−a and K₀=(a+y)y for y=max(0,D/r). For 0≤k≤a+1 write k=x(a+x) and let u=x/(a+x), d=(b−x)/(a+x). After scaling at this root, the scaled trial derivative is given up to a positive factor by Q=(D−rx)(a+2x)+2x(b−x) plus an alternating correction of magnitude ≤x/8. The sign is nonnegative for 0<k≤K₀ and nonpositive past K₀+1/2 by a≥r(b−1). The second divided difference is nonpositive and monotone, so one can bound the forward difference from above by the derivative at the midpoint. This confines the optimum to floor(K₀) and its successor (TwoLevel.two_candidates). Both candidate values are attained by codes using the existing partition reduction.

Computation: at length 11, above the first band the test gives exactly 15 through 19, 27 through 29, and 39. The general Lean proof is independent of this example.
