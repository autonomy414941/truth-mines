# Exceptional alphabets for non-overlapping codes

Status: open

## Target

Determine all pairs (q,n), q,n ≥ 2 for which S_n(q) > B_n(q) (Chee's second open problem, [Section IV](https://arxiv.org/abs/2611.28776)). The split bound B is the largest b(q-b)^(n-1). The threshold alone is known, including [Yoshida](https://doi.org/10.5281/zenodo.25095998), and the exceptional-set density is known on main.

## Central gap and route

For q up to n−2 and n ≥ 5 the strict inequality is already known (Lean, SubThresholdBands). For q ≥ n−1 try to characterize the entire optimum by the split and a transfer of an integer number of words at level two. This would give an efficient exact classification even at the unresolved band edges. The obstruction is controlling all later profile levels without losing more than integer rounding of the first two levels. Compare coefficients of the generating functions for the original profile and the two-level candidate.

## Status of evidence

Argument: the nested partition theorem encodes a profile by L and R satisfying (1-L)(1-R) = 1-qz mod z^n. This makes the change in the objective under moving a level accessible by a divided difference. The large-length comparison is now checked as described below.

## Compression argument

Lean: take a size-maximizing profile with l₁ ≥ r₁ and l_{n−1}=0. For its left root t, write aᵢ=lᵢ/tⁱ and bᵢ=rᵢ/tⁱ, so ∑aᵢ=1. Put b₀=−1, bₙ=M=S/tⁿ, δ=q/t−1. Then D=δ−M is the tail mass ∑_{i+j>n}aᵢ bⱼ. If the split bound fails, t is strictly between the two integers around q(n−1)/n, since M≤δ. Write A=⌊t⌋, u=1−A/t, z=1/t. For q≥n+2 and n≥11 we have A≥n, z≤1/n, u≤min(δ,1/(n+1)), z²/δ≤1/(n+1).

The trial profile has left polynomial Az+Kz² (here z denotes a formal variable), K=t(t−A). At scale t, its right coefficients are g₀=−1, g₁=δ+u, gⱼ=δ−u g_{j−1} for j≥2. The recurrence with K replaced by either adjoining integer has second coefficient p instead of u. Linearize the recurrence at u. At j≥2 the derivative is bounded below by −1+(j−2)(5/6)z²/δ by induction. Summing these partial losses in the second divided difference bounds the rounding cost by (3/5)δ times the smaller of z²/4 and the distance from u to the lower grid point. This uses (n−3)v(1−(n−4)5v/12)≤(3/5)(1−1/n) for v=z²/δ≤1/(n+1).

To force l₁=A use x=a₁, y=b₁. For internal i+j=n, xy aᵢ bⱼ ≤ x a_{i+1}bⱼ + y aᵢ b_{j+1} + b_{i+1}a_{j+1}. The initial suggestion that one could sum with coefficient x+y on the tail overlooked a collision at (3,n−1). Instead group the x terms and the endpoint separately from the other two terms. Each group uses distinct entries, so (1+x)D ≥ min(1−x,xy)M. If 1−x≥u+z then xy≥u+z by x≥y, d=δ≥z and u≤z. Thus 2D≥(u+z)δ. The rounded trial beats this because gₙ ≥ (1−u+u²(1−u))δ.

At l₁=A, set α=∑_{i≥3}aᵢ. The cost of rounding is at most (3/5)δ min(z²/4,α). For s₀=−1, sⱼ=bⱼ−u s_{j−1}, the exact difference gₙ−M equals ∑_{i≥3}aᵢ∑_{j=n−i}^{n−2}sⱼ. Since bⱼ≤y≤2δ and M≥0.9δ, the last three b's are large by the recurrence. Every inner sum is at least s_{n−2}≥(2/5)δ. If α≤3z²/8, apply the same difference identity at n−2 to obtain b_{n−2}≥g_{n−2}−3(n−4)αδ≥0.85δ. Thus s_{n−2}≥(3/5)δ in the remaining case.

Computation: at n=6..10 the maximizing counts previously tabulated on the exceptional q≥n−1 match the proposed two-level recurrence at A=⌊q(n−1)/n⌋. Existing Lean modules give the upper bounds for 7..10. At 6, only q=8,9 need extra checking.

## Verification

Lean checks the argument at n≥11 and q≥n+2 through the integer comparison (TwoLevel.profile_bound). A profile strictly beating the split is dominated by the trial with A=⌊(n−1)q/n⌋ and 0≤k≤A+1. Both neighboring integers are feasible. Still to assemble the remaining cases, attainment and classification.

## Stronger target

Lean also checks the short improving profiles, including two finite length-six bounds. New argument in progress: a closed formula with only two trials. Set a=A, b=q−a, r=n−1, D=(n−2)b−a and K₀=(a+D/r)D/r when D>0. For k≥0 write k=x(a+x) and let u=x/(a+x), d=(b−x)/(a+x). After scaling at this root the sign of the trial derivative is given by Q=(D−rx)(a+2x)+2x(b−x), up to a small alternating correction. The sign is positive for k≤K₀ and negative past K₀+1/2 by a≥r(b−1). Nonpositive higher coefficients let one bound the forward difference from above by the derivative at the midpoint. This should confine the optimum to floor(K₀) and its successor. At D≤0 the ordinary split suffices. Computation: tested neighboring integer candidates through length 65 under the threshold.
