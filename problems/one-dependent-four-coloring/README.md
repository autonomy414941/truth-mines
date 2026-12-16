# Stationary one-dependent proper four-colorings of the line

Status: open

Is the Holroyd–Liggett law the unique stationary one-dependent proper four-coloring of the integers? No color symmetry or reversibility assumed.

**Literature (checked statements).** Holroyd and Liggett, Finitely dependent coloring, arXiv:1403.2448 open problem (i) and Theorem 4, give one law and prove rigidity of each one-color marginal. Liggett and Tang, arXiv:1804.06877 §3.2, exhibit free parameters in the symmetric finite systems through length six, including α=48P(1212) at length four. AIM #588 restates the problem. A prior-art search found no resolution.

**Plan (unverified).** Use criticality of every one-color process and conditioning on very long color-avoidance intervals to constrain arbitrary word probabilities. Study the algebra of the linear gap identities and the cones of positive extensions before specializing to symmetry.

**Progress (argument, pending Lean).** Normalize F(w)=2^|w| P(w), so F(w)=ℓB_w r with B_i²=0, sum B_i=2rℓ and ℓB_i r=1/2. For C_i=sum of the other generators, ℓC_i^n=ℓ+nℓ(1−B_i), and likewise on the right. Positivity on long avoidance intervals gives ℓ(1−B_i)B_w(1−B_j)r≥0. For i=j and w avoiding i this vanishes, by summing over all such words. For complementary pairs put D=B_a+B_b, T=B_c+B_d, U=B_a−B_b. Hence ℓU T^n U r=−ℓT^(n+2)r. Expand T^n−(−D)^n by telescoping the rank-one difference. Since UD=−DU and U²=−D², the first nonzero imbalance ℓU D^m r in either pair would give a sum of two squares equal to zero at n=2m+1. This suggests equality of all oriented alternating probabilities and then full invariance under the Klein four group of double transpositions. Working on that implication and further rigidity in the increment process.
