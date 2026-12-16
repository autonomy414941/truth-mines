# Erasure MAC capacity

Status: open

[D’yachkov, Polyanskii, Vorobyev and Shchukin §III.C](https://arxiv.org/pdf/1701.06085#page=5) conjecture that C(eras)(s,q)=C(eras)(s,2) for every s,q≥2. The capacity here is the maximum iid single-letter output entropy divided by s in equation (18). The channel reports the common symbol if all s inputs agree and an erasure otherwise. For an input law p the output has masses p_i^s and 1−∑p_i^s.

## Strategy (argument to check)

Merge the two smallest positive input masses x,y into c=x+y. For s≥3 there is a third mass ≥c/2, so the erasure probability R after merging exceeds c^s. With Δ=c^s−x^s−y^s the entropy gain is at least Δ(1+ln(R/c^s))−s(x^s ln(c/x)+y^s ln(c/y)). The one-minority-letter terms of Δ alone control the negative term. For s=2 and c≤1/2 we have R≥2c², and ln u≤(u−1/u)/2 for u≥1 should suffice. This leaves s=2 and three positive masses all ≤1/2. Tangency at erasure probability 1/2 and a quadratic bound on x(1−ln 2−2ln x) give a cubic inequality related to Schur. Aim for a full Lean proof.
