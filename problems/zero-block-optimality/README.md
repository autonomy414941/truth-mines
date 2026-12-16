# Exact optimality for binary codes forbidding short overlaps

Status: open

## Target

[Blackburn, Nasr Esfahani, Kreher and Stinson](https://arxiv.org/abs/2211.10309v4), Section VII, ask whether the m-minimum and Zero Block constructions give equal bounds infinitely often. Interpret this as infinitely many distinct overlap cutoffs k, since the free middle simply multiplies sizes for n≥2k. Seek a proof of global optimality over arbitrary codes if possible. The asymptotic leading constant of the zero block construction along a subsequence (their Theorem 28) cannot decide exact equality.

## Strategy

Argument pending verification. With X the density of allowed prefixes, let a_i be the bits of 1−X, terminating at k. For m-minimum codes the complemented suffixes are strictly smaller than the corresponding initial bit string at every length. A first difference argument bounds their count by the coefficient of degree k in 1/(1−∑ a_i T^i). The zero block construction corresponds to a_i=1 through z and 0 later. Try a sharp variational comparison near k=2^(z+1). For arbitrary codes the integer profile recurrence gives the same objective with unrestricted digits subject to feasibility. The difficulty is controlling profiles that change a small coefficient before z and compensate much later.
