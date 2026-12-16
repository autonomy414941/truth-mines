# Sharp bias versus geometric rank

Status: open

[Chen–Zhao §7.3](https://arxiv.org/pdf/2607.21015#page=15) ask how analytic and geometric rank depend on order. The diagonal over the binary field already disproves order-independence in one direction. Aim for the sharp dependence in that direction.

## Order three

Lean. [PR 668](https://github.com/tomato414941/truth-mines/pull/668) proves for every trilinear tensor of geometric rank at least r over the field of q elements that bias ≤ ((2q−1)/q²)^r, equivalently AR ≥ log_q(q²/(2q−1)) r. Equality is attained by the diagonal for every q and r. This determines the optimal factor in [Cohen–Moshkovitz Proposition 4.1](https://arxiv.org/pdf/2102.04657#page=12). All 19 modules passed compiled verification and static checks.

Lean. For the contraction M(x) the proof bounds E binom(max(0,r−rank M(x)),k) ≤ binom(r,k)q^(−k) for every 0≤k≤r. A folded Koszul complex and elementary descent show that a bilinear system on k by b variables over an algebraically closed field with no nontrivial zero generates every polynomial of bidegree (1,k). For b=r−k+1 restrict the second space to a generic b-plane, and the first to a generic k-plane for elimination only. The geometric-rank condition makes this restriction nonsingular by transcendence degree. Count degree k functions on the kernels in the b-plane. The dimension in the fiber of x is at least binom(r−rank M(x),k), whereas elimination reduces the x-coordinate functions to n−k of them and Frobenius allows exponents below q. This avoids computing multiplicities of determinantal loci.

Computation. Exhaustive checks of the moments and the bias bound on all 397,442 tensors of format 2 by 2 by 2 over fields of orders 2, 3 and 5 passed. Rank two in this format requires an injective pencil with nonzero determinant polynomial, and any remaining nonzero tensor has geometric rank one.

## Next target

Argument to test. For order d seek bias ≤ (1−(1−1/q)^(d−1))^r with equality for the diagonal. Investigate simultaneous elimination along flags in the d−2 free blocks. The required kth moment bound on the remaining matrix would have a factor (1−(1−1/q)^(d−2))^k in place of q^(−k). A direct attempt to condition on the geometric rank of just one contracted block appears to encounter pencils with more exceptional values than their expected codimension.
