# Strength versus partition rank of a multilinear form

Status: solved

## Target
[Chen–Zhao, Question 6.1](https://arxiv.org/pdf/2607.21015v1#page=13) asks whether ordinary homogeneous strength of a block multilinear form always equals its tensor partition rank. Their Theorem 6.3 proves the analogous equality for slice rank. The unrestricted product factors may mix the blocks. Find a strict example or a general reduction.

## Approach
Argument. Start in degree four, where non-slice terms are pairings of quadratics. A quadratic map into a split quadratic space can provide a short strength decomposition if its norm is block multilinear. The exterior-square map with the four-dimensional Pfaffian gives the determinant whose two ranks are already known to agree. Seek constructions in which cancellations between mixed blocks lower the cost, and use small-field enumeration or flattening bounds to test partition rank. A second possibility is to exploit syzygies in higher degree.

## Construction
Argument. The convention in Chen–Zhao §2 is an algebraically closed field. Over imperfect fields there is a different mechanism in characteristic two. For a finite purely inseparable extension L=A(u) of exponent one over K, q(a+ub)=D(ab) for D:A→K satisfies q(xy)=x²q(y)+y²q(x). Polarizing q(xy+zw) gives a four-way field multiplication table with strength at most half its full partition rank plus four. This example does not address the algebraically closed case.

Lean. Instead take V=K⁴⊕K⁴, W=Λ² K⁴ with hyperbolic Pfaffian q and polar B, Hodge star * swapping paired coordinates. For x,y in V write u=x₀∧y₀, v=x₁∧y₁. Form M=(u+*v,*u−v) and pair it blockwise by B with (z₀∧w₀,z₁∧w₁). The two q-values on M sum to zero. Adding each z,w wedge to its M component and summing q gives the tensor as six products. For x with x₀·x₁≠0 the two maps from y to M components have the same two-dimensional kernel. Any nonzero value gives a block skew pairing of rank at least four, and any subspace whose image dimension is at least four gives some value of rank eight. The latter follows since the q values are opposite and a totally isotropic subspace has dimension at most three. The direct-sum argument below proves the separation.

## Direct sums
Lean. The cancellation identity, common-kernel bounds, generic choice over any infinite field and local dimension inequality now check. For subspaces X,Y in a single eight-dimensional block, one can take generic x in X and then generic y in Y to get 3 dim X + 4 dim Y ≤ 32 + 3 rank T(x,y,−,−). The same generic conditions are simultaneously achievable in all projected blocks. Summation gives a constraint on any decomposition of R terms on t copies with a,b,c,d singleton counts and e,f,g counts of the xy, xz, xw cuts. Namely 24t ≤ 3R + b + e, and the symmetries permute the singleton count.

Lean. Use three x samples in the surviving X-space and three z samples in the Z-space killing the xz cuts against all chosen x's. Choose the samples so each projection to K⁴ spans at least the minimum of three and the projected dimension. The linear map on y triples obtained by summing paired wedges then has rank at least 3/2 dim X, and likewise on w triples. Only e+9g equations plus the singleton constraints are needed to annihilate the pairing of the images. The resulting inequalities and the version interchanging x and y give 25t ≤ 4R. This gives unbounded additive gap without assuming direct-sum additivity.

## Answer
Lean. [PR #702](https://github.com/tomato414941/truth-mines/pull/702) answers Question 6.1 negatively over ℂ, with the direct sum bounds over every infinite field of characteristic different from two. The 8×8×8×8 tensor has strength at most 6 and partition rank at least 7. For t copies the strength is at most 6t and partition rank at least 25t/4. The proof uses the existing tensor and quartic definitions, the associated polynomial, and checks all seven masks. The 27 scoped modules and 134 theorem audits passed. Both registry passes completed.

Computation. Independently checked 2,500 substitutions over the five fields of orders 3, 5, 7, 11, 101, including the rank-12 balanced flattening, the two projection ranks and the skew block ranks. Enumerated final cost inequalities for up to 20 blocks. Finite-field rank lower bounds do not follow from these numerical checks.
