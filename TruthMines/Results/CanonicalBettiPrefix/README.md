# Arbitrarily long canonical Betti prefixes do not determine the next term

Target: the second question in Mohsen Asgharzadeh, [On the initial Betti numbers](https://arxiv.org/html/1912.10864v2#S1), Problem 1.1. We address determination from the previous numerical data, not the distinct strict monotonicity question. For every N >= 0, construct two non-Gorenstein finite-dimensional local commutative rational algebras with rational residue field, identical canonical-module Betti numbers in degrees 0 through N, and different degree N+1.

## Mathematical argument

For e >= 2, let A_e = Q ⊕ Q^e with square-zero radical. Its ordinary canonical module is the Q-dual, with action (a phi)(b)=phi(ab). It has e generators (dual to the radical); the kernel of the minimal free cover is a semisimple vector space of dimension e^2-1. The residue field has Betti series 1/(1-et), hence the canonical module has Poincare series

    I_e(t) = e + (e^2-1)t/(1-et) = (e-t)/(1-et).

A finite tensor product over Q of such augmented local algebras is an actual finite-dimensional local algebra with residue Q: its augmentation ideal is the sum of the extended nilpotent augmentation ideals, hence nilpotent. The canonical dual is the tensor product of the ordinary duals (finite-dimensional duality, multiplication action compatible). Tensoring their actual minimal free resolutions over Q and taking the ordinary total complex therefore gives a minimal free resolution of that dual; exactness follows from the field splitting/Kunneth argument. Thus the canonical Betti generating functions multiply.

Fix N. Let

    f(X) = X (X-1)^2 product_(m=1)^N (X-2^m)(2^m X-1).

Write f(X)=sum c_i X^i with integral coefficients. Take E_+ (respectively E_-) to contain c_i positive copies (respectively -c_i negative copies) of 2^i. Because f has factor X and f(1)=f'(1)=0, both lists are nonempty, every factor size is at least 2, their cardinalities agree and the products of their sizes agree. The tensor products indexed by these lists thus have nontrivial canonical Betti number in degree 0 and equal degree-zero values.

For a list E, write I_E for the product of the I_e. Its formal logarithmic derivative is the sum of

    I'_e/I_e = e/(1-et) - e^(-1)/(1-e^(-1)t).

The difference of the degree-(m-1) coefficients for the two lists is f(2^m)-f(2^(-m)). This vanishes for 1<=m<=N. At m=N+1 the difference is nonzero: if g=f/X has degree d=2N+2, its displayed factors give g(1/x)=x^(-d)g(x), so f(1/x)=x^(-d-2)f(x), and f(2^(N+1))>0. If F'=FU and G'=GV with equal nonzero constant terms, coefficient-by-coefficient induction shows equality of F and G through degree N when U and V agree below N. In degree N, the right sides differ by exactly the common constant coefficient times the first nonzero difference of U and V. Since the coefficient of degree N of the derivative is (N+1) times the coefficient of degree N+1 of the series, their next coefficients differ. This uses only formal power series over Q, not analytic logarithms or convergence. The construction answers numerical non-determination at every index, with explicit actual local algebras.

## Prior art, checked 2026-12-27

The exact source is Asgharzadeh, [arXiv:1912.10864v2](https://arxiv.org/html/1912.10864v2#S1), Problem 1.1(ii): can the next canonical Betti number be determined from the initial ones? We refute determination from those numbers **alone**, even within Artinian local rational algebras. Problem 1.1(i), strict increase, is not answered here.

The individual factor computation is classical: Christensen–Striuli–Veliche, [arXiv:0812.4672v2](https://arxiv.org/abs/0812.4672), Example 1.5, supplies the square-zero/minimal-multiplicity series. Amanzadeh, [arXiv:1611.05790](https://arxiv.org/abs/1611.05790), Example 3.9 and Proposition 3.11, already uses the square-zero tensor family and multiplication of the canonical Bass/Poincaré series. Neither those family definitions nor the convolution rule is the novelty. Asgharzadeh Example 2.5 also discusses the single square-zero factors. For example, at N=0 our two factor-size lists [2,8] and [4,4] give the same initial type 16 and next coefficients 150 and 120, respectively.

Lyle [arXiv:2612.28548v1](https://arxiv.org/abs/2612.28548) studies exponential Betti growth; Kimura [arXiv:2610.29309v1](https://arxiv.org/html/2610.29309v1#S5), Question 5.1(4), concerns a strict initial inequality in the non-Gorenstein case, not determination of the numerical sequence. Targeted searches of Problem 1.1, arbitrary matching canonical Betti prefixes and next-term non-determination, repository and recent PR comparisons, and two independent early reviews have not found the reciprocal-moment construction. The mathematical delta is the exact first difference at every prescribed N, in actual local Artinian algebras rather than a formal numerical sequence. This is a scoped comparison, not a claim of an exhaustive search of all mathematical literature.

The theorem `noDetermination : Claim.noDetermination` in `Solution.lean` is proved through the actual native Tor computation. The implementation uses the existing native Tor Betti function and minimal-resolution API from Core/RingTheory/LocalHomological, Mathlib's coextension-of-scalars for the canonical module, and genuine rational tensor products. The external tensor-algebra module
and its natural tensor of linear maps over compatible commutative
algebras are directly reusable from
`TruthMines.Core.Algebra.ExternalTensorModule`. The particular rational
local-algebra resolution and Betti convolution remain in this Result. No strict monotonicity result or determination given additional ring invariants is asserted.
