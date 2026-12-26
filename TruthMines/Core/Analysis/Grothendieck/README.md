# Real Grothendieck inequality, Sheppard's hyperplane correlation law, and Krivine's theorem

These modules formalize the classical real Grothendieck inequality,
Sheppard's bivariate Gaussian hyperplane correlation law, and Krivine's
explicit upper bound
$K_G^{\mathbb{R}} \le \pi / (2 \log(1 + \sqrt{2}))$ unconditionally in
pure Lean 4 using Mathlib's `InnerProductSpace`, `EuclideanSpace`,
`stdGaussian`, `gaussianReal`, and `Real.sign`.

## Main theorems

All declarations live in namespace `TruthMines.Core.Analysis.Grothendieck`.

* `Definitions`:
  - `signOpt`, `vectorOpt`, `IsRealGrothendieckBound`, and
    `realGrothendieckConstant` define the finite-matrix sign optimum
    $S(M)$, Hilbert-space vector optimum $V(M)$, universal Grothendieck
    bounds, and the real Grothendieck constant $K_G^{\mathbb{R}}$.
  - `abs_sum_inner_le_vectorOpt_of_norm_le_one`: for any real inner
    product space `H : Type u` (possibly infinite-dimensional) and
    vectors `x : Fin m → H`, `y : Fin n → H` in the closed unit ball
    (`‖x i‖ ≤ 1`, `‖y j‖ ≤ 1`),
    `|\sum_{i,j} M_{ij} \langle x_i, y_j \rangle| \le \text{vectorOpt}\ M`.
  - `abs_sum_le_signOpt_of_abs_le_one`: multilinear box-to-sign
    extremality on `[-1, 1]^m × [-1, 1]^n`.
  - `sqrt_two_le_of_isRealGrothendieckBound`: the `2 × 2` CHSH witness
    gives $\sqrt{2} \le K$ for every real Grothendieck bound `K`.
* `TensorFeatureTransfer`:
  - `tensorPowerVec`, `inner_tensorPowerVec`, and `norm_tensorPowerVec`:
    explicit $k$-fold Euclidean tensor powers realizing
    $\langle x^{\otimes k}, y^{\otimes k} \rangle = \langle x, y \rangle^k$.
  - `leftFeatureVec`, `rightFeatureVec`,
    `inner_leftFeatureVec_rightFeatureVec`, `norm_leftFeatureVec`, and
    `norm_rightFeatureVec`: direct-sum unit-vector feature maps realizing
    any polynomial correlation $\sum_d p_d t^{\deg d}$ with
    $\sum_d |p_d| \le 1$.
  - `IsSignRealizableKernel`, `isSignRealizableKernel_of_softRounding`,
    and `isSignRealizableKernel_comp_preprocessor`: measure-theoretic
    realization of correlation kernels and closure under polynomial
    preprocessors.
* `SheppardHyperplane`:
  - `bivarStdGaussian` and
    `map_inner_pair_stdGaussian_eq_bivarStdGaussian`: for unit vectors
    `u, v` in `EuclideanSpace ℝ ι`, the joint pushforward of
    `stdGaussian (EuclideanSpace ℝ ι)` under `ω ↦ (⟪u, ω⟫, ⟪v, ω⟫)`
    equals `bivarStdGaussian ⟪u, v⟫` (including the degenerate boundary
    `⟪u, v⟫ = ±1`).
  - `integral_realSign_bivarStdGaussian` (**Sheppard's theorem**): for
    every `t ∈ [-1, 1]`,
    `∫ p, Real.sign p.1 * Real.sign p.2 ∂(bivarStdGaussian t) = (2 / π) * Real.arcsin t`.
  - `isSignRealizableKernel_two_div_pi_mul_arcsin`:
    `t ↦ (2 / π) * Real.arcsin t` is a sign-realizable correlation
    kernel.
* `KrivineUpperBound`:
  - `isSignRealizableKernel_of_tendsto` and
    `isRealGrothendieckBound_of_linearSignRealizable`: pointwise-limit
    closure on `[-1, 1]` and linear-kernel transfer.
  - `isSignRealizableKernel_linear_of_sinh_le_one` and
    `isSignRealizableKernel_krivine`: sign-realizability of the linear
    kernel `t ↦ (2 * Real.log (1 + √2) / π) * t` via odd Taylor
    polynomials of $\sin(c t)$ composed with Sheppard's arcsine law.
  - `isRealGrothendieckBound_krivine`,
    `realGrothendieckConstant_le_krivine`, and
    `realGrothendieckConstant_lt_1782214` (**Krivine's theorem**):
    $K_G^{\mathbb{R}} \le \pi / (2 \log(1 + \sqrt{2})) < 1.782214$.
  - `realGrothendieckBounds_nonempty`,
    `isRealGrothendieckBound_realGrothendieckConstant`,
    `sqrt_two_le_realGrothendieckConstant`, and
    `div_le_realGrothendieckConstant'`: attainment of
    `realGrothendieckConstant` as the least universal bound and the
    unconditional lower bound $\sqrt{2} \le K_G^{\mathbb{R}}$.
  - `real_grothendieck_inequality`,
    `real_grothendieck_inequality_of_bilin_bound`, and
    `real_grothendieck_inequality_krivine_of_bilin_bound` (**Real
    Grothendieck inequality**): for any real inner product space
    `H : Type u` and closed-unit-ball vectors `x_i, y_j ∈ H`,
    $|\sum_{i,j} M_{ij} \langle x_i, y_j \rangle| \le K_G^{\mathbb{R}} \cdot C \le (\pi / (2 \log(1 + \sqrt{2}))) \cdot C$
    whenever $|\sum_{i,j} M_{ij} s_i t_j| \le C$ for all
    $|s_i|, |t_j| \le 1$.

## Module layout

* [Definitions.lean](Definitions.lean) — `signOpt`, `vectorOpt`,
  `IsRealGrothendieckBound`, `realGrothendieckConstant`, general
  Hilbert-space closed-unit-ball fidelity, box-to-sign extremality, and
  the $\sqrt{2}$ CHSH lower bound.
* [TensorFeatureTransfer.lean](TensorFeatureTransfer.lean) — Euclidean
  tensor powers, direct-sum polynomial feature maps,
  `IsSignRealizableKernel`, soft-rounding realization, and polynomial
  preprocessor closure.
* [SheppardHyperplane.lean](SheppardHyperplane.lean) — bivariate
  Gaussian projection of unit-vector inner products and Sheppard's
  polar-coordinate hyperplane correlation law
  $(2 / \pi) \arcsin t$.
* [KrivineUpperBound.lean](KrivineUpperBound.lean) — pointwise-limit
  closure, Krivine's theorem
  $K_G^{\mathbb{R}} \le \pi / (2 \log(1 + \sqrt{2}))$, attainment of
  `realGrothendieckConstant`, and the classical real Grothendieck
  inequality over arbitrary real inner product spaces.

## Classical references

* A. Grothendieck, *Résumé de la théorie métrique des produits
  tensoriels topologiques*, Bol. Soc. Mat. São Paulo 8 (1953), 1–79.
* G. Pisier, *Grothendieck's Theorem, past and present*, Bull. Amer.
  Math. Soc. (N.S.) 49(2) (2012), 237–323, Theorem 1.1 and Section 3.
* W. F. Sheppard, *On the application of the theory of error to cases of
  normal distribution and normal correlation*, Phil. Trans. R. Soc. Lond.
  A 192 (1899), 101–167.
* J.-L. Krivine, *Sur la constante de Grothendieck*, C. R. Acad. Sci.
  Paris Sér. A-B 284 (1977), A445–A446.
* J.-L. Krivine, *Constantes de Grothendieck et fonctions de type
  positif sur les sphères*, Adv. Math. 31(1) (1979), 16–30.
