# Positive classes and the exterior Hermitian pairing on complex tori

Native complex-torus de Rham cohomology, using the existing smooth cup
product and complex Hodge covectors.

* [Definitions](Definitions.lean) gives real pure Hodge classes,
  decomposable strongly positive classes, the strong cone (nonnegative
  finite sums) and the semipositive cone (nonnegative Hermitian form
  on all finite linear combinations of decomposable exterior vectors).
* [Pairing](Pairing.lean) gives the actual iterated holomorphic/
  antiholomorphic insertion pairing. The theorem
  `iterPairContraction_decomposableStrongClass` computes it on any
  decomposable strongly positive class as
  `conj(det(ℓᵢ(xⱼ))) * det(ℓᵢ(yⱼ))` for arbitrary tuples,
  in every nonnegative degree. The cup-step comparison
  `elem11_cup_biWedge` handles independent holomorphic and
  antiholomorphic covector tuples.
* [ConeInclusions](ConeInclusions.lean) proves
  `decomposableStrongClass_isRealHodgeType` and
  `strongPositive_subset_semiPositive` for every degree, on arbitrary
  compact complex tori. The positivity test is on all finite sums of
  exterior vectors, not only decomposable vectors. The strong cone is
  closed under nonnegative real scaling and addition; its multiplication
  by a degree-one strongly positive class and iterated divisor cup
  products remain strongly positive.

See Debarre–Ein–Lazarsfeld–Voisin [arXiv:1003.3183](https://arxiv.org/abs/1003.3183)
§1.2 and Rempel [arXiv:1109.2483v2](https://arxiv.org/abs/1109.2483)
§1–§3. The canonical polarization divisor subalgebra on powers of
polarized tori, its specific separation witnesses, and the Hermite-block
extremal-ray dichotomy remain in the existing Rempel Result.
No identification with a geometric pseudoeffective cone is asserted here.
