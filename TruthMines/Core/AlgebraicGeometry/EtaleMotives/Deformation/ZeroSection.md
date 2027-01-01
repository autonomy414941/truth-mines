# Zero-section normalization for refined Gysin

Let `B` be a separated finite-type scheme over a field, `E` a locally free
sheaf of constant rank `r`, and `V`E` = Spec Sym E`
with projection `p` and zero section `z`. This is the quotient convention
for total spaces. The two a priori different maps on integral Chow groups are:

1. The refined pullback for the actual regular closed immersion `z`, using
   deformation to its normal cone and the scheme-theoretic inverse image.
2. The inverse of the isomorphism `π* : CHⱼ`B` → CHⱼ₊ᵣ(V`E`)`.

Fulton, *Intersection Theory*, second edition, **Example 6.2.3**, compares the
first construction with **Definition 3.3**. In the implementation the
scheme-theoretic inverse image of the identity test is identified with `B`
by restricting `p`, not by treating isomorphic schemes as equal.
The main declaration is `ZeroSection.gysin_eq_inverse_homotopy`.

The proof works on every integral closed subscheme `W ⊆ B`.
The bundle over `W` is an actual Cartesian base change; no flatness of
`W → B` is required. The zero section is regular, independently of
zero divisors in the affine base. Over the integral centre the closed
embedding of its normal cone into the target bundle is an isomorphism:
both are rank `r` bundles, integral of the same dimension. Refined Gysin
therefore sends the fundamental class of `V(E|W)` to that of `W`.
Proper covariance and flat base change transport this result to `B`.
These cycles generate the entire Chow group. No smoothness of `B`,
perfectness of the field or positivity of the rank is imposed.

In this convention `V(E)` represents linear functionals on `E`: its bundle of sections is the dual of `E`. The normalization has no sign. After first pushing along the zero section, the resulting operator is `(−1)^r` times the top Chern action of `E`.

The stronger `toBaseGysin_eq_inverse_homotopy` applies to any map between rank-`r` bundle total spaces whose scheme-theoretic inverse image of zero is the zero section. For an actual base change the ideal equality is automatic: `baseChange_gysin_eq_inverse` includes nonflat maps, with no extra Noetherian hypothesis on the test base beyond its finite type over the field.
