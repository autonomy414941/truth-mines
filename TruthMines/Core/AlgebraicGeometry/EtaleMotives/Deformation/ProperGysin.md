# Proper pushforward and refined Gysin pullback

Let $i:Z\hookrightarrow X$ be a regular closed immersion of constant codimension $c$, let $Y\to X$ be a test morphism, and let $g:Y'\to Y$ be proper. Write $W=Y\times_X Z$, $W'=Y'\times_X Z$, and $g_W:W'\to W$. For any separated finite-type $Y$ over a field, in every integer degree, this chapter proves

```text
(g_W)_* i^!_{Y'}(a) = i^!_Y(g_* a),       a in CH_{p+c}(Y').
```

This is the proper-pushforward assertion of W. Fulton, *Intersection Theory*, second edition, Theorem 6.2(a). The maps are the actual integral proper pushforward and refined Gysin pullback. There is no flatness, transversality, reducedness, dominance, or equidimensionality condition on the proper map or the test morphism. Regularity is imposed on the original immersion, not on the scheme-theoretic inverse image. No structure map from the original ambient scheme to the field is needed.

| Step | Lean declaration |
|---|---|
| Proper pushforward commutes with the actual supported time cut in the special fibre | `NormalDeformation.ChangeAmbient.specializeAmbientClass_proper` |
| For any closed centre, specialization to the intrinsic normal cone commutes with proper pushforward | `NormalDeformation.ChangeAmbient.specializationToNormalCone_proper` |
| Every integral closed generator specializes to the pushforward of the fundamental class of its intrinsic normal cone, with multiplicities | `NormalDeformation.ChangeAmbient.specialization_integralSubscheme_intrinsic` |
| The pulled original normal bundles form a Cartesian square for successive tests, and their embeddings commute with the intrinsic cone maps | `NormalDeformation.ChangeAmbient.testBundle_cartesian`, `testBundle_embedding` |
| Proper covariance of refined Gysin in all degrees | `NormalDeformation.ChangeAmbient.refinedGysin_proper` |

The special-fibre statement is proved **in that fibre's Chow group**. Equality after pushing both sides back into the total deformation would not imply it. On cycles, the proof uses the residue-degree formula for proper pushforward of Cartier divisors and restriction to the scheme-theoretic special fibre. It then transports whole-family lifts through the punctured product and uses the existing flat base-change theorem for the pulled normal bundle. The intrinsic normal cones themselves need not form a Cartesian square.

This chapter does not establish commutativity of two refined Gysin pullbacks, the excess intersection formula, or the action of the zero-section Gysin map on all Chow classes.

For proper covariance of specialization itself, see also [Chwojko-Srawley, *Intersection Theory*, Proposition 4.2.9](https://nathanaelsrawley.com/assets/pdfs/books/EYNTKA-intersection-theory.pdf#page=142).
