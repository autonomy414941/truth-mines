Status: open

# Mixed Tate for K3 surfaces over finite fields

Goal: prove Tate surjectivity for mixed products. [Draft PR 569](https://github.com/tomato414941/truth-mines/pull/569) gives minimum-dimension and projection-degree results.

## Latest checkpoint

The degree-two necessary condition extends to normal ample joint images with nonisolated singularities and simple normal-crossing exceptional divisor. Either one smooth exceptional surface carries the entire orbit of 2n(n-1) two-axis weights (and hence has b2 at least 2n(n-1)+1), or the constructible first higher direct image on the singular curves has H^1 of dimension at least 2n(n-1).

In the H^2 Leray filtration the ambient weak-Lefschetz part has none of these weights. Over a dense open of each singular curve, the second direct image is Tate times a finite permutation action on curve components. Its non-Tate weight-two possibilities therefore come from exceptional surfaces at the remaining points; a single such surface containing any orbit member contains them all by rationality. If that alternative fails, all the weights must occur in the first-cohomology Leray term. On nonproper smooth curve strata with generic local-system rank r_i, normalization genus g_i, puncture count s_i and summed Swan conductor w_i, the Grothendieck–Ogg–Shafarevich estimate gives sum_i [r_i(2g_i+s_i-1)+w_i] at least 2n(n-1). This is 180 in the height-ten case. If all generic exceptional fibers have vanishing H^1, including trees of rational curves, the large-surface alternative remains mandatory even with nonisolated singularities.

Draft PR 569 was updated and the static gate passed. Neither arbitrary singular curves nor the existence of a correspondence have been settled.
