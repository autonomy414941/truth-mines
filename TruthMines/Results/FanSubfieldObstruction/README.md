# `TruthMines.Results.FanSubfieldObstruction`

Formal Lean 4 proofs of universal subfield-arc left-kernel obstructions, characteristic-3 matching
collapse, the 7-point characteristic-3 coboundary obstruction, the unconditional refutation of
Fan's reduced matching-system rigidity $D_3^{(2)}(9)$ over every characteristic-3 field containing
$\sqrt{-1}$ (including $\mathbb{F}_{3^{2m}}$ for every $m \ge 1$, in particular $\mathbb{F}_9$ and
$\mathbb{F}_{81}$), and complete degree-two Chowdhury height rigidity across the 11-point
$\mathbb{F}_9$-subfield 10-arc projection families (`Glynn10` and `NRC10`) in $\mathrm{PG}(5, 81)$
(one point above Fan's unconditional 10-point rank range at $p = 3, k = 6, e = 2$,
`arXiv:2610.03740v2` §4.4; arbitrary 11-arcs in $\mathrm{PG}(5, 81)$ and the dimension-30 MDS
conjecture over $\mathbb{F}_{81}$ remain open).

## Structure

- `SubfieldArcKernel.lean`:
  - `subfield_arc_chowdhury_kernel` and `subfield_arc_chowdhury_kernel_sq`: for any odd finite
    field $F$ of cardinality $q$, any field homomorphism $\varphi : F \to K$, any $m$-arc $v$ in
    $\mathrm{PG}(r+1, F)$, and any positive even integer $a$ with
    $a(m - r - 1) = (a - 1)q + 1 + e$, the all-nonzero vector
    $y(C) = \bigl(\prod_{u \notin C} \det(v_u, v_C)^{-1}\bigr)^a$ lies in
    `InChowdhuryLeftKernel (φ ∘ v) e y`. At $a = 2, m = q + 2$, this matches Fan's exact exponent
    $e_{\mathrm{Fan}} = q - 2k + 5$.
  - `liesOnNRC_map_iff`: universal field-extension descent of `LiesOnNRC` along any ring
    homomorphism $\varphi : F \to K$ for all $m$-arcs ($k \ge 2, m \ge k + 2$).
- `Char3MatchingCollapse.lean`:
  - `char_3_matching_collapse` and `char_3_matching_zero_of_one`: over any field $K$ of
    characteristic $3$, for every $n \ge 1$, any $(2n+1)$-set $Y$, and any boundary-kernel function
    $f$ on $Y$, every $n$-matching in $Y$ yields the same alternating sum up to $\pm 1$.
  - `fiveSetWeight_coboundary2_eq_zero` and `const_one_in_matching_kernel_and_not_coboundary`:
    exact 7-point characteristic-3 coboundary obstruction separated by the 5-set weight functional
    `fiveSetWeight`.
- `GlynnFanRefutation.lean`:
  - Explicit computable field `F9` ($\mathbb{F}_9$) and embedding `F9.embedF9` into every
    characteristic-3 field with $\sqrt{-1}$, plus `exists_sqrt_neg_one_galoisField_3_2_mul`
    for every `GaloisField 3 (2 * m)` ($m \ge 1$).
  - `glynn_refutes_fan_D32_rigidity` and `glynn_refutes_fan_D32_rigidity_galoisField`: the
    projected Glynn 9-arc $v(t) = (1, t, t^2 + \eta t^6, t^3)$ ($\eta = 1 + i$) in
    $\mathrm{PG}(3, K)$ is a non-NRC 9-arc with an all-nonzero vector simultaneously in
    `InChowdhuryLeftKernel v 2 y` and `InFanKernelD v 2 y`, and with nonzero 5-set weight on
    $U = \{0, 1\}, A = \{2, 3, 4, 5, 6\}$ (witnessing that $f_U$ is not a 2-coboundary).
- `Main.lean`:
  - Root module exposing the headline theorems.

## Reconstruction across projection centers

Fix a parent row $C$ of size five and a disjoint determinant pair $U$. Write
$Y=[11]\setminus U$ and $f_U(Q)=y(Q)\prod_{u\in U}\det(u,Q)$. Each of the
six pairs $P\subseteq Y\setminus C$ is a possible pair of projection centers.
In parent coordinates, its five-set weight is
$w_P(C)=\sum_{T\subseteq C,\,|T|=3} f_U(P\cup T)$. Changing to projected
coordinates multiplies it by a nonzero scalar depending only on the centers.

For every parent kernel vector in characteristic three,
$\sum_{P\subseteq Y\setminus C,\,|P|=2}w_P(C)=f_U(C)$. To see the coefficient,
fix a triple $T\subset C$. The boundary equations make
$\{a,b\}\mapsto f_U(T\cup\{a,b\})$ an edge weighting with zero sum at each
vertex. Deleting the two vertices of $C\setminus T$ leaves edge sum $f_U(C)$.
The ten choices of $T$ contribute $10f_U(C)=f_U(C)$.

The weight $w_P(C)$ equals the sum of $f_U(Q)$ over **all** five-sets in $Y$
containing $P$. These edge weights have zero sum at each vertex. Conversely,
any such graph recovers its own edge weights after summing its six-edge
complements and taking the sums through each pair. Across different $U$,
divide each recovered row by its determinant product. Equality of these
quotients for each $C$ is necessary and sufficient for a common parent
kernel vector. On the projected arc, varying $U$ evaluates a single symmetric
bilinear form for each fixed $P$.

The reconstruction forces a nonzero projected five-set weight for every
nonzero parent vector. An 11-point affine NRC supplies one over every
characteristic-three field with at least 11 elements, including
$\mathbb F_{81}$. The rigidity of the parent arc remains open.

- `FiveSetReconstruction.lean` and `TwoCenterWeights.lean` prove the reconstruction and transport formulas.
- `Nrc11Kernel.lean` and `FiveSetDescent.lean` construct the witness and refute the vanishing proposal. `H4Star6.Statement` and `MdsGF81Dimension30.Statement` record the open targets.
- `TripleMoment.lean`, `PairSynthesis.lean`, and `PairCoordinates.lean` identify the projected bilinear form and prove the two inverse edge formulas and `nonzero_kernel_iff_compatible_pair_data`.

## Lifts of the full Glynn 10-arc

`GlynnLift.lean` proves that the degree-two Chowdhury kernel is exactly the vanishing of three determinant moments per face. Restriction away from a chosen center detects every nonzero kernel vector and gives a fixed unsigned boundary and a mixed equation linear in the height.

`GlynnHeightDirections.lean` excludes every lift whose first nine heights are defined over the order-nine subfield up to coordinate functions and common scaling. The tenth height can take any value in the extension field.

`GlynnPencilCertificate.lean` proves projective height normalization and `glynn_line_exclusion_of_certificate`. A basis spanning identity and two factorizations over the base field exclude the entire nonrational part of a certified line.

`GlynnHeightExclusion.lean` proves `glynn_lift_exclusion : GlynnLiftExclusionStatement`. Every arc lift of the full Glynn 10-arc over the quadratic extension has full row rank in the degree-two Chowdhury matrix. More generally, `glynn_height_line_exclusion` excludes nonrational parameters on every admissible base-field height line in every extension. The proof combines the 210 forbidden forms (`GlynnLineCover`), the symmetry paths (`GlynnOrbitPaths`), and the split-row identities on the 71 representatives (`GlynnRepresentativeCertificates`). The rigidity conjecture for arbitrary 11-arcs is still open.

## Projected kernels at the MDS-relevant lift

`ProjectionVacuity.lean` shows that, at the lift used for MDS, projected levels carry no information for arcs defined over the base field. If `q = 3e + 3`, every arc of size `r + 2e + 3` in `PG(r+1, q)` has a nowhere-zero left kernel of `M^{↑e}` (`ladder_arc_chowdhury_kernel`). Every `(q+1)`-arc with `2r + 1 ≤ q` has one at `e = q - 2r - 1` (`oval_arc_chowdhury_kernel`). Kernel rigidity for `(q+1)`-arcs is therefore equivalent to classifying them as NRCs (`deficient_oval_rigidity_iff_classification`). That classification gives no `(q+2)`-arc in the next dimension, by gluing two projections (`no_long_arc_of_oval_classification`, `no_long_arc_of_deficient_oval_rigidity`). Any descent proof of `H4*(3^{h-1}+3)` through projections reduces to the classical `(q+1)`-arc classification, so a useful kernel argument has to work at the parent level.

## Lifts of the full rational normal quartic 10-arc

`NrcFullHeightRigidity.lean` proves `full_normal_height_rigidity : FullNormalHeightRigidity.Statement`
and `full_normal_h4 : FullNormalH4.Statement`: in the 11-point `GF(9)`-subfield projection
family in `PG(5, 81)` over the 10-point `GF(9)`-rational normal quartic (one point above Fan's
unconditional 10-point rank range at `p = 3, k = 6, e = 2`, `arXiv:2610.03740v2` §4.4), an
11-arc has a nontrivial degree-two Chowdhury left kernel if and only if it lies on a
degree-five normal rational curve (`72` reciprocal pole classes out of `1,554,192` admissible
projective height classes across `21,586` admissible `GF(9)`-lines). The proof combines
`NrcGaloisQuadratic.lean`, `NrcChartReduction.lean`, `NrcLineCover.lean`, `NrcOrbitPaths.lean`,
`NrcRationalApolar.lean`, and `[V₀ | W]` width-`≤ 4` block-Bezout + quadratic-syzygy `{1, 2, 3}`
second-boundary certificates across all `42` nonsingular `PGL(2, 9)` orbits
(`NrcBlockRigidity.lean`, `NrcRepresentativeRigidity.lean`).

This classification settles `H4*(6)` for the `GF(9)`-subfield 10-arc projection families
(`Glynn10` and `NRC10`). Arbitrary 11-arcs in `PG(5, 81)` (`ElevenArcChowdhuryRigidityGF81`)
and the dimension-30 MDS conjecture over `GF(81)` (`MdsConjectureGF81DimensionThirty`) remain open.

`Statement.lean` extracts the shared `F9`, `glynn10`/`glynnLift`, `NrcSecant.normalLift`, and
`NrcSecant.ReciprocalClass` definitions together with the three settled claims:
`Claim.fanSystemD32NineArcRigidity_refuted`, `Claim.glynnTenArcLiftKernelExclusionGF81`, and
`Claim.rationalNormalQuarticLiftRigidityGF81` (bridging directly to
`TruthMines.Core.LinearAlgebra.ArcMatrix`). `Solution.lean` proves all three claims 1-to-1.
`Questions.lean` retains the remaining open parent targets `ElevenArcChowdhuryRigidityGF81`
and `MdsConjectureGF81DimensionThirty`.

## Verification

```sh
lake build TruthMines.Results.FanSubfieldObstruction.Solution TruthMines.Results.FanSubfieldObstruction.Questions
python3 -E -B tools/verify_lean.py --compiled --require-compiled $(find TruthMines/Results/FanSubfieldObstruction -name '*.lean' | sort)
```
