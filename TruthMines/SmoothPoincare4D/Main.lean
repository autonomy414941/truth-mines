/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import TruthMines.SmoothPoincare4D.MarkedExteriorTopology
import TruthMines.SmoothPoincare4D.FrickeMatchingRigidity
import TruthMines.SmoothPoincare4D.SurgerySkeinObstruction
import TruthMines.SmoothPoincare4D.GlobalMatchingElimination
import TruthMines.SmoothPoincare4D.DottedCobordismSweeps
import TruthMines.SmoothPoincare4D.WidthZeroAndExactTriangle
import TruthMines.SmoothPoincare4D.FirstJetAndHorizontalKernel
import TruthMines.SmoothPoincare4D.ParameterIntegralityAndDiskIntegration
import TruthMines.SmoothPoincare4D.SatelliteOrbitsAndRayReduction
import TruthMines.SmoothPoincare4D.AnnularChargeAndPlanarCobordisms
import TruthMines.SmoothPoincare4D.DeformedKhovanovCubeAndReidemeister
import TruthMines.SmoothPoincare4D.Reidemeister3AndPantsCurrents
import TruthMines.SmoothPoincare4D.HandleSlideAndGlobalSewing
import TruthMines.SmoothPoincare4D.OuterTangleGluingAndModularLowerBound
import TruthMines.SmoothPoincare4D.PlanarGraphCubeAndDVRUniversalCoefficients
import TruthMines.SmoothPoincare4D.OuterR3WeldingAndIntegralDerivationSeamBridge
import TruthMines.SmoothPoincare4D.GlobalSeamHandlebodyAndMultiOuterWelding
import TruthMines.SmoothPoincare4D.SmoothDiffeomorphismAndLasagnaFunctoriality
import TruthMines.SmoothPoincare4D.CylinderDehnTransportAndSubcubeSaddleGluing
import TruthMines.SmoothPoincare4D.TorusNeckCuttingAndPlanarDiagramCompiler
import TruthMines.SmoothPoincare4D.DiagramConeAndGaussianElimination
import TruthMines.SmoothPoincare4D.DiagramSubdivisionAndReidemeister1
import TruthMines.SmoothPoincare4D.DiagramReidemeister2AndTwoStepCone
import TruthMines.SmoothPoincare4D.DiagramReidemeisterInvariance
import TruthMines.SmoothPoincare4D.KirbyHandlebodyEvaluationBridge
import TruthMines.SmoothPoincare4D.TorusFillingAndDirectEvaluationAudit
import TruthMines.SmoothPoincare4D.ZGradedCochainShift
import TruthMines.SmoothPoincare4D.WritheNormalizedZGradedKhovanov
import TruthMines.SmoothPoincare4D.DisjointUnionCubeKoszul
import TruthMines.SmoothPoincare4D.DisjointUnionKunnethChainMap
import TruthMines.SmoothPoincare4D.DisjointUnionKunnethCohomology
import TruthMines.SmoothPoincare4D.HopfDegreeOneAndBandSlideReduction
import TruthMines.SmoothPoincare4D.BeltDiskQuotientAndKirbySlideInvariance
import TruthMines.SmoothPoincare4D.GeometricStrandOrientationAndLinking
import TruthMines.SmoothPoincare4D.WhiteheadLinkZeroLinkingSharpness
import TruthMines.SmoothPoincare4D.InfiniteLasagnaSubfunctorAndKirbyRealization
import TruthMines.SmoothPoincare4D.ZGradedDisjointUnionKunneth
import TruthMines.SmoothPoincare4D.GeometricStrandReidemeisterLift
import TruthMines.SmoothPoincare4D.GeometricStrandReidemeister3Lift
import TruthMines.SmoothPoincare4D.ConcreteCoupledKirbySmoothModel
import TruthMines.SmoothPoincare4D.HopfDegreeTwoAndContractibleKirbyBridge
import TruthMines.SmoothPoincare4D.BijectiveStrandAndSaddleParity
import TruthMines.SmoothPoincare4D.BandSumSaddleCobordismChainMap
import TruthMines.SmoothPoincare4D.ParallelCopyCableAndThreeToTwoSlide
import TruthMines.SmoothPoincare4D.TwoCableCohomologyAndBeltEvalInjection
import TruthMines.SmoothPoincare4D.GeometricBeltDiscriminantAndSurvival
import TruthMines.SmoothPoincare4D.DottedOneHandleWordAndCellularBoundary
import TruthMines.SmoothPoincare4D.MazurWindingThreePlanarDiagram
import TruthMines.SmoothPoincare4D.MazurThreeCircleDiscriminantAndTorsion
import TruthMines.SmoothPoincare4D.ManolescuNeithalathPsiMapsAndLeeCollapse
import TruthMines.SmoothPoincare4D.OrderedPiercingWordAndBoundaryWirtinger
import TruthMines.SmoothPoincare4D.WritheZeroEvaluationAndLassoBridge
import TruthMines.SmoothPoincare4D.MazurSeifertVertexUniversalSplitR2
import TruthMines.SmoothPoincare4D.MazurCorkClassAndRankStratification
import TruthMines.SmoothPoincare4D.BasepointDotActionAndNegativeCrossingFlip
import TruthMines.SmoothPoincare4D.UndeformedDotQuotientMazurVsHopfSeparation

/-!
# Top-Level Synthesis and Open Target Specification for the 4D Smooth Poincaré Conjecture Campaign

Records the machine-checked algebraic, combinatorial, and conditional-invariant theorems of
`TruthMines.SmoothPoincare4D` (Pillars I–XXVI) together with the flagship open target specification
(`SmoothPoincareConjecture4DQuestion`) bound directly to Mathlib's
`ContinuousMap.HomotopyEquiv.NonemptyDiffeomorphSphere M 4`.

Scope separation between Lean-verified statements and remaining geometric bridges:
* `MarkedExteriorMeridianBasisAndWitness` (settled, Pillar I): non-abelian `S₃` permutation witness
  inside `Equiv.Perm (Fin 4)` for `CapBundleRelations` (`p * q ≠ q * p`), the explicit rank-`4`
  free-group automorphism `polygonMeridianAuto`, unimodularity (`det = ±1`) of the `12 × 12`
  handle-bar homology matrix, and universal ring-coefficient Mayer–Vietoris trivialization
  `fullMayerVietoris_trivial_over_any_ring` (`MarkedExteriorTopology.lean`). Note that the
  Seifert–van Kampen and topological Mayer–Vietoris identifications with smooth `C^∞` 4-manifolds
  remain external geometric bridges not yet formalized in Lean.
* `MarkoffCubicAffineRigidity` (settled, Pillar II): Vieta degree-descent and transcendence-matroid
  `𝔸¹`-rigidity theorem on Markoff-type affine cubic surfaces
  `x² + y² + z² + x y z = A x + B y + C₀ z + D` (`FrickeMatchingRigidity.lean`, Ren Lemma 8.5).
* `SkeinLasagnaObstructionConsequences` (settled, Pillar III): conditional consequences for any
  abstract `SkeinLasagnaSystem` satisfying diffeomorphism invariance, `dim(B⁴) = 1`, and bigraded
  Künneth supermultiplicativity (`m X # N ≇ B⁴`, infinitely many pairwise non-diffeomorphic powers
  with no extra multiplicativity assumption, and exclusion of positive-dimension ball-complement
  splittings) (`SurgerySkeinObstruction.lean`). Bridging a smooth embedding `X^\circ ↪ S⁴` to a
  positive-dimension complement splitting in `SkeinLasagnaSystem` remains part of the unformalized
  geometric/functorial layer.
* `YamabeManuscriptLeanGapAudit` (settled, Pillar III): real-inequality model proving that the
  existential bound `-8√2 π ≤ Y ≤ -c` (`c > 0`) admits counterexamples `Y ≠ -8√2 π`, whereas
  combining `-8√2 π ≤ Y` with `Y ≤ -8√2 π` uniquely determines `Y = -8√2 π < 0`.
* `GlobalThreeBarPinAndDegenerateRulingAudit` (settled, Pillar IV): sharpness audit exhibiting
  explicit non-constant `𝔸¹`-rulings on Bar `03` at `t₀ ∈ {0, 4}`, on Bar `12` at rank-`2`
  degenerate leg `P_a = 0`, and non-reduced nilpotency `cGen² = 0` at `t = 0`, paired with the
  rank-`64` free global three-bar matching algebra and universal maximal-ideal residue pin theorem
  keeping all four polygon traces `(t₀, t₁, t₂, t₃)` jointly algebraically independent and all leg,
  pants, and bar discriminants nonzero (`GlobalMatchingElimination.lean`, Ren Lemma 4.2 & Def. 4.3).
* `UniversalSweepFrickeAndGlobalLaurentPoleElimination` (settled, Pillar V): algebraic derivation
  of cyclic trace invariance `T(u v) = T(v u)` from `six_term` at `u = 1`, matrix-free universal
  derivation of determinant multiplicativity `d(a b) = d(a) d(b)` and `PGL₂` Fricke Eq. (9),
  monic total-residue principal-part uniqueness, and end-to-end unrescaled `K⟦ℤ⟧` valued-Laurent
  holomorphicity (`DottedCobordismSweeps.lean`). Matching actual geometric sweep constant terms on
  `X` to the generic algebraic pin remains part of the geometric functorial layer.
* `HomologyWidthZeroAndSeamSplittingAudit` (settled, Pillar VI): universal Mayer–Vietoris homology
  trivialization over any commutative ring, width-zero cofiber vanishing and non-commutative
  nilpotence transfer, `8`-seam / `11`-slot sign involution `ς² = 1` and nilpotent-commutator
  centrality `L_u = R_u`, arbitrary-rank linear independence of core-torus polynomial powers, and
  filling-ball bidegree / `δ`-grading audit (`MarkedExteriorTopology.lean`,
  `WidthZeroAndExactTriangle.lean`).
* `FirstJetHandleAndHorizontalProfileAudit` (settled, Pillar VII): iterated jet-trace derivation
  `(∂^[n])(t₀) = n! · t_n`, cuff torus-weight norm polynomials `cuffWeightNorm a` (`natDegree = a`,
  leading coefficient `-1` in every characteristic, and simultaneous non-vanishing across all four
  polygon traces and all `a ≥ 1` on `GlobalThreeBarChart` maximal-ideal pins), non-commutative
  `SL₂(ℤ)` band-shear odd-sector decomposition, complete first-jet horizontal pole removal
  `y = s^m • y₀` (`∂ y₀ = 0`), and `2^m`-dimensional cable sign-profile horizontal kernel splitting
  `((Fin m → Bool) → k) ≃ₗ[k] ker ∂` (`FirstJetAndHorizontalKernel.lean`). Instantiating the
  localized skein modules `S^* → S^#` and `W(K(p₁), K(p₂))` on smooth link cobordisms remains part
  of the unformalized geometric/categorical layer.
* `MatchRingIntegralityConstantsAndPrismFiltrationAudit` (settled, Pillar VIII): knot-bar
  commutator conic parameterizations (`X-param.tex` §3.3), exact non-square domain criterion for
  quadratic double covers `QuadExt R 0 F` together with unconditional characteristic-zero domain &
  geometric non-squareness on the concrete Bar-`45` fiber `knotBar45_charZero_cover_domain_and_nonsquare`,
  rational-function quotient-derivative constants, exact first-jet derivation constants `ker(D̃) = k`
  and concrete polynomial-base `2^m` horizontal kernel isomorphism
  `mvPolynomial_scaledQuadCover_horizontalKernelSignEquiv` (modeling `∂ : A_{0,0} → A_{0,2}` via
  `profileCoordMap`, paired with a reducible-cover counterexample when `F = r₀²`), all-order block
  lower-triangular jet Jacobian surjectivity, and simplicial prism word-insertion injectivity wired
  directly into skeletal filtration horizontal elimination via
  `prism_graded_filtration_horizontal_in_vacuum`
  (`ParameterIntegralityAndDiskIntegration.lean`).
* `SatelliteBraidAxisOrbitsDoubleTwistAndRayReductionAudit` (settled, Pillar IX): satellite
  companion active braid-axis root-of-unity trace disjointness `((↑z : K) + ↑(z⁻¹))² ≠ 4`
  (`X-param.tex` §3.1 Lemma `lem:active-marker`), universal `2 × 2` `SL₂` double-twist matrix word,
  trace, Chebyshev `S_n` relator, and `(c, h)`-plane Zariski density theorem
  (`X-param.tex` §3.2 Eqs. `(eq:param-word)`–`(eq:param-cheb)`), genuine field-extension tower &
  compositum `ℓ`-adic Galois orbit divisibility `ℓ^i ∣ Module.finrank K L`
  (`X-param.tex` §3.4 Prop. `prop:prime-selection`), multiquadratic `{±1}` Galois character linear
  independence for narrow Heegaard pants markings (`X-param.tex` §3.5 Prop. `prop:narrow-marking`),
  and separated-ray `k[r]` (`|r| = (-2, 2)`) special-fiber `δ ≥ j` relative-bound lifting
  (`X-positive.tex` §10.2 Lemma `lem:positive-ray`) (`SatelliteOrbitsAndRayReduction.lean`).
* `AnnularChargeVerticalCleavingAndPlanarCobordismAudit` (settled, Pillar X): annular digon
  symmetric braiding `(1 - S M)² = 1` and non-commutative cable single-fiber vacuum-quotient
  collapse (`X-weight.tex` §4 & Lemma `lem:seam-verticals`), planar cut-complex `δ`-bound and
  cyclic collar smoothing width drop (`X-planar.tex` §5.2), unconditional `ℚ`-saturation
  classification of polygon match-offset torsion `(B_{YM})_tors ≅ (ℤ/2)²` and `m`-recipient charge
  torsion order `32^m` (`X-charge.tex` Prop. `ch:torsion`), vertical cleaving unipotent-belt
  `9 × 9` adjoint Gram determinant vanishing (`X-charge.tex` §6.1 & `X-vertical.tex` §7.3), and
  deformed `(h, t)` Bar-Natan planar Frobenius / Reidemeister-I curl calculus together with the
  concrete bivariate Bar-`45` first-jet horizontal-kernel instantiation
  `concreteBar45LasagnaSystem` of `SkeinLasagnaSystem` (`AnnularChargeAndPlanarCobordisms.lean`).
* `DeformedKhovanovCubeReidemeisterAndCableGluingAudit` (settled, Pillar XI): all four 2D
  deformed `(h, t)` Frobenius cube-face movie moves, arbitrary `n`-crossing Koszul-signed
  hypercube `d² = 0` (`cubeDifferential_sq_zero`), explicit division-free right/left Reidemeister I
  and 2-crossing Reidemeister II chain-homotopy equivalences, glued two-curl Künneth cocycle
  isomorphism, and reducible-fiber cable profile horizontality
  (`DeformedKhovanovCubeAndReidemeister.lean`).
* `Reidemeister3PantsCurrentsAndChargeCableGramAudit` (settled, Pillar XII): explicit division-free
  3-crossing deformed `(h, t)` Reidemeister III chain-homotopy equivalence (`σ₁ σ₂ σ₁ ≃_h σ₂ σ₁ σ₂`,
  inducing `H⁰..H³` `R`-linear isomorphisms over every commutative ring `R`), pair-of-pants
  exceptional `(p, n) = (1, 2)` `𝔰𝔩₂[u]` current-algebra primitive & graded cokernel
  leading-derivative injectivity (`X-positive.tex` §10.5 Lemmas `lem:positive-current` &
  `lem:positive-pants`), genuine relation-quotient conserved charge torsion exponent `2`
  (`2 • γ = 0` on `ConservedChargeTorsionSubgroup ≤ B_Σ ⊕ B_{YM}`, ruling out `ℤ/4`, with
  `((Fin 3 → ZMod 2) × (ZMod 2 × ZMod 2)) ≃+ ConservedChargeTorsionSubgroup`), un-decomposed
  two-recipient glued cable connection `∇`-intertwining onto `Bar45HorizontalKernel k 2`, and
  concrete `9 × 9` `SL₂(ℤ)` non-vanishing adjoint Gram exclusion of unipotent compression belts
  (`Reidemeister3AndPantsCurrents.lean`).
* `HandleSlideTwoHandleConeAndGlobalSewingAudit` (settled, Pillar XIII): division-free 3-term &
  4-term cobordism chain-homotopy functoriality (`ChainHomotopy3.H0Map_eq`,
  `mappingCone_chainHomotopyEquiv_of_homotopic`, `mappingCone_chainHomotopyEquiv_of_targetEquiv`,
  `mappingCone_chainHomotopyEquiv_of_sourceEquiv`) and deformed `(h, t)` 4D 2-handle band-slide /
  framing-curl mapping-cone chain-homotopy equivalences (`handleSlide_twoHandleCone_chainHomotopyEquiv`,
  inducing `H⁰..H³` `R`-linear isomorphisms over every commutative ring `R`), seam sign-sector
  equivalence `F' ≃ₗ[F'] F₁^χ` (`X-close.tex` §11.1 `sew:signs`, paired with char-`2` nilpotent
  collapse), normalized sewing bar length-`0` `H⁰` injection (`X-close.tex` §11.2 `sew:inj`),
  characteristic-zero derivation transcendence & parallel cap-torus linear independence
  (`D t ≠ 0 ⟹ Transcendental k t` & `LinearIndependent k c`, `X-close.tex` §11.2 `X:detection`,
  paired with char-`2` inseparable failure), all-plus sector filtered horizontal isolation &
  multi-recipient joint tangent-tuple vs. summed scalar translation audit (`X-close.tex` §§12.2–12.3
  `sew:finish`, `sew:product`), and DVR good-reduction integral sign-profile mod-`π` linear
  independence vs. bad-reduction nilpotent collapse (`X-close.tex` §13 `cor:modular-integral`,
  `HandleSlideAndGlobalSewing.lean`).
* `OuterTangleGluingAndModularLowerBoundAudit` (settled, Pillar XIV): boundary-arc
  `QuadExt R h t`-equivariance & 4-term outer-tangle Koszul welding homotopy transfer, 4D 1- and
  2-handle uncurled/curled birth-death cancellation, independently constructed non-strict all-degree
  Reidemeister-II and Reidemeister-III 2-handle band-slide homotopy squares & mapping-cone
  equivalences, genuine cochain short-exact-sequence snake connecting homomorphism
  `cochainSESConnectingHom` separating `H⁻¹(L) = 0 ⟹ δ = 0` from `ker(ι_*) = im(δ)` (`δ = 0 ⟺ ι_*`
  injective) and proving injectivity of the explicit iterated filtration inclusion
  `iteratedFiltrationLinearMap`, `(K, dM)`-equivariant current-module comparison pullback
  `graded_current_comparison_pulls_back_hdiv_and_cokernel_equiv` instantiated on
  `HigherPantsCurrentModule`, generator-identification mixed-projector collapse sharpness
  `identified_cable_generators_mixed_projectors_vanish`, and end-to-end `8`-seam `allPlus` +
  un-decomposed `m`-recipient glued Bar-`45` cable + DVR `k[π]_{(π)}` good-reduction `2^m`
  cohomology dimension lower bound (`OuterTangleGluingAndModularLowerBound.lean`).
* `PlanarGraphCubeAndDVRUniversalCoefficientsAudit` (settled, Pillar XV): arbitrary-circle
  deformed `(h, t)` Frobenius state space `MultiCircleState R I` with all ten 2D orientable planar
  saddle-square movie identities and unconditional `n`-crossing `PlanarSmoothingCube` hypercube
  `d² = 0` (`planarSmoothingCube_differential_sq_zero`, instantiated on the `4`-crossing
  `16`-vertex `4`-circle two-component Hopf link cube `concreteFourCrossingPlanarCube_d_sq_zero`),
  cochain-level DVR mod-`π` reduction `DVRModPiCochainReduction` & Bockstein exactness
  (`dvrModPiH2QuotMap_injective`, `dvrModPi_range_eq_ker_bockstein`, plus free `H³[π] ≠ 0`
  surjectivity sharpness and `C³ = V/(π)` cochain-torsion injectivity sharpness over
  `DVRPolyAtZero k`), integral-cocycle Bar-`45` `2^m` lower bound eliminating abstract `j₀`
  (`integral_cocycles_dvr_modPi_bar45_sewed_2pow_lower_bound`,
  `concrete_dvr_integral_cocycles_bar45_sewed_2pow_lower_bound`), and three-puncture `(0, 1, ∞)`
  two-cuff pair-of-pants Taylor current representation `TwoCuffPantsCurrentModule` discharging
  `hdiv` and graded-cokernel leading-derivative injectivity for every residue-balanced split
  `w₀ + w₁ = 1` (`twoCuffPants_residueBalanced_discharges_hdiv_and_cokernel_equiv`, contrasted with
  anti-diagonal cancellation `twoCuffPants_antidiagonal_weights_annihilated_by_fusion`,
  `PlanarGraphCubeAndDVRUniversalCoefficients.lean`).
* `OuterR3WeldingAndIntegralDerivationSeamBridgeAudit` (settled, Pillar XVI): full all-degree
  two-arc `(a, b)`-biequivariance of 3-crossing `reidemeister3_chainHomotopyEquiv` across all
  differentials, chain maps, and homotopies (`reidemeister3_allDegree_twoArc_biequivariant`),
  5-term Koszul outer-tangle R3 welding (`weldedOuterTangle_reidemeister3_chainHomotopyEquiv5`),
  spectator-circle `MultiCircleState` saddle intertwining and arbitrary-spectator Reidemeister
  I/II/III equivalences (`multiCircle_spectator_reidemeister123_equivalences`), derivation of
  `Function.Injective dC` from translation injectivity on `ker Φ` paired with the zero-translation
  direct-summand counterexample (`current_comparison_zero_translation_summand_breaks_dC_and_cokernel_injectivity`),
  division-free cleared quadratic-cover derivation & exact mod-`π` Gauss–Manin connection
  intertwining (`clearedBar45Derivation_ker_eq_constants`, `multiRecipientCableDifferential_map_comm`),
  and explicit `8`-seam volume operators on `MultiRecipientCable` (`cableSeamVolumeOp`) with
  joint `allPlusHorizontalSubmodule` (`dim_k = 2^m` vs. unpaired flip `= ⊥`) and concrete
  `DVRPolyAtZero k` realization with nonzero integral derivation `dA_V`, nontrivial `2 + π` units,
  vanishing Bockstein, and nontrivial 2-step filtration (`OuterR3WeldingAndIntegralDerivationSeamBridge.lean`).
* `GlobalSeamHandlebodyAndMultiOuterWeldingAudit` (settled, Pillar XVII): `22`-half-slot /
  `4`-polygon handlebody decomposition, unique `(+1, -1, -1, -1)` bar fiber-sign forcing,
  cap-only `H₁(G_Y; ℤ/2ℤ) ≅ (ℤ/2ℤ)^4` odd-cycle seam-sign flip vs. `Bar 67` rigidity, exterior
  handlebody `ς = χ(-1)³` calibration dichotomy, arbitrary `r`-crossing iterated outer-tangle
  Koszul welding, `ValidPlanarSaddleEdge` outer R3 saddle welding, and non-split cochain-SES
  Gauss–Manin DVR `2^m` sewing (`GlobalSeamHandlebodyAndMultiOuterWelding.lean`).
* `SmoothDiffeomorphismAndLasagnaFunctorialityAudit` (settled, Pillar XVIII): orientation-reversing
  `C^∞` reflection `standardSphere4MirrorDiffeomorph` (`det = -1`) on `StandardSphere 4`,
  single-orientation exotic 4-sphere separation vs. chiral unoriented sharpness, genuine `C^∞`
  `SmoothLasagnaFunctorPackage` (`Diffeomorph` functoriality), homotopy-invariance barrier, and
  movie-move / Kirby writhe-framing renormalization (`SmoothDiffeomorphismAndLasagnaFunctoriality.lean`).
* `CylinderDehnTransportAndSubcubeSaddleGluingAudit` (settled, Pillar XIX): `SL₂(ℤ)` Dehn-twist
  factorization `matchMatrix k (-1) = (-I₂) * matchMatrix k 1`, CMW disorientation + parallel-sheet
  swap `-I₂` eigenvalue dichotomy (`+1` on `oppositeParallelPairClass` vs. `-1` on
  `coOrientedParallelPairClass`), unconditional cellular relative `1`-cochain lift exactness on
  `(O, Y)` and `(Z, Y)`, zero-auxiliary-summand `IntrinsicSeamCable` DVR `2^m` theorem, and
  `2^r`-vertex circle-reindexing outer saddle hypercube R3 / handle-slide equivalences
  (`CylinderDehnTransportAndSubcubeSaddleGluing.lean`).
* `TorusNeckCuttingAndPlanarDiagramCompilerAudit` (settled, Pillar XX): homological null-bordism
  in `T² × [0, 1]` / incompressible collars & oriented annulus neck-cutting selecting
  `oppositeParallelPairClass` (`+1` half-turn sector, torus closure `2`), separation of `H⁰(Y)`
  connecting homomorphisms (`= 0` on connected `Y`) from `C⁰(Y)` cochain extension
  (`bar12SignFlipSeamCochain ∉ ker d_Y⁰`), volume-operator-driven `8`-seam differential
  `geometricSeamGaussManinComplex4` (eliminating `χ_even : Bool` while keeping `orientMode : Bool`
  explicit) wired end-to-end to geometric torus neck-cutting and `SmoothLasagnaFunctorPackage`
  (`smoothLasagna_remaining_geometric_hypotheses_audit` isolating `hEvalInj` and smooth boundary
  connected sum `♮`), positional `Fin.last` mixed-face counterexample resolved by crossing-tagged
  `OuterTaggedCircles` + `NatChainIso`, and general `n`-crossing all-`A` ribbon-graph /
  checkerboard planar link diagram-to-hypercube compiler `CheckerboardLinkDiagram.toSymmetricCube`
  verified on Hopf, trefoil, and `(2, 4)`-torus links (`TorusNeckCuttingAndPlanarDiagramCompiler.lean`).
* `DiagramReidemeisterAndKirbyEvaluationAudit` & `WritheNormalizedAndIncompressibleFillingAudit`
  (settled, Pillar XXI): general-`n` compiled planar diagram Reidemeister I, II, III chain-homotopy
  equivalences (`DiagramConeAndGaussianElimination.lean`, `DiagramSubdivisionAndReidemeister1.lean`,
  `DiagramReidemeister2AndTwoStepCone.lean`, `DiagramReidemeisterInvariance.lean`), disjoint-union
  `H⁰` Künneth injectivity, Hopf `oppositeParallelPairClass` cocycle vs. raw-`H⁰` Kirby slide
  non-invariance (`2 ≠ 4`), `12 × 12` unimodular marked-exterior Gram presentation (`det = 1`),
  two-factor Kirby-to-smooth-4-manifold bridge (`KirbyHandlebodyEvaluationBridge.lean`),
  compressible `D² × S¹` / `B⁴` co-oriented meridian filling counterexample vs. incompressible
  `T² × [0, 1]` bar-cylinder forcing, direct two-class `LinearIndependent k ![ev c_plus, ev c_minus]`
  evaluation (`TorusFillingAndDirectEvaluationAudit.lean`), and crossing-sign `(n₊, n₋)`
  writhe-normalized `ℤ`-graded Khovanov invariance `H^i_ℤ ≃ₗ[R] H^i_ℤ` (`∀ i ∈ ℤ`) across all
  four oriented Reidemeister moves (`ZGradedCochainShift.lean`,
  `WritheNormalizedZGradedKhovanov.lean`).
* `BeltDiskKunnethAndUnboundedKirbyAudit` (settled, Pillar XXII): all-degree Koszul-signed
  disjoint-union cochain Leibniz derivation `d(x ⊔ y) = (dx ⊔ y) + (-1)^p (x ⊔ dy)` and
  cohomology Künneth product `H^p(D₁) ⊗_R H^q(D₂) →ₗ[R] H^{p+q}(D₁ ⊔ D₂)`
  (`DisjointUnionCubeKoszul.lean`, `DisjointUnionKunnethChainMap.lean`,
  `DisjointUnionKunnethCohomology.lean`), 2-handle belt-disk / band-saddle mapping-cone resolution
  of the `2 ≠ 4` Hopf-to-2-unlink Kirby slide discrepancy (`finrank H⁰(Cone_belt) = 2 = finrank H⁰(Hopf)`)
  (`HopfDegreeOneAndBandSlideReduction.lean`, `BeltDiskQuotientAndKirbySlideInvariance.lean`),
  geometric half-edge strand orientations (`vertexMatch_involutive`, `StrandOrientation.derivedIsPositive`)
  forcing automatic R1±/R2/Hopf/trefoil sign laws (`GeometricStrandOrientationAndLinking.lean`),
  `5`-crossing Whitehead link `lk = 0` (`2` components) separation from `twoUnlinkDiagram` at `ZH (-2)`
  (`WhiteheadLinkZeroLinkingSharpness.lean`), and unbounded/infinite-dimensional `Polynomial k`-tower
  lasagna functors (`UnboundedSmoothLasagnaFunctorPackage`, `FiniteHorizontalSubfunctor`) coupled to
  `Kirby4DHandlebodyDiagram` via `CoupledKirbySmoothRealizationBridge`
  (`InfiniteLasagnaSubfunctorAndKirbyRealization.lean`).
* `GeometricReidemeisterAndContractibleKirbyAudit` (settled, Pillar XXIII): writhe-normalized
  `ℤ`-graded all-degree disjoint-union Künneth product, bottom-degree field injectivity, and
  `finrank` supermultiplicativity (`ZGradedDisjointUnionKunneth.lean`); purely geometric
  `StrandOrientation` bijections and `0`-shift `ℤ`-graded Reidemeister I±, II, III equivalences
  including mixed-orientation R3 crossing-sign permutations with zero manual `Bool` vectors
  (`GeometricStrandReidemeisterLift.lean`, `GeometricStrandReidemeister3Lift.lean`); concrete `C^∞`
  monoidal handlebody realization (`monoidalMultiComponentSmooth4Family`, resolving `emptyKirbyB4`
  idempotency vs. `multiComponentSmooth4Family`) paired with `multiBallManifold4D` non-homotopy-sphere
  sharpness (`ConcreteCoupledKirbySmoothModel.lean`); and universal `H²(hopfLinkDiagram) ≃ₗ[R] R²`
  (`finrank_k = 2`), `r = 1` belt-cone `H²` sharpness (`0 ≠ R²`), `ℂℙ²` pure-`2`-handlebody
  obstruction (`χ = 3 ≠ 2`), diagram-linking consistency (`IsDiagramLinkingConsistent`), and
  seed-scoped balanced `(1, 2)`-handlebody bridge `SeedScopedContractibleKirbyBridge` with two
  linearly independent surviving classes and zero `NonSpherePolyTower`
  (`HopfDegreeTwoAndContractibleKirbyBridge.lean`).
* `FramedCableBeltDiscriminantAndDotted12Audit` (settled, Pillar XXIV): bijective strand-component
  colorings (`components_unique`, `hopfLink_not_one_bijective_component`) and `2 → 2` single
  orientable saddle impossibility (`no_single_orientable_saddle_two_to_two`,
  `BijectiveStrandAndSaddleParity.lean`); 3D band-sum saddle cobordism chain maps & isolated-circle
  unit/dotted/counit maps (`BandSumSaddleCobordismChainMap.lean`); Manolescu–Neithalath `2 r_i + |α_i|`
  strand-count formula, `3 → 2` band-sum fusion on `(r₁ = 1, α₁ = 0)` cabled Hopf
  (`hopfMN10AntiparallelDiagram → hopfMN10SlidUnlinkDiagram`), fixed-`α` antiparallel-pair
  introduction, and `+1`-framed `3 → 2` parallel-copy slide (`ParallelCopyCableAndThreeToTwoSlide.lean`);
  universal `(r₁ = 1, α₁ = 0)` `ZH²` split-`R²` survival vs. `(r = 0, α : 0 → 1)` single-strand
  belt-cone vanishing and `2^m` single-seed span-restricted Künneth propagation
  (`TwoCableCohomologyAndBeltEvalInjection.lean`); genuine geometric belt-quotient evaluation via
  `hopfHTwoEquiv` and exact Frobenius discriminant `det = -(h² + 4t)` (`h = t = 0` undeformed
  collapse vs. `h² + 4t ≠ 0` étale survival, `GeometricBeltDiscriminantAndSurvival.lean`); and
  Akbulut dotted `(1, 2)`-handlebody diagrams with diagram-derived `derivedIncidence12`,
  machine-checked Hurewicz theorem (`π₁ = 1 ⟹ H₁^{cell} = 0`), dot-zero boundary surgery
  determinant (`det !![0, 1; 1, f] = -1`), Montague–Sullivan (`arXiv:2606.29452`) 1D rational-input
  & Rozansky–Willis `1`-handle lasso comparison (`3 ≤ |attachingWord|`), and `1`-handle-aware
  `Dotted12BeltEvaluatedBridge` (`DottedOneHandleWordAndCellularBoundary.lean`).
* `SmoothPoincareConjecture4DQuestion` (open): the 4-dimensional smooth Poincaré conjecture
  `∀ (M : Type) [TopologicalSpace M] [T2Space M], NonemptyDiffeomorphSphere M 4`.
-/

namespace TruthMines.SmoothPoincare4D

/-- **Marked Surface Exterior Non-Abelian Permutation Witness and Meridian Free-Basis Isomorphism**:
the algebraic cap-bundle relations admit a non-abelian `S₃` image inside `Equiv.Perm (Fin 4)` while
the four polygon meridian words generate `FreeGroup (Fin 4)` via an explicit group automorphism
(`MarkedExteriorTopology.lean`). -/
def MarkedExteriorMeridianBasisAndWitness : Prop :=
  (∃ p q y b : Equiv.Perm (Fin 4), CapBundleRelations p q y b ∧ p * q ≠ q * p) ∧
    Function.Bijective (polygonMeridianAuto : FreeGroup (Fin 4) → FreeGroup (Fin 4))

theorem markedExteriorMeridianBasisAndWitness_proved :
    MarkedExteriorMeridianBasisAndWitness :=
  ⟨capBundleRelations_nonAbelian_S4_witness, polygonMeridianAuto.bijective⟩

/-- **Affine `𝔸¹`-Rigidity of Markoff-Type Fricke Cubic Surfaces at Generic Basepoints**
(Ren Lemma 8.5, `FrickeMatchingRigidity.lean`): over any field extension `L / F`, every polynomial
curve `(x(t), y(t), z(t)) ∈ L[X]³` on `x² + y² + z² + x y z = A x + B y + C₀ z + D` (`A, B, C₀, D ∈ F`)
whose basepoint `(x(0), y(0), z(0))` has `F`-transcendence rank at least `2` is constant. -/
def MarkoffCubicAffineRigidity : Prop :=
  ∀ (F L : Type) [Field F] [Field L] [Algebra F L]
    (A B C₀ D : F) (x y z : Polynomial L),
    MarkoffCubicPt
      (Polynomial.C (algebraMap F L A)) (Polynomial.C (algebraMap F L B))
      (Polynomial.C (algebraMap F L C₀)) (Polynomial.C (algebraMap F L D))
      x y z →
    2 ≤ (AlgebraicIndependent.matroid F L).eRk
      ({x.eval 0, y.eval 0, z.eval 0} : Set L) →
    x.natDegree = 0 ∧ y.natDegree = 0 ∧ z.natDegree = 0

theorem markoffCubicAffineRigidity_proved : MarkoffCubicAffineRigidity := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ hcubic hrk
  exact markoff_cubic_polynomial_curve_constant hcubic hrk

/-- **Functorial `gl₂` Skein Lasagna Connected-Sum Non-Torsion, Unconditional Infinite Powers, and
`S⁴` Non-Embeddability (`X-head.tex` Corollary 1.2, `SurgerySkeinObstruction.lean`)**. -/
def SkeinLasagnaObstructionConsequences : Prop :=
  (∀ (Ball4 : Type) (sys : SkeinLasagnaSystem Ball4) (X₀ N₀ : Ball4),
    2 ≤ sys.lasagnaDim X₀ → 1 ≤ sys.lasagnaDim N₀ →
    ∀ (m : ℕ), 1 ≤ m →
      2 ^ m ≤ sys.lasagnaDim (sys.bdySum (iterBdySum sys m X₀) N₀) ∧
        ¬ sys.Diffeo (sys.bdySum (iterBdySum sys m X₀) N₀) sys.B4) ∧
  (∀ (Ball4 : Type) (sys : SkeinLasagnaSystem Ball4) (X₀ : Ball4),
    2 ≤ sys.lasagnaDim X₀ →
    ∀ (m₁ m₂ : ℕ), m₁ ≠ m₂ →
      ¬ sys.Diffeo (iterBdySum sys m₁ X₀) (iterBdySum sys m₂ X₀)) ∧
  (∀ (Ball4 : Type) (sys : SkeinLasagnaSystem Ball4) (X₀ : Ball4),
    2 ≤ sys.lasagnaDim X₀ →
      ¬ ∃ C : Ball4, 1 ≤ sys.lasagnaDim C ∧ sys.Diffeo (sys.bdySum X₀ C) sys.B4)

theorem skeinLasagnaObstructionConsequences_proved :
    SkeinLasagnaObstructionConsequences :=
  ⟨fun _ sys _ _ hX hN _ hm => no_torsion_connected_sum_of_lasagna_ge_two sys hX hN hm,
   fun _ sys _ hX _ _ hne =>
     infinitely_many_pairwise_non_diffeomorph_powers_of_ge_two sys hX hne,
   fun _ sys _ hX => no_ball_complement_splitting_of_lasagna_ge_two sys hX⟩

/-- **Exact Logical Audit of the Yamabe Invariant Manuscript-vs-Lean Discrepancy**
(`SurgerySkeinObstruction.lean`, Section 3): Kähler–Einstein lower bound plus monopole upper bound
uniquely pins down `Y = -8√2 π < 0`, whereas the weaker existential bound `-8√2 π ≤ Y ≤ -c`
(`c > 0`) admits countermodels `Y ≠ -8√2 π`. -/
def YamabeManuscriptLeanGapAudit : Prop :=
  (∀ {Y : ℝ}, KahlerEinsteinYamabeLowerBound Y → MonopoleYamabeUpperBound Y →
    Y = exactExoticYamabeTarget ∧ Y < 0) ∧
  (∃ Y : ℝ, WeakExistentialYamabeBound Y ∧ Y ≠ exactExoticYamabeTarget)

theorem yamabeManuscriptLeanGapAudit_proved : YamabeManuscriptLeanGapAudit :=
  ⟨fun hlo hhi => exact_yamabe_of_kahler_and_monopole hlo hhi,
   weak_yamabe_does_not_determine_exact_value⟩

/-- **Global Three-Bar Matching Pin Field Existence and Degenerate `𝔸¹`-Ruling Sharpness Audit**
(`GlobalMatchingElimination.lean`, Ren Lemma 4.2 & Definition 4.3). -/
def GlobalThreeBarPinAndDegenerateRulingAudit : Prop :=
  (∀ (R : Type) [CommRing R] [Nontrivial R],
    FrickeEq9 (4 : Polynomial R) Polynomial.X 4 Polynomial.X ∧
      FrickeEq9 (0 : Polynomial R) Polynomial.X 0 (2 - Polynomial.X) ∧
      (∀ u v : R,
        FrickeEq9 (0 : Polynomial R) (Polynomial.C v + Polynomial.X)
          (Polynomial.C (u ^ 2)) (Polynomial.C (2 + u - v) - Polynomial.X)) ∧
      (∀ u v : R,
        let P_a : Polynomial R := Polynomial.C v + Polynomial.X
        let P_b : Polynomial R := Polynomial.C (2 + u - v) - Polynomial.X
        FrickeEq9 P_a P_b (Polynomial.C (u ^ 2)) (P_a * P_b)) ∧
      (Polynomial.X : Polynomial R).natDegree = 1) ∧
  (∀ (F : Type) [Field F], (16 : F) ≠ 0 →
    ∀ (M : Ideal (GlobalThreeBarGeneric F)), M.IsMaximal →
      let t := globalThreeBarQuotientTrace F M
      @AlgebraicIndependent (Fin 4) F (GlobalThreeBarGeneric F ⧸ M) t _ _
          (globalThreeBarQuotientAlgebra F M) ∧
        (∃ P_ab03 P_ab12 P_ab45 : GlobalThreeBarGeneric F ⧸ M,
          FrickeEq9 (t 0) (t 1) (t 0) P_ab03 ∧
          FrickeEq9 (t 2) (t 3) (t 1) P_ab12 ∧
          FrickeEq9 (t 2) (t 0) (t 3) P_ab45) ∧
        (∀ i : Fin 4, t i ≠ 0 ∧ t i * (t i - 4) ≠ 0) ∧
        (∀ i₁ i₂ i₃ : Fin 4, pantsReducibilityPoly (t i₁) (t i₂) (t i₃) ≠ 0) ∧
        barMatchingDiscriminant (t 0) (t 1) (t 0) ≠ 0 ∧
        barMatchingDiscriminant (t 2) (t 3) (t 1) ≠ 0 ∧
        barMatchingDiscriminant (t 2) (t 0) (t 3) ≠ 0)

theorem globalThreeBarPinAndDegenerateRulingAudit_proved :
    GlobalThreeBarPinAndDegenerateRulingAudit :=
  ⟨fun R _ _ =>
    ⟨(bar03_parabolic_A1_ruling R).1,
     (bar03_zero_trace_A1_ruling R).1,
     fun u v => (bar12_rank2_zero_leg_A1_ruling R u v).1,
     fun u v => (bar12_nondegenerate_etale_rank2_A1_ruling R u v).1,
     (bar03_parabolic_A1_ruling R).2.2⟩,
   fun F _ h16 M hM => global_three_bar_quotient_pin F h16 M hM⟩

/-- **Universal 6-Term Sweep Trace `PGL₂` Fricke Theorem, Monic Total-Residue Principal-Part
Uniqueness, and Unrescaled Valued-Laurent Holomorphicity**
(`DottedCobordismSweeps.lean`, `F-sweep.tex` §4 & Ren Lemma 8.6). -/
def UniversalSweepFrickeAndGlobalLaurentPoleElimination : Prop :=
  (∀ (G A : Type) [Group G] [CommRing A] (S : SweepTraceAlgebra G A) (a b : G),
    S.T (a * b) = S.T (b * a) ∧
      S.det (a * b) = S.det a * S.det b ∧
      FrickeEq9 (S.paired a) (S.paired b)
        (S.paired (a * b * a⁻¹ * b⁻¹)) (S.paired (a * b))) ∧
  (∀ (R : Type) [CommRing R] (D : Polynomial R), D.Monic →
    ∀ (a : ℕ) (F₁ F₂ : Polynomial R),
      (∀ k : ℕ, k < a * D.natDegree →
        totalResidue D a (Polynomial.X ^ k * F₁) =
          totalResidue D a (Polynomial.X ^ k * F₂)) →
      F₁ %ₘ (D ^ a) = F₂ %ₘ (D ^ a)) ∧
  (∀ (F K 𝒪 L : Type) [Field F] [CharZero F] [CommRing K] [CommRing 𝒪] [Field L] [Algebra F L]
    (B : ValuedLaurentBridge K 𝒪 L) (g : Fin 6 → HahnSeries ℤ K) (c₀ : Fin 6 → 𝒪),
    FrickeEq9 (g 0) (g 1) (g 0) (g 4) →
    FrickeEq9 (g 2) (g 3) (g 1) (g 5) →
    (∀ j : Fin 6, B.ι (c₀ j) = (g j).coeff 0) →
    (∀ (j : Fin 6) (m : ℤ), 0 ≤ m → (g j).coeff m ≠ 0 → 0 ≤ B.val ((g j).coeff m)) →
    (∀ (j : Fin 6) (k : ℕ), 1 ≤ k →
      (g j).coeff (-(k : ℤ)) ≠ 0 → 0 < B.val ((g j).coeff (-(k : ℤ)))) →
    AlgebraicIndependent F ![B.π (c₀ 0), B.π (c₀ 1), B.π (c₀ 2), B.π (c₀ 3)] →
    ∀ (j : Fin 6) (m : ℤ), m < 0 → (g j).coeff m = 0) ∧
  (∀ (F K V L : Type) [Field F] [CharZero F] [CommRing K] [CommRing V] [Field L] [Algebra F L]
    (D : IntDVRBridge K V L) (g : Fin 6 → HahnSeries ℤ K) (c₀ : Fin 6 → V),
    FrickeEq9 (g 0) (g 1) (g 0) (g 4) →
    FrickeEq9 (g 2) (g 3) (g 1) (g 5) →
    (∀ j : Fin 6, D.ι (c₀ j) = (g j).coeff 0) →
    (∀ (j : Fin 6) (m : ℤ), 0 ≤ m → (g j).coeff m ≠ 0 → 0 ≤ D.ord ((g j).coeff m)) →
    (∀ (j : Fin 6) (k : ℕ), 1 ≤ k →
      (g j).coeff (-(k : ℤ)) ≠ 0 → 1 ≤ D.ord ((g j).coeff (-(k : ℤ)))) →
    AlgebraicIndependent F ![D.res (c₀ 0), D.res (c₀ 1), D.res (c₀ 2), D.res (c₀ 3)] →
    ∀ (j : Fin 6) (m : ℤ), m < 0 → (g j).coeff m = 0)

theorem universalSweepFrickeAndGlobalLaurentPoleElimination_proved :
    UniversalSweepFrickeAndGlobalLaurentPoleElimination :=
  ⟨fun _ _ _ _ S a b => ⟨S.trace_comm a b, S.det_mul a b, S.paired_commutator_frickeEq9 a b⟩,
   fun _ _ _ hD _ _ _ hmom => principal_part_eq_of_totalResidue_mul_pow_eq hD hmom,
   fun _ _ _ _ _ _ _ _ _ _ B g c₀ h03 h12 hc₀ hnn hp hind =>
     global_four_polygon_valued_laurent_no_poles B g c₀ h03 h12 hc₀ hnn hp hind,
   fun _ _ _ _ _ _ _ _ _ _ D g c₀ h03 h12 hc₀ hnn hp hind =>
     int_dvr_four_polygon_laurent_no_poles D g c₀ h03 h12 hc₀ hnn hp hind⟩

/-- **Mayer–Vietoris Homology Trivialization, Width-Zero Cofiber Vanishing, Seam-Slot Sign
Centrality, and Core-Torus Polynomial Independence**
(`MarkedExteriorTopology.lean` §5 & `WidthZeroAndExactTriangle.lean`, Pillar VI). -/
def HomologyWidthZeroAndSeamSplittingAudit : Prop :=
  (IsUnit capAndHandleBarsMatrix.det ∧
    ∀ (R : Type) [CommRing R] (v : Fin 18 → R),
      (∀ r : Fin 26, ∑ c : Fin 18, (fullMayerVietorisMatrix r c : R) * v c = 0) → v = 0) ∧
  (∀ (B C A : Type) [AddCommGroup B] [AddCommGroup C] [AddCommGroup A]
    (β : B →+ C) (δ : C →+ A) (φB : B →+ B) (φC : C →+ C) (φA : A →+ A),
    (∀ b, β (φB b) = φC (β b)) →
    (∀ c, δ (φC c) = φA (δ c)) →
    (∀ c, δ c = 0 → ∃ b, β b = c) →
    Function.Injective φC →
    (∀ b, ∃ n : ℕ, (φB^[n]) b = 0) →
    (∀ a, ∃ n : ℕ, (φA^[n]) a = 0) →
    ∀ c : C, c = 0) ∧
  (∀ (A : Type) [CommRing A] (θ : Fin 8 → A) (t : Fin 11 → Aˣ),
    (∀ i : Fin 8, θ i ^ 2 = ∏ ℓ ∈ incidentSlots i, (↑(t ℓ) : A)) →
    (seamSignInvolution θ t) ^ 2 = 1) ∧
  (∀ (M : Type) [AddCommGroup M] (L_u R_u : M →+ M),
    (∀ x, L_u (L_u x) = x) →
    (∀ x, R_u (R_u x) = x) →
    (∀ x, L_u (R_u x) = R_u (L_u x)) →
    (∀ y : M, y + y = 0 → y = 0) →
    (∀ x : M, ∃ n : ℕ, (((L_u - R_u) : M →+ M)^[n]) x = 0) →
    ∀ x : M, L_u x = R_u x) ∧
  (∀ (k H : Type) [Field k] [AddCommGroup H] [Module k H]
    (Φ : Polynomial k →ₗ[k] H),
    Function.Injective Φ →
    ∀ d : ℕ, LinearIndependent k (fun j : Fin d => Φ (Polynomial.X ^ (j : ℕ))))

theorem homologyWidthZeroAndSeamSplittingAudit_proved :
    HomologyWidthZeroAndSeamSplittingAudit :=
  ⟨⟨isUnit_det_capAndHandleBarsMatrix.1,
    fun _ _ v hv => fullMayerVietoris_trivial_over_any_ring.1 v hv⟩,
   fun _ _ _ _ _ _ β δ φB φC φA hβ hδ hex hinj hnilB hnilA =>
     exact_middle_trivial_of_injective_and_locallyNilpotent β δ φB φC φA
       hβ hδ hex hinj hnilB hnilA,
   fun _ _ θ t hθ => seam_sign_involution_sq_eq_one θ t hθ,
   fun _ _ L_u R_u hL hR hLR hno2 hnil =>
     commuting_involutions_eq_of_nilpotent_sub L_u R_u hL hR hLR hno2 hnil,
   fun _ _ _ _ _ Φ hΦ d => polynomial_core_torus_monomials_linearIndependent Φ hΦ d⟩

/-- **First-Jet Handle Cuff-Denominator Non-Vanishing, `SL₂(ℤ)` Band-Shear Decomposition,
Horizontal First-Jet Pole Removal, and `2^m` Cable-Profile Horizontal Kernel Splitting**
(`FirstJetAndHorizontalKernel.lean`, `X-jets.tex` §8, `X-positive.tex` §10 & `X-close.tex` §12). -/
def FirstJetHandleAndHorizontalProfileAudit : Prop :=
  (∀ (R : Type) [CommRing R] [Nontrivial R] (n a : ℕ), 1 ≤ a →
    ((jetTraceDerivation R : MvPolynomial ℕ R → MvPolynomial ℕ R)^[n]) (MvPolynomial.X 0) =
        (Nat.factorial n : MvPolynomial ℕ R) * MvPolynomial.X n ∧
      (cuffWeightNorm (R := R) a).natDegree = a ∧
      (cuffWeightNorm (R := R) a).coeff a = -1) ∧
  (∀ (F L : Type) [Field F] [Field L] [Algebra F L] (t : Fin 4 → L),
    AlgebraicIndependent F t →
    ∀ (i : Fin 4) (a : ℕ), 1 ≤ a →
      Polynomial.aeval (t i) (cuffWeightNorm (R := F) a) ≠ 0) ∧
  (∀ (E : Type) [Ring E] (half U₀ V₀ : E),
    half + half = 1 → U₀ * U₀ = 0 → V₀ * V₀ = 0 →
    (1 + U₀) * (1 + V₀) * (1 + U₀) = (1 + V₀) * (1 + U₀) * (1 + V₀) →
    ((1 + U₀) * (1 + V₀) * (1 + U₀)) * ((1 + U₀) * (1 + V₀) * (1 + U₀)) = -1 →
    U₀ + U₀ * V₀ * U₀ = 0 ∧ (-(U₀ * V₀)) + (-(V₀ * U₀)) = 1) ∧
  (∀ (A L : Type) [CommRing A] [AddCommGroup L] [Module A L]
    (dA : A →+ A) (dL : L →+ L) (s : A),
    (∀ (a : A) (y : L), dL (a • y) = (dA a) • y + a • dL y) →
    (∀ y : L, s • y = 0 → y = 0) →
    (∀ y : L, (∃ z : L, (dA s) • y = s • z) → (∃ w : L, y = s • w)) →
    (∀ (m : ℕ) (y : L), 1 ≤ m → (∃ z : L, (m : A) • y = s • z) → (∃ w : L, y = s • w)) →
    ∀ (m : ℕ) (y : L), s • dL y = ((m : A) * dA s) • y →
      ∃ y₀ : L, y = (s ^ m) • y₀ ∧ dL y₀ = 0) ∧
  (∀ (k A₀₀ : Type) [Field k] [CommRing A₀₀] [Nontrivial A₀₀] [Algebra k A₀₀]
    (dA : A₀₀ →ₗ[k] A₀₀),
    (∀ a : A₀₀, dA a = 0 ↔ ∃ c : k, algebraMap k A₀₀ c = a) →
    ∀ m : ℕ,
      Nonempty (((Fin m → Bool) → k) ≃ₗ[k] LinearMap.ker (profileCoordDerivation dA m)) ∧
        Fintype.card (Fin m → Bool) = 2 ^ m)

theorem firstJetHandleAndHorizontalProfileAudit_proved :
    FirstJetHandleAndHorizontalProfileAudit :=
  ⟨fun R _ _ n _ ha =>
    ⟨iterated_jetTraceDerivation_X_zero R n,
     (cuffWeightNorm_natDegree_and_coeff ha).1,
     (cuffWeightNorm_natDegree_and_coeff ha).2.1⟩,
   fun _ _ _ _ _ _ hind i _ ha =>
     cuffWeightNorm_ne_zero_of_transcendental
       (transcendental_of_algebraicIndependent hind i) ha,
   fun _ _ _ _ _ h2 hU hV hbr hodd =>
     let h := sl2_shear_odd_sector_decomposition h2 hU hV hbr hodd
     ⟨h.1, h.2.2.2.2.2.2.1⟩,
   fun _ _ _ _ _ dA dL _ hLeib hsinj hds hch m _ hhor =>
     horizontal_first_jet_pole_complete_removal dA dL hLeib hsinj hds hch m hhor,
   fun _ _ _ _ _ _ dA hconst m =>
     ⟨⟨horizontalKernelSignEquiv dA hconst m⟩, card_signProfiles_eq_two_pow m⟩⟩

/-- **Matched Surface Conic/Double-Cover Geometric Integrality, Exact Derivation Constants
`ker(∂|_{A^{0,0}}) = k`, All-Order Jet Jacobian Surjectivity, and Simplicial Prism Filtration
Horizontal Elimination**
(`ParameterIntegralityAndDiskIntegration.lean`, `X-param.tex` §3.3, `X-positive.tex` §10,
`X-sew.tex` §11 & `X-close.tex` §12). -/
def MatchRingIntegralityConstantsAndPrismFiltrationAudit : Prop :=
  (∀ (R : Type) [CommRing R] [IsDomain R] (F : R),
    (∀ w₁ w₂ : QuadExt R 0 F, w₁ * w₂ = 0 → w₁ = 0 ∨ w₂ = 0) ↔
      (∀ a b : R, b ≠ 0 → a ^ 2 ≠ F * b ^ 2)) ∧
  (∀ (K : Type) [Field K] [CharZero K] (f s : Polynomial K), s ≠ 0 →
    (s * f.derivative = f * s.derivative ↔ ∃ c : K, f = Polynomial.C c * s)) ∧
  (∀ (ι k R : Type) [Field k] [CommRing R] [IsDomain R] [Algebra k R]
    (half : R) (F : Rˣ) (D : ι → (R →ₗ[k] R)),
    (2 : R) * half = 1 →
    (∀ (i : ι) (x y : R), D i (x * y) = D i x * y + x * D i y) →
    (∀ r : R, (∀ i : ι, D i r = 0) ↔ ∃ c : k, algebraMap k R c = r) →
    (∀ c : k, ∃ γ : k, γ ^ 2 = c) →
    (∀ (b : R) (γ : k), b ^ 2 * (↑F : R) = algebraMap k R (γ ^ 2) → b = 0) →
    ∀ w : QuadExt R 0 (↑F),
      (∀ i : ι, quadCoverDerivation half F (D i) w = 0) ↔
        ∃ c : k, @algebraMap k (QuadExt R 0 (↑F)) _ _ (quadCoverAlgebra k R (↑F)) c = w) ∧
  (∀ (A W E : Type) [CommRing A] [AddCommGroup W] [AddCommGroup E] [Module A W] [Module A E]
    (J₀ : W →ₗ[A] E) (R₀ : E →ₗ[A] W),
    (∀ e : E, J₀ (R₀ e) = e) →
    ∀ (L : ℕ → ℕ → (W →ₗ[A] E)) (N : ℕ),
      Function.Surjective (blockLowerTriJetMap J₀ L N)) ∧
  (∀ (r : ℕ), 1 ≤ r → ∀ (V : Type) [AddCommGroup V],
    (∀ (n : ℕ) (v : V), 1 ≤ n → n • v = 0 → v = 0) →
    Function.Injective (prismInsertionOp r V)) ∧
  (∀ (k : Type) [Field k] [CharZero k],
    let F := knotBar45FiberQuartic (2 : k) 3 1 2
    (∀ w₁ w₂ : QuadExt (Polynomial (FractionRing (Polynomial k))) 0 F,
      w₁ * w₂ = 0 → w₁ = 0 ∨ w₂ = 0) ∧
      (∀ (B : Polynomial (FractionRing (Polynomial k))) (γ : FractionRing (Polynomial k)),
        B ^ 2 * F = Polynomial.C (γ ^ 2) → B = 0))

theorem matchRingIntegralityConstantsAndPrismFiltrationAudit_proved :
    MatchRingIntegralityConstantsAndPrismFiltrationAudit :=
  ⟨fun _ _ _ F => quadCover_noZeroDivisors_iff_no_square_ratio F,
   fun _ _ _ f s hs => ratFunc_quotient_derivative_eq_zero_iff f s hs,
   fun _ _ _ _ _ _ _ _ F D h2 hLeib hRc hqc hnsq w =>
     quadCover_joint_derivation_ker_eq_constants h2 F D hLeib hRc hqc hnsq w,
   fun _ _ _ _ _ _ _ _ J₀ R₀ hR₀ L N => blockLowerTriJetMap_surjective J₀ R₀ hR₀ L N,
   fun _ hr _ _ htf => prismInsertionOp_injective hr htf,
   fun k _ _ =>
     ⟨(knotBar45_charZero_cover_domain_and_nonsquare k).2.1,
      (knotBar45_charZero_cover_domain_and_nonsquare k).2.2⟩⟩

/-- **Satellite Active Braid-Axis Trace Disjointness, Double-Twist `SL₂` Chebyshev Relators,
`ℓ`-adic Galois Orbit Survival, Narrow Pants Sign-Character Independence, and Separated-Ray
Relative-Bound Lifting**
(`SatelliteOrbitsAndRayReduction.lean`, `X-param.tex` §§3.1–3.2, 3.4–3.5 &
`X-positive.tex` §10.2 Lemma `lem:positive-ray`). -/
def SatelliteBraidAxisOrbitsDoubleTwistAndRayReductionAudit : Prop :=
  (∀ (K : Type) [CommRing K] [IsDomain K] (p : ℕ), Odd p →
    ∀ (z : Kˣ), (↑z : K) ^ p = -1 → (↑z : K) ≠ -1 →
      ((↑z : K) + ↑(z⁻¹)) ^ 2 ≠ 4) ∧
  (∀ (R : Type) [CommRing R] (u v : Matrix (Fin 2) (Fin 2) R) (c : R),
    u.det = 1 → v.det = 1 → u.trace = c → v.trace = c →
    let t : R := (u * mat2Adj v).trace
    let w : Matrix (Fin 2) (Fin 2) R := (v * mat2Adj u) ^ 2 * (mat2Adj v * u) ^ 2
    w.trace = 2 + t ^ 2 * ((t - 2) * (t + 2 - c ^ 2)) ∧
      (∀ m : ℕ,
        w ^ (m + 2) * u - v * w ^ (m + 2) =
          (Polynomial.eval w.trace (chebyshevS (R := R) (m + 1)) *
              (1 - t * (t - 1) * (t + 2 - c ^ 2)) -
            Polynomial.eval w.trace (chebyshevS (R := R) m)) • (u - v))) ∧
  (∀ (F₀ K₁ K E L : Type)
    [Field F₀] [Field K₁] [Field K] [Field E] [Field L]
    [Algebra F₀ K₁] [Algebra F₀ K] [Algebra K₁ K] [IsScalarTower F₀ K₁ K]
    [Algebra F₀ E] [Algebra F₀ L] [Algebra E L] [Algebra K L]
    [IsScalarTower F₀ E L] [IsScalarTower F₀ K L]
    [Module.Finite F₀ L]
    (ℓ p i r : ℕ),
    Nat.Prime ℓ → ℓ ≠ 2 → Odd p → ℓ ^ i ∣ (p - 1) →
    Module.finrank F₀ E = (p - 1) / 2 →
    ¬ (ℓ ∣ Module.finrank F₀ K₁) →
    Module.finrank K₁ K ∣ 2 ^ r →
    0 < Module.finrank K L ∧ ℓ ^ i ∣ Module.finrank K L ∧ ℓ ^ i ≤ Module.finrank K L) ∧
  (∀ (ι F V G : Type) [Field F], (2 : F) ≠ 0 →
    ∀ [AddCommGroup V] [Module F V]
      (act : G → (V →ₗ[F] V)) (χ : ι → G → Bool),
      Function.Injective χ →
      ∀ (v : ι → V), (∀ i : ι, v i ≠ 0) →
        (∀ (g : G) (i : ι), act g (v i) = (boolSign (χ i g) : F) • v i) →
        LinearIndependent F v) ∧
  (∀ (Z Q : ℤ → ℤ → Type)
    [∀ h q : ℤ, AddCommGroup (Z h q)] [∀ h q : ℤ, AddCommGroup (Q h q)]
    (rMul : ∀ h q : ℤ, Z (h + 2) (q - 2) →+ Z h q)
    (red : ∀ h q : ℤ, Z h q →+ Q h q),
    (∀ (h q : ℤ) (z : Z h q), red h q z = 0 → ∃ y : Z (h + 2) (q - 2), rMul h q y = z) →
    ∀ (j : ℤ),
      (∀ h q : ℤ, h + q < j → ∀ w : Q h q, w = 0) →
      (∀ δ : ℤ, δ < j → ∃ hMax : ℤ, ∀ h q : ℤ, h + q = δ → hMax < h → ∀ z : Z h q, z = 0) →
      ∀ h q : ℤ, h + q < j → ∀ z : Z h q, z = 0)

theorem satelliteBraidAxisOrbitsDoubleTwistAndRayReductionAudit_proved :
    SatelliteBraidAxisOrbitsDoubleTwistAndRayReductionAudit :=
  ⟨fun _ _ _ _ hp z hpow hne => (active_braid_axis_trace_ne_four hp z hpow hne).2.2.2.2,
   fun _ _ u v _ hud hvd hut hvt =>
     let h := sl2_doubleTwist_word_trace_and_commutator u v hud hvd hut hvt
     ⟨h.2.2.1, h.2.2.2.2⟩,
   fun F₀ K₁ K E L _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hℓ h2 hp hv hdeg hnot hq =>
     let hf := finite_field_tower_compositum_galois_orbit_dvd_and_le F₀ K₁ K E L
       hℓ h2 hp hv hdeg hnot hq
     ⟨hf.1, hf.2.1, hf.2.2.1⟩,
   fun _ _ _ _ _ h2 _ _ act χ hχ v hv heig =>
     distinct_sign_characters_linearIndependent h2 act χ hχ v hv heig,
   fun Z Q _ _ rMul red hex _ hQb hZu =>
     separated_ray_relative_bound_lift Z Q rMul red hex hQb hZu⟩

attribute [local instance] quadCoverAlgebra

/-- **Annular Digon Braiding & Cable Single-Fiber Collapse, Planar Cut-Complex & Collar Width Drop,
`ℚ`-Saturated `(ℤ/2ℤ)^5` Charge Torsion, Vertical Cleaving Unipotent-Belt Exclusion, and Concrete
Bar-`45` `SkeinLasagnaSystem` Realization**
(`AnnularChargeAndPlanarCobordisms.lean`, `X-weight.tex` §4, `X-planar.tex` §5.2,
`X-charge.tex` §6 & `X-vertical.tex` §7). -/
def AnnularChargeVerticalCleavingAndPlanarCobordismAudit : Prop :=
  (∀ (k K E : Type) [Field k] [Field K] [Algebra k K] [Ring E] [Algebra K E]
    (c : kˣ) (u v : K),
    AlgebraicIndependent k ![u, v] →
    ∀ (L_op : Eˣ),
      (↑L_op : E) + ↑(L_op⁻¹) = algebraMap K E u →
      algebraMap K E (algebraMap k K (↑c)) * ↑(L_op⁻¹) +
          algebraMap K E (algebraMap k K (↑(c⁻¹))) * (↑L_op : E) =
        algebraMap K E v →
      ∀ x : E, x = 0) ∧
  (∀ (n : ℕ) (hn2 : 2 ≤ n) (s : Fin n → Bool),
    (∃ i j : Fin n, s i ≠ s j) →
      2 ≤ (cyclicSmoothingChanges (by omega : 1 ≤ n) s).card) ∧
  (∀ (uw : Fin 4 → ℚ × ℚ) (par : Fin 4 → ZMod 2),
    PolygonMatchOffsetValid uw par →
      par 1 = par 0 ∧ par 2 = 0 ∧ par 3 = par 0 ∧
        (∃ w1Par : ZMod 2, IsIntegralWithParity (uw 1).2 w1Par)) ∧
  (∀ (R : Type) [CommRing R] (G : Fin 9 → Matrix (Fin 2) (Fin 2) R),
    (∀ a : Fin 9, G a 1 0 = 0) →
    (∀ a : Fin 9, (G a).det = 1) →
    (Matrix.of (fun a b : Fin 9 => ((G a * G b).trace) ^ 2 - 1)).det = 0) ∧
  (∀ (R : Type) [CommRing R] (h t : R),
    Function.Surjective (planarMergeMap h t) ∧
      Nonempty (QuadExt R h t ≃ₗ[R] LinearMap.ker (planarMergeMap h t))) ∧
  (∀ (k : Type) [Field k] [CharZero k],
    (∀ c : k, ∃ γ : k, γ ^ 2 = c) →
    ∀ m : ℕ,
      Module.finrank k (Bar45HorizontalKernel k m) = 2 ^ m ∧
        ∀ m₂ : ℕ, m ≠ m₂ →
          ¬ Nonempty (Bar45HorizontalKernel k m ≃ₗ[k] Bar45HorizontalKernel k m₂))

theorem annularChargeVerticalCleavingAndPlanarCobordismAudit_proved :
    AnnularChargeVerticalCleavingAndPlanarCobordismAudit :=
  ⟨fun _ _ _ _ _ _ _ _ c _ _ hind L_op h1 h2 x =>
     (cable_single_fiber_quotient_vanishes c hind).2.2 L_op h1 h2 x,
   fun _ hn2 s hex => (cyclic_collar_smoothing_changes_zero_or_ge_two hn2 s).2 hex |>.1,
   fun uw par hval =>
     let h := (rational_polygon_match_torsion_classification uw par).mp hval
     ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2.2.1⟩,
   fun _ _ G hup hdet => upper_triangular_adjoint_gram_det_zero G hup hdet,
   fun _ _ h t => ⟨planarMergeMap_surjective h t, ⟨curlCycleEquiv h t⟩⟩,
   fun k _ _ hqc m =>
     ⟨finrank_bar45HorizontalKernel hqc m, fun m₂ hne ⟨e⟩ => by
       have heq := e.finrank_eq
       rw [finrank_bar45HorizontalKernel hqc m,
         finrank_bar45HorizontalKernel hqc m₂] at heq
       have hm_eq : m = m₂ := by
         by_contra hnot
         rcases Nat.lt_or_gt_of_ne hnot with hlt | hgt
         · exact Nat.ne_of_lt (pow_lt_pow_of_two_le (le_refl 2) hlt) heq
         · exact Nat.ne_of_gt (pow_lt_pow_of_two_le (le_refl 2) hgt) heq
       exact hne hm_eq⟩⟩

/-- **Multi-Crossing Deformed Khovanov / Bar-Natan Cube `d² = 0`, Explicit Division-Free
Reidemeister I & II Chain-Homotopy Equivalences, Glued Two-Curl Künneth Isomorphism, and
Recipient Cable Profile Horizontality**
(`DeformedKhovanovCubeAndReidemeister.lean`, `X-planar.tex` §5.2 & `X-positive.tex` §§10.3–10.4). -/
def DeformedKhovanovCubeReidemeisterAndCableGluingAudit : Prop :=
  (∀ (R : Type) [CommRing R] (h t : R),
    (planarMergeMap h t).comp (planarMerge01 h t) =
        (planarMergeMap h t).comp (planarMerge12 h t) ∧
      (planarSplit0 h t).comp (planarSplitMap h t) =
        (planarSplit1 h t).comp (planarSplitMap h t) ∧
      (planarMerge12 h t).comp (planarSplit0 h t) =
        (planarSplitMap h t).comp (planarMergeMap h t)) ∧
  (∀ (R : Type) [CommRing R] (n : ℕ) (V : CubeVertex n → Type)
    [∀ v, AddCommGroup (V v)] [∀ v, Module R (V v)]
    (inEdge : ∀ (w : CubeVertex n) (i : Fin n), V (Function.update w i false) →ₗ[R] V w),
    (∀ (w : CubeVertex n) (i j : Fin n),
      i < j → w i = true → w j = true → ∀ (x : ∀ v : CubeVertex n, V v),
        inEdge w i (inEdge (Function.update w i false) j
          (x (Function.update (Function.update w i false) j false))) =
        inEdge w j (inEdge (Function.update w j false) i
          (x (Function.update (Function.update w j false) i false)))) →
    (cubeDifferential inEdge).comp (cubeDifferential inEdge) = 0) ∧
  (∀ (R : Type) [CommRing R] (h t : R),
    Nonempty (ChainHomotopyEquiv3 (rightCurlComplex3 R h t)
      (concentratedComplex3 R (QuadExt R h t))) ∧
    Nonempty (ChainHomotopyEquiv3 (leftCurlComplex3 R h t)
      (concentratedComplex3 R (QuadExt R h t))) ∧
    Nonempty (ChainHomotopyEquiv3 (reidemeister2Complex3 R h t)
      (concentratedComplex3 R (PlanarTwoCircles R))) ∧
    Nonempty ((reidemeister2Complex3 R h t).H0 ≃ₗ[R] PlanarTwoCircles R)) ∧
  (∀ (R : Type) [CommRing R] (h t : R),
    Nonempty (QuadExt R h t ≃ₗ[R] LinearMap.ker (gluedTwoCurlsComplex3 R h t).dNeg)) ∧
  (∀ (R : Type) [CommRing R] (x X : Rˣ) (half : R),
    (2 : R) * half = 1 →
    let A := CableSeamAlgebra R ((↑x : R) ^ 2) ((↑X : R) ^ 2)
    let v : A := cableProfile x X
    v * v = 1 ∧
      ∀ (D : A →+ A), (∀ a b : A, D (a * b) = D a * b + a * D b) → D v = 0)

theorem deformedKhovanovCubeReidemeisterAndCableGluingAudit_proved :
    DeformedKhovanovCubeReidemeisterAndCableGluingAudit :=
  ⟨fun _ _ h t =>
     let hf := planar_frobenius_2d_cube_faces h t
     ⟨hf.1, hf.2.2.1, hf.2.2.2.1⟩,
   fun _ _ _ _ _ _ inEdge hcomm => cubeDifferential_sq_zero inEdge hcomm,
   fun _ _ h t =>
     ⟨⟨reidemeister1_right_chainHomotopyEquiv h t⟩,
      ⟨reidemeister1_left_chainHomotopyEquiv h t⟩,
      ⟨reidemeister2_chainHomotopyEquiv h t⟩,
      ⟨reidemeister2_H0LinearEquiv h t⟩⟩,
   fun _ _ h t => ⟨gluedTwoCurlsCycleEquiv h t⟩,
   fun _ _ x X half h2 =>
     let hc := cable_profile_involution_and_horizontal x X
     ⟨hc.1, hc.2.2 half h2⟩⟩

/-- **Three-Crossing Deformed `(h, t)` Reidemeister III Chain-Homotopy Equivalence, Pair-of-Pants
`𝔰𝔩₂[u]` Current-Algebra Leading-Derivative Injectivity, Quotient Conserved Charge Torsion
`Γ_tors ≅ (ℤ/2)⁵` (`2 • γ = 0`), Two-Recipient Glued Cable Differential Intertwining, and
Concrete `9 × 9` `SL₂(ℤ)` Adjoint Gram Non-Vanishing Unipotent-Belt Exclusion**
(`Reidemeister3AndPantsCurrents.lean`, `X-planar.tex` §5.2, `X-positive.tex` §§10.3–10.5,
`X-charge.tex` §6.3, `X-vertical.tex` §8). -/
def Reidemeister3PantsCurrentsAndChargeCableGramAudit : Prop :=
  (∀ (R : Type) [CommRing R] (h t : R),
    Nonempty (ChainHomotopyEquiv4
      (reidemeister3LeftComplex4 R h t) (reidemeister3RightComplex4 R h t)) ∧
    Nonempty (((reidemeister3LeftComplex4 R h t).H0 ≃ₗ[R] (reidemeister3RightComplex4 R h t).H0) ×
      ((reidemeister3LeftComplex4 R h t).H1 ≃ₗ[R] (reidemeister3RightComplex4 R h t).H1) ×
      ((reidemeister3LeftComplex4 R h t).H2 ≃ₗ[R] (reidemeister3RightComplex4 R h t).H2) ×
      ((reidemeister3LeftComplex4 R h t).H3 ≃ₗ[R] (reidemeister3RightComplex4 R h t).H3))) ∧
  (∀ (M : Type) [AddCommGroup M],
    (∀ x : M, (2 : ℤ) • x = 0 → x = 0) →
    ∀ (Y : ℕ → Sl2Gen → (M →+ M)),
      (∀ l : ℕ, 1 ≤ l → ∀ v : M,
        Y 1 .H (Y l .E v) - Y l .E (Y 1 .H v) = (2 : ℤ) • Y (l + 1) .E v) →
      (∀ l : ℕ, 1 ≤ l → ∀ v : M,
        Y 1 .H (Y l .F v) - Y l .F (Y 1 .H v) = -((2 : ℤ) • Y (l + 1) .F v)) →
      (∀ l : ℕ, 1 ≤ l → ∀ v : M,
        Y 1 .E (Y l .F v) - Y l .F (Y 1 .E v) = Y (l + 1) .H v) →
      (∀ v : M, (∀ l : ℕ, ∀ g : Sl2Gen, Y l g v = 0) → v = 0) →
      ∀ (MG0 : AddSubgroup M), (∀ w ∈ MG0, ∀ g : Sl2Gen, Y 0 g w = 0) →
        Function.Injective (fun (w : MG0) (g : Sl2Gen) => Y 1 g w.1)) ∧
  (∀ (I1 I2 C1 C2 : Type)
    [AddCommGroup I1] [AddCommGroup I2] [AddCommGroup C1] [AddCommGroup C2]
    (dI : I1 →+ I2) (dC : C1 →+ C2) (K1 : I1 →+ C1) (K2 : I2 →+ C2)
    (hcomm : dC.comp K1 = K2.comp dI),
    Function.Injective dC →
    (∀ w : I2, K2 w ∈ dC.range → w ∈ dI.range) →
    Function.Injective (leadingDerivGradedCokernel dI dC K1 K2 hcomm)) ∧
  ((∀ γ : ConservedChargeGroup, γ ∈ ConservedChargeTorsionSubgroup → (2 : ℕ) • γ = 0) ∧
    Nonempty (((Fin 3 → ZMod 2) × (ZMod 2 × ZMod 2)) ≃+ ConservedChargeTorsionSubgroup)) ∧
  (∀ (k A ι : Type) [CommRing k] [CommRing A] [Algebra k A]
    (half : A) (h2 : (2 : A) * half = 1) (s₁ s₂ : Aˣ)
    (dA : A →ₗ[k] (ι → A)),
    (∀ (i : ι) (x y : A), dA (x * y) i = dA x i * y + x * dA y i) →
    Nonempty (TwoRecipientCable A (s₁.1 ^ 2) (s₂.1 ^ 2) ≃+* ((Fin 2 → Bool) → A)) ∧
      (∀ (w : TwoRecipientCable A (s₁.1 ^ 2) (s₂.1 ^ 2)) (i : ι) (ε : Fin 2 → Bool),
        twoRecipientSignComparisonLinearEquiv (k := k) h2 s₁ s₂
            (twoRecipientCableDifferential s₁ s₂ dA w i) ε =
          (profileCoordMap dA 2 (twoRecipientSignComparisonLinearEquiv (k := k) h2 s₁ s₂ w) ε) i)) ∧
  ((∀ a : Fin 9, (concreteNineSL2Words a).det = 1) ∧
    concreteNineSL2GramInt.det ≠ 0 ∧
    (∀ (K : Type) [CommRing K] [IsDomain K], (2 : K) ≠ 0 → (3 : K) ≠ 0 →
      let GK : Fin 9 → Matrix (Fin 2) (Fin 2) K :=
        fun a => (concreteNineSL2Words a).map (Int.castRingHom K)
      ¬ (∀ a : Fin 9,
          ((GK a * unipotentBeltMatrix K).trace) ^ 2 = ((GK a).trace) ^ 2 ∧
            ((GK a * mat2Adj (unipotentBeltMatrix K)).trace) ^ 2 = ((GK a).trace) ^ 2)))

theorem reidemeister3PantsCurrentsAndChargeCableGramAudit_proved :
    Reidemeister3PantsCurrentsAndChargeCableGramAudit :=
  ⟨fun _ _ h t =>
     ⟨⟨reidemeister3_chainHomotopyEquiv h t⟩,
      ⟨reidemeister3_cohomologyLinearEquivs h t⟩⟩,
   fun _ _ h2 Y hE hF hH hMP =>
     (order_one_current_map_injective_on_invariants h2 Y hE hF hH hMP).2,
   fun _ _ _ _ _ _ _ _ dI dC K1 K2 hcomm hdC hdiv =>
     graded_cokernel_leading_derivative_injective dI dC K1 K2 hcomm hdC hdiv,
   ⟨conservedChargeTorsion_two_nsmul_eq_zero, ⟨conservedChargeTorsionEquiv⟩⟩,
   fun _ _ _ _ _ _ _ h2 s₁ s₂ dA hLeib =>
     ⟨⟨twoRecipientSignComparisonRingEquiv h2 s₁ s₂⟩,
      twoRecipientSignComparison_intertwines_differential h2 s₁ s₂ dA hLeib⟩,
   ⟨concreteNineSL2Words_gram_det_ne_zero_and_excludes_belt.{0}.1,
    concreteNineSL2Words_gram_det_ne_zero_and_excludes_belt.{0}.2.1,
    fun _ _ _ h2 h3 =>
      (concreteNineSL2Words_gram_det_ne_zero_and_excludes_belt.2.2 h2 h3).2.2⟩⟩

/-- **Division-Free Deformed `(h, t)` 4D 2-Handle Slide Mapping-Cone Chain-Homotopy Invariance,
Normalized Sewing Bar `H⁰` Injection, Characteristic-Zero Derivation Torus Detection,
Multi-Recipient Joint Tangent vs. Summed Translation Audit, and DVR Good-Reduction Integral
Sign-Profile Descent**
(`HandleSlideAndGlobalSewing.lean`, `X-planar.tex` §5.2 & `X-close.tex` §§11–13). -/
def HandleSlideTwoHandleConeAndGlobalSewingAudit : Prop :=
  (∀ (R : Type) [CommRing R] (A B : ChainComplex3.{0, 0, 0, 0} R) (φ ψ : ChainMap3 A B),
    ChainHomotopy3 φ ψ →
      φ.H0Map = ψ.H0Map ∧
        Nonempty (ChainHomotopyEquiv4 (mappingConeComplex4 φ) (mappingConeComplex4 ψ))) ∧
  (∀ (R : Type) [CommRing R] (h t : R),
    Nonempty (ChainHomotopyEquiv4
      (mappingConeComplex4 (slidBandMergeChainMap h t))
      (mappingConeComplex4 (directBandMergeChainMap h t))) ∧
    Nonempty (ChainHomotopyEquiv4
      (mappingConeComplex4 (directBandSplitChainMap h t))
      (mappingConeComplex4 (slidPostBandSplitChainMap h t))) ∧
    Nonempty (ChainHomotopyEquiv4
      (mappingConeComplex4 (curledFramingBandSplitChainMap h t))
      (mappingConeComplex4 (directBandSplitChainMap h t))) ∧
    Nonempty (((mappingConeComplex4 (slidBandMergeChainMap h t)).H0 ≃ₗ[R]
        (mappingConeComplex4 (directBandMergeChainMap h t)).H0) ×
      ((mappingConeComplex4 (slidBandMergeChainMap h t)).H1 ≃ₗ[R]
        (mappingConeComplex4 (directBandMergeChainMap h t)).H1) ×
      ((mappingConeComplex4 (slidBandMergeChainMap h t)).H2 ≃ₗ[R]
        (mappingConeComplex4 (directBandMergeChainMap h t)).H2) ×
      ((mappingConeComplex4 (slidBandMergeChainMap h t)).H3 ≃ₗ[R]
        (mappingConeComplex4 (directBandMergeChainMap h t)).H3))) ∧
  ((∀ (F' : Type) [CommRing F'] (half : F'), (2 : F') * half = 1 →
      ∀ (c : F'ˣ) (χ : Bool), Nonempty (F' ≃ₗ[F'] seamSectorSubmodule half c χ)) ∧
    (∀ e : QuadExt (ZMod 2) 0 1, e * e = e → e = 0 ∨ e = 1)) ∧
  (∀ (N : ℕ) (H0 H_neg1 : ℕ → Type)
    [∀ n, AddCommGroup (H0 n)] [∀ n, AddCommGroup (H_neg1 n)]
    (step : ∀ n : ℕ, H0 n →+ H0 (n + 1))
    (conn : ∀ n : ℕ, H_neg1 n →+ H0 n),
    ((∀ n : ℕ, n < N → ∀ y : H_neg1 n, y = 0) →
      (∀ n : ℕ, n < N → conn n = 0)) ∧
    ((∀ n : ℕ, n < N → ∀ x : H0 n, step n x = 0 → ∃ y : H_neg1 n, conn n y = x) →
      (∀ n : ℕ, n < N → conn n = 0) →
      (∀ n : ℕ, n < N → Function.Injective (step n)) ∧
        Function.Injective (iteratedStepAddMonoidHom H0 step N))) ∧
  (∀ (k A : Type) [Field k] [CharZero k] [CommRing A] [IsDomain A] [Algebra k A]
    (D : A →ₗ[k] A),
    (∀ x y : A, D (x * y) = D x * y + x * D y) →
    ∀ t : A, D t ≠ 0 →
      (∀ P : Polynomial k, Polynomial.aeval t P = 0 → P = 0) ∧
        LinearIndependent k (fun j : ℕ => t ^ j) ∧
        (∀ (HV HW : Type) [AddCommGroup HV] [Module k HV] [AddCommGroup HW] [Module k HW]
          (α : HV →ₗ[k] HW) (ι : A →ₗ[k] HW),
          Function.Injective ι →
          ∀ (c : ℕ → HV), (∀ j : ℕ, α (c j) = ι (t ^ j)) →
            LinearIndependent k c)) ∧
  (∀ (k : Type) [CommRing k] (m : ℕ)
    (W ΩW : (Fin m → Bool) → Type)
    [∀ χ, AddCommGroup (W χ)] [∀ χ, Module k (W χ)]
    [∀ χ, AddCommGroup (ΩW χ)] [∀ χ, Module k (ΩW χ)]
    (dW : ∀ χ : Fin m → Bool, W χ →ₗ[k] ΩW χ)
    (F : ∀ χ : Fin m → Bool, ℕ → Submodule k (W χ)),
    (∀ (χ : Fin m → Bool) (x : W χ), ∃ n : ℕ, x ∈ F χ n) →
    (∀ (χ : Fin m → Bool) (n : ℕ) (x : W χ),
      x ∈ F χ (n + 1) → dW χ x = 0 → x ∈ F χ n) →
    (∀ χ : Fin m → Bool, χ ≠ allPlusSector m →
      ∀ x : W χ, x ∈ F χ 0 → dW χ x = 0 → x = 0) →
    Nonempty (LinearMap.ker (sectorDirectSumDifferential dW) ≃ₗ[k]
      LinearMap.ker ((dW (allPlusSector m)).domRestrict (F (allPlusSector m) 0)))) ∧
  (∀ (k : Type) [Field k] [CharZero k],
    let P_diff : MvPolynomial (Fin 2) k := MvPolynomial.X 0 - MvPolynomial.X 1
    MvPolynomial.pderiv 0 P_diff + MvPolynomial.pderiv 1 P_diff = 0 ∧
      (¬ ∃ c : k, MvPolynomial.C c = P_diff)) ∧
  ((∀ (V k : Type) [CommRing V] [CommRing k] [Nontrivial k]
      (half : V), (2 : V) * half = 1 → ∀ (x X : Vˣ) (res : V →+* k),
        let u := x * X
        let π_res := quadExtZeroMapRingHom res ((↑u : V) ^ 2)
        let ePlus := seamSectorIdempotent half u true
        let eMinus := seamSectorIdempotent half u false
        π_res ePlus ≠ π_res eMinus ∧
          (∀ c₁ c₂ : k, c₁ • π_res ePlus + c₂ • π_res eMinus = 0 → c₁ = 0 ∧ c₂ = 0)) ∧
    (∀ (V k : Type) [CommRing V] [CommRing k] [IsDomain k],
      (2 : k) ≠ 0 → ∀ (res : V →+* k) (x : V), res x = 0 →
        ∀ w : QuadExt k 0 0, w * w = 1 ↔ w = 1 ∨ w = -1)) ∧
  ((let t1 : Fin 11 → ℚˣ := fun _ => 1
    let bFlip0 : Fin 8 → ℚ := fun i => if i = 0 then -1 else 1
    (∀ i : Fin 8, bFlip0 i ^ 2 = ∏ ℓ ∈ incidentSlots i, (↑(t1 ℓ) : ℚ)) ∧
      seamSignInvolution bFlip0 t1 = -1) ∧
    (∀ (A : Type) [CommRing A] (m : ℕ)
      (b : Fin m → Fin 8 → A) (t : Fin m → Fin 11 → Aˣ),
      (∀ (r : Fin m) (i : Fin 8), (b r i) ^ 2 = ∏ ℓ ∈ incidentSlots i, (↑(t r ℓ) : A)) →
      (∀ r : Fin m, (∏ i : Fin 8, b r i) = (∏ ℓ : Fin 11, (↑(t r ℓ) : A))) →
      ∀ (ε : Fin m → Bool) (r : Fin m),
        seamSignInvolution (cablePairSeamLift (b r) (ε r)) (t r) = 1)) ∧
  (let dM := pantsCurrentTranslation
   let Y := pantsCurrentOp
   let MG0 := pantsG0Invariants
   let dI : MG0 →+ MG0 :=
     { toFun := fun w => ⟨dM w.1, by
         change (fun h => Polynomial.X * w.1.2 h) = 0
         rw [w.2]; funext _; exact mul_zero _⟩
       map_zero' := Subtype.ext (map_zero dM)
       map_add' := fun x y => Subtype.ext (map_add dM x.1 y.1) }
   let dC : (Sl2Gen → PantsCurrentModule) →+ (Sl2Gen → PantsCurrentModule) :=
     { toFun := fun f g => dM (f g)
       map_zero' := by funext _; exact map_zero dM
       map_add' := fun x y => by funext g; exact map_add dM (x g) (y g) }
   let K : MG0 →+ (Sl2Gen → PantsCurrentModule) :=
     { toFun := fun w g => Y 1 g w.1
       map_zero' := by funext g; exact map_zero (Y 1 g)
       map_add' := fun x y => by funext g; exact map_add (Y 1 g) x.1 y.1 }
   ∃ hcomm : dC.comp K = K.comp dI,
     Function.Injective dM ∧
       Function.Injective K ∧
       (∀ w : MG0, K w ∈ dC.range → w ∈ dI.range) ∧
       Nontrivial ((Sl2Gen → PantsCurrentModule) ⧸ K.range) ∧
       Function.Injective (leadingDerivGradedCokernel dI dC K K hcomm)) ∧
  (∀ (R K₀ : Type) [CommRing R] [IsDomain R] [CommRing K₀] [IsDomain K₀],
    (2 : R) ≠ 0 → (2 : K₀) ≠ 0 → (3 : K₀) ≠ 0 →
    ∀ (A B : Matrix (Fin 2) (Fin 2) R) (hA : A.det = 1) (hB : B.det = 1)
      (ev : R →+* K₀),
      A.map ev = !![1, 1; 0, 1] →
      B.map ev = !![1, 0; 1, 1] →
      let GR : Fin 9 → Matrix (Fin 2) (Fin 2) R :=
        fun a => (sl2PairRep hA hB (concreteNineFreeWords a)).val
      (Matrix.of (fun a b : Fin 9 => ((GR a * GR b).trace) ^ 2 - 1)).det ≠ 0 ∧
        ¬ (∀ a : Fin 9,
            ((GR a * unipotentBeltMatrix R).trace) ^ 2 = ((GR a).trace) ^ 2 ∧
              ((GR a * mat2Adj (unipotentBeltMatrix R)).trace) ^ 2 = ((GR a).trace) ^ 2))

theorem handleSlideTwoHandleConeAndGlobalSewingAudit_proved :
    HandleSlideTwoHandleConeAndGlobalSewingAudit :=
  ⟨fun _ _ _ _ _ _ H => ⟨H.H0Map_eq, ⟨mappingCone_chainHomotopyEquiv_of_homotopic H⟩⟩,
   fun _ _ h t =>
     let E := handleSlide_twoHandleCone_chainHomotopyEquiv h t
     ⟨⟨E.1⟩, ⟨E.2.1⟩, ⟨E.2.2⟩, ⟨handleSlide_twoHandleCone_cohomologyLinearEquivs h t⟩⟩,
   ⟨fun _ _ _ h2 c χ => ⟨seamSectorLinearEquiv h2 c χ⟩,
    seamSector_splitting_fails_in_char_two.2.2.2⟩,
   fun N H0 H_neg1 _ _ step conn =>
     skeletal_bar_H0_injective_of_layer_H_neg_one_zero N H0 H_neg1 step conn,
   fun _ _ _ _ _ _ _ D hLeib _ hDt =>
     let h := transcendental_and_torus_detection_of_derivation_ne_zero D hLeib hDt
     ⟨h.1, h.2.1, fun _ _ _ _ _ _ α ι hι c hc => h.2.2 α ι hι c hc⟩,
   fun _ _ _ _ _ _ _ _ _ dW F hexh hpos hoff =>
     ⟨allPlus_sector_filtered_horizontal_equiv dW F hexh hpos hoff⟩,
   fun k _ _ =>
     let h := joint_independent_pderiv_vs_summed_translation_audit.{0, 0}.2 k
     ⟨h.1, h.2.1⟩,
   ⟨fun _ _ _ _ _ _ h2 x X res =>
      let hg := good_reduction_integral_sign_profiles_and_mod_pi_independence h2 x X res
      ⟨hg.2.2.2.2.2.2.2.1, hg.2.2.2.2.2.2.2.2⟩,
    fun _ _ _ _ _ h2 res _ hx0 =>
      (bad_reduction_leg_vanishing_mod_pi_nilpotent_collapse h2 res hx0 1).2.2.2⟩,
   ⟨⟨seam_single_flip_vs_cable_pair_allPlus_invariance.{0}.1.1,
     seam_single_flip_vs_cable_pair_allPlus_invariance.{0}.1.2.1⟩,
    fun _ _ _ b t hb hcal ε r =>
      (seam_single_flip_vs_cable_pair_allPlus_invariance.2 b t hb hcal ε r).2.2⟩,
   concrete_pants_current_extension_discharges_hdiv_and_cokernel_injective,
   fun _ _ _ _ _ _ h2R h2K h3K _ _ hA hB ev hevA hevB =>
     (sl2PairRep_concreteNineFreeWords_specialization_excludes_belt.2
       h2R h2K h3K hA hB ev hevA hevB).2⟩

/-- **Outer-Tangle Koszul Welding, Independently Constructed Non-Strict All-Degree Handle-Slide
Squares, Cochain-SES Connecting Homomorphism & Explicit Iterated Bar Inclusion, Current-Module
Comparison Pullback, and End-to-End `m`-Recipient DVR Bar-`45` `2^m` Dimension Lower Bound**:
settles the Pillar XIV algebraic, homological, and modular-reduction theorems in
`OuterTangleGluingAndModularLowerBound.lean`:
1. Outer-tangle Koszul welding chain-homotopy transfer (`weldedOuterTangle_reidemeister12_equivalences`)
   and 4D 1- and 2-handle uncurled/curled birth-death cancellation
   (`oneTwoHandle_birthDeath_and_curled_cancellation`);
2. Independently constructed pre-slide vs. post-slide 2-handle band maps across 2-crossing R2 and
   3-crossing R3 movies whose comparison squares fail strict equality on chains yet commute up to
   explicit nonzero `ChainHomotopy3` / `ChainHomotopy4`, inducing 4-term mapping-cone
   `ChainHomotopyEquiv4` (`geometricR2BandSlide_mappingCone_chainHomotopyEquiv`,
   `braidBand02_reidemeister3_allDegree_homotopySquare`);
3. Genuine cochain short-exact-sequence snake connecting homomorphism `cochainSESConnectingHom`
   separating `H⁻¹(L) = 0 ⟹ δ = 0` from `ker(ι_*) = im(δ)` (`δ = 0 ⟺ ι_*` injective), proving
   injectivity of the explicit iterated inclusion `iteratedFiltrationLinearMap`, and separating
   `H⁻¹(L) ≠ 0` with `δ = 0` (split extension) from `H⁻¹(L) ≠ 0` with `δ ≠ 0` (acyclic cone);
4. `(K, dM)`-equivariant current-module comparison pullback
   (`graded_current_comparison_pulls_back_hdiv_and_cokernel_equiv`) instantiated on the coupled
   higher-summand `HigherPantsCurrentModule`;
5. Generator-identifying quotient collapse sharpness (`identified_cable_generators_mixed_projectors_vanish`),
   and the end-to-end synthesis of `8`-seam `allPlus` double-seam `{6, 7}` lifts, un-decomposed
   `m`-recipient glued cable algebra `MultiRecipientCable`, concrete DVR `DVRPolyAtZero k`
   (`k[π]_{(π)}`) mod-`π` reduction onto the bivariate Bar-`45` cover, and the explicit
   `iteratedFiltrationLinearMap` sewing bar inclusion yielding `2^m` linearly independent classes
   and `2 ^ m ≤ Module.finrank k ((F N).H2)`. -/
def OuterTangleGluingAndModularLowerBoundAudit : Prop :=
  (∀ (R : Type) [CommRing R] (h t : R) (matE : Fin 2 → Fin 2 → R),
    Nonempty (ChainHomotopyEquiv4
      (weldedOuterCrossingComplex4 (reidemeister2Complex3 R h t) matE)
      (weldedOuterCrossingComplex4 (concentratedComplex3 R (PlanarTwoCircles R)) matE)) ∧
    (planarMergeMap h t).comp (planarCupRightMap h t) = LinearMap.id ∧
    (planarCapRightMap h t).comp (planarSplitMap h t) = LinearMap.id) ∧
  ((∀ (R : Type) [CommRing R] (h t : R),
      Nonempty (ChainHomotopy3
        (geometricPostSlideR2BandMap h t) (transportedPreSlideR2BandMap h t)) ∧
      Nonempty (ChainHomotopyEquiv4
        (mappingConeComplex4 (geometricPostSlideR2BandMap h t))
        (mappingConeComplex4 (geometricPreSlideSplitBandMap h t))) ∧
      Nonempty (ChainHomotopy4
        (braidBand02LeftChainMap4 h t) (transportedBraidBand02RightChainMap4 h t))) ∧
    ((geometricPostSlideR2BandMap (0 : ℤ) 0).fNeg 1 ≠
        (transportedPreSlideR2BandMap (0 : ℤ) 0).fNeg 1 ∧
      (braidBand02LeftChainMap4 (0 : ℤ) 0).f3 (quadTensorPure (h := (0 : ℤ)) (t := 0) 1 1) ≠
        (transportedBraidBand02RightChainMap4 (0 : ℤ) 0).f3
          (quadTensorPure (h := (0 : ℤ)) (t := 0) 1 1))) ∧
  ((∀ (R : Type) [CommRing R] {F E L : ChainComplex4.{0, 0, 0, 0, 0} R}
      (ι : ChainMap4 F E) (π : ChainMap4 E L)
      (hι2 : Function.Injective ι.f2) (hι3 : Function.Injective ι.f3)
      (hπ0 : Function.Surjective π.f0) (hπ1 : Function.Surjective π.f1)
      (hex1 : ∀ y : E.C1, π.f1 y = 0 → ∃ u : F.C1, ι.f1 u = y)
      (hex2 : ∀ v : E.C2, π.f2 v = 0 → ∃ x : F.C2, ι.f2 x = v)
      (_ : ∀ x : F.C2, π.f2 (ι.f2 x) = 0),
      let δ := cochainSESConnectingHom ι π hι2 hι3 hπ0 hπ1 hex1 hex2
      ((∀ z : L.C1, L.d1 z = 0 → ∃ w : L.C0, L.d0 w = z) → δ = 0) ∧
        LinearMap.ker ι.H2Map = LinearMap.range δ ∧
        (δ = 0 ↔ Function.Injective ι.H2Map)) ∧
    (∀ (R : Type) [CommRing R] (N : ℕ) (F L : ℕ → ChainComplex4.{0, 0, 0, 0, 0} R)
      (ι : ∀ n : ℕ, ChainMap4 (F n) (F (n + 1)))
      (π : ∀ n : ℕ, ChainMap4 (F (n + 1)) (L n)),
      (∀ n : ℕ, n < N → Function.Injective (ι n).f2) →
      (∀ n : ℕ, n < N → Function.Surjective (π n).f0) →
      (∀ n : ℕ, n < N → ∀ y : (F (n + 1)).C1, (π n).f1 y = 0 → ∃ u : (F n).C1, (ι n).f1 u = y) →
      (∀ n : ℕ, n < N → ∀ x : (F n).C2, (π n).f2 ((ι n).f2 x) = 0) →
      (∀ n : ℕ, n < N → ∀ z : (L n).C1, (L n).d1 z = 0 → ∃ w : (L n).C0, (L n).d0 w = z) →
      (∀ n : ℕ, n < N → Function.Injective (ι n).H2Map) ∧
        Function.Injective
          (iteratedFiltrationLinearMap (fun n => (F n).H2) (fun n => (ι n).H2Map) N))) ∧
  (∀ (M : Type) [AddCommGroup M] (dM : M →+ M) (MG0 : AddSubgroup M)
    (dI : MG0 →+ MG0), (∀ w : MG0, (dI w).1 = dM w.1) →
    ∀ (K_M : MG0 →+ (Sl2Gen → M)) (dC : (Sl2Gen → M) →+ (Sl2Gen → M)),
      (∀ (f : Sl2Gen → M) (g : Sl2Gen), dC f g = dM (f g)) →
      ∀ (hcomm : dC.comp K_M = K_M.comp dI) (Φ : M →+ PantsCurrentModule),
        (∀ m : M, Φ (dM m) = pantsCurrentTranslation (Φ m)) →
        ∀ (Φ_inv : MG0 ≃+ pantsG0Invariants),
          (∀ w : MG0, (Φ_inv w).1 = Φ w.1) →
          (∀ (w : MG0) (g : Sl2Gen), Φ (K_M w g) = pantsCurrentOp 1 g (Φ_inv w).1) →
          Function.Injective dI ∧
            Function.Injective K_M ∧
            (∀ w : MG0, K_M w ∈ dC.range → w ∈ dI.range) ∧
            (Function.Injective dC →
              Function.Injective (leadingDerivGradedCokernel dI dC K_M K_M hcomm) ∧
                Nonempty (((Sl2Gen → M) ⧸ K_M.range) ≃+
                  (leadingDerivGradedCokernel dI dC K_M K_M hcomm).range))) ∧
  (∀ (A : Type) [CommRing A] [Nontrivial A] (half : A) (h2 : (2 : A) * half = 1) (s : Aˣ),
    let diag := twoRecipientDiagonalQuotientRingHom (s.1 ^ 2)
    let Φ := twoRecipientSignComparisonRingEquiv h2 s s
    diag (⟨half, half * (↑(s⁻¹) : A), 0, 0⟩ : TwoRecipientCable A (s.1 ^ 2) (s.1 ^ 2)) ≠ 0 ∧
      diag (Φ.symm (fun ε => if ε = ![true, false] then 1 else 0)) = 0 ∧
      diag (Φ.symm (fun ε => if ε = ![false, true] then 1 else 0)) = 0) ∧
  (∀ (V k A_V : Type) [CommRing V] [Field k] [CharZero k],
    (∀ c : k, ∃ γ : k, γ ^ 2 = c) →
    ∀ [CommRing A_V] [Algebra V A_V] (half_V : A_V), (2 : A_V) * half_V = 1 →
      ∀ (m : ℕ) (s_V : Fin m → A_Vˣ)
        (b_V : Fin m → Fin 8 → A_V) (t_V : Fin m → Fin 11 → A_Vˣ),
        (∀ (r : Fin m) (i : Fin 8),
          (b_V r i) ^ 2 = ∏ ℓ ∈ incidentSlots i, (↑(t_V r ℓ) : A_V)) →
        (∀ r : Fin m, (∏ i : Fin 8, b_V r i) = (∏ ℓ : Fin 11, (↑(t_V r ℓ) : A_V))) →
        ∀ (resA : A_V →+*
            QuadExt (MvPolynomial (Fin 2) k) 0 (knotBar45BivariatePoly (2 : k) 3 1 2)),
          let F45 := knotBar45BivariatePoly (2 : k) 3 1 2
          let A45 := QuadExt (MvPolynomial (Fin 2) k) 0 F45
          let dBar45 := scaledQuadCoverFirstJetDifferential (MvPolynomial.C (2⁻¹ : k)) F45
            (fun i => (MvPolynomial.pderiv i).toLinearMap)
          let s_k : Fin m → A45ˣ := fun r => Units.map resA.toMonoidHom (s_V r)
          let Ker45 := LinearMap.ker (multiRecipientCableDifferential dBar45 m s_k)
          (∀ (ε : Fin m → Bool) (r : Fin m),
            seamSignInvolution (cablePairSeamLift (b_V r) (ε r)) (t_V r) = 1) ∧
          Module.finrank k Ker45 = 2 ^ m ∧
          (∃ e_ker : (Fin m → Bool) → Ker45,
            LinearIndependent k e_ker ∧
            (∀ (N : ℕ) (F L : ℕ → ChainComplex4.{0, 0, 0, 0, 0} k)
              (ι : ∀ n : ℕ, ChainMap4 (F n) (F (n + 1)))
              (π : ∀ n : ℕ, ChainMap4 (F (n + 1)) (L n)),
              (∀ n : ℕ, n < N → Function.Injective (ι n).f2) →
              (∀ n : ℕ, n < N → Function.Surjective (π n).f0) →
              (∀ n : ℕ, n < N → ∀ y : (F (n + 1)).C1, (π n).f1 y = 0 →
                ∃ u : (F n).C1, (ι n).f1 u = y) →
              (∀ n : ℕ, n < N → ∀ x : (F n).C2, (π n).f2 ((ι n).f2 x) = 0) →
              (∀ n : ℕ, n < N → ∀ z : (L n).C1, (L n).d1 z = 0 →
                ∃ w : (L n).C0, (L n).d0 w = z) →
              ∀ (j₀ : Ker45 →ₗ[k] (F 0).H2), Function.Injective j₀ →
                let sew_N :=
                  iteratedFiltrationLinearMap (fun n => (F n).H2) (fun n => (ι n).H2Map) N
                LinearIndependent k (fun ε : Fin m → Bool => sew_N (j₀ (e_ker ε))) ∧
                  (∀ [Module.Finite k (F N).H2], 2 ^ m ≤ Module.finrank k (F N).H2)))) ∧
  (∀ (k : Type) [Field k] [CharZero k],
    (∀ c : k, ∃ γ : k, γ ^ 2 = c) →
      let resV : DVRPolyAtZero k →+* k := dvrEvalZeroRingHom k
      let π : DVRPolyAtZero k := algebraMap (Polynomial k) (DVRPolyAtZero k) Polynomial.X
      π ≠ 0 ∧ resV π = 0 ∧ ¬ IsUnit π)

theorem outerTangleGluingAndModularLowerBoundAudit_proved :
    OuterTangleGluingAndModularLowerBoundAudit := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ h t matE
    exact ⟨⟨(weldedOuterTangle_reidemeister12_equivalences h t matE).2.2⟩,
      (oneTwoHandle_birthDeath_and_curled_cancellation h t).2.1,
      (oneTwoHandle_birthDeath_and_curled_cancellation h t).2.2.2.1⟩
  · refine ⟨fun _ _ h t => ?_, ?_⟩
    · exact ⟨⟨geometricR2BandSlide_homotopySquare h t⟩,
        ⟨geometricR2BandSlide_mappingCone_chainHomotopyEquiv h t⟩,
        ⟨braidBand02_reidemeister3_allDegree_homotopySquare h t⟩⟩
    · exact ⟨(geometricR2BandSlide_square_nonstrict_and_homotopy_nonzero (0 : ℤ) 0).1,
        (braidBand02_reidemeister3_square_nonstrict_in_degree3 (0 : ℤ) 0).1⟩
  · refine ⟨?_, ?_⟩
    · intro _ _ _ _ _ ι π hι2 hι3 hπ0 hπ1 hex1 hex2 hcomp2
      have hex := cochainSES_ker_H2Map_eq_range_connecting ι π hι2 hι3 hπ0 hπ1 hex1 hex2 hcomp2
      exact ⟨cochainSES_connecting_vanishes_of_H_neg_one_zero ι π hι2 hι3 hπ0 hπ1 hex1 hex2,
        hex.1, hex.2⟩
    · intro _ _ N F L ι π hι2 hπ0 hex1 hcomp2 hL0
      exact cochain_ses_iterated_H0_inclusion_injective N F L ι π hι2 hπ0 hex1 hcomp2 hL0
  · intro _ _ dM MG0 dI hdI K_M dC hdC hcomm Φ hΦ Φ_inv hΦ_inv hΦ_K
    exact graded_current_comparison_pulls_back_hdiv_and_cokernel_equiv
      dM MG0 dI hdI K_M dC hdC hcomm Φ hΦ Φ_inv hΦ_inv hΦ_K
  · intro _ _ _ _ h2 s
    have hc := identified_cable_generators_mixed_projectors_vanish h2 s
    exact ⟨hc.2.1, hc.2.2.2.1, hc.2.2.2.2⟩
  · intro V _ A_V _ _ _ hqc _ _ _ h2_V m s_V b_V t_V hb_sq hcal resA
    let dZero : A_V →ₗ[V] (Unit → A_V) := 0
    have hmain := end_to_end_glued_good_reduction_bar45_seam_2pow_lower_bound
      (V := V) (A_V := A_V) (ι_V := Unit) hqc h2_V m s_V b_V t_V hb_sq hcal dZero
      (fun _ _ _ => by
        dsimp only [dZero]
        simp only [LinearMap.zero_apply, Pi.zero_apply]
        ring)
      resA
    obtain ⟨hfin, ⟨e_ker, _, hlin, hsew⟩⟩ := hmain.2.2.2.2.2.2
    exact ⟨hmain.1, hfin, ⟨e_ker, hlin, hsew⟩⟩
  · intro _ _ _ hqc
    have hdvr := concrete_dvr_bar45_glued_allPlus_2pow_lower_bound hqc 1
    exact ⟨hdvr.1, hdvr.2.1, hdvr.2.2.1⟩

/-- **Multi-Circle Planar Smoothing Hypercube `d² = 0`, Cochain-Level DVR Mod-`π` Universal-Coefficient
& Bockstein Exactness, Integral-Cocycle Bar-`45` `2^m` Lower Bound, and Three-Puncture Two-Cuff
Pair-of-Pants Taylor Current Comparison (Pillar XV)**:
1. Every `n`-crossing multi-circle `PlanarSmoothingCube` (equipped with combinatorial merge/split
   saddle edges and 2D orientable planar face witnesses across arbitrary spectator circles)
   unconditionally satisfies `(C.differential h t) ∘ₗ (C.differential h t) = 0` over every
   commutative ring `R`, concretely realized on the `4`-crossing (`16`-vertex, up to `4`-circle)
   two-Hopf cube `concreteFourCrossingPlanarCube`.
2. Every cochain-level DVR mod-`π` short-exact reduction
   `R_red : DVRModPiCochainReduction resV π C_V C_k` with `π`-torsion-free degree-`+1` cochains
   `C_V.C3` induces an **injective** mod-`π` cohomology map
   `R_red.h2QuotMap : (C_V.H2 ⧸ π • C_V.H2) →ₛₗ[resV] C_k.H2` whose image equals the kernel of the
   Bockstein connecting homomorphism `R_red.bocksteinAddHom`, paired over `DVRPolyAtZero k` with
   both `H³[π] ≠ 0` non-surjectivity on free cochains and `C³ = V/(π)` non-injectivity when
   degree-`+1` `π`-torsion-freeness is dropped.
3. Over `V = DVRPolyAtZero k = k[π]_{(π)}`, `2^m` integral cohomology classes detected integrally
   by the un-decomposed `m`-recipient cable sign projectors push through `R_red.h2QuotMap` to yield
   `2 ^ m ≤ Module.finrank k F0_k.H2` without assuming an abstract special-fiber map `j₀`.
4. On the three-puncture `(0, 1, ∞)` two-cuff pair-of-pants Taylor current module
   `TwoCuffPantsCurrentModule`, Lie-defined `𝔰𝔩₂ × 𝔰𝔩₂` zero-mode invariants equal
   `{m | m.2.1 = 0 ∧ m.2.2 = 0}`, `twoCuffFusionHom` has a nontrivial relative-cuff kernel yet
   intertwines `(X, X + 1)` puncture translations with `pantsCurrentTranslation`, and every
   residue-balanced weight split `w₀ + w₁ = 1` (including `(2, -1)`) discharges `dI` injectivity,
   `K_M` injectivity, `hdiv`, `leadingDerivGradedCokernel` injectivity, and the graded-cokernel
   range isomorphism (`PlanarGraphCubeAndDVRUniversalCoefficients.lean`). -/
def PlanarGraphCubeAndDVRUniversalCoefficientsAudit : Prop :=
  -- 1. Universal n-crossing multi-circle planar smoothing hypercube d² = 0 & 4-crossing witness
  (∀ (R : Type) [CommRing R] (h t : R) (n : ℕ) (C : PlanarSmoothingCube.{0} n),
    (C.differential (R := R) h t).comp (C.differential (R := R) h t) = 0) ∧
  (∀ (R : Type) [CommRing R] (h t : R),
    (concreteFourCrossingPlanarCube.differential (R := R) h t).comp
      (concreteFourCrossingPlanarCube.differential (R := R) h t) = 0) ∧
  -- 2. Cochain-level DVR mod-π cohomology injection & Bockstein exactness (im = ker δ_Bock)
  (∀ (V k : Type) [CommRing V] [CommRing k] (resV : V →+* k) (π : V)
      (C_V : ChainComplex4.{0, 0, 0, 0, 0} V) (C_k : ChainComplex4.{0, 0, 0, 0, 0} k)
      (R_red : DVRModPiCochainReduction resV π C_V C_k)
      (hTF3 : ∀ y : C_V.C3, π • y = 0 → y = 0),
      Function.Injective R_red.h2QuotMap ∧
        (∀ c_k : C_k.H2,
          (∃ q : C_V.H2 ⧸ piSpanSubmodule V π C_V.H2, R_red.h2QuotMap q = c_k) ↔
            R_red.bocksteinAddHom hTF3 c_k = 0)) ∧
  -- 3. Both DVRPolyAtZero k sharpness witnesses (free H³[π] ≠ 0 vs. C³ = V/(π) cochain torsion)
  (∀ (k : Type) [Field k],
    let V := DVRPolyAtZero k
    let resV := dvrEvalZeroRingHom k
    let π : V := algebraMap (Polynomial k) V Polynomial.X
    let C_free : ChainComplex4.{0, 0, 0, 0, 0} V :=
      { C0 := PUnit, C1 := PUnit, C2 := V, C3 := V
        d0 := 0, d1 := 0, d2 := π • LinearMap.id
        d1_comp_d0 := rfl, d2_comp_d1 := by ext; simp }
    let Ck_zero : ChainComplex4.{0, 0, 0, 0, 0} k :=
      { C0 := PUnit, C1 := PUnit, C2 := k, C3 := k
        d0 := 0, d1 := 0, d2 := 0
        d1_comp_d0 := rfl, d2_comp_d1 := rfl }
    let I_pi : Ideal V := Ideal.span {π}
    let C_tor : ChainComplex4.{0, 0, 0, 0, 0} V :=
      { C0 := PUnit, C1 := PUnit, C2 := V, C3 := V ⧸ I_pi
        d0 := 0, d1 := 0, d2 := Submodule.mkQ I_pi
        d1_comp_d0 := rfl, d2_comp_d1 := by ext; simp }
    let Ck_id : ChainComplex4.{0, 0, 0, 0, 0} k :=
      { C0 := PUnit, C1 := PUnit, C2 := k, C3 := k
        d0 := 0, d1 := 0, d2 := LinearMap.id
        d1_comp_d0 := rfl, d2_comp_d1 := by ext; simp }
    (∃ R_red : DVRModPiCochainReduction resV π C_free Ck_zero,
      Function.Injective R_red.h2QuotMap ∧ ¬ Function.Surjective R_red.h2QuotMap) ∧
    (∃ R_red : DVRModPiCochainReduction resV π C_tor Ck_id,
      ¬ Function.Injective R_red.h2QuotMap)) ∧
  -- 4. Concrete DVRPolyAtZero k integral-cocycle Bar-45 2^m dimension lower bound
  (∀ (k : Type) [Field k] [CharZero k],
    (∀ c : k, ∃ γ : k, γ ^ 2 = c) →
    ∀ m : ℕ,
      let F0_V : ChainComplex4.{0, 0, 0, 0, 0} (DVRPolyAtZero k) :=
        { C0 := PUnit, C1 := PUnit, C2 := (Fin m → Bool) → DVRPolyAtZero k, C3 := DVRPolyAtZero k
          d0 := 0, d1 := 0, d2 := 0
          d1_comp_d0 := rfl, d2_comp_d1 := rfl }
      let F0_k : ChainComplex4.{0, 0, 0, 0, 0} k :=
        { C0 := PUnit, C1 := PUnit, C2 := (Fin m → Bool) → k, C3 := k
          d0 := 0, d1 := 0, d2 := 0
          d1_comp_d0 := rfl, d2_comp_d1 := rfl }
      ∃ (R_red : DVRModPiCochainReduction (dvrEvalZeroRingHom k)
          (algebraMap (Polynomial k) (DVRPolyAtZero k) Polynomial.X) F0_V F0_k)
        (c_V : (Fin m → Bool) → F0_V.H2),
        Function.Injective R_red.h2QuotMap ∧
          LinearIndependent k (fun ε : Fin m → Bool => R_red.h2Map (c_V ε)) ∧
          2 ^ m ≤ Module.finrank k F0_k.H2) ∧
  -- 5. Three-puncture (0, 1, ∞) two-cuff pair-of-pants Taylor current comparison & sharpness
  ((∀ m : TwoCuffPantsCurrentModule, m ∈ twoCuffLieInvariants ↔ m.2.1 = 0 ∧ m.2.2 = 0) ∧
    (∃ m_rel : TwoCuffPantsCurrentModule, m_rel ≠ 0 ∧ twoCuffFusionHom m_rel = 0) ∧
    (∀ (w₀ w₁ : ℤ), w₀ + w₁ = 1 →
      let K_M : twoCuffLieInvariants →+ (Sl2Gen → TwoCuffPantsCurrentModule) :=
        { toFun := fun w g => twoCuffOrderOneOp w₀ w₁ g w.1
          map_zero' := by funext g; exact map_zero (twoCuffOrderOneOp w₀ w₁ g)
          map_add' := fun x y => by funext g; exact map_add (twoCuffOrderOneOp w₀ w₁ g) x.1 y.1 }
      let dC : (Sl2Gen → TwoCuffPantsCurrentModule) →+ (Sl2Gen → TwoCuffPantsCurrentModule) :=
        { toFun := fun f g => twoCuffTranslation (f g)
          map_zero' := by funext _; exact map_zero twoCuffTranslation
          map_add' := fun x y => by funext g; exact map_add twoCuffTranslation (x g) (y g) }
      Function.Injective K_M ∧ Function.Injective dC))

theorem planarGraphCubeAndDVRUniversalCoefficientsAudit_proved :
    PlanarGraphCubeAndDVRUniversalCoefficientsAudit := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ h t _ C
    exact planarSmoothingCube_differential_sq_zero h t C
  · intro _ _ h t
    exact concreteFourCrossingPlanarCube_d_sq_zero h t
  · intro _ _ _ _ _ _ _ _ R_red hTF3
    exact ⟨dvrModPiH2QuotMap_injective R_red hTF3,
      dvrModPi_range_eq_ker_bockstein R_red hTF3⟩
  · intro k _
    obtain ⟨R1, _, h1_inj, h1_nsurj, _⟩ := dvr_free_H3_torsion_breaks_modPi_surjectivity k
    obtain ⟨R2, _, h2_ninj⟩ := dvr_C3_cochain_torsion_breaks_modPi_injectivity k
    exact ⟨⟨R1, h1_inj, h1_nsurj⟩, ⟨R2, h2_ninj⟩⟩
  · intro _ _ _ hqc m
    exact concrete_dvr_integral_cocycles_bar45_sewed_2pow_lower_bound hqc m
  · refine ⟨mem_twoCuffLieInvariants_iff, ?_, ?_⟩
    · exact (twoCuffPants_residueBalanced_discharges_hdiv_and_cokernel_equiv 2 (-1) (by omega)).1
    · intro w₀ w₁ hw
      have hp := twoCuffPants_residueBalanced_discharges_hdiv_and_cokernel_equiv w₀ w₁ hw
      obtain ⟨_, _, hKM, _, _, _⟩ := hp.2.2.2
      exact ⟨hKM, hp.2.2.1⟩

/-- **All-Degree Reidemeister-III Two-Arc Biequivariance & 5-Term Koszul Outer-Tangle Welding,
Spectator-Circle `MultiCircleState` Reidemeister Lifting, Derived `ker Φ` Current Translation
Injectivity & Zero-Translation Sharpness, Division-Free Cleared Integral Quadratic-Cover Derivation &
Mod-`π` Gauss–Manin Intertwining, and Explicit `8`-Seam Glued Volume Eigenspace + Nonzero-Derivation
`DVRPolyAtZero k` `2^m` Synthesis**
(`OuterR3WeldingAndIntegralDerivationSeamBridge.lean`). -/
def OuterR3WeldingAndIntegralDerivationSeamBridgeAudit : Prop :=
  -- 1. All-degree two-arc biequivariance of R3 & 5-term Koszul outer-tangle R3 welding
  (∀ (R : Type) [CommRing R] (h t : R) (a b : QuadExt R h t),
    Nonempty (EquivariantChainHomotopyEquiv4
      (reidemeister3LeftOuterEndo4 h t a b)
      (reidemeister3RightOuterEndo4 h t a b)
      (reidemeister3_chainHomotopyEquiv h t))) ∧
  (∀ (R : Type) [CommRing R] (h t : R) (I₀ I₁ : Type) [Fintype I₀] (matE : I₁ → I₀ → R),
    Nonempty (ChainHomotopyEquiv5
      (weldedOuterCrossingComplex5 (reidemeister3LeftComplex4 R h t) matE)
      (weldedOuterCrossingComplex5 (reidemeister3RightComplex4 R h t) matE))) ∧
  -- 2. Spectator-circle MultiCircleState saddle intertwining across arbitrary spectator types
  (∀ (R : Type) [CommRing R] (h t : R) (I_spec : Type) [DecidableEq I_spec]
    (f : MultiCircleState R (Fin 2 ⊕ I_spec)) (σ_spec : I_spec → Bool),
    multiCircleFin1Equiv h t
        (multiCircleSpectatorSplitEquiv R (Fin 1) I_spec
          (multiCircleMerge h t (Sum.map (fun _ => (0 : Fin 1)) id)
            (Sum.inl 0) (Sum.inl 1) (Sum.inl 0) f) σ_spec) =
      planarMergeMap h t
        (multiCircleFin2Equiv R
          (multiCircleSpectatorSplitEquiv R (Fin 2) I_spec f σ_spec))) ∧
  -- 3. Derived dC injectivity on TwoCuffPantsCurrentModule vs. zero-translation summand counterexample
  ((∀ (w₀ w₁ : ℤ), w₀ + w₁ = 1 →
      (∀ m : TwoCuffPantsCurrentModule,
        twoCuffFusionHom m = 0 → twoCuffTranslation m = 0 → m = 0)) ∧
    (let M_bad := PantsCurrentModule × ℤ
     let dM_bad : M_bad →+ M_bad :=
       { toFun := fun p => (pantsCurrentTranslation p.1, 0)
         map_zero' := by apply Prod.ext; exact map_zero pantsCurrentTranslation; rfl
         map_add' := fun x y => Prod.ext (map_add pantsCurrentTranslation x.1 y.1) rfl }
     let dC_bad : (Sl2Gen → M_bad) →+ (Sl2Gen → M_bad) :=
       { toFun := fun f g => dM_bad (f g)
         map_zero' := by funext _; exact map_zero dM_bad
         map_add' := fun x y => by funext g; exact map_add dM_bad (x g) (y g) }
     ¬ Function.Injective dC_bad)) ∧
  -- 4. Division-free cleared quadratic-cover derivation Leibniz, base-change intertwining, & Bar-45 constants
  ((∀ (R : Type) [CommRing R] (F : MvPolynomial (Fin 2) R) (i : Fin 2)
      (x y : QuadExt (MvPolynomial (Fin 2) R) 0 F),
      clearedQuadCoverDerivation F (x * y) i =
        clearedQuadCoverDerivation F x i * y + x * clearedQuadCoverDerivation F y i) ∧
    (∀ (k : Type) [Field k] [CharZero k],
      (∀ c : k, ∃ γ : k, γ ^ 2 = c) →
      let F45 := knotBar45BivariatePoly (2 : k) 3 1 2
      let D45 := clearedQuadCoverDerivation F45
      D45 ⟨MvPolynomial.X 0, 0⟩ 0 ≠ 0 ∧
        D45 ⟨MvPolynomial.X 1, 0⟩ 1 ≠ 0 ∧
        (∀ x : QuadExt (MvPolynomial (Fin 2) k) 0 F45,
          D45 x = 0 ↔ ∃ c : k, x = ⟨MvPolynomial.C c, 0⟩))) ∧
  -- 5. Explicit 8-seam cable volume eigenspace sharpness & concrete DVRPolyAtZero k nonzero-derivation synthesis
  (∀ (k : Type) [Field k] [CharZero k],
    (∀ c : k, ∃ γ : k, γ ^ 2 = c) →
    ∀ m : ℕ,
      let resV := dvrEvalZeroRingHom k
      let π : DVRPolyAtZero k := algebraMap (Polynomial k) (DVRPolyAtZero k) Polynomial.X
      let ι_kV : k →+* DVRPolyAtZero k :=
        (algebraMap (Polynomial k) (DVRPolyAtZero k)).comp Polynomial.C
      let F45_k := knotBar45BivariatePoly (2 : k) 3 1 2
      let F45_V : MvPolynomial (Fin 2) (DVRPolyAtZero k) :=
        MvPolynomial.map ι_kV F45_k + MvPolynomial.C π * MvPolynomial.X 0
      π ≠ 0 ∧
        resV π = 0 ∧
        ¬ IsUnit π ∧
        ∃ (w_V : (DVRPolyAtZero k)ˣ)
          (htf : ∀ v : DVRPolyAtZero k, π * v = 0 → v = 0)
          (hFV_red : MvPolynomial.map resV F45_V = F45_k),
          w_V.1 = ι_kV 2 + π ∧
            resV w_V.1 = 2 ∧
            NonzeroDerivationDVRSynthesisProp resV π ι_kV htf w_V F45_V hFV_red m)

theorem outerR3WeldingAndIntegralDerivationSeamBridgeAudit_proved :
    OuterR3WeldingAndIntegralDerivationSeamBridgeAudit := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ h t a b
    exact ⟨reidemeister3_allDegree_twoArc_biequivariant h t a b⟩
  · intro _ _ h t _ _ _ matE
    exact ⟨weldedOuterTangle_reidemeister3_chainHomotopyEquiv5 h t matE⟩
  · intro _ _ h t I_spec _ f σ_spec
    exact multiCircleMerge_spectator_intertwines_planarMerge h t I_spec f σ_spec
  · refine ⟨fun w₀ w₁ hw => (twoCuffPants_ker_translation_derives_dC_and_cokernel_equiv w₀ w₁ hw).1, ?_⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, hnot_dC, _⟩ :=
      current_comparison_zero_translation_summand_breaks_dC_and_cokernel_injectivity
    exact hnot_dC
  · exact ⟨fun _ _ F i x y => clearedQuadCoverDerivation_leibniz F i x y,
      fun _ _ _ hqc => clearedBar45Derivation_ker_eq_constants hqc⟩
  · intro _ _ _ hqc m
    exact concrete_dvr_nonzero_derivation_nontrivial_units_sewed_bockstein_2pow_lower_bound hqc m

/-- **4D Handlebody Half-Slot / Polygon Orbit Decomposition & Unique `(+1, -1, -1, -1)` Bar Fiber-Sign
Forcing, Cap-Only `H₁(G_Y; ℤ/2ℤ)` Odd-Cycle Seam-Sign Flip vs. `Bar 67` / 4-Bar Parity Rigidity,
Exterior Handlebody `SL₂`-Trace-Even (`ς = +1`, `dim = 2^m`) vs. Orientation-Odd (`ς = -1`, `= ⊥`)
Calibration Dichotomy, Oriented Seam Boundary Sum-Zero & Relative Lift Obstruction, and Arbitrary
`r`-Crossing Iterated Outer-Tangle Koszul Welding**
(`GlobalSeamHandlebodyAndMultiOuterWelding.lean`). -/
def GlobalSeamHandlebodyAndMultiOuterWeldingAudit : Prop :=
  -- 1. 22-half-slot cap/bar involutions & unique (+1, -1, -1, -1) bar fiber-sign monodromy forcing
  (Function.Injective halfSlotData ∧
    (∀ ε : Fin 4 → Bool,
      (∀ j : Fin 4, polygonMonodromyParam ε j = (1 : Matrix (Fin 2) (Fin 2) ℤ)) ↔
        ε = canonicalBarFiberSigns) ∧
    (∏ b : Fin 4, (boolSign (canonicalBarFiberSigns b) : ℤ)) = -1) ∧
  -- 2. Cap-only H₁(G_Y; ℤ/2ℤ) ≅ (ℤ/2ℤ)^4 odd-cycle flip vs. Bar 67 & 4-bar parity rigidity
  (Module.finrank (ZMod 2) SeamGraphCycleSubmodule = 4 ∧
    (∀ c : SeamGraphCycleSubmodule, (∑ ℓ : Fin 11, c.1 ℓ) = c.1 1 + c.1 7) ∧
    (∀ c : Fin 11 → ZMod 2,
      (c ∈ SeamGraphCycleSubmodule ∧ isBarParityMatchedMod2 c) ↔ c = 0) ∧
    (∀ (A : Type) [CommRing A] (b : Fin 8 → A) (t : Fin 11 → Aˣ),
      (∀ i : Fin 8, (b i) ^ 2 = ∏ ℓ ∈ incidentSlots i, (↑(t ℓ) : A)) →
      (let t' := twistSlotsByFlip t oddFiveCycleFlip
       (∀ i : Fin 8, (b i) ^ 2 = ∏ ℓ ∈ incidentSlots i, (↑(t' ℓ) : A)) ∧
         seamSignInvolution b t' = -seamSignInvolution b t))) ∧
  -- 3. 4D handlebody + 4-polygon exterior seam calibration dichotomy (χ(-1) = +1 vs. χ(-1) = -1)
  (∀ (k : Type) [Field k] [CharZero k],
    (∀ c : k, ∃ γ : k, γ ^ 2 = c) →
    ∀ (m : ℕ),
      let F45 := knotBar45BivariatePoly (2 : k) 3 1 2
      let A45 := QuadExt (MvPolynomial (Fin 2) k) 0 F45
      let half45 : A45 := QuadExt.ofBase (MvPolynomial.C (2⁻¹ : k))
      let dBar45 := scaledQuadCoverFirstJetDifferential (k := k) (MvPolynomial.C (2⁻¹ : k)) F45
        (fun i : Fin 2 => (MvPolynomial.pderiv i).toLinearMap)
      ∀ (h2 : (2 : A45) * half45 = 1) (s : Fin m → A45ˣ)
        (T : Fin m → Fin 4 → A45ˣ) (η : Fin m → Fin 11 → A45ˣ)
        (c03 c12 c45 θc : Fin m → A45)
        (_hc03 : ∀ r, (c03 r) ^ 2 = (↑(T r 0) : A45))
        (_hc12 : ∀ r, (c12 r) ^ 2 = (↑(T r 1) : A45))
        (_hc45 : ∀ r, (c45 r) ^ 2 = (↑(T r 3) : A45))
        (_hθc : ∀ r, (θc r) ^ 2 = (↑(T r 0) : A45) * (↑(T r 2) : A45))
        (sheet : Fin m → Fin 4 → Bool),
        Module.finrank k (allPlusHorizontalSubmodule (k := k) h2 dBar45 m s
          (fun r => exteriorHandlebodySeamTuple (T r) (η r) (c03 r) (c12 r) (c45 r) (θc r)
            (sheet r) true)
          (fun r => exteriorSlotUnits (T r) (η r))) = 2 ^ m ∧
        (0 < m →
          allPlusHorizontalSubmodule (k := k) h2 dBar45 m s
            (fun r => exteriorHandlebodySeamTuple (T r) (η r) (c03 r) (c12 r) (c45 r) (θc r)
              (sheet r) false)
            (fun r => exteriorSlotUnits (T r) (η r)) = ⊥)) ∧
  -- 4. Oriented seam boundary 2-chain cancellation ∑ ∂[S_i] = 0 across all 11 slot tori
  (∀ ℓ : Fin 11,
    (Finset.univ.filter (fun i : Fin 8 => seamOrientedBoundary2Chain i ℓ = 1)).card = 1 ∧
      (Finset.univ.filter (fun i : Fin 8 => seamOrientedBoundary2Chain i ℓ = -1)).card = 1 ∧
      ∑ i : Fin 8, seamOrientedBoundary2Chain i ℓ = 0) ∧
  -- 5. Arbitrary r-crossing iterated outer-tangle R3 & 4D handle-slide Koszul welding + 2^m indexing
  (∀ (R : Type) [CommRing R] (h t : R) (r m : ℕ) (a b : Fin r → QuadExt R h t),
    Nonempty (NatChainHomotopyEquiv
      (indexedTensorNatComplex (Fin m → Bool)
        (iteratedOuterWeldedComplex r
          (chainComplex4ToNat (reidemeister3LeftComplex4 R h t))
          (fun i => chainEndo4ToNat (reidemeister3LeftOuterEndo4 h t (a i) (b i)))
          (fun i j n => reidemeister3LeftOuterEndo4_comm h t (a i) (b i) (a j) (b j) n)))
      (indexedTensorNatComplex (Fin m → Bool)
        (iteratedOuterWeldedComplex r
          (chainComplex4ToNat (reidemeister3RightComplex4 R h t))
          (fun i => chainEndo4ToNat (reidemeister3RightOuterEndo4 h t (a i) (b i)))
          (fun i j n => reidemeister3RightOuterEndo4_comm h t (a i) (b i) (a j) (b j) n))))) ∧
  (∀ (R : Type) [CommRing R] (h t : R) (r m : ℕ) (c : Fin r → R),
    Nonempty (NatChainHomotopyEquiv
      (indexedTensorNatComplex (Fin m → Bool)
        (iteratedOuterWeldedComplex r
          (chainComplex4ToNat (mappingConeComplex4 (slidBandMergeChainMap h t)))
          (fun i => chainEndo4ToNat (scalarChainEndo4 _ (c i)))
          (fun i j n => scalarChainEndo4_nat_comm _ (c i) (c j) n)))
      (indexedTensorNatComplex (Fin m → Bool)
        (iteratedOuterWeldedComplex r
          (chainComplex4ToNat (mappingConeComplex4 (directBandMergeChainMap h t)))
          (fun i => chainEndo4ToNat (scalarChainEndo4 _ (c i)))
          (fun i j n => scalarChainEndo4_nat_comm _ (c i) (c j) n))))) ∧
  -- 6. Validated planar saddle edges (excluding 1 → 1 self-merges), two-arc circle-changing outer R3 welding,
  --    non-split cochain-SES sewing, and nonzero-differential + nontrivial-coboundary Gauss-Manin DVR 2^m package
  (∀ (n : ℕ), IsEmpty (ValidPlanarSaddleEdge (Fin n) (Fin n))) ∧
  (∀ (R : Type) [CommRing R] (h t : R),
    Nonempty (NatChainHomotopyEquiv
      (twoStateOuterCone
        (outerCircleMergeNatMap
          (C := chainComplex4ToNat (reidemeister3LeftComplex4 R h t))
          (chainEndo4ToNat (reidemeister3LeftOuterEndo4 h t QuadExt.gen 1))))
      (twoStateOuterCone
        (outerCircleMergeNatMap
          (C := chainComplex4ToNat (reidemeister3RightComplex4 R h t))
          (chainEndo4ToNat (reidemeister3RightOuterEndo4 h t QuadExt.gen 1)))))) ∧
  (∀ (k : Type) [Field k] [CharZero k],
    (∀ c : k, ∃ γ : k, γ ^ 2 = c) →
    ∀ (m : ℕ),
      let V := DVRPolyAtZero k
      let resV := dvrEvalZeroRingHom k
      let π : V := algebraMap (Polynomial k) V Polynomial.X
      let ι_kV : k →+* V := (algebraMap (Polynomial k) V).comp Polynomial.C
      let F45_k := knotBar45BivariatePoly (2 : k) 3 1 2
      let F45_V : MvPolynomial (Fin 2) V :=
        MvPolynomial.map ι_kV F45_k + MvPolynomial.C π * MvPolynomial.X 0
      π ≠ 0 ∧ resV π = 0 ∧ ¬ IsUnit π ∧
        ∃ (w_V : Vˣ) (hFV_red : MvPolynomial.map resV F45_V = F45_k),
          w_V.1 = ι_kV 2 + π ∧ resV w_V.1 = 2 ∧
            Nonempty (GaussManinNonSplitDVRPackage resV π ι_kV w_V F45_V F45_k hFV_red m))

theorem globalSeamHandlebodyAndMultiOuterWeldingAudit_proved :
    GlobalSeamHandlebodyAndMultiOuterWeldingAudit := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨halfSlot_polygon_orbit_decomposition.1,
      unique_bar_fiber_signs_forcing_polygon_monodromy.2.1,
      unique_bar_fiber_signs_forcing_polygon_monodromy.2.2.2.1⟩
  · refine ⟨seamGraphCycleSubmodule_finrank_and_cable_parity.1,
      seamGraphCycleSubmodule_finrank_and_cable_parity.2,
      cableBar67_kills_odd_cycles_and_fourBars_trivialize_cycles.2, ?_⟩
    intro _ _ b t hsq
    have h := cap_only_odd_cycle_preserves_squares_flips_seamSignInvolution.{0, 0}.1 b t hsq
    exact ⟨h.1, h.2.1⟩
  · intro _ _ _ hqc m
    exact exterior_handlebody_polygon_seam_calibration_dichotomy.{0, 0}.2 hqc m
  · exact oriented_seam_boundaries_sum_zero_and_relative_lift_obstruction.{0, 0, 0, 0, 0}.1
  · intro _ _ h t r m a b
    exact ⟨allPlusIndexed_natChainHomotopyEquiv (Fin m → Bool)
      (iteratedOuterTangle_reidemeister3_chainHomotopyEquiv h t r a b)⟩
  · intro _ _ h t r m c
    exact ⟨allPlusIndexed_natChainHomotopyEquiv (Fin m → Bool)
      (iteratedOuterTangle_handleSlide_chainHomotopyEquiv h t r c)⟩
  · intro n
    exact validPlanarSaddleEdge_self_isEmpty (Fin n)
  · intro R _ h t
    exact ⟨outerCircleMergeSaddle_reidemeister3_chainHomotopyEquiv (R := R) h t⟩
  · intro k _ _ hqc m
    exact concrete_dvr_gaussManin_nonSplit_sewed_2pow_lower_bound (k := k) hqc m

section PillarXVIII
open scoped Manifold ContDiff BigOperators

/-- **Pillar XVIII Umbrella Audit (`SmoothDiffeomorphismAndLasagnaFunctoriality.lean`)**:
1. Explicit orientation-reversing (`det = -1`) `C^∞` hyperplane reflection self-diffeomorphism
   `standardSphere4MirrorDiffeomorph : StandardSphere 4 ≃ₘ⟮𝓡 4, 𝓡 4⟯ StandardSphere 4` (`≠ refl`,
   order-2 involution) and connectedness of `StandardSphere 4`;
2. Single-orientation `ExoticFourSphere` separation criterion
   `exoticFourSphere_of_orientPresDiffeomorphInvariant` (ruling out both orientation-preserving and
   orientation-reversing `C^∞` diffeomorphisms to `𝕊⁴`) contrasted with the chiral unoriented
   non-separation sharpness witness `chiral_orientPresInvariant_fails_unoriented_separation`;
3. Genuine `C^∞` `SmoothLasagnaFunctorPackage` end-to-end bridge to Pillar XVII's non-split DVR
   Gauss–Manin `2^m` package (`smoothLasagna_wired_to_gaussManin_nonSplit_dvr_exotic_family`),
   homotopy-invariance barrier (`homotopyInvariant_smoothLasagnaFunctor_cannot_detect_exoticFourSphere`),
   and unconditional inhabitedness on genuine Mathlib Hausdorff `C^∞` 4-manifolds
   (`genuineCInfManifold_smoothLasagnaFunctor_inhabited`);
4. Movie-move `-1` holonomy colimit collapse (`lasagnaColimit_subsingleton_of_neg_one_holonomy`),
   groupoid `1`-cocycle renormalization (`cocycle_trivializable_iff_trivial_loop_holonomy`),
   Kirby 2-handle slide unimodular determinant & framing law (`kirbySlide_preserves_det_and_framing_law`),
   and writhe-framing renormalization descending `(gmSewedExtK ... m).H2` of dimension `2^m`
   (`kirbyWritheFraming_renormalization_descends_gaussManin_2pow`). -/
def SmoothDiffeomorphismAndLasagnaFunctorialityAudit : Prop :=
  -- 1. Explicit C^∞ orientation-reversing self-diffeomorphism of StandardSphere 4 (det = -1)
  (LinearMap.det mirrorE5CLM.toLinearMap = -1 ∧
    standardSphere4MirrorDiffeomorph.trans standardSphere4MirrorDiffeomorph =
      standardSphere4DiffeomorphRefl ∧
    standardSphere4MirrorDiffeomorph ≠ standardSphere4DiffeomorphRefl) ∧
  -- 2. Chiral unoriented non-separation sharpness witness
  (∃ (Obj : Type) (inv : Obj → Bool → ℕ × ℕ)
      (Diffeo : Obj → Obj → Type) (preservesOrient : ∀ {X Y}, Diffeo X Y → Bool)
      (W₁ W₂ : Obj),
      (∀ {X Y} (φ : Diffeo X Y) (o : Bool),
        inv X o = inv Y (if preservesOrient φ then o else !o)) ∧
      (∀ X o, inv X (!o) = (inv X o).swap) ∧
      inv W₁ true ≠ inv W₂ true ∧
      Nonempty (Diffeo W₁ W₂)) ∧
  -- 3. Homotopy-invariance barrier & unconditional C^∞ 4-manifold inhabitedness wired to Gauss-Manin DVR 2^m
  (∀ (k : Type) [Field k] {Ball4 : Type} {fam : SmoothClosed4ManifoldFamily Ball4}
      (pkg : SmoothLasagnaFunctorPackage.{0, 0} k fam),
    (∀ {U V : Ball4},
      Nonempty (ContinuousMap.HomotopyEquiv (fam.close4 U) (fam.close4 V)) →
        Module.finrank k (pkg.H U) = Module.finrank k (pkg.H V)) →
    ∀ (X : Ball4),
      Nonempty (ContinuousMap.HomotopyEquiv (fam.close4 X) (StandardSphere 4)) →
      Module.finrank k (pkg.H X) = 1 ∧ ¬ (2 ≤ Module.finrank k (pkg.H X))) ∧
  (∀ (k : Type) [Field k] [CharZero k],
    (∀ c : k, ∃ γ : k, γ ^ 2 = c) →
    let pkg := locConstSmoothLasagnaFunctorPackage k
    let X₁ : MultiComponentBall4 := .balls 2 (by decide)
    (∀ m : ℕ, 2 ^ m ≤
      Module.finrank k (pkg.H (iterBdySum pkg.toSkeinLasagnaSystem m X₁))) ∧
    (∀ {m₁ m₂ : ℕ}, m₁ ≠ m₂ →
      IsEmpty (multiComponentSmooth4Family.close4
          (iterBdySum pkg.toSkeinLasagnaSystem m₁ X₁) ≃ₘ⟮𝓡 4, 𝓡 4⟯
        multiComponentSmooth4Family.close4
          (iterBdySum pkg.toSkeinLasagnaSystem m₂ X₁)))) ∧
  -- 4. Movie-move -1 holonomy colimit collapse & Kirby handle-slide framing/renormalization descent of 2^m
  (∀ (k : Type) [Field k] [CharZero k] (V : Type) [AddCommGroup V] [Module k V]
      (χ : Unit → k),
    χ () = -1 → Subsingleton (lasagnaCoinvariantQuotient k V χ)) ∧
  (∀ {n : ℕ} (P : KirbyHandlePresentation n) (i j : Fin n),
    i ≠ j → ∀ (ε δw : ℤ), ε ^ 2 = 1 →
    (P.slide i j ε δw).linking.det = P.linking.det ∧
      (P.slide i j ε δw).framing i = P.framing i + P.framing j + 2 * ε * P.linking i j) ∧
  (∀ (k : Type) [Field k] [CharZero k],
    (∀ c : k, ∃ γ : k, γ ^ 2 = c) →
    ∀ {n : ℕ} (P : KirbyHandlePresentation n) (i : Fin n) (α : kˣ),
      α ≠ 1 → ∀ (m : ℕ),
      rawBlackboardPhase α (P.r1WritheShift i 1) ≠ rawBlackboardPhase α P ∧
      (∀ δ : ℤ,
        renormalizedKirbyPhase α (P.r1WritheShift i δ) = renormalizedKirbyPhase α P ∧
          renormalizedKirbyPhase α P = α ^ (∑ j : Fin n, P.framing j)))

theorem smoothDiffeomorphismAndLasagnaFunctorialityAudit_proved :
    SmoothDiffeomorphismAndLasagnaFunctorialityAudit := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨mirrorE5CLM_det, standardSphere4MirrorDiffeomorph_trans_self,
      standardSphere4MirrorDiffeomorph_ne_refl⟩
  · exact chiral_orientPresInvariant_fails_unoriented_separation
  · intro k _ Ball4 fam pkg hhom X hheq
    exact homotopyInvariant_smoothLasagnaFunctor_cannot_detect_exoticFourSphere.{0, 0} pkg hhom X hheq
  · intro k _ _ hqc
    exact genuineCInfManifold_smoothLasagnaFunctor_inhabited hqc
  · intro k _ _ V _ _ χ hχ
    have : Invertible (2 : k) := invertibleOfNonzero (two_ne_zero' k)
    exact (lasagnaColimit_subsingleton_of_neg_one_holonomy (V := V) χ hχ).2
  · intro n P i j hij ε δw hε
    exact kirbySlide_preserves_det_and_framing_law P i j hij ε δw hε
  · intro k _ _ hqc n P i α hα m
    have h := kirbyWritheFraming_renormalization_descends_gaussManin_2pow hqc P i α hα m
    exact ⟨h.1, h.2.1⟩

end PillarXVIII

/-! ## Pillar XIX: `T² × I` Cylinder Dehn-Twist Sign Audit, Unconditional Cellular Relative Cochains,
Intrinsic Zero-Auxiliary-Factor Seam Gauss–Manin DVR `2^m` Package, and Multi-Crossing
Circle-Reindexing Outer Saddle Hypercubes -/

section PillarXIX

/-- Umbrella audit bundle for Pillar XIX (`CylinderDehnTransportAndSubcubeSaddleGluing.lean`):
1. `SL₂(ℤ)` Dehn-twist factorization `matchMatrix k 1 = T_a^{-k} S`, `matchMatrix k (-1) = (-I₂) · matchMatrix k 1`
   across the `3` negative-fiber handlebody bars (`matchMatrix_dehnTwist_factorization`), Fricke torus cubic
   Dehn-twist invariance & `-I₂` identity (`frickeDehn_preserves_cubic_and_halfTurn_id`), and Clark–Morrison–Walker
   parallel-sheet `-I₂` cylinder transport dichotomy (`(+1)³ = +1` on `oppositeParallelPairClass` vs.
   `(-1)³ = -1` on `coOrientedParallelPairClass`, `cylinderHalfTurn_eigenvalue_dichotomy_across_three_negative_bars`).
2. Unconditional cellular relative cochain exactness `ker δ_O = im res_O⁰`, `ker δ_Z = im res_Z⁰ = ker d_Y⁰`,
   vanishing on `1_Y`, and non-vacuity obstruction `δ_O(bar12SignFlipSeamCochain) ≠ 0` when `(2 : R) ≠ 0`
   (`unconditional_cellular_relative_lift_exactness_and_obstruction`, zero `_hexO` / `_hexZ` hypotheses).
3. Intrinsic zero-auxiliary-factor seam-gluing + Gauss–Manin DVR mod-`π` reduction & non-split sewing `2^m`
   package over `DVRPolyAtZero k` (`concrete_dvr_intrinsicSeam_gaussManin_nonSplit_2pow_lower_bound`).
4. Non-scalar `a ∈ QuadExt R h t` boundary-arc `0` equivariance of 4D 2-handle band-slide mapping cones
   (`handleSlide_twoHandleCone_leftArc_equivariant`) and arbitrary `r`-crossing (`2^r`-vertex)
   `ValidPlanarSaddleEdge`-backed circle-reindexing outer saddle hypercube chain-homotopy equivalences
   across both 3-crossing deformed `(h, t)` Reidemeister III and 4D 2-handle slides
   (`outerCubeEdgeValidPlanarSaddle`, `iteratedCircleReindexingOuterTangle_reidemeister3_chainHomotopyEquiv`,
   `iteratedCircleReindexingOuterTangle_handleSlide_chainHomotopyEquiv`). -/
def CylinderDehnTransportAndSubcubeSaddleGluingAudit : Prop :=
  -- 1. SL2(Z) Dehn-twist factorization & CMW cylinder -I2 (+1)^3 vs (-1)^3 transport dichotomy
  ((∀ k : ℤ, matchMatrix k 1 = dehnTwistANegPow k * sl2QuarterTurnWord) ∧
    (∀ k : ℤ, matchMatrix k (-1) = sl2HalfTurnWord * matchMatrix k 1) ∧
    sl2HalfTurnWord = -(1 : Matrix (Fin 2) (Fin 2) ℤ) ∧
    (Finset.univ.filter (fun b : Fin 4 => canonicalBarFiberSigns b = false)).card = 3 ∧
    derivedCylinderNegBarSign true = true ∧
    derivedCylinderNegBarSign false = false) ∧
  (∀ (R : Type) [CommRing R] (h t : R),
    (cylinderHalfTurnPairTransport h t)^[3] (oppositeParallelPairClass h t) =
        oppositeParallelPairClass h t ∧
      (cylinderHalfTurnPairTransport h t)^[3] (coOrientedParallelPairClass h t) =
        -coOrientedParallelPairClass h t) ∧
  -- 2. Unconditional cellular relative cochain exactness & lift obstruction (zero _hexO/_hexZ)
  (∀ (R : Type) [CommRing R],
    LinearMap.ker (cellularLiftObstructionO R) = LinearMap.range (cellularResO0 R) ∧
      LinearMap.ker (cellularLiftObstructionZ R) = LinearMap.range (cellularResZ0 R) ∧
      LinearMap.range (cellularResZ0 R) = LinearMap.ker (cellularCoboundaryY0 R) ∧
      cellularLiftObstructionO R (constantSeamCochainY R) = 0 ∧
      cellularLiftObstructionZ R (constantSeamCochainY R) = 0 ∧
      ((2 : R) ≠ 0 → cellularLiftObstructionO R (bar12SignFlipSeamCochain R) ≠ 0)) ∧
  -- 3. Intrinsic zero-auxiliary-factor DVR seam + Gauss-Manin non-split 2^m package over DVRPolyAtZero k
  (∀ (k : Type) [Field k] [CharZero k],
    (∀ c : k, ∃ γ : k, γ ^ 2 = c) →
    ∀ (m : ℕ),
      let V := DVRPolyAtZero k
      let resV := dvrEvalZeroRingHom k
      let π : V := algebraMap (Polynomial k) V Polynomial.X
      let ι_kV : k →+* V := (algebraMap (Polynomial k) V).comp Polynomial.C
      let F45_k := knotBar45BivariatePoly (2 : k) 3 1 2
      let F45_V : MvPolynomial (Fin 2) V :=
        MvPolynomial.map ι_kV F45_k + MvPolynomial.C π * MvPolynomial.X 0
      ∃ (w_V : Vˣ) (hFV_red : MvPolynomial.map resV F45_V = F45_k),
        Nonempty (IntrinsicSeamGaussManinDVRPackage resV π ι_kV w_V F45_V F45_k hFV_red m)) ∧
  -- 4. Non-scalar 2-handle slide boundary-arc equivariance & r-crossing circle-reindexing outer saddle cube
  (∀ (R : Type) [CommRing R] (h t : R) (a : QuadExt R h t),
    EquivariantChainHomotopyEquiv4
      (slidBandMergeOuterEndo4 h t a)
      (directBandMergeOuterEndo4 h t a)
      (handleSlide_twoHandleCone_chainHomotopyEquiv h t).1) ∧
  (∀ (c₀ r : ℕ) (polarity v : Fin r → Bool) (k : Fin r),
    v k = false →
    Nonempty (ValidPlanarSaddleEdge
      (Fin (outerCubeVertexCircles c₀ polarity v))
      (Fin (outerCubeVertexCircles c₀ polarity (Function.update v k true))))) ∧
  (∀ (R : Type) [CommRing R] (h t : R) (r m : ℕ) (polarity : Fin r → Bool),
    let xh : QuadExt R h t := QuadExt.gen - QuadExt.ofBase h
    Nonempty (NatChainHomotopyEquiv
      (iteratedCircleSaddleCube r polarity
        (chainComplex4ToNat (reidemeister3LeftComplex4 R h t))
        (chainEndo4ToNat (reidemeister3LeftOuterEndo4 h t QuadExt.gen 1))
        (chainEndo4ToNat (reidemeister3LeftOuterEndo4 h t xh 1))
        (reidemeister3LeftOuterEndo4_comm h t QuadExt.gen 1 xh 1))
      (iteratedCircleSaddleCube r polarity
        (chainComplex4ToNat (reidemeister3RightComplex4 R h t))
        (chainEndo4ToNat (reidemeister3RightOuterEndo4 h t QuadExt.gen 1))
        (chainEndo4ToNat (reidemeister3RightOuterEndo4 h t xh 1))
        (reidemeister3RightOuterEndo4_comm h t QuadExt.gen 1 xh 1))) ∧
    Nonempty (NatChainHomotopyEquiv
      (indexedTensorNatComplex (Fin m → Bool)
        (iteratedCircleSaddleCube r polarity
          (chainComplex4ToNat (mappingConeComplex4 (slidBandMergeChainMap h t)))
          (chainEndo4ToNat (slidBandMergeOuterEndo4 h t QuadExt.gen))
          (chainEndo4ToNat (slidBandMergeOuterEndo4 h t xh))
          (slidBandMergeOuterEndo4_comm h t QuadExt.gen xh)))
      (indexedTensorNatComplex (Fin m → Bool)
        (iteratedCircleSaddleCube r polarity
          (chainComplex4ToNat (mappingConeComplex4 (directBandMergeChainMap h t)))
          (chainEndo4ToNat (directBandMergeOuterEndo4 h t QuadExt.gen))
          (chainEndo4ToNat (directBandMergeOuterEndo4 h t xh))
          (directBandMergeOuterEndo4_comm h t QuadExt.gen xh)))))

theorem cylinderDehnTransportAndSubcubeSaddleGluingAudit_proved :
    CylinderDehnTransportAndSubcubeSaddleGluingAudit := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := matchMatrix_dehnTwist_factorization
    have hd := derivedCylinderNegBarSign_eq
    exact ⟨h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2, hd.1, hd.2⟩
  · intro R _ h t
    have hc := cylinderHalfTurn_eigenvalue_dichotomy_across_three_negative_bars (R := R) h t
    exact ⟨hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2⟩
  · intro R _
    have hu := unconditional_cellular_relative_lift_exactness_and_obstruction R
    exact ⟨hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.2.1, hu.2.2.2.2.2.1, hu.2.2.2.2.2.2⟩
  · intro k _ _ hqc m
    obtain ⟨_, _, _, w_V, hFV_red, _, _, hpkg⟩ :=
      concrete_dvr_intrinsicSeam_gaussManin_nonSplit_2pow_lower_bound hqc m
    exact ⟨w_V, hFV_red, hpkg⟩
  · intro R _ h t a
    exact handleSlide_twoHandleCone_leftArc_equivariant h t a
  · intro c₀ r polarity v k hvk
    exact ⟨outerCubeEdgeValidPlanarSaddle c₀ polarity v k hvk⟩
  · intro R _ h t r m polarity
    exact ⟨⟨iteratedCircleReindexingOuterTangle_reidemeister3_chainHomotopyEquiv h t r polarity⟩,
      ⟨(iteratedCircleReindexingOuterTangle_handleSlide_chainHomotopyEquiv h t r m polarity).2⟩⟩

end PillarXIX

section PillarXX

/-- **Pillar XX Synthesis (`TorusNeckCuttingAndPlanarDiagramCompiler.lean`)**:
1. Homological null-bordism (`nullBordantParallelTorusPair_iff_oppositeOrientation`), oriented
   annulus neck-cutting selecting `oppositeParallelPairClass` (`+1` half-turn sector, CMW torus
   closure `2`) over `coOrientedParallelPairClass` (`-1` half-turn sector), and explicit separation
   of `H⁰(Y)` connecting homomorphisms (`= 0` on connected `Y`) from `C⁰(Y)` cochain extension
   (`bar12SignFlipSeamCochain R ∉ ker d_Y⁰`).
2. Parameter-free `8`-seam Gauss–Manin complex `geometricSeamGaussManinComplex4` (zero `χ_even`
   flag) wired directly to geometric torus neck-cutting over `DVRPolyAtZero k`
   (`GeometricTorusSeamDVRPackage`) and the scope-separation audit of remaining geometric hypotheses
   on `locConstSmoothLasagnaFunctorPackage`.
3. Positional `Fin.last` mixed `(merge, split)` non-commutativity counterexample over `ℤ` at
   `h = t = 0`, crossing-tagged `outerTaggedMixed2CrossingCube : PlanarSmoothingCube 2`, and strict
   degreewise `NatChainIso` between `iteratedCircleSaddleCube 2 ![false, true]` and
   `planarSmoothingCubeToNatComplex`.
4. General `n`-crossing checkerboard planar link diagram-to-hypercube compiler
   (`perm_mul_swap_surgery_dichotomy`, `CheckerboardLinkDiagram.toSymmetricCube`,
   `compiledDiagramDifferential_sq_zero`), concrete Hopf link (`n = 2`), trefoil knot (`n = 3`),
   and `(2, 4)`-torus link (`n = 4`) smoothings, and non-bipartite `1`-crossing virtual Möbius
   `1 → 1` self-saddle sharpness. -/
def TorusNeckCuttingAndPlanarDiagramCompilerAudit : Prop :=
  -- 1. Torus null-bordism, oriented annulus neck-cutting (+1 sector), and H^0 connecting vs C^0 lift
  ((∀ (pq : ℤ × ℤ), pq ≠ (0, 0) → ∀ (ε₀ ε₁ : Bool),
      parallelTorusPairHomologyClass pq ε₀ ε₁ = (0, 0) ↔ ε₁ = !ε₀) ∧
    (∀ (R : Type) [CommRing R] (h t : R),
      annularNeckCuttingPairState h t true = oppositeParallelPairClass h t ∧
        annularNeckCuttingPairState h t false = coOrientedParallelPairClass h t ∧
        cmwOrientedTorusClosureEval h t (annularNeckCuttingPairState h t true) = 2 ∧
        (cylinderHalfTurnPairTransport h t)^[3] (annularNeckCuttingPairState h t true) =
          annularNeckCuttingPairState h t true ∧
        (cylinderHalfTurnPairTransport h t)^[3] (annularNeckCuttingPairState h t false) =
          -annularNeckCuttingPairState h t false) ∧
    (∀ (R : Type) [CommRing R],
      cellularConnectingH0O R = 0 ∧
        cellularConnectingH0Z R = 0 ∧
        (Nontrivial R →
          bar12SignFlipSeamCochain R ∉ LinearMap.ker (cellularCoboundaryY0 R)))) ∧
  -- 2. Parameter-free 8-seam DVR 2^m vs 0 dichotomy & SmoothLasagnaFunctorPackage scope audit
  ((∀ (k : Type) [Field k] [CharZero k],
      (∀ c : k, ∃ γ : k, γ ^ 2 = c) →
      ∀ (m : ℕ),
        let V := DVRPolyAtZero k
        let resV := dvrEvalZeroRingHom k
        let π : V := algebraMap (Polynomial k) V Polynomial.X
        let ι_kV : k →+* V := (algebraMap (Polynomial k) V).comp Polynomial.C
        let F45_k := knotBar45BivariatePoly (2 : k) 3 1 2
        let F45_V : MvPolynomial (Fin 2) V :=
          MvPolynomial.map ι_kV F45_k + MvPolynomial.C π * MvPolynomial.X 0
        ∃ (w_V : Vˣ) (hFV_red : MvPolynomial.map resV F45_V = F45_k),
          Nonempty (GeometricTorusSeamDVRPackage resV π ι_kV w_V F45_V F45_k hFV_red m)) ∧
    (∀ (k : Type) [Field k] (W : Type) [AddCommGroup W] [Module k W],
      Module.finrank k W = 2 →
      let pkg := locConstSmoothLasagnaFunctorPackage k
      ∀ X₁ : MultiComponentBall4,
        Nonempty (ContinuousMap.HomotopyEquiv
          (multiComponentSmooth4Family.close4 X₁) (StandardSphere 4)) →
        Module.finrank k (pkg.H X₁) = 1 ∧
          ¬ ∃ ev : W →ₗ[k] pkg.H X₁, Function.Injective ev)) ∧
  -- 3. Positional Fin.last mixed-face counterexample & crossing-tagged NatChainIso
  (((validPlanarSplitFin 0).toPlanarSaddleEdge.eval (0 : ℤ) 0).comp
      ((validPlanarMergeFin 0).toPlanarSaddleEdge.eval 0 0) ≠
    ((validPlanarMergeFin 1).toPlanarSaddleEdge.eval (0 : ℤ) 0).comp
      ((validPlanarSplitFin 1).toPlanarSaddleEdge.eval 0 0) ∧
    (∀ (R : Type) [CommRing R] (h t : R),
      Nonempty (NatChainIso
        (iteratedCircleSaddleCube 2 ![false, true]
          (singleCircleDeg0NatComplex R h t)
          (singleCircleEndo R h t ⟨0, 1⟩)
          (singleCircleEndo R h t ⟨-h, 1⟩)
          (singleCircleEndo_comm R h t ⟨0, 1⟩ ⟨-h, 1⟩))
        (planarSmoothingCubeToNatComplex (outerTaggedMixed2CrossingCube 0) h t)))) ∧
  -- 4. Bipartite diagram-to-cube compiler, Hopf/trefoil/(2,4)-torus links, and virtual Möbius sharpness
  ((∀ {m : ℕ} (π : Equiv.Perm (Fin m)) (a b : Fin m), a ≠ b →
      ((cycleRepOf (π * Equiv.swap a b) a = cycleRepOf (π * Equiv.swap a b) b) ↔
        cycleRepOf π a ≠ cycleRepOf π b)) ∧
    (∀ (R : Type) [CommRing R] (h t : R) {n m : ℕ} (D : CheckerboardLinkDiagram n m),
      (D.toSymmetricCube.differential (R := R) h t).comp
        (D.toSymmetricCube.differential (R := R) h t) = 0) ∧
    smoothedCircleCount hopfLinkDiagram ![false, false] = 2 ∧
    smoothedCircleCount hopfLinkDiagram ![true, true] = 2 ∧
    smoothedCircleCount trefoilKnotDiagram ![false, false, false] = 2 ∧
    smoothedCircleCount trefoilKnotDiagram ![true, true, true] = 3 ∧
    smoothedCircleCount torus24LinkDiagram ![false, false, false, false] = 2 ∧
    smoothedCircleCount torus24LinkDiagram ![true, true, true, true] = 4 ∧
    ¬ ∃ col : Fin 4 → Bool,
      ∀ x : Fin 4,
        col ((Equiv.swap 0 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4)) x) = !col x ∧
          col ((Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) x) = !col x ∧
          col ((Equiv.swap 0 3 * Equiv.swap 1 2 : Equiv.Perm (Fin 4)) x) = !col x)

theorem torusNeckCuttingAndPlanarDiagramCompilerAudit_proved :
    TorusNeckCuttingAndPlanarDiagramCompilerAudit := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact nullBordantParallelTorusPair_iff_oppositeOrientation
  · intro R _ h t
    have ha := orientedAnnulusNeckCutting_selects_plusOne_halfTurn_sector (R := R) h t
    exact ⟨ha.1, ha.2.1, ha.2.2.2.1, ha.2.2.2.2.2.1, ha.2.2.2.2.2.2.1⟩
  · intro R _
    have hc := cellular_H0_connecting_vs_C0_extension_dichotomy R
    exact ⟨hc.1, hc.2.1, hc.2.2.1⟩
  · intro k _ _ hqc m
    obtain ⟨_, _, _, w_V, hFV_red, _, _, hpkg⟩ :=
      geometric_torus_to_dvr_full_H2_2pow_vs_zero_dichotomy hqc m
    exact ⟨w_V, hFV_red, hpkg⟩
  · intro k _ W _ _ hW
    exact (smoothLasagna_remaining_geometric_hypotheses_audit k hW).1
  · exact untaggedFinLast_mixedFace_counterexample.2.2.2.2
  · intro R _ h t
    exact ⟨mixed2Crossing_iteratedCone_iso_planarSmoothingCube R h t⟩
  · intro m π a b hab
    exact perm_mul_swap_surgery_dichotomy π a b hab
  · intro R _ h t n m D
    exact compiledDiagramDifferential_sq_zero h t D
  · exact (hopfLinkDiagram_circleCounts_and_d_sq_zero (0 : ℤ) 0).1
  · exact (hopfLinkDiagram_circleCounts_and_d_sq_zero (0 : ℤ) 0).2.2.2.1
  · exact (trefoilKnotDiagram_circleCounts_and_d_sq_zero (0 : ℤ) 0).1
  · exact (trefoilKnotDiagram_circleCounts_and_d_sq_zero (0 : ℤ) 0).2.2.2.2.2.2.2.1
  · exact (torus24LinkDiagram_circleCounts_and_d_sq_zero (0 : ℤ) 0).1
  · exact (torus24LinkDiagram_circleCounts_and_d_sq_zero (0 : ℤ) 0).2.2.1
  · exact virtualMoebius1Crossing_selfSaddle_sharpness.2.2

end PillarXX

namespace PillarXXI

/-- **Pillar XXI Audit — General-`n` Compiled Planar Diagram Reidemeister I–II–III Chain-Homotopy
Invariance, Disjoint-Union `H⁰` Künneth Injectivity, Hopf `oppositeParallelPairClass` Cocycle vs.
Kirby 2-Handle Slide `H⁰` Non-Invariance (`2 ≠ 4`), `12 × 12` Unimodular Marked-Exterior Gram
Presentation (`det = 1`), and Two-Factor Kirby-to-Smooth-4-Manifold Bridge**:
1. Over *every* commutative ring `R` and arbitrary deformed Frobenius parameters `h, t : R`, the
   general `n`-crossing compiled planar diagram complex `D.toNatCochainComplex R h t` satisfies
   two-sided chain-homotopy equivalences under Reidemeister I (right unshifted, left `[+1]`),
   Reidemeister II (bigon `[+1]`), and Reidemeister III (`D.r3BraidLeft ≃_h D.r3BraidRight`).
2. Over *every* field `k` and arbitrary `h, t : k`, the degree-`0` Künneth map
   `H⁰(D₁) ⊗_k H⁰(D₂) →ₗ[k] H⁰(D₁ ⊔ D₂)` is injective (`finrank H⁰(D₁) * finrank H⁰(D₂) ≤ finrank H⁰(D₁ ⊔ D₂)`).
3. `hopfOppositePairCochain` (`X ⊗ 1 - 1 ⊗ X`) lies in `H⁰(hopfLinkDiagram; R, h, t)` over every
   commutative ring `R`, `H⁰(hopfLinkDiagram; R, h, t) ≃ₗ[R] (Fin 2 → R)`, and sliding component `1`
   over component `0` in `hopfPlumbingPresentation` transforms `linking = !![1, 1; 1, 0]` (`det = -1`)
   into `!![1, 0; 0, -1]` (`twoUnlinkDiagram`, `finrank_k H⁰ = 4 ≠ 2`), certifying why raw diagram
   `H⁰` is not invariant under Kirby 2-handle slides without belt-disk / handle-slide quotienting.
4. `markedExteriorGramKirbyPresentation` (`12 × 12` `Bᵀ * B`) satisfies `det = 1`, and any
   `KirbyRealizedLasagnaBridge` over a quadratically closed characteristic-zero field `k` yields
   `2^m ≤ finrank_k H(X₁^{♮ m})`, pairwise smooth non-diffeomorphism, and `ExoticFourSphere`. -/
def DiagramReidemeisterAndKirbyEvaluationAudit : Prop :=
  -- 1. General-n Reidemeister I, II, III chain-homotopy equivalences over every CommRing R
  (∀ (R : Type) [CommRing R] (h t : R),
    (∀ {n m : ℕ} (D : CheckerboardLinkDiagram n m) (d₀ : Fin m) (hd₀ : IsCrossingFreeDart D d₀),
      Nonempty (NatChainHomotopyEquiv
        ((D.r1RightCurl d₀ hd₀).toNatCochainComplex R h t)
        (D.toNatCochainComplex R h t))) ∧
    (∀ {n m : ℕ} (D : CheckerboardLinkDiagram n m) (d₀ : Fin m) (hd₀ : IsCrossingFreeDart D d₀),
      Nonempty (NatChainHomotopyEquiv
        ((D.r1LeftCurl d₀ hd₀).toNatCochainComplex R h t)
        (shiftSuccNatComplex (D.toNatCochainComplex R h t)))) ∧
    (∀ {n m : ℕ} (D : CheckerboardLinkDiagram n m) (a b : Fin m) (hab : a ≠ b)
        (ha : IsCrossingFreeDart D a) (hb : IsCrossingFreeDart D b),
      Nonempty (NatChainHomotopyEquiv
        ((D.r2BigonPoke a b hab ha hb).toNatCochainComplex R h t)
        (shiftSuccNatComplex (D.toNatCochainComplex R h t)))) ∧
    (∀ {n m : ℕ} (D : CheckerboardLinkDiagram n m) (a b c : Fin m)
        (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
        (ha : IsCrossingFreeDart D a) (hb : IsCrossingFreeDart D b) (hc : IsCrossingFreeDart D c),
      Nonempty (NatChainHomotopyEquiv
        ((D.r3BraidLeft a b c hab hac hbc ha hb hc).toNatCochainComplex R h t)
        ((D.r3BraidRight a b c hab hac hbc ha hb hc).toNatCochainComplex R h t)))) ∧
  -- 2. Degree-0 Künneth injectivity on disjoint unions D₁ ⊔ D₂ over every field k
  (∀ (k : Type) [Field k] (h t : k) {n₁ m₁ n₂ m₂ : ℕ}
      (D₁ : CheckerboardLinkDiagram n₁ m₁) (D₂ : CheckerboardLinkDiagram n₂ m₂),
    Function.Injective (disjointUnionHZeroKunneth k h t D₁ D₂) ∧
      Module.finrank k (D₁.toNatCochainComplex k h t).HZero *
        Module.finrank k (D₂.toNatCochainComplex k h t).HZero ≤
        Module.finrank k ((D₁.disjointUnion D₂).toNatCochainComplex k h t).HZero) ∧
  -- 3. Universal Hopf opposite-pair cocycle, rank-2 H⁰(hopfLinkDiagram), and Kirby slide 2 ≠ 4 sharpness
  ((∀ (R : Type) [CommRing R] (h t : R),
      hopfOppositePairCochain R h t ∈ (hopfLinkDiagram.toNatCochainComplex R h t).HZero ∧
        Nonempty ((hopfLinkDiagram.toNatCochainComplex R h t).HZero ≃ₗ[R] (Fin 2 → R))) ∧
    (∀ (k : Type) [Field k] (h t : k),
      hopfPlumbingPresentation.linking.det = -1 ∧
        slidUnlinkPresentation.linking = !![(1 : ℤ), 0; 0, -1] ∧
        Module.finrank k (hopfLinkDiagram.toNatCochainComplex k h t).HZero = 2 ∧
        Module.finrank k (twoUnlinkDiagram.toNatCochainComplex k h t).HZero = 4)) ∧
  -- 4. Unimodular 12 × 12 Gram presentation (det = 1) & two-factor Kirby-to-smooth-manifold bridge
  (markedExteriorGramKirbyPresentation.linking.det = 1 ∧
    (∀ (k : Type) [Field k] [CharZero k],
      (∀ c : k, ∃ γ : k, γ ^ 2 = c) →
      ∀ {Ball4 : Type} {fam : SmoothClosed4ManifoldFamily Ball4}
        {pkg : SmoothLasagnaFunctorPackage.{0, 0} k fam}
        (B : KirbyRealizedLasagnaBridge.{0} k fam pkg),
        (∀ m : ℕ, 2 ^ m ≤
          Module.finrank k (pkg.H (iterBdySum pkg.toSkeinLasagnaSystem m B.smoothSeed))) ∧
        (∀ {m : ℕ}, 1 ≤ m →
          ExoticFourSphere (fam.close4 (iterBdySum pkg.toSkeinLasagnaSystem m B.smoothSeed)) ∧
            ¬ SmoothPoincareConjecture4D)))

theorem diagramReidemeisterAndKirbyEvaluationAudit_proved :
    DiagramReidemeisterAndKirbyEvaluationAudit := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro R _ h t
    exact compiledPlanarLinkDiagram_reidemeister123_invariance_summary R h t
  · intro k _ h t n₁ m₁ n₂ m₂ D₁ D₂
    exact ⟨disjointUnionHZeroKunneth_injective k h t D₁ D₂,
           disjointUnion_HZero_finrank_mul_le k h t D₁ D₂⟩
  · intro R _ h t
    exact ⟨hopfOppositePairCochain_mem_HZero R h t, ⟨hopfHZeroEquiv R h t⟩⟩
  · intro k _ h t
    obtain ⟨hd, hs, _, h2, h4, _⟩ := raw_HZero_kirby_handleSlide_nonInvariance_sharpness k h t
    exact ⟨hd, hs, h2, h4⟩
  · exact markedExteriorGramKirbyPresentation_det_eq_one
  · intro k _ _ hqc Ball4 fam pkg B
    have hbr := (kirbyToSmoothManifold_exact_bridge_decomposition k hqc).2.2.2 B
    exact ⟨hbr.1, hbr.2.2⟩

/-- **Early Draft Feedback #13 Resolution Audit — Compressible `D² × S¹` Meridian Filling
Counterexample vs. Incompressible `T² × [0, 1]` Bar-Cylinder Forcing, Direct Two-Class Linear
Independence Evaluation, Unshifted Split-R1 `H⁰ = 0` Sharpness, and Crossing-Sign `(n₊, n₋)`
Writhe-Normalized `ℤ`-Graded Reidemeister I±, II, III Invariance**:
1. Two co-oriented meridians `(1, 0)` on `T² = ∂(D² × S¹)` have `(2, 0) ≠ (0, 0)` in `H₁(T²; ℤ)`
   yet vanish in `H₁(D² × S¹; ℤ)`, whereas on every 4D bar cylinder `B_{ij} ≅ T² × [0, 1]`
   (`det_matchMatrix = 1`) vanishing of `matchMatrixH1Map k ε (parallelTorusPairHomologyClass pq ε₀ ε₁)`
   for `pq ≠ (0, 0)` holds iff `ε₁ = !ε₀`.
2. Direct `k`-linear independence `LinearIndependent k ![ev c_plus, ev c_minus]` of two classes
   from `(geometricHandlebodySewedExtK ... true 1).H2` in `W` directly implies `Function.Injective ev`
   without `evalInj_of_finrank_two`.
3. Counit left-inverse implies `Function.Injective (planarSplitMap h t)` and raw unshifted
   `H⁰(oneUnknotDiagram.r1LeftCurl) ≇ H⁰(oneUnknotDiagram)` over every nontrivial commutative ring.
4. Crossing-sign writhe normalization `C^i(D) = C_raw^{i + n₋(D)}(D)` induces `H^i_ℤ ≃ₗ[R] H^i_ℤ`
   across **every integer degree `i ∈ ℤ`** for **all four** oriented Reidemeister moves (R1+, R1-,
   R2, R3), while separating `posOrientedHopfDiagram` (`writhe = +2`, `ZH 0 ≃ R²`, `ZH (-2) = 0`)
   from `negOrientedHopfDiagram` (`writhe = -2`, `ZH (-2) ≃ R²`). -/
def WritheNormalizedAndIncompressibleFillingAudit : Prop :=
  -- 1. Solid-torus meridian filling counterexample vs. bar-cylinder SL₂(ℤ) incompressibility
  ((parallelTorusPairHomologyClass (1, 0) true true = (2, 0) ∧
      solidTorusH1Inclusion (parallelTorusPairHomologyClass (1, 0) true true) = 0) ∧
    (∀ (k ε : ℤ), ε ^ 2 = 1 → ∀ (pq : ℤ × ℤ), pq ≠ (0, 0) →
      ∀ ε₀ ε₁ : Bool,
        matchMatrixH1Map k ε (parallelTorusPairHomologyClass pq ε₀ ε₁) = (0, 0) ↔ ε₁ = !ε₀)) ∧
  -- 2. Direct two-class linear independence implies injectivity
  (∀ (k : Type) [Field k] (U W : Type) [AddCommGroup U] [Module k U]
      [AddCommGroup W] [Module k W],
    Module.finrank k U = 2 →
    ∀ (ev : U →ₗ[k] W) (c_plus c_minus : U),
      LinearIndependent k ![ev c_plus, ev c_minus] → Function.Injective ev) ∧
  -- 3. Counit injectivity of planarSplitMap & unshifted split-R1 H⁰ non-equivalence
  (∀ (R : Type) [CommRing R] [Nontrivial R] (h t : R),
    Function.Injective (planarSplitMap (R := R) h t) ∧
      ¬ Nonempty
        (((oneUnknotDiagram.r1LeftCurl 0 (fun i => Fin.elim0 i)).toNatCochainComplex R h t).HZero ≃ₗ[R]
          (oneUnknotDiagram.toNatCochainComplex R h t).HZero)) ∧
  -- 4. Writhe-normalized ℤ-graded Reidemeister I±, II, III invariance across all i ∈ ℤ + Hopf writhe check
  (∀ (R : Type) [CommRing R] (h t : R),
    (∀ {n m : ℕ} (D : OrientedCheckerboardLinkDiagram n m) (d₀ : Fin m)
        (hd₀ : IsCrossingFreeDart D.diagram d₀) (i : ℤ),
      Nonempty (((D.orientedR1Pos d₀ hd₀).toZKhovanovComplex R h t).ZH i ≃ₗ[R]
        (D.toZKhovanovComplex R h t).ZH i) ∧
      Nonempty (((D.orientedR1Neg d₀ hd₀).toZKhovanovComplex R h t).ZH i ≃ₗ[R]
        (D.toZKhovanovComplex R h t).ZH i)) ∧
    (∀ {n m : ℕ} (D : OrientedCheckerboardLinkDiagram n m) (a b : Fin m) (hab : a ≠ b)
        (ha : IsCrossingFreeDart D.diagram a) (hb : IsCrossingFreeDart D.diagram b) (i : ℤ),
      Nonempty (((D.orientedR2Bigon a b hab ha hb).toZKhovanovComplex R h t).ZH i ≃ₗ[R]
        (D.toZKhovanovComplex R h t).ZH i)) ∧
    (∀ {n m : ℕ} (D : OrientedCheckerboardLinkDiagram n m) (a b c : Fin m)
        (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
        (ha : IsCrossingFreeDart D.diagram a) (hb : IsCrossingFreeDart D.diagram b)
        (hc : IsCrossingFreeDart D.diagram c) (s₁ s₂ s₃ : Bool) (i : ℤ),
      Nonempty
        (((D.orientedR3BraidLeft a b c hab hac hbc ha hb hc s₁ s₂ s₃).toZKhovanovComplex R h t).ZH i ≃ₗ[R]
         ((D.orientedR3BraidRight a b c hab hac hbc ha hb hc s₁ s₂ s₃).toZKhovanovComplex R h t).ZH i)) ∧
    (posOrientedHopfDiagram.writhe = 2 ∧
      negOrientedHopfDiagram.writhe = -2 ∧
      Nonempty ((posOrientedHopfDiagram.toZKhovanovComplex R h t).ZH 0 ≃ₗ[R] (Fin 2 → R)) ∧
      (∀ z : (posOrientedHopfDiagram.toZKhovanovComplex R h t).ZH (-2), z = 0) ∧
      Nonempty ((negOrientedHopfDiagram.toZKhovanovComplex R h t).ZH (-2) ≃ₗ[R] (Fin 2 → R))))

theorem writheNormalizedAndIncompressibleFillingAudit_proved :
    WritheNormalizedAndIncompressibleFillingAudit := by
  refine ⟨⟨⟨solidTorusMeridianFilling_coOriented_counterexample.1,
            solidTorusMeridianFilling_coOriented_counterexample.2.2⟩,
           fun k ε hε pq hpq =>
             (barCylinder_matchMatrix_incompressible_forces_oppositeOrientation k ε hε pq hpq).2⟩,
          ?_, ?_, ?_⟩
  · intro k _ U W _ _ _ _ hdim ev cp cm hind
    exact (injective_of_two_mapped_classes_linearIndependent hdim ev cp cm hind).2
  · intro R _ _ h t
    exact ⟨(planarSplitMap_injective_of_counit R h t).1,
           oneUnknot_r1LeftCurl_no_unshifted_HZero_equiv R h t⟩
  · intro R _ h t
    obtain ⟨hr1p, hr1n, hr2, hr3⟩ := orientedDiagram_reidemeister123_zGraded_invariance R h t
    exact ⟨fun D d₀ hd₀ i => ⟨hr1p D d₀ hd₀ i, hr1n D d₀ hd₀ i⟩,
           hr2, hr3, orientedHopf_pos_vs_neg_zGraded_cohomology R h t⟩

end PillarXXI

section PillarXXII

open scoped TensorProduct Manifold ContDiff

/-- **Pillar XXII & Early Draft Feedback #14 Synthesis — All-Degree Disjoint-Union Künneth Product,
2-Handle Belt-Disk Resolution of `2 ≠ 4`, Geometric Half-Edge Strand Orientations, Whitehead `lk = 0`
Sharpness, and Infinite-Dimensional Lasagna Functors Coupled to Kirby Realizations**:
1. All-degree Koszul-signed cochain Leibniz law `d(x ⊔ y) = (dx ⊔ y) + (-1)^p (x ⊔ dy)` and
   induced Künneth product `H^p(D₁) ⊗_R H^q(D₂) →ₗ[R] H^{p+q}(D₁ ⊔ D₂)` over every commutative ring `R`.
2. 2-handle belt-disk / band-saddle mapping-cone resolution of the `2 ≠ 4` Hopf-to-2-unlink Kirby slide
   discrepancy (`hopfToSlidUnlinkBeltConeHZeroEquiv`, `finrank = 2` on both sides, while raw `twoUnlinkDiagram`
   has `finrank = 4`), plus `H¹(hopfLinkDiagram) = 0`.
3. Geometric half-edge strand orientations (`vertexMatch_involutive`, `derivedIsPositive`) forcing
   R1+ `↦ true`, R1- `↦ false`, R2 `↦ opposite`, trefoil `writhe = +3`, and the `5`-crossing
   `2`-component Whitehead link (`2·lk = 0`, `0`-framed linking matrix `= 0`) separated from
   `orientedTwoUnlinkDiagram` at `ZH (-2)` over every nontrivial commutative ring `R`.
4. Infinite-dimensional `Polynomial k` tower realization (`¬ Module.Finite k (H X)`) and end-to-end
   coupled `CoupledKirbySmoothRealizationBridge` deriving unimodularity of `K₁^{♮ m}`, homotopy-4-sphere
   closures, `2^m` horizontal subfunctor growth, pairwise smooth non-diffeomorphism (`m₁ ≠ m₂`), and
   `ExoticFourSphere ∧ ¬ SmoothPoincareConjecture4D` without global `Module.Finite`. -/
def BeltDiskKunnethAndUnboundedKirbyAudit : Prop :=
  -- 1. All-degree disjoint-union Leibniz & Künneth product
  (∀ (R : Type) [CommRing R] (h t : R) {n₁ m₁ n₂ m₂ : ℕ}
      (D₁ : CheckerboardLinkDiagram n₁ m₁) (D₂ : CheckerboardLinkDiagram n₂ m₂)
      (p q : ℕ) (c₁ : (D₁.toNatCochainComplex R h t).natH p)
      (c₂ : (D₂.toNatCochainComplex R h t).natH q),
    disjointUnionNatCohomologyKunneth R h t D₁ D₂ p q (c₁ ⊗ₜ[R] c₂) =
      disjointUnionNatCohomologyBilin R h t D₁ D₂ p q c₁ c₂) ∧
  -- 2. Belt-disk mapping-cone resolution of Hopf (2) vs raw 2-unlink (4)
  (∀ (k : Type) [Field k] (h t : k),
    Nonempty ((hopfLinkDiagram.toNatCochainComplex k h t).HZero ≃ₗ[k]
      (twoStateOuterCone (twoUnlinkBeltSaddleDiagram.lastCrossingChainMap k h t)).HZero) ∧
    Module.finrank k
      (twoStateOuterCone (twoUnlinkBeltSaddleDiagram.lastCrossingChainMap k h t)).HZero = 2 ∧
    Module.finrank k (hopfLinkDiagram.toNatCochainComplex k h t).HZero = 2 ∧
    Module.finrank k (twoUnlinkDiagram.toNatCochainComplex k h t).HZero = 4 ∧
    Subsingleton ((hopfLinkDiagram.toNatCochainComplex k h t).HSucc 0)) ∧
  -- 3. Geometric strand orientation laws & Whitehead lk = 0 non-unlink sharpness
  ((∀ {n m : ℕ} (D : CheckerboardLinkDiagram n m) (d₀ : Fin m) (hd₀ : IsCrossingFreeDart D d₀),
      (∀ O : StrandOrientation (D.r1RightCurl d₀ hd₀), O.derivedIsPositive (Fin.last n) = true) ∧
      (∀ O : StrandOrientation (D.r1LeftCurl d₀ hd₀), O.derivedIsPositive (Fin.last n) = false)) ∧
    twiceDerivedLinking whiteheadStrandOrientation whiteheadTwoComponents 0 1 = 0 ∧
    (∀ (R : Type) [CommRing R] [Nontrivial R],
      IsEmpty
        (((whiteheadStrandOrientation.toOrientedDiagram).toZKhovanovComplex R 0 0).ZH (-2) ≃ₗ[R]
          ((orientedTwoUnlinkDiagram).toZKhovanovComplex R 0 0).ZH (-2)))) ∧
  -- 4. Infinite-dimensional lasagna obstruction & coupled Kirby-to-smooth realization bridge
  ((∀ (k : Type) [Field k], ¬ Module.Finite k (Polynomial k)) ∧
    (∀ (k : Type) [Field k] [CharZero k],
      (∀ c : k, ∃ γ : k, γ ^ 2 = c) →
      ∀ {Ball4 : Type} {fam : SmoothClosed4ManifoldFamily Ball4}
        {pkg : UnboundedSmoothLasagnaFunctorPackage.{0, 0} k fam}
        {sub : FiniteHorizontalSubfunctor pkg}
        (B : CoupledKirbySmoothRealizationBridge k fam sub),
        (∀ m : ℕ, IsUnit (iterKirbyBdySum m B.kirbySeed).presentation.linking.det) ∧
        (∀ m : ℕ, 2 ^ m ≤
          Module.finrank k (sub.H_fin (B.realizeHandlebody (iterKirbyBdySum m B.kirbySeed)))) ∧
        (∀ {m : ℕ}, 1 ≤ m →
          ExoticFourSphere (fam.close4 (B.realizeHandlebody (iterKirbyBdySum m B.kirbySeed))) ∧
            ¬ SmoothPoincareConjecture4D)))

theorem beltDiskKunnethAndUnboundedKirbyAudit_proved :
    BeltDiskKunnethAndUnboundedKirbyAudit := by
  refine ⟨?_, ?_, ⟨?_, whitehead_derivedLinking_and_counts.1, fun R _ _ =>
    whitehead_not_zGraded_equiv_twoUnlink R⟩, ⟨?_, ?_⟩⟩
  · intro R _ h t n₁ m₁ n₂ m₂ D₁ D₂ p q c₁ c₂
    rfl
  · intro k _ h t
    obtain ⟨hcone2, heq, h4⟩ := beltDiskCone_resolves_hopf_vs_twoUnlink_finrank k h t
    exact ⟨⟨hopfToSlidUnlinkBeltConeHZeroEquiv k h t⟩, hcone2, heq.symm.trans hcone2,
      h4, hopfHOne_subsingleton k h t⟩
  · intro n m D d₀ hd₀
    exact ⟨derivedIsPositive_r1RightCurl D d₀ hd₀, derivedIsPositive_r1LeftCurl D d₀ hd₀⟩
  · intro k _
    exact (polynomial_not_moduleFinite_and_pair_linearIndependent k).1
  · intro k _ _ hqc Ball4 fam pkg sub B
    obtain ⟨huni, hpow, _, hex⟩ := coupledKirbyBridge_unboundedLasagna_exotic_family hqc B
    exact ⟨huni, hpow, hex⟩

end PillarXXII

section PillarXXIII

open scoped TensorProduct Manifold ContDiff

/-- **Pillar XXIII & Early Draft Feedback #15 Synthesis — Writhe-Normalized `ℤ`-Graded Künneth,
Purely Geometric `StrandOrientation` Reidemeister I–III Invariance, Monoidal `C^∞` Handlebody
Realization vs. Disconnected Non-Homotopy-Sphere Sharpness, Exact `H²(hopfLinkDiagram) ≃ R²`, and
Seed-Scoped Contractible `(1, 2)`-Handlebody Bridge (Zero `NonSpherePolyTower`)**:
1. Writhe-normalized `ℤ`-graded all-degree disjoint-union Künneth map `zGradedDisjointUnionKunneth`,
   bottom-degree (`-n₋`) field injectivity, and `finrank` supermultiplicativity.
2. Purely geometric `StrandOrientation` bijections across R1+, R1-, R2, and R3 (including
   mixed-orientation R3 crossing-sign permutation) inducing `0`-shift `ℤ`-graded equivalences
   `H^i_ℤ ≃ₗ[R] H^i_ℤ` (`∀ i ∈ ℤ`) with zero manually supplied `Bool` sign vectors.
3. Resolution of `emptyKirbyB4.bdySum emptyKirbyB4 = emptyKirbyB4` vs.
   `multiComponentSmooth4Family` non-idempotency via `monoidalMultiComponentSmooth4Family`,
   unconditional infinite-dimensional `C^∞` handlebody realization on `hopfPlumbingKirbyDiagram`
   and `markedExteriorGramKirbyDiagram`, and `multiBallManifold4D` non-homotopy-sphere sharpness.
4. Universal `H²(hopfLinkDiagram; R, h, t) ≃ₗ[R] R²` (`finrank_k = 2`), `r = 1` belt-cone `H²`
   sharpness (`0 ≠ R²`), linear independence of surviving belt-disk cocycles `beltSurvivingClass0`
   and `beltSurvivingClass1`, `ℂℙ²` pure-`2`-handlebody obstruction (`χ = 3 ≠ 2`),
   `IsDiagramLinkingConsistent`, and `SeedScopedContractibleKirbyBridge` (`ExoticFourSphere ∧
   ¬ SmoothPoincareConjecture4D` with zero `Module.Finite` and zero `NonSpherePolyTower`). -/
def GeometricReidemeisterAndContractibleKirbyAudit : Prop :=
  -- 1. Writhe-normalized ℤ-graded bottom-degree Künneth injectivity & finrank product bound
  (∀ (k : Type) [Field k] (h t : k) {n₁ m₁ n₂ m₂ : ℕ}
      (D₁ : OrientedCheckerboardLinkDiagram n₁ m₁) (D₂ : OrientedCheckerboardLinkDiagram n₂ m₂),
    Function.Injective
      (zGradedDisjointUnionKunneth k h t D₁ D₂ (-(D₁.negCount : ℤ)) (-(D₂.negCount : ℤ))) ∧
    Module.finrank k ((D₁.toZKhovanovComplex k h t).ZH (-(D₁.negCount : ℤ))) *
      Module.finrank k ((D₂.toZKhovanovComplex k h t).ZH (-(D₂.negCount : ℤ))) ≤
      Module.finrank k
        (((D₁.disjointUnion D₂).toZKhovanovComplex k h t).ZH
          (-((D₁.disjointUnion D₂).negCount : ℤ)))) ∧
  -- 2. Purely geometric StrandOrientation 0-shift ℤ-graded Reidemeister I±, II, III invariance
  (∀ (R : Type) [CommRing R] (h t : R),
    (∀ {n m : ℕ} {D : CheckerboardLinkDiagram n m} (O : StrandOrientation D)
        (d₀ : Fin m) (hd₀ : IsCrossingFreeDart D d₀) (i : ℤ),
      Nonempty ((((O.liftR1RightCurl d₀ hd₀).toOrientedDiagram).toZKhovanovComplex R h t).ZH i ≃ₗ[R]
        ((O.toOrientedDiagram).toZKhovanovComplex R h t).ZH i) ∧
      Nonempty ((((O.liftR1LeftCurl d₀ hd₀).toOrientedDiagram).toZKhovanovComplex R h t).ZH i ≃ₗ[R]
        ((O.toOrientedDiagram).toZKhovanovComplex R h t).ZH i)) ∧
    (∀ {n m : ℕ} {D : CheckerboardLinkDiagram n m} (O : StrandOrientation D)
        (a b : Fin m) (hab : a ≠ b)
        (ha : IsCrossingFreeDart D a) (hb : IsCrossingFreeDart D b) (i : ℤ),
      Nonempty
        ((((O.liftR2BigonPoke a b hab ha hb).toOrientedDiagram).toZKhovanovComplex R h t).ZH i ≃ₗ[R]
         ((O.toOrientedDiagram).toZKhovanovComplex R h t).ZH i)) ∧
    (∀ {n m : ℕ} {D : CheckerboardLinkDiagram n m}
        {a b c : Fin m} {hab : a ≠ b} {hac : a ≠ c} {hbc : b ≠ c}
        {ha : IsCrossingFreeDart D a} {hb : IsCrossingFreeDart D b} {hc : IsCrossingFreeDart D c}
        (O : StrandOrientation (D.r3BraidLeft a b c hab hac hbc ha hb hc)) (i : ℤ),
      Nonempty
        (((O.toOrientedDiagram).toZKhovanovComplex R h t).ZH i ≃ₗ[R]
         (((O.transferR3Braid).toOrientedDiagram).toZKhovanovComplex R h t).ZH i))) ∧
  -- 3. Monoidal C^∞ handlebody realization & disconnected non-homotopy-sphere sharpness
  (emptyKirbyB4.bdySum emptyKirbyB4 = emptyKirbyB4 ∧
    multiComponentSmooth4Family.bdySum multiComponentSmooth4Family.B4
      multiComponentSmooth4Family.B4 ≠ multiComponentSmooth4Family.B4 ∧
    (∀ (k : Type) [Field k],
      ¬ Module.Finite k
        ((polynomialTowerUnboundedPackage (monoidalLocConstSmoothLasagnaPackage k)).H
          (monoidalRealizeHandlebody hopfPlumbingKirbyDiagram))) ∧
    IsEmpty (ContinuousMap.HomotopyEquiv
      (monoidalMultiComponentSmooth4Family.close4
        (monoidalRealizeHandlebody hopfPlumbingKirbyDiagram))
      (StandardSphere 4))) ∧
  -- 4. Exact H²(hopfLinkDiagram) ≃ R², r = 1 belt-cone sharpness, ℂℙ² & SeedScopedContractibleKirbyBridge
  ((∀ (R : Type) [CommRing R] [Nontrivial R] (h t : R),
      Nonempty ((hopfLinkDiagram.toNatCochainComplex R h t).HSucc 1 ≃ₗ[R] (Fin 2 → R)) ∧
      Subsingleton ((twoStateOuterCone (twoUnlinkBeltSaddleDiagram.lastCrossingChainMap R h t)).HSucc 1) ∧
      ¬ Subsingleton ((hopfLinkDiagram.toNatCochainComplex R h t).HSucc 1)) ∧
    (∀ (k : Type) [Field k] (h t : k),
      Module.finrank k ((hopfLinkDiagram.toNatCochainComplex k h t).HSucc 1) = 2 ∧
      LinearIndependent k ![beltSurvivingClass0 k h t, beltSurvivingClass1 k h t]) ∧
    (cp2PosUnknotPresentation.linking.det = 1 ∧
      handlebodyCap4EulerChar 0 1 = 3 ∧
      IsDiagramLinkingConsistent hopfPlumbingKirbyDiagram) ∧
    (∀ (k : Type) [Field k] {Ball4 : Type} {fam : SmoothClosed4ManifoldFamily Ball4}
        {pkg : UnboundedSmoothLasagnaFunctorPackage.{0, 0} k fam}
        (B : SeedScopedContractibleKirbyBridge k fam pkg),
      handlebodyCap4EulerChar B.candidate.numOneHandles B.candidate.kirby.components = 2 ∧
      Function.Bijective B.candidate.incidence12.mulVecLin ∧
      (∀ m : ℕ, IsUnit (iterKirbyBdySum m B.candidate.kirby).presentation.linking.det) ∧
      (∀ {m : ℕ}, 1 ≤ m →
        ExoticFourSphere (fam.close4 (B.realizeHandlebody (iterKirbyBdySum m B.candidate.kirby))) ∧
          ¬ SmoothPoincareConjecture4D)))

theorem geometricReidemeisterAndContractibleKirbyAudit_proved :
    GeometricReidemeisterAndContractibleKirbyAudit := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k _ h t n₁ m₁ n₂ m₂ D₁ D₂
    exact ⟨zGradedDisjointUnionKunneth_bottom_injective k h t D₁ D₂,
           zGradedDisjointUnion_bottom_finrank_mul_le k h t D₁ D₂⟩
  · intro R _ h t
    obtain ⟨hr1p, hr1n, hr2, hr3⟩ := geometricStrandOrientation_reidemeister123_zGraded_invariance R h t
    exact ⟨fun O d₀ hd₀ i => ⟨hr1p O d₀ hd₀ i, hr1n O d₀ hd₀ i⟩, hr2, hr3⟩
  · refine ⟨emptyKirbyB4_bdySum_self, multiComponentSmooth4Family_not_bdySum_B4_idempotent,
      fun k _ => concreteMonoidalAmbient_infinite_dimensional k hopfPlumbingKirbyDiagram (by decide),
      concreteMonoidalRealization_cannot_close_to_homotopySphere hopfPlumbingKirbyDiagram (by decide)⟩
  · refine ⟨fun R _ _ h t => ⟨⟨hopfHTwoEquiv R h t⟩, singleBeltCone_HTwo_zero_vs_hopfHTwo R h t⟩,
      fun k _ h t => ⟨hopfLinkDiagram_finrank_HTwo k h t, beltSurvivingPair_linearIndependent k h t⟩,
      ⟨(pureTwoHandlebody_cap4_eulerChar_ne_sphere4 (Nat.le_refl 1)).1,
       (pureTwoHandlebody_cap4_eulerChar_ne_sphere4 (Nat.le_refl 1)).2.1,
       hopfPlumbingKirbyDiagram_linkingConsistent⟩,
      fun k _ _ _ _ B => seedScopedContractibleKirbyBridge_exotic_family B⟩

end PillarXXIII

section PillarXXIV

open scoped TensorProduct Manifold ContDiff

/-- **Pillar XXIV & Early Draft Feedback #16 Synthesis — Bijective Strand Components & `3 → 2` Saddle
Parity, Manolescu–Neithalath `(r = 1, α = 0)` `ZH²` Split-`R²` Survival, Exact Frobenius Discriminant
`-(h² + 4t)` of Geometric Belt-Quotient Evaluation, and Diagram-Derived Dotted `(1, 2)`-Handlebody
Cellular Boundary + Montague–Sullivan Lasso Audit**:
1. `BijectiveStrandComponentColoring` uniquely pins component counts (`k₁ = k₂`), refutes vacuous
   `components = 1` on `hopfLinkDiagram`, and `no_single_orientable_saddle_two_to_two` proves no
   single orientable saddle can map a `2`-component diagram to a `2`-component diagram (`3 → 2`
   cabled fusion required).
2. Under Manolescu–Neithalath Definition 3.4 (`2 r_i + |α_i|` strands), `(r₁ = 1, α₁ = 0)` already
   cables `K₁` by `2` oppositely oriented parallel strands (`hopfMN10AntiparallelDiagram`, `3`
   bijective components, `negCount = 2`), where `mn10ZH2SplitProj ∘ₗ mn10ZH2SplitSec = id` recovers
   a universal split `R²` in `ZH²` over *every* `CommRing R` and `(h, t) ∈ R × R` (contrasted with
   `r = 0` `singleBeltCone` `H² = 0`).
3. Evaluating `(hopfOppositePairClass, hopfQuadraticPairClass)` directly into the genuine geometric
   belt quotient `TwoUnlinkGeometricBeltQuotient R h t ≃ₗ[R] H²(hopfLinkDiagram)` via `hopfHTwoEquiv`
   yields `beltDiscriminantMatrix R h t = !![2, -h; -h, -(2 * t)]` of determinant `-(h ^ 2 + 4 * t)`:
   at `h = t = 0` (undeformed Khovanov), `hopfQuadraticPairClass` dies identically over every
   `CommRing R`, whereas over any field `k`, span-restricted evaluation injectivity holds **iff
   `h ^ 2 + 4 * t ≠ 0`** and propagates `2^m` linearly independent profile classes across all `m`.
4. `DottedKirby12HandlebodyDiagram` derives `derivedIncidence12` directly from planar diagram
   linking / `FreeGroup` abelianization of `1`-handle attaching words, proves Hurewicz
   (`IsSimplyConnectedPresentation ⟹ Subsingleton cellularH1`) and `dottedHopfCancelling12Diagram`
   topology (`π₁ = 1`, `H₁ = H₂ = 0`, `det(dotZero) = -1`), formalizes the Montague–Sullivan
   (`arXiv:2606.29452`) 1D rational-input & Rozansky–Willis cancelling-pair lasso bound
   (`3 ≤ |attachingWord|`), and wires `1`-handle attaching data into `Dotted12BeltEvaluatedBridge`. -/
def FramedCableBeltDiscriminantAndDotted12Audit : Prop :=
  -- 1. Bijective strand components, vacuous 1-component refutation, and 2 -> 2 single-saddle impossibility
  ((∀ {n m k₁ k₂ : ℕ} {D : CheckerboardLinkDiagram n m},
      BijectiveStrandComponentColoring D k₁ → BijectiveStrandComponentColoring D k₂ → k₁ = k₂) ∧
    IsEmpty (BijectiveStrandComponentColoring hopfLinkDiagram 1) ∧
    IsBijectiveDiagramLinkingConsistent hopfPlumbingKirbyDiagram ∧
    (∀ {n m : ℕ} {D : CheckerboardLinkDiagram n m}
        (O : StrandOrientation D) (a b : Fin m),
      a ≠ b → IsCrossingFreeDart D a → IsCrossingFreeDart D b →
      O.orient (a, true) = O.orient (b, true) →
      BijectiveStrandComponentColoring D 2 →
      BijectiveStrandComponentColoring (D.saddleSwap a b) 2 → False)) ∧
  -- 2. Manolescu-Neithalath 2r + |α| indexing & universal (r = 1, α = 0) ZH^2 split-R^2 survival
  ((∀ (r : ℕ) (α : ℤ), mnCableTotalStrands r α = 2 * r + α.natAbs) ∧
    mnCableTotalStrands 1 0 = 2 ∧
    (∀ (R : Type) [CommRing R] (h t : R),
      (mn10ZH2SplitProj R h t).comp (mn10ZH2SplitSec R h t) = LinearMap.id ∧
      LinearIndependent R ![mn10ZH2Class0 R h t, mn10ZH2Class1 R h t] ∧
      Nonempty (((hopfMN10SlidOrientation.toOrientedDiagram).toZKhovanovComplex R h t).ZH 0 ≃ₗ[R]
        ((orientedTwoUnlinkDiagram).toZKhovanovComplex R h t).ZH 0))) ∧
  -- 3. Geometric belt-quotient Frobenius discriminant -(h^2 + 4t) & 2^m span-restricted evaluation
  ((∀ (R : Type) [CommRing R] (h t : R),
      (beltDiscriminantMatrix R h t).det = -(h ^ 2 + 4 * t) ∧
      Nonempty (TwoUnlinkGeometricBeltQuotient R h t ≃ₗ[R]
        (hopfLinkDiagram.toNatCochainComplex R h t).HSucc 1) ∧
      hopfGeometricBeltQuotientEval R 0 0 (hopfQuadraticPairClass R 0 0) = 0) ∧
    (∀ (k : Type) [Field k] (h t : k),
      (Disjoint
        (Submodule.span k {hopfOppositePairClass k h t, hopfQuadraticPairClass k h t})
        (LinearMap.ker (hopfGeometricBeltQuotientEval k h t)) ↔ h ^ 2 + 4 * t ≠ 0) ∧
      (LinearIndependent k
        ![hopfGeometricBeltQuotientEval k h t (hopfOppositePairClass k h t),
          hopfGeometricBeltQuotientEval k h t (hopfQuadraticPairClass k h t)] ↔
        h ^ 2 + 4 * t ≠ 0))) ∧
  -- 4. Diagram-derived (1, 2) cellular boundary, Hurewicz, Montague-Sullivan lasso bound & Dotted12 bridge
  ((∀ (K : DottedKirby12HandlebodyDiagram),
      K.IsSimplyConnectedPresentation → Subsingleton K.cellularH1) ∧
    (∀ (f : ℤ),
      (dottedHopfCancelling12Diagram f).IsSimplyConnectedPresentation ∧
      Subsingleton (dottedHopfCancelling12Diagram f).cellularH1 ∧
      Subsingleton (dottedHopfCancelling12Diagram f).cellularH2 ∧
      (Matrix.reindex finSumFinEquiv finSumFinEquiv
        (dottedHopfCancelling12Diagram f).dotZeroBoundarySurgeryMatrix).det = -1) ∧
    (mazurWindingThreeWord.length = 3 ∧
      wordExponentSum mazurWindingThreeWord 0 = 1 ∧
      wordToFreeGroup mazurWindingThreeWord = FreeGroup.of 0) ∧
    (∀ (k : Type) [Field k] {Ball4 : Type} {fam : SmoothClosed4ManifoldFamily Ball4}
        {pkg : UnboundedSmoothLasagnaFunctorPackage.{0, 0} k fam}
        (B : Dotted12BeltEvaluatedBridge k fam pkg),
      Subsingleton B.seed12.cellularH1 ∧
      Subsingleton B.seed12.cellularH2 ∧
      (∀ (n : ℕ),
        LinearIndependent k (B.iterSurvivingProfile n) ∧
        ExoticFourSphere
          (fam.close4 (iterFamBdySum fam (n + 1) (B.realizeDotted12 B.seed12))) ∧
        ¬ SmoothPoincareConjecture4D)))

theorem framedCableBeltDiscriminantAndDotted12Audit_proved :
    FramedCableBeltDiscriminantAndDotted12Audit := by
  refine ⟨⟨?_, hopfLink_not_one_bijective_component,
           hopfPlumbingKirbyDiagram_bijectiveLinkingConsistent, ?_⟩,
          ⟨fun r α => (mnCableTotalStrands_eq r α).1, rfl, ?_⟩,
          ⟨?_, ?_⟩,
          ⟨?_, ?_, mazurWindingThreeWord_properties, ?_⟩⟩
  · intro _ _ _ _ _ C₁ C₂
    exact C₁.components_unique C₂
  · intro _ _ _ O a b hab ha hb hcompat C₁ C₂
    exact no_single_orientable_saddle_two_to_two O a b hab ha hb hcompat C₁ C₂
  · intro R _ h t
    have hm := mn10ZH2_split_R2_vs_r0BeltCone R h t
    exact ⟨hm.1, hm.2.1, ⟨(hopfMN10Slid_zChainHomotopyEquiv_twoUnlink R h t).ZHLinearEquiv 0⟩⟩
  · intro R _ h t
    exact ⟨beltDiscriminantMatrix_det R h t,
           ⟨twoUnlinkGeometricBeltQuotientEquivHopfHTwo R h t⟩,
           (hopfGeometricBeltQuotient_undeformed_collapse R).1⟩
  · intro k _ h t
    exact hopfGeometricBeltQuotient_span_injective_iff_discriminant k h t
  · intro K hpi1
    exact K.simplyConnected_implies_cellularH1_subsingleton hpi1
  · intro f
    have hc := dottedHopfCancelling12_topology_certificate f
    exact ⟨hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2⟩
  · intro k _ _ _ _ B
    have hd := dotted12BeltEvaluatedBridge_exotic_family B
    exact ⟨hd.1, hd.2.1, hd.2.2.2⟩

end PillarXXIV

section PillarXXV

/-- **Master Pillar XXV Synthesis Theorem (`MazurCorkLeeCollapsePsiMapsWirtingerAndWritheZeroAudit`)**:
1. **Planar `7`-Crossing Mazur `(1, 2)` Dotted Handlebody, Discriminant Vanishing & `2`-Torsion Jump**:
   - `mazurLinkDiagram` (`L7a3`, `3 - 7 + 6 = 2`) has `d² = 0`, `2` bijective components with zero
     self-crossings on the dotted `1`-handle unknot, `2 · lk = +2`, `writhe = +3`, and separates
     `ZH (-2)` at `(0, 0)` from every positively linked oriented `hopfLinkDiagram`.
   - `IsUnit (h ^ 2 + 4 * t) ⟹ Subsingleton H⁰(mazurLinkDiagram; R, h, t)` over *every* `CommRing R`
     (hence no `Dotted12BeltEvaluatedBridge` on raw `HZero` can use `dottedMazurWindingThree12Diagram f`
     whenever `h ^ 2 + 4 * t ≠ 0`), while undeformed `(0, 0)` `ZH (-2)` jumps from `finrank ℚ = 1`
     to `finrank (ZMod 2) = 2`.
2. **Manolescu–Neithalath `ψ[0]` vs. `ψ[1]` Separation & Ren–Willis Lee Final-Quotient Collapse**:
   - Undotted `ψ_local[0]` vanishes in `MNLocalPsiZeroQuotient` and under `twoCoreDiskCounitCap`,
     whereas `1`-dotted `ψ_local[1]` provides the exact section (`mnPsiZeroQuotientCap ∘ mk ∘ ψ[1] = id`).
   - At Lee `(0, t)`, `hopfOppositePairClass` is odd under `leeBeltQuotientInvolution` and killed by
     every `ι_Lee`-invariant final quotient whenever `IsUnit (2 : R)` (evaluating to `0` under
     `leeZeroZeroVacuumFunctional`, while `hopfQuadraticPairClass` evaluates to `-2t`), and flat
     splitting-field base change to a `1`-dimensional target forces `finrank_k V ≤ 1`.
3. **Diagram-Extracted Ordered Piercing Word, R2-Poked Hopf Collision & Wirtinger `A₅` Separation**:
   - `diagramExtractedPiercingWord` extracts `[(0, true)]` on `hopfLinkDiagram` and the *identical*
     length-`3` word `mazurWindingThreeWord = [(0, true), (0, true), (0, false)]` on *both*
     `hopfR2PokedLinkDiagram` and `mazurLinkDiagram`, while `IsDiagramBoundarySurgeryRep` proves
     universal triviality `π₁(∂W) = {1}` on `hopfLinkDiagram` and `hopfR2PokedLinkDiagram` for all
     `f : ℤ` vs. non-trivial, non-abelian `A₅ ≤ S₅` representation `mazurBoundaryA5Rep` at `f = 0`.
4. **Derived Rank-`1` Cancelling-Hopf Belt+Lasso Quotient & `WritheZeroDotted12Bridge` (`ZH 0`)**:
   - Derives `CancellingHopf12BeltLassoQuotient R h t ≃ₗ[R] R` (`finrank_k = 1`, zero linearly
     independent pairs), proves `ZH 0` linear-independence tracking across negative Reidemeister-I
     curls (`liftR1LeftCurl`), and proves `writheZeroDotted12Bridge_exotic_family`. -/
def MazurCorkLeeCollapsePsiMapsWirtingerAndWritheZeroAudit : Prop :=
  -- 1. Mazur planar diagram, discriminant annihilation & ℚ vs. ZMod 2 torsion rank jump
  ((∀ (R : Type) [CommRing R] (h t : R),
      IsUnit (h ^ 2 + 4 * t) →
        Subsingleton ((mazurLinkDiagram.toNatCochainComplex R h t).HZero)) ∧
    (Module.finrank ℚ
      (((mazurStrandOrientation.toOrientedDiagram).toZKhovanovComplex ℚ 0 0).ZH (-2)) = 1 ∧
     Module.finrank (ZMod 2)
      (((mazurStrandOrientation.toOrientedDiagram).toZKhovanovComplex (ZMod 2) 0 0).ZH (-2)) = 2)) ∧
  -- 2. Manolescu-Neithalath ψ[0] vs. ψ[1] & Ren-Willis Lee final-quotient collapse
  ((∀ (R : Type) [CommRing R] (h t : R),
      (twoCoreDiskCounitCap R h t).comp (mnPsiZeroLocalState R h t) = 0 ∧
      (twoCoreDiskCounitCap R h t).comp (mnPsiOneLocalState R h t) = LinearMap.id) ∧
    (∀ (R : Type) [CommRing R] (t : R),
      leeZeroZeroVacuumFunctional R t
        (hopfGeometricBeltQuotientEval R 0 t (hopfOppositePairClass R 0 t)) = 0 ∧
      leeZeroZeroVacuumFunctional R t
        (hopfGeometricBeltQuotientEval R 0 t (hopfQuadraticPairClass R 0 t)) = -(2 * t))) ∧
  -- 3. Diagram-extracted piercing word collision & Wirtinger + (0, f)-surgery A₅ separation
  ((diagramExtractedPiercingWord (h₁ := 1) (h₂ := 1)
      hopfR2PokedLinkDiagram hopfR2PokedBijectiveTwoComponents.toStrandComponentColoring
      hopfR2PokedOrientation hopfR2PokedOverIsHead (4, false) = mazurWindingThreeWord ∧
    diagramExtractedPiercingWord (h₁ := 1) (h₂ := 1)
      mazurLinkDiagram mazurBijectiveTwoComponents.toStrandComponentColoring
      mazurStrandOrientation (fun _ => true) (1, false) = mazurWindingThreeWord) ∧
    ((∀ f : ℤ, ¬ (geometricHopfCancelling12Diagram f).HasNonTrivialBoundarySurgeryGroup) ∧
     (∀ f : ℤ, ¬ (geometricHopfR2Poked12Diagram f).HasNonTrivialBoundarySurgeryGroup) ∧
     (geometricMazurWindingThree12Diagram 0).HasNonTrivialBoundarySurgeryGroup)) ∧
  -- 4. Derived rank-1 cancelling-Hopf belt+lasso collapse, raw HZero Mazur obstruction & ZH 0 bridge
  ((∀ (k : Type) [Field k] (h t : k),
      Module.finrank k (CancellingHopf12BeltLassoQuotient k h t) = 1 ∧
      ¬ ∃ c₀ c₁ : CancellingHopf12BeltLassoQuotient k h t, LinearIndependent k ![c₀, c₁]) ∧
    (∀ (k : Type) [Field k] {Ball4 : Type} {fam : SmoothClosed4ManifoldFamily Ball4}
        {pkg : UnboundedSmoothLasagnaFunctorPackage.{0, 0} k fam}
        (B : WritheZeroDotted12Bridge k fam pkg),
      Subsingleton B.seed12.toDotted12.cellularH1 ∧
      Subsingleton B.seed12.toDotted12.cellularH2 ∧
      (∀ f : ℤ, B.seed12 ≠ geometricHopfCancelling12Diagram f) ∧
      (∀ f : ℤ, B.seed12 ≠ geometricHopfR2Poked12Diagram f) ∧
      (∀ (n : ℕ),
        LinearIndependent k (B.iterSurvivingProfile n) ∧
        ExoticFourSphere
          (fam.close4 (iterFamBdySum fam (n + 1) (B.realizeGeometric12 B.seed12))) ∧
        ¬ SmoothPoincareConjecture4D)))

theorem mazurCorkLeeCollapsePsiMapsWirtingerAndWritheZeroAudit_proved :
    MazurCorkLeeCollapsePsiMapsWirtingerAndWritheZeroAudit := by
  refine ⟨⟨fun R _ h t huni => mazur_HZero_raw_subsingleton_of_discriminant_unit R h t huni,
           mazur_ZH_negTwo_rat_vs_zmod2_rank_jump⟩,
          ⟨fun R _ h t => ⟨(mn_psiZero_psiOne_twoCoreDisk_quotient R h t).1,
                           (mn_psiZero_psiOne_twoCoreDisk_quotient R h t).2.1⟩,
           fun R _ t => ⟨(renWillis_lee_finalQuotient_kills_oppositePairClass R t).2.2.2.2.1,
                         (renWillis_lee_finalQuotient_kills_oppositePairClass R t).2.2.2.2.2⟩⟩,
          ⟨⟨diagramExtractedPiercingWord_hopf_hopfR2_mazur_collision.2.2.2.2.2.1,
            diagramExtractedPiercingWord_hopf_hopfR2_mazur_collision.2.2.2.2.2.2⟩,
           geometricDotted12_boundarySurgery_separation⟩,
          ⟨fun k _ h t => cancellingHopf12BeltLasso_derived_finrank_one k h t,
           fun k _ _ _ _ B => ?_⟩⟩
  have hw := writheZeroDotted12Bridge_exotic_family B
  exact ⟨hw.1, hw.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2⟩

end PillarXXV

section PillarXXVI

/-- **Master Pillar XXVI Synthesis Theorem (`MazurZHZeroCorkClassDotFlipAndUndeformedSeparationAudit`)**:
1. **Universal Split `R²` & Characteristic Stratification (`2` / `3` / `4`) of `ZH 0(Mazur)`**:
   - Over *every* `CommRing R`, *all* `(h, t) ∈ R × R`, and *all* `f : ℤ`, `mazurZHZeroSplitProj`
     and `mazurZHZeroSplitSec` split `R²` inside `(geometricMazurWindingThree12Diagram f).writheZeroCohomology R h t`
     (`2 ≤ finrank_k` over every field `k`).
   - At undeformed `(h, t) = (0, 0)`, the third non-Seifert `17`-state cork cocycle
     `mazurZHZeroCorkClass` splits `R³` over *every* `CommRing R` (`3 ≤ finrank_k` over every field
     `k`), while in characteristic `2` (`(2 : R) = 0`) the `2`-torsion cocycle
     `mazurZHZeroCharTwoMod2Class` splits `R⁴` (`4 ≤ finrank_k` when `(2 : k) = 0`).
2. **All-Degree Cochain-Level Dart-Dot Action & Negative-Crossing `X_a + X_b ≃ h · id` Flip**:
   - `mazur_ZHZero_dotAction_on_seifertBasis` computes `X_0` and the `1`-handle basepoint `X_{12}`
     on `(ω₀, ω₁)` over *every* `CommRing R` and `(h, t) ∈ R²`, proving `X_0(ω_i) + X_{12}(ω_i) = h • ω_i`
     and proving that at Bar-Natan `(h, 0)` with `IsUnit h`, both universal Seifert classes collapse
     into `im(X_0) ⊔ im(X_{12})` (`mazur_barNatan_dotPair_kills_seifertClasses`).
3. **Undeformed `(0, 0)` Dot-Quotient Rank-`1` Collapse on Cancelling & R2-Poked Hopf vs.
   Characteristic-Free Rank `≥ 2` Survival on Mazur**:
   - On both `geometricHopfCancelling12Diagram f` (piercing word `x₀`) and
     `geometricHopfR2Poked12Diagram f` (sharing the length-`3` piercing word `x₀ x₀ x₀⁻¹` with Mazur),
     both `OneHandleDotZHZeroQuotient R` and `AllDartDotZHZeroQuotient R` are `R`-linearly
     isomorphic to `R` over *every* `CommRing R` (`finrank_k = 1` over every field `k`).
   - On `geometricMazurWindingThree12Diagram f`, weight-`3` vertices `[1, 3, 6]`, `[3, 5, 6]`, and
     `[4, 5, 6]` force `mazurSeifertFunc R false (X_d z) = 0`, `mazurMod2Func R (X_d z) = 0`, and
     `(2 : R) * mazurCorkFunc R (X_d z) = 0` for every undeformed `2`-cocycle `z` and all `14` darts
     `d`, yielding split `R²` retractions on `AllDartDotZHZeroQuotient R` over every `2`-torsion-free
     `CommRing R` (including `ℤ`) and over every `(2 : R) = 0` `CommRing R`, and proving
     `2 ≤ finrank_k` on both `OneHandleDotZHZeroQuotient k` and `AllDartDotZHZeroQuotient k` over
     **every** field `k` in **every** characteristic. -/
def MazurZHZeroCorkClassDotFlipAndUndeformedSeparationAudit : Prop :=
  -- 1. Universal split R² and undeformed rank stratification (2 / 3 / 4) on ZH 0(Mazur)
  ((∀ (k : Type) [Field k] (h t : k) (f : ℤ),
      2 ≤ Module.finrank k ((geometricMazurWindingThree12Diagram f).writheZeroCohomology k h t)) ∧
    (∀ (k : Type) [Field k] (f : ℤ),
      3 ≤ Module.finrank k ((geometricMazurWindingThree12Diagram f).writheZeroCohomology k 0 0)) ∧
    (∀ (k : Type) [Field k], (2 : k) = 0 → ∀ (f : ℤ),
      4 ≤ Module.finrank k ((geometricMazurWindingThree12Diagram f).writheZeroCohomology k 0 0))) ∧
  -- 2. Negative-crossing dot-flip X_0 + X_12 = h · id and Bar-Natan (h, 0) dot-pair collapse
  (∀ (R : Type) [CommRing R] (h : R), IsUnit h → ∀ (f : ℤ),
    let S := LinearMap.range
        ((geometricMazurWindingThree12Diagram f).dartDotWritheZeroMap R h 0 (0 : Fin 14)) ⊔
      LinearMap.range
        ((geometricMazurWindingThree12Diagram f).oneHandleBaseDotMap R h 0 (0 : Fin 1))
    mazurZHZeroClass0 R h 0 f ∈ S ∧ mazurZHZeroClass1 R h 0 f ∈ S) ∧
  -- 3. Ring-level split R² over 2-torsion-free rings (e.g. ℤ) and (2 : R) = 0 rings
  ((∀ (R : Type) [CommRing R], (∀ r : R, (2 : R) * r = 0 → r = 0) → ∀ (f : ℤ),
      ∃ (Proj : (geometricMazurWindingThree12Diagram f).AllDartDotZHZeroQuotient R →ₗ[R] (Fin 2 → R))
        (Sec : (Fin 2 → R) →ₗ[R] (geometricMazurWindingThree12Diagram f).AllDartDotZHZeroQuotient R),
        Proj.comp Sec = LinearMap.id) ∧
    (∀ (R : Type) [CommRing R], (2 : R) = 0 → ∀ (f : ℤ),
      ∃ (Proj : (geometricMazurWindingThree12Diagram f).AllDartDotZHZeroQuotient R →ₗ[R] (Fin 2 → R))
        (Sec : (Fin 2 → R) →ₗ[R] (geometricMazurWindingThree12Diagram f).AllDartDotZHZeroQuotient R),
        Proj.comp Sec = LinearMap.id)) ∧
  -- 4. Characteristic-free Mazur (>= 2) vs. Hopf (= 1) and R2-poked Hopf (= 1) separation
  (∀ (k : Type) [Field k] (f : ℤ),
    Module.finrank k ((geometricHopfCancelling12Diagram f).OneHandleDotZHZeroQuotient k) = 1 ∧
    Module.finrank k ((geometricHopfCancelling12Diagram f).AllDartDotZHZeroQuotient k) = 1 ∧
    Module.finrank k ((geometricHopfR2Poked12Diagram f).OneHandleDotZHZeroQuotient k) = 1 ∧
    Module.finrank k ((geometricHopfR2Poked12Diagram f).AllDartDotZHZeroQuotient k) = 1 ∧
    2 ≤ Module.finrank k ((geometricMazurWindingThree12Diagram f).OneHandleDotZHZeroQuotient k) ∧
    2 ≤ Module.finrank k ((geometricMazurWindingThree12Diagram f).AllDartDotZHZeroQuotient k))

theorem mazurZHZeroCorkClassDotFlipAndUndeformedSeparationAudit_proved :
    MazurZHZeroCorkClassDotFlipAndUndeformedSeparationAudit :=
  ⟨⟨fun k _ h t f => mazur_ZHZero_two_le_finrank k h t f,
    fun k _ f => mazur_ZHZero_undeformed_three_le_finrank k f,
    fun k _ h2 f => mazur_ZHZero_charTwo_four_le_finrank k h2 f⟩,
   fun R _ h hh f => mazur_barNatan_dotPair_kills_seifertClasses R h hh f,
   ⟨fun R _ h2tf f => mazur_allDartDotQuotient_split_R2_of_two_torsionFree R h2tf f,
    fun R _ h2 f => mazur_allDartDotQuotient_split_R2_of_two_eq_zero R h2 f⟩,
   fun k _ f => undeformedDotQuotient_separates_mazur_from_hopf_and_r2Poked k f⟩

end PillarXXVI

/-- **The 4-Dimensional Smooth Poincaré Conjecture (SPC4)**:
every Hausdorff topological 4-manifold `M` equipped with a `C^∞` smooth structure that is homotopy
equivalent to the standard unit 4-sphere `𝕊⁴ ⊂ ℝ⁵` is `C^∞`-diffeomorphic to `𝕊⁴`. -/
def SmoothPoincareConjecture4DQuestion : Prop :=
  SmoothPoincareConjecture4D

end TruthMines.SmoothPoincare4D
