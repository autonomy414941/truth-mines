import TruthMines.Frontier
import TruthMines.CartanHadamardPinchedTotalCurvature.AlgebraicCurvatureAndPinchedPfaffian
import TruthMines.CartanHadamardPinchedTotalCurvature.NewtonTransformsAndFiveDimPinching
import TruthMines.CartanHadamardPinchedTotalCurvature.ConullityFourAndSixDimGerochBarriers

/-!
# Named Questions and Frontier for Pinched Total Curvature

Registers the open frontier targets and five pure-kernel settled advances on the
**Willmore-Saleemi Total Curvature Conjecture** (1966) under negative sectional-curvature
pinching, building on M. Ghomi (`arXiv:2608.12020`, August 2026; `arXiv:2605.24638v2`,
October 2026; AMS Sectional Talk, October 2026), M. Ville (1987), and R. Geroch (1976).
(Note: in dimension five, Chen-Ghomi-Wang `arXiv:2609.11005` already gives the unpinched
Cartan-Hadamard isoperimetric inequality, whereas the unpinched five-dimensional
Willmore-Saleemi total Gauss-Kronecker curvature inequality remains open.)

* **Settled questions**:
  - `ConstructiveAllDimPinchedCurvaturePolarizationBounds`: explicit dimension-free
    unit-vector polarization bounds `|(R - R_{-1})(x, y, z, w)| ≤ 2 (1 - λ)` and
    `|R(x, y, z, w)| ≤ 2 b²` across all dimensions `n`, replacing the non-constructive
    compactness constant `c_n` in Lemma 2.1 and Theorem 1.1 of Ghomi (`arXiv:2608.12020`).
  - `SharpPinchedFourDimSingerThorpePfaffianBound`: sharp pinched 4D Gauss-Bonnet
    Pfaffian bound `Pf_4(R) ≤ 1 - 2 λ (1 + Scal_R / 12) - (1 + Scal_R / 12)² - (5 / 9) ‖Z_R‖_F²`
    under `-1 ≤ K_R ≤ -λ` (`0 ≤ λ ≤ 1`), strictly improving Ville (1987) and Ghomi
    (`arXiv:2608.12020`, Lemma 2.4) whenever `λ > 0` and `Scal_R > -12` and attaining
    exact equality `λ²` on every space form `R_{-λ}`.
  - `ImprovedFiveDimPinchedTotalCurvatureThreshold`: unconditional pointwise 5D
    Pfaffian-Codazzi coupling `Pf_4(R|_{TΓ}) + (λ / 6) ‖(Ric_R(ν))⊤‖ ≤ 1 + ((√5 - 2) / 4) λ (1 - λ)`
    and conditional reduction on `FiveDimConvexHypersurfaceModel` (with `SurfaceIntegral`
    restricted to integrable functions and instantiated on finite measure spaces by
    `SurfaceIntegral.ofFiniteMeasure`), lowering Ghomi's five-dimensional diameter-free
    Willmore-Saleemi total-curvature pinching threshold from
    `λ_5^{Ghomi} = (1 + √113) / 14 ≈ 0.8307247` to
    `λ_5^⋆ = (√5 - 2 + √(73 + 12 √5)) / (2 (4 + √5)) < 410023 / 500000 < (1 + √113) / 14`.
  - `ConullityFourSlicePfaffianAndNullitySharpnessBarrier`: exact conullity-four
    (`μ = n - 4`, `ℍ⁴(-c²) × ℝ^k`, `n = 4 + k`) nullity characterization, 4D hyperbolic-slice
    Gauss-Pfaffian excess `(c² - ε²)² > ε⁴` (giving full intrinsic 4D hypersurface Pfaffian
    sharpness at `n = 5`, `μ = 1` of Ghomi's `arXiv:2605.24638v2` Theorem 1.1 threshold
    `μ ≥ n - 3`), and algebraic positive-product comparison.
  - `SixDimGerochPinchedPositivePfaffianAndProfileBarriers`: Kulkarni-Kostant-Kashiwada
    negative bivector-operator Pfaffian barrier `Pf_6(M) ≤ -λ³ ≤ 0`, contrasted with
    an explicit `SO(3)`-invariant 6D Geroch tensor satisfying `-1 ≤ K_R ≤ -1 / 61 < 0`
    and `Pf_6(R) = 471 / 226981 > 0`, Plucker 4-form Pfaffian sign-flip from `≤ -1` to
    `+471`, and algebraic scalar-and-curvature-tuple profile ratio unboundedness / defect
    rescue motivated by Ghomi `arXiv:2608.12020` Note 7.3.
* **Open frontier questions**:
  - `SixDimQuarterPinchedNonpositivePfaffianQuestion`: does classical `1 / 4`-pinching
    `-1 ≤ K_R ≤ -1 / 4` on `ℝ⁶` force nonpositive 6D Gauss-Bonnet Pfaffian `Pf_6(R) ≤ 0`
    across all `R ∈ ℛ₆` (between our counterexample `λ = 1 / 61` and `λ = 1`)?
  - `FiveDimFourFifthsPinchedTotalCurvatureQuestion`: does retaining the radial-cosine
    quadratic integrals `∫_Γ ⟨∇r, ν⟩²` and `∫_Γ ⟨∇r, ν⟩² σ_1(A)` in
    `FiveDimConvexHypersurfaceModel` (Ghomi `arXiv:2608.12020`, Note 6.4) establish
    `𝒢(Γ) ≥ |S⁴|` at pinching ratio `λ = 4 / 5` (below both `λ_5^⋆` and `√(2 / 3)`)?
-/

set_option autoImplicit false

namespace TruthMines.CartanHadamardPinchedTotalCurvature

open scoped BigOperators

/-! ## Open frontier questions -/

/-- **Six-Dimensional Quarter-Pinched Nonpositive Gauss-Bonnet Pfaffian Problem**:
Does classical quarter-pinching `-1 ≤ K_R ≤ -1 / 4` across all two-planes in `ℝ⁶` force
nonpositive six-dimensional Gauss-Bonnet Pfaffian `Pf_6(R) ≤ 0` for every algebraic
curvature tensor `R ∈ ℛ₆` (bracketing the interior Chern-Gauss-Bonnet sign problem of
Hopf-Chern, Geroch 1976, and Ghomi `arXiv:2608.12020` Note 7.3 between our positive-Pfaffian
Geroch counterexample at `λ = 1 / 61` and constant curvature `λ = 1`)? -/
@[open_question, search_keys "Geroch positive sectional curvature Gauss Bonnet" "six dimensional pinched Pfaffian" "2608.12020" "Hopf Chern conjecture pinching"]
def SixDimQuarterPinchedNonpositivePfaffianQuestion : Prop :=
  ∀ R : AlgebraicCurvatureTensor 6,
    IsPinchedCurvature R (-1) (-(1 / 4 : ℝ)) → sixDimPfaffian R ≤ 0

/-- **Five-Dimensional `4 / 5`-Pinched Total Curvature with Retained Radial-Cosine Integrals**:
Does retaining the quadratic radial-cosine terms `∫_Γ ⟨∇r, ν⟩²` and `∫_Γ ⟨∇r, ν⟩² σ_1(A)`
in the Hsiung-Minkowski Newton-transform system (`arXiv:2608.12020`, Note 6.4) establish
`𝒢(Γ) ≥ |S⁴|` for every `FiveDimConvexHypersurfaceModel X (4 / 5)` (pushing the five-dimensional
total-curvature pinching threshold below both `λ_5^⋆ ≈ 0.8200444` and `√(2 / 3) ≈ 0.8164966`)? -/
@[open_question, search_keys "2608.12020" "Willmore Saleemi total curvature" "total Gauss Kronecker curvature dimension five" "Ghomi pinched negatively curved"]
def FiveDimFourFifthsPinchedTotalCurvatureQuestion : Prop :=
  ∀ (X : Type) (M : FiveDimConvexHypersurfaceModel X (4 / 5 : ℝ)),
    M.unitSphereFourArea ≤ M.surf.int (fun x => fourDimGaussKronecker (M.principalCurv x))

/-! ## Settled questions -/

/-- **Constructive All-Dimension Berger-Karcher Pinched Curvature Polarization Bounds**:
Across every dimension `n`, `-1 ≤ K_R ≤ -λ` (`λ ≤ 1`) implies `|(R - R_{-1})(x, y, z, w)| ≤ 2 (1 - λ)`
on unit vectors and `‖R - R_{-1}‖_F² ≤ 4 n⁴ (1 - λ)²`, while `-b² ≤ K_R ≤ 0` (`b ≥ 0`) implies
`|R(x, y, z, w)| ≤ 2 b²` on unit vectors, replacing the non-constructive compactness argument
in Lemma 2.1 and Theorem 1.1 of Ghomi (`arXiv:2608.12020`). -/
@[open_question, search_keys "2608.12020" "Berger Karcher curvature tensor estimates" "pinched negatively curved manifolds"]
def ConstructiveAllDimPinchedCurvaturePolarizationBounds : Prop :=
  (∀ (n : ℕ) (R : AlgebraicCurvatureTensor n) (lam : ℝ) (x y z w : Fin n → ℝ),
    lam ≤ 1 → IsPinchedCurvature R (-1) (-lam) →
    euclidNormSq x = 1 → euclidNormSq y = 1 → euclidNormSq z = 1 → euclidNormSq w = 1 →
    |(R - constCurvatureTensor n (-1)).eval x y z w| ≤ 2 * (1 - lam)) ∧
  (∀ (n : ℕ) (R : AlgebraicCurvatureTensor n) (upperB : ℝ) (x y z w : Fin n → ℝ),
    0 ≤ upperB → IsPinchedCurvature R (-(upperB ^ 2)) 0 →
    euclidNormSq x = 1 → euclidNormSq y = 1 → euclidNormSq z = 1 → euclidNormSq w = 1 →
    |R.eval x y z w| ≤ 2 * upperB ^ 2)

theorem constructiveAllDimPinchedCurvaturePolarizationBounds_proved :
    ConstructiveAllDimPinchedCurvaturePolarizationBounds :=
  ⟨fun _ R _ _ _ _ _ hlam hR hx hy hz hw =>
    explicit_pinched_deviation_entry_bound R hlam hR hx hy hz hw,
   fun _ R _ _ _ _ _ hB hR hx hy hz hw =>
    explicit_nonpos_pinched_entry_bound R hB hR hx hy hz hw⟩

/-- **Sharp Pinched Four-Dimensional Singer-Thorpe Gauss-Bonnet Pfaffian Inequality**:
Every four-dimensional algebraic curvature tensor `R ∈ ℛ₄` with `-1 ≤ K_R ≤ -λ`
satisfies
`Pf_4(R) ≤ 1 - 2 λ (1 + Scal_R / 12) - (1 + Scal_R / 12)² - (5 / 9) ‖Z_R‖_F²`,
strictly improving Ville (1987) and Ghomi (`arXiv:2608.12020`, Lemma 2.4) whenever `λ > 0`
and `Scal_R > -12`, and attaining exact equality `Pf_4(R_{-λ}) = λ²` on every space form. -/
@[open_question, search_keys "Ville pinched four-manifolds Pfaffian" "2608.12020" "Singer Thorpe four-dimensional Pfaffian" "Bettiol Kummer Mendes pinched four-manifolds"]
def SharpPinchedFourDimSingerThorpePfaffianBound : Prop :=
  (∀ (R : AlgebraicCurvatureTensor 4) (lam : ℝ),
    IsPinchedCurvature R (-1) (-lam) →
    fourDimPfaffian R ≤
      1 - 2 * lam * (1 + scalarCurvature R / 12) -
        (1 + scalarCurvature R / 12) ^ 2 -
        (5 / 9 : ℝ) * matThreeFrobSq (mixedHodgeBlock R)) ∧
  (∀ (R : AlgebraicCurvatureTensor 4) (lam : ℝ),
    0 < lam → -12 < scalarCurvature R →
    1 - 2 * lam * (1 + scalarCurvature R / 12) -
        (1 + scalarCurvature R / 12) ^ 2 -
        (5 / 9 : ℝ) * matThreeFrobSq (mixedHodgeBlock R) <
      1 - (1 + scalarCurvature R / 12) ^ 2) ∧
  (∀ c : ℝ, fourDimPfaffian (constCurvatureTensor 4 c) = c ^ 2)

theorem sharpPinchedFourDimSingerThorpePfaffianBound_proved :
    SharpPinchedFourDimSingerThorpePfaffianBound :=
  ⟨fun R _ hR => sharp_pinched_fourDim_pfaffian_bound R hR,
   fun R _ hlam hsc => sharp_pinched_fourDim_pfaffian_strict_improvement R hlam hsc,
   fourDimPfaffian_constCurvature⟩

/-- **Improved Five-Dimensional Diameter-Free Total-Curvature Pinching Threshold `λ_5^⋆ < 410023 / 500000 < (1 + √113) / 14`**:
Coupling our sharp 4D Singer-Thorpe Pfaffian bound with the `2 × 2` mixed normal-tangent
curvature discriminant yields the unconditional pointwise inequality
`Pf_4(R|_{TΓ}) + (λ / 6) ‖(Ric_R(ν))⊤‖ ≤ 1 + ((√5 - 2) / 4) λ (1 - λ)`, and conditionally on
the integrable Gauss-Bonnet and Hsiung-Minkowski hypotheses of `FiveDimConvexHypersurfaceModel`
lowers Ghomi's five-dimensional diameter-free Willmore-Saleemi total-curvature pinching threshold
(`arXiv:2608.12020`, Theorem 1.2 & Proposition 6.3) from `(1 + √113) / 14 ≈ 0.8307247` to
`λ_5^⋆ = (√5 - 2 + √(73 + 12 √5)) / (2 (4 + √5)) < 410023 / 500000`, with strict total-curvature
excess `𝒢(Γ) > |S⁴|` certified at `λ = 410023 / 500000 < λ_5^{Ghomi}`. -/
@[open_question, search_keys "2608.12020" "1 + sqrt 113" "Willmore Saleemi total curvature" "five dimensional pinched total curvature"]
def ImprovedFiveDimPinchedTotalCurvatureThreshold : Prop :=
  fiveDimPinchingThresholdStar < (410023 / 500000 : ℝ) ∧
  (410023 / 500000 : ℝ) < ghomiFiveDimPinchingThreshold ∧
  (∀ (R : AlgebraicCurvatureTensor 5) (lam : ℝ)
      (nu : Fin 5 → ℝ) (L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ)),
    0 ≤ lam → lam ≤ 1 → IsPinchedCurvature R (-1) (-lam) → IsUnitNormalHyperplane nu L →
    fourDimPfaffian (R.pullback L) + (lam / 6) * tangentialRicciNorm R nu ≤
      1 + ((Real.sqrt 5 - 2) / 4) * lam * (1 - lam)) ∧
  (∀ (X : Type) (lam : ℝ) (M : FiveDimConvexHypersurfaceModel X lam),
    fiveDimPinchingThresholdStar ≤ lam → lam ≤ 1 →
    M.unitSphereFourArea ≤ M.surf.int (fun x => fourDimGaussKronecker (M.principalCurv x))) ∧
  (∀ (X : Type) (M : FiveDimConvexHypersurfaceModel X (410023 / 500000 : ℝ)),
    0 < M.surf.int (fun _ => 1) →
    M.unitSphereFourArea < M.surf.int (fun x => fourDimGaussKronecker (M.principalCurv x)))

theorem improvedFiveDimPinchedTotalCurvatureThreshold_proved :
    ImprovedFiveDimPinchedTotalCurvatureThreshold :=
  ⟨fiveDimPinchingThresholdStar_lt_rational,
   rational_lt_ghomiFiveDimPinchingThreshold,
   fun R _ _ _ hnn hle hR hH => fiveDim_coupled_pfaffian_ricci_bound R hnn hle hR hH,
   fun _ _ M hlb hle => fiveDim_total_curvature_pinched_theorem hlb hle M,
   fun _ M hpos => (fiveDim_strict_excess_below_ghomi_threshold M hpos).2.2⟩

/-- **Conullity-Four Nullspace Characterization, Four-Slice Gauss-Pfaffian Excess, and Five-Dimensional Sharpness (`arXiv:2605.24638v2`)**:
For every `k : ℕ` (`n = 4 + k`) and `c > 0`, the product algebraic curvature tensor
`ℍ⁴(-c²) × ℝ^k` has nonpositive curvature `-c² ≤ K ≤ 0` and exact nullspace `{z | π_4(z) = 0}`
of dimension `k = n - 4` (conullity `4`), while along the 4-dimensional hyperbolic slice
`inclFirstFour k` with umbilical shape operator `diag(ε, ε, ε, ε)` (`0 < ε`, `2 ε² < c²`) its
4D Gauss-Pfaffian `(c² - ε²)²` strictly exceeds `GK = ε⁴` (giving full intrinsic 4D hypersurface
Pfaffian sharpness at `n = 5`, `μ = 1` of Ghomi's threshold `μ ≥ n - 3`, together with the
algebraic positive-factor product inequality). -/
@[open_question, search_keys "2605.24638" "Cartan Hadamard manifolds with nullity" "positive nullity total curvature"]
def ConullityFourSlicePfaffianAndNullitySharpnessBarrier : Prop :=
  (∀ (k : ℕ) (c : ℝ), c ≠ 0 →
    IsPinchedCurvature (hyperbolicFourProductTensor k c) (-(c ^ 2)) 0 ∧
    ∀ z : Fin (4 + k) → ℝ,
      InCurvatureNullspace (hyperbolicFourProductTensor k c) z ↔ projFirstFour k z = 0) ∧
  (∀ (k : ℕ) (c eps : ℝ), 0 < c → 0 < eps → 2 * eps ^ 2 < c ^ 2 →
    fourDimGaussKronecker (fun _ => eps) <
      fourDimPfaffian
        ((hyperbolicFourProductTensor k c).pullback (inclFirstFour k) +
          halfKulkarniNomizu (Matrix.diagonal (fun _ : Fin 4 => eps))
            (Matrix.isSymm_diagonal (fun _ : Fin 4 => eps)))) ∧
  (∀ (k : ℕ) (c eps : ℝ) (transCurv : Fin k → ℝ),
    0 < c → 0 < eps → 2 * eps ^ 2 < c ^ 2 → (∀ r : Fin k, 0 < transCurv r) →
    eps ^ 4 * (∏ r : Fin k, transCurv r) <
      ((c ^ 2 - eps ^ 2) ^ 2) * (∏ r : Fin k, transCurv r))

theorem conullityFourSlicePfaffianAndNullitySharpnessBarrier_proved :
    ConullityFourSlicePfaffianAndNullitySharpnessBarrier :=
  ⟨fun k c hc =>
    ⟨hyperbolicFourProduct_isPinched k c, hyperbolicFourProduct_nullspace_iff k hc⟩,
   fun k _ _ hc heps hlt =>
    conullityFour_fourSlice_pfaffian_exceeds_gaussKronecker k hc heps hlt,
   fun k _ _ tc hc heps hlt htc =>
    conullityFour_allDim_positive_product_comparison k hc heps hlt tc htc⟩

/-- **Six-Dimensional Geroch Pinched Positive-Pfaffian SOS Certificate, Plucker Sign-Flip, and
Algebraic Curvature-Profile Comparisons**:
1. Every curvature tensor `R ∈ ℛ₆` with negative-semidefinite bivector operator
   `⟨R̂(ω), ω⟩ ≤ -λ ‖ω‖²` on `Λ²(ℝ⁶)` (`λ ≥ 0`) satisfies `Pf_6(R) ≤ -λ³ ≤ 0`.
2. On decomposable two-planes, `gerochPinchedSixTensor ∈ ℛ₆` satisfies strictly pinched
   negative sectional curvature `-1 ≤ K_R ≤ -1 / 61 < 0` and strictly positive 6D Pfaffian
   `Pf_6(R) = 471 / 226981 > 0`, while its Plucker-modified operator `N ≼ -I_{15}` has
   `Pf_6(N) ≤ -1 < 0` vs `Pf_6(gerochIntSixTensor) = 471 > 0`.
3. On free positive algebraic scalar-and-curvature-tuple profiles `(vol, area, kap)` (motivated by
   Ghomi `arXiv:2608.12020`, Note 7.3), `(area * σ_1(kap)) / (vol + area * σ_3(kap))` is unbounded
   above, whereas assuming `Mone ≤ Λ * vol` in the Note 7.3 defect expression forces `0 ≤ defect`
   for all `λ ∈ [1 - 15 / (8 C₆ (1 + Λ)), 1]`. -/
@[open_question, search_keys "Geroch positive sectional curvature Gauss Bonnet" "2608.12020" "Kashiwada curvature operator Pfaffian" "Plucker relations Gauss Bonnet"]
def SixDimGerochPinchedPositivePfaffianAndProfileBarriers : Prop :=
  (∀ (R : AlgebraicCurvatureTensor 6) (lam : ℝ),
    0 ≤ lam →
    (∀ w : Fin 15 → ℝ,
      (∑ i : Fin 15, ∑ j : Fin 15, w i * sixBivectorMatrix R i j * w j) ≤
        -lam * (∑ i : Fin 15, (w i) ^ 2)) →
    sixDimPfaffian R ≤ -(lam ^ 3)) ∧
  (IsPinchedCurvature gerochPinchedSixTensor (-1) (-(1 / 61 : ℝ)) ∧
    sixDimPfaffian gerochPinchedSixTensor = (471 / 226981 : ℝ) ∧
    0 < sixDimPfaffian gerochPinchedSixTensor) ∧
  (sixDimOperatorPfaffian gerochPluckerModifiedMatrix ≤ -1 ∧
    sixDimPfaffian gerochIntSixTensor = 471 ∧
    ∀ u v : Fin 6 → ℝ,
      (∑ i : Fin 15, ∑ j : Fin 15,
        sixWedgeVec u v i * gerochPluckerModifiedMatrix i j * sixWedgeVec u v j) =
        gerochIntSixTensor.eval u v u v) ∧
  (∀ K : ℝ, ∃ (vol area : ℝ) (kap : Fin 5 → ℝ),
    0 < vol ∧ 0 < area ∧ (∀ i : Fin 5, 0 < kap i) ∧
      K * (vol + area * fiveDimHypersurfaceThirdMean kap) <
        area * fiveDimHypersurfaceFirstMean kap) ∧
  (∀ Csix bigLambda vol Mone defect lam : ℝ,
    0 < Csix → 0 ≤ bigLambda → 0 ≤ vol → Mone ≤ bigLambda * vol →
    lam ≤ 1 → 1 - 15 / (8 * Csix * (1 + bigLambda)) ≤ lam →
    ((15 / 8 : ℝ) - Csix * (1 - lam)) * vol - Csix * (1 - lam) * Mone ≤ defect →
    0 ≤ defect)

theorem sixDimGerochPinchedPositivePfaffianAndProfileBarriers_proved :
    SixDimGerochPinchedPositivePfaffianAndProfileBarriers :=
  ⟨fun R _ hlam hop => sixDim_negative_curvature_operator_barrier R hlam hop,
   sixDim_geroch_pinched_positive_pfaffian_theorem,
   ⟨sixDim_plucker_modification_pfaffian_sign_flip.2.2.2.1,
    sixDim_plucker_modification_pfaffian_sign_flip.2.2.2.2,
    sixDim_plucker_modification_pfaffian_sign_flip.2.2.1⟩,
   sixDim_note_algebraic_profile_ratio_unbounded,
   fun _ _ _ _ _ _ hC hL hvol hM1 hle hlb hnote =>
    sixDim_bounded_mean_curvature_ratio_pinching_rescue hC hL hvol hM1 hle hlb hnote⟩

end TruthMines.CartanHadamardPinchedTotalCurvature
