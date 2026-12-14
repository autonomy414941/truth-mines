import TruthMines.CartanHadamardPinchedTotalCurvature.AlgebraicCurvatureAndPinchedPfaffian
import TruthMines.CartanHadamardPinchedTotalCurvature.NewtonTransformsAndFiveDimPinching

/-!
# Named Questions and Frontier for Pinched Total Curvature

The algebraic estimates hold for pinched curvature tensors. The integral comparison
assumes the Gauss–Bonnet identity and two Hsiung–Minkowski inequalities.
-/

set_option autoImplicit false

namespace TruthMines.CartanHadamardPinchedTotalCurvature

open scoped BigOperators

/-! ## Open frontier questions -/

/-- **Five-Dimensional `4 / 5`-Pinched Total Curvature with Retained Radial-Cosine Integrals**:
Does retaining the quadratic radial-cosine terms `∫_Γ ⟨∇r, ν⟩²` and `∫_Γ ⟨∇r, ν⟩² σ_1(A)`
in the Hsiung-Minkowski Newton-transform system (`arXiv:2608.12020`, Note 6.4) establish
`𝒢(Γ) ≥ |S⁴|` for every `FiveDimConvexHypersurfaceModel X (4 / 5)` (pushing the five-dimensional
total-curvature pinching threshold below both `λ_5^⋆ ≈ 0.8200444` and `√(2 / 3) ≈ 0.8164966`)? -/
def FiveDimFourFifthsPinchedTotalCurvatureQuestion : Prop :=
  ∀ (X : Type) (M : FiveDimConvexHypersurfaceModel X (4 / 5 : ℝ)),
    M.unitSphereFourArea ≤ M.surf.int (fun x => fourDimGaussKronecker (M.principalCurv x))

/-! ## Settled questions -/

/-- **Constructive All-Dimension Berger-Karcher Pinched Curvature Polarization Bounds**:
Across every dimension `n`, `-1 ≤ K_R ≤ -λ` (`λ ≤ 1`) implies `|(R - R_{-1})(x, y, z, w)| ≤ 2 (1 - λ)`
on unit vectors and `‖R - R_{-1}‖_F² ≤ 4 n⁴ (1 - λ)²`, while `-b² ≤ K_R ≤ 0` (`b ≥ 0`) implies
`|R(x, y, z, w)| ≤ 2 b²` on unit vectors, replacing the non-constructive compactness argument
in Lemma 2.1 and Theorem 1.1 of Ghomi (`arXiv:2608.12020`). -/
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

end TruthMines.CartanHadamardPinchedTotalCurvature
