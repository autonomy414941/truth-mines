import TruthMines.Frontier
import TruthMines.EscobarSteklovConjecture.SharpenedEscobarBounds

/-!
# Named Questions and Frontier for Escobar's Steklov Eigenvalue Conjecture

Registers the open Escobar Steklov conjecture (`σ_1 ≥ κ` for `n ≥ 2`, `Ric_g ≥ 0`, `A_g ≥ κ g|_Σ`)
together with our settled improvements over Duncan–Kumar (`arXiv:2406.18290v1`).
-/

set_option autoImplicit false

namespace TruthMines.EscobarSteklovConjecture

/-! ## Open frontier questions -/

/-- **Escobar's Steklov Eigenvalue Conjecture (1999)**:
On every compact connected `(n + 1)`-dimensional Riemannian manifold `(M, g)` (`n ≥ 2`) with
nonempty smooth boundary `Σ = ∂M`, `Ric_g ≥ 0` in `M`, and boundary second fundamental form
`A_g ≥ κ g|_Σ` (`κ > 0`), does every non-constant Steklov eigenfunction (`∫_M |∇f|^2 > 0`)
satisfy `σ ≥ κ` (in particular `σ_1(M, g) ≥ κ`)? -/
@[open_question, search_keys "Escobar Steklov eigenvalue conjecture" "2406.18290" "first Steklov eigenvalue non-negative Ricci curvature convex boundary"]
def EscobarSteklovEigenvalueConjecture : Prop :=
  ∀ (n : ℕ) (H : EscobarManifoldHypotheses n) (D : SteklovEigenfunctionData n H),
    0 ≤ H.ricGlobalLower → 0 < H.principalCurvatureLower → 0 < D.intGradSqM →
    H.principalCurvatureLower ≤ D.eigenval

/-! ## Settled questions -/

/-- **Traceless Harmonic Hessian `n / (n + 1)` Factor**:
For every traceless symmetric `(n + 1) × (n + 1)` matrix `H` (`n ≥ 1`) and unit vector `e`,
`‖H e‖^2 ≤ (n / (n + 1)) ‖H‖_F^2`, yielding the sharpened directional Young inequality
`2 |H(u, e)| ≤ (n / (n + 1)) ε |u|^2 + ε⁻¹ ‖H‖_F^2` for any harmonic function `Δf = 0`. -/
@[open_question, search_keys "traceless symmetric matrix row norm bound" "Bochner Reilly harmonic Steklov"]
def TracelessHarmonicHessianSharpFactor : Prop :=
  (∀ (n : ℕ), 1 ≤ n → ∀ (H : Fin (n + 1) → Fin (n + 1) → ℝ),
    (∀ i j, H i j = H j i) → (∑ i, H i i = 0) →
    ∀ (e : Fin (n + 1) → ℝ), (∑ i, e i ^ 2 = 1) →
      ∑ i, (∑ j, H i j * e j) ^ 2 ≤
        ((n : ℝ) / ((n : ℝ) + 1)) * ∑ i, ∑ j, H i j ^ 2) ∧
  (∀ (n : ℕ), 1 ≤ n → ∀ (prodAbs gradSq rowSq frobSq ε : ℝ),
    0 ≤ gradSq → 0 ≤ frobSq → 0 < ε →
    prodAbs ^ 2 ≤ gradSq * rowSq →
    rowSq ≤ ((n : ℝ) / ((n : ℝ) + 1)) * frobSq →
    2 * prodAbs ≤ (((n : ℝ) / ((n : ℝ) + 1)) * ε) * gradSq + ε⁻¹ * frobSq)

theorem tracelessHarmonicHessianSharpFactor_proved :
    TracelessHarmonicHessianSharpFactor :=
  ⟨fun _ hn H hSymm hTrace e he => traceless_symm_row_normSq_le hn H hSymm hTrace e he,
   fun _ hn _ _ _ _ _ hgrad hfrob hε hprod hrow =>
     traceless_hessian_directional_young hn hgrad hfrob hε hprod hrow⟩

/-- **Sharpened Escobar–Steklov Lower Bound Strictly Improving Duncan–Kumar (2024)**:
For every dimension `n ≥ 2`, `κ > 0`, `a ≥ 0`, and collar comparison constant `E`,
`duncanKumarBound n κ a E < sharpenedEscobarBound n κ a E ≤ D.eigenval`, and on the unit
3-ball `B^3` (`n = 2`, `κ = 1`, `a = 0`, `E = 3 + 2√2`), `duncanKumarBound < 3 / 5` while
`614 / 1000 < sharpenedEscobarBound`. -/
@[open_question, search_keys "2406.18290" "Duncan Kumar Steklov eigenvalue" "Escobar Steklov lower bound"]
def SharpenedEscobarSteklovCollarLowerBound : Prop :=
  (∀ (n : ℕ) (H : EscobarManifoldHypotheses n) (D : SteklovEigenfunctionData n H)
      (a β K δ : ℝ),
    0 ≤ a → 0 ≤ H.ricGlobalLower → H.ricCollarLower = a ^ 2 →
    0 < H.principalCurvatureLower → 0 < D.intGradSqM → 0 < D.intGradSqCollar δ →
    0 < δ → δ ≤ H.collarRadius → D.collarAdmissible δ (ebetaK n β K δ) →
    duncanKumarBound n H.principalCurvatureLower a (ebetaK n β K δ) <
      sharpenedEscobarBound n H.principalCurvatureLower a (ebetaK n β K δ) ∧
    sharpenedEscobarBound n H.principalCurvatureLower a (ebetaK n β K δ) ≤ D.eigenval) ∧
  (duncanKumarBound 2 1 0 (3 + 2 * Real.sqrt 2) < 3 / 5 ∧
    (614 / 1000 : ℝ) < sharpenedEscobarBound 2 1 0 (3 + 2 * Real.sqrt 2))

theorem sharpenedEscobarSteklovCollarLowerBound_proved :
    SharpenedEscobarSteklovCollarLowerBound :=
  ⟨fun _ _ D _ _ _ _ ha hRicG hRicC hκ hGradM hGradC hδ0 hδr hadm =>
    sharpened_escobar_theorem_1_2 D ha hRicG hRicC hκ hGradM hGradC hδ0 hδr hadm,
   sharpened_unit_3ball_surpasses_three_fifths⟩

/-- **Sharpened Ricci-Upper-Bound Estimate and Negative-Ricci Spectral Gap**:
Under `Ric_g ≥ 0` in `M`, `Ric_g ≥ a^2` in `M_r`, and `E = n * pbH b H_max δ`,
`sharpenedEscobarBound` strictly beats Duncan–Kumar Theorem 1.9; and under global
`Ric_g ≥ -a^2`, `(a^2 / (n κ), κ / 2]` contains no Steklov eigenvalues (Proposition 3.8). -/
@[open_question, search_keys "2406.18290" "Steklov spectral gap negative Ricci curvature"]
def NegativeRicciSteklovSpectralGapAndRicciUpperBound : Prop :=
  (∀ (n : ℕ) (H : EscobarManifoldHypotheses n) (D : SteklovEigenfunctionData n H)
      (a b Hmax δ : ℝ),
    0 ≤ a → 0 ≤ H.ricGlobalLower → H.ricCollarLower = a ^ 2 →
    0 < H.principalCurvatureLower → 0 < D.intGradSqM → 0 < D.intGradSqCollar δ →
    0 < δ → δ ≤ H.collarRadius → D.collarAdmissible δ ((n : ℝ) * pbH b Hmax δ) →
    duncanKumarBound n H.principalCurvatureLower a ((n : ℝ) * pbH b Hmax δ) <
      sharpenedEscobarBound n H.principalCurvatureLower a ((n : ℝ) * pbH b Hmax δ) ∧
    sharpenedEscobarBound n H.principalCurvatureLower a ((n : ℝ) * pbH b Hmax δ) ≤ D.eigenval) ∧
  (∀ (n : ℕ) (H : EscobarManifoldHypotheses n) (D : SteklovEigenfunctionData n H) (a : ℝ),
    H.ricGlobalLower = -(a ^ 2) → 0 < H.principalCurvatureLower → 0 < D.intGradSqM →
    ¬ (a ^ 2 / ((n : ℝ) * H.principalCurvatureLower) < D.eigenval ∧
       D.eigenval ≤ H.principalCurvatureLower / 2))

theorem negativeRicciSteklovSpectralGapAndRicciUpperBound_proved :
    NegativeRicciSteklovSpectralGapAndRicciUpperBound :=
  ⟨fun _ _ D _ _ _ _ ha hRicG hRicC hκ hGradM hGradC hδ0 hδr hadm =>
    sharpened_escobar_ricci_upper_bound D ha hRicG hRicC hκ hGradM hGradC hδ0 hδr hadm,
   fun _ _ D _ hRicG hκ hGradM =>
    steklov_negative_ricci_spectral_gap D hRicG hκ hGradM⟩

end TruthMines.EscobarSteklovConjecture
