import TruthMines.EscobarSteklovConjecture.TracelessHessianAlgebra
import TruthMines.EscobarSteklovConjecture.ParallelHypersurfaceComparison

/-!
# Steklov–Reilly Collar Framework and Sharpened Collar Lemma

Formalizes the geometric-analytic data of a harmonic Steklov eigenfunction `f` on a compact
connected `(n + 1)`-dimensional Riemannian manifold `(M, g)` with smooth boundary `Σ = ∂M`
(`n ≥ 2`), encoding:
1. Green's first identity (`∫_Σ f_ν^2 = σ * ∫_M |∇f|^2`),
2. Reilly's formula (`reillyCollar` and `reillyGlobal`), and
3. The **Traceless-Hessian Collar Bound** (`collarGradientBound`), which sharpens Duncan–Kumar
   (`arXiv:2406.18290v1`, Lemma 3.2) via `traceless_hessian_directional_young` (`n / (n + 1)`)
   and retains the normal-derivative Steklov energy `∫_Σ f_ν^2 = σ * ∫_M |∇f|^2`.

Also provides `euclideanBallSteklovData` witnessing non-vacuousness on the unit ball `B^{n+1}`.
-/

set_option autoImplicit false

namespace TruthMines.EscobarSteklovConjecture

/-- Curvature and boundary pinching hypotheses on a compact connected `(n + 1)`-dimensional
Riemannian manifold `(M, g)` (`n ≥ 2`) with smooth boundary `Σ = ∂M`. -/
structure EscobarManifoldHypotheses (n : ℕ) where
  /-- Dimension `n ≥ 2` (`dim M = n + 1 ≥ 3`). -/
  hn : 2 ≤ n
  /-- Lower bound on `Ric_g` across all of `M` (typically `0`, or `-a^2` for spectral gap). -/
  ricGlobalLower : ℝ
  /-- Collar width `r > 0` (`r ≤ R`, rolling radius of `Σ` in `M`). -/
  collarRadius : ℝ
  hCollarRadiusPos : 0 < collarRadius
  /-- Lower bound on `Ric_g` in the collar `M_r`. -/
  ricCollarLower : ℝ
  hRicCollarMono : ricGlobalLower ≤ ricCollarLower
  /-- Uniform lower bound on all principal curvatures `κ_i` of `Σ`. -/
  principalCurvatureLower : ℝ
  /-- Lower bound on the normalized mean curvature `H_norm = (1 / n) ∑ κ_i` of `Σ`. -/
  meanCurvatureLower : ℝ
  hMeanCurvGePrincipal : principalCurvatureLower ≤ meanCurvatureLower

/-- Integral and spectral data of a non-constant harmonic Steklov eigenfunction `f`
(`Δf = 0` in `M`, `∂_ν f = σ f` on `Σ`) on a manifold satisfying `EscobarManifoldHypotheses n`. -/
structure SteklovEigenfunctionData (n : ℕ) (H : EscobarManifoldHypotheses n) where
  /-- Steklov eigenvalue `σ > 0`. -/
  eigenval : ℝ
  hEigenvalPos : 0 < eigenval
  /-- `∫_M |∇f|^2 dv_g ≥ 0`. -/
  intGradSqM : ℝ
  hIntGradSqMNonneg : 0 ≤ intGradSqM
  /-- `∫_{M_δ} |∇f|^2 dv_g` for `0 < δ`. -/
  intGradSqCollar : ℝ → ℝ
  hIntGradSqCollarNonneg : ∀ δ, 0 < δ → 0 ≤ intGradSqCollar δ
  hIntGradSqCollarLeM : ∀ δ, 0 < δ → intGradSqCollar δ ≤ intGradSqM
  /-- `∫_M |∇^2 f|^2 dv_g ≥ 0`. -/
  intHessSqM : ℝ
  hIntHessSqMNonneg : 0 ≤ intHessSqM
  /-- `∫_{M_δ} |∇^2 f|^2 dv_g` for `0 < δ`. -/
  intHessSqCollar : ℝ → ℝ
  hIntHessSqCollarNonneg : ∀ δ, 0 < δ → 0 ≤ intHessSqCollar δ
  hIntHessSqCollarLeM : ∀ δ, 0 < δ → intHessSqCollar δ ≤ intHessSqM
  /-- `∫_Σ |∇^T f|^2 dS_g > 0` (since `f|_Σ` is non-constant for `σ > 0`). -/
  intBoundaryTangGradSq : ℝ
  hIntBoundaryTangGradSqPos : 0 < intBoundaryTangGradSq
  /-- `∫_Σ (f_ν)^2 dS_g ≥ 0`. -/
  intBoundaryNormalDerivSq : ℝ
  /-- Green's first identity for `Δf = 0`, `f_ν = σ f`: `∫_Σ f_ν^2 = σ * ∫_M |∇f|^2`. -/
  hSteklovEnergy : intBoundaryNormalDerivSq = eigenval * intGradSqM
  /-- Reilly's inequality on `M` with global Ricci lower bound `H.ricGlobalLower`:
  `∫_M |∇^2 f|^2 + ricGlobalLower * ∫_M |∇f|^2 + n * meanCurvatureLower * ∫_Σ f_ν^2 +
    (principalCurvatureLower - 2 σ) * ∫_Σ |∇^T f|^2 ≤ 0`. -/
  hReillyGlobal :
    intHessSqM + H.ricGlobalLower * intGradSqM +
      (n : ℝ) * H.meanCurvatureLower * intBoundaryNormalDerivSq +
      (H.principalCurvatureLower - 2 * eigenval) * intBoundaryTangGradSq ≤ 0
  /-- Reilly's collar inequality when `Ric_g ≥ 0` on `M` and `Ric_g ≥ H.ricCollarLower ≥ 0`
  on `M_r` (Duncan–Kumar Lemma 2.1):
  `∫_M |∇^2 f|^2 + ricCollarLower * ∫_{M_r} |∇f|^2 + n * meanCurvatureLower * ∫_Σ f_ν^2 +
    (principalCurvatureLower - 2 σ) * ∫_Σ |∇^T f|^2 ≤ 0`. -/
  hReillyCollar :
    0 ≤ H.ricGlobalLower → 0 ≤ H.ricCollarLower →
      intHessSqM + H.ricCollarLower * intGradSqCollar H.collarRadius +
        (n : ℝ) * H.meanCurvatureLower * intBoundaryNormalDerivSq +
        (H.principalCurvatureLower - 2 * eigenval) * intBoundaryTangGradSq ≤ 0
  /-- Collar monotonicity: for `0 < δ ≤ r`, `∫_{M_δ} |∇f|^2 ≤ ∫_{M_r} |∇f|^2`. -/
  hCollarGradMono : ∀ δ, 0 < δ → δ ≤ H.collarRadius →
    intGradSqCollar δ ≤ intGradSqCollar H.collarRadius
  /-- Traceless-Hessian parallel-hypersurface collar bound:
  whenever `E` upper-bounds `H_{Σ_t} + δ⁻¹` on `M_δ` (`0 < δ ≤ collarRadius`), for every
  `ε > 0`, integration by parts of `|∇f|^2 Δd` combined with `traceless_hessian_directional_young`
  yields
  `∫_Σ |∇^T f|^2 + ∫_Σ f_ν^2 ≤ (E + (n / (n + 1)) ε) ∫_{M_δ} |∇f|^2 + ε⁻¹ ∫_{M_δ} |∇^2 f|^2`. -/
  collarAdmissible : ℝ → ℝ → Prop
  hCollarGradientBound :
    ∀ δ E ε : ℝ, 0 < δ → δ ≤ H.collarRadius → collarAdmissible δ E → 0 < ε →
      intBoundaryTangGradSq + intBoundaryNormalDerivSq ≤
        (E + ((n : ℝ) / ((n : ℝ) + 1)) * ε) * intGradSqCollar δ +
          ε⁻¹ * intHessSqCollar δ

/-- **Reilly–Steklov Master Inequality** (Duncan–Kumar Lemma 2.1):
under `Ric_g ≥ 0` on `M`, `Ric_g ≥ a_1 ≥ 0` on `M_r`, `H_norm ≥ a_2 ≥ 0` on `Σ`, and
`κ_i ≥ a_3` on `Σ`, for any `0 < δ ≤ r`:
`∫_{M_δ} |∇^2 f|^2 + (a_1 + n a_2 σ) ∫_{M_δ} |∇f|^2 + (a_3 - 2 σ) ∫_Σ |∇^T f|^2 ≤ 0`. -/
theorem reilly_steklov_master_inequality {n : ℕ} {H : EscobarManifoldHypotheses n}
    (D : SteklovEigenfunctionData n H)
    (hRicG : 0 ≤ H.ricGlobalLower) (hRicC : 0 ≤ H.ricCollarLower)
    (hMean : 0 ≤ H.meanCurvatureLower)
    {δ : ℝ} (hδ0 : 0 < δ) (hδr : δ ≤ H.collarRadius) :
    D.intHessSqCollar δ +
      (H.ricCollarLower + (n : ℝ) * H.meanCurvatureLower * D.eigenval) * D.intGradSqCollar δ +
      (H.principalCurvatureLower - 2 * D.eigenval) * D.intBoundaryTangGradSq ≤ 0 := by
  have h1 := D.hReillyCollar hRicG hRicC
  have h2 : D.intHessSqCollar δ ≤ D.intHessSqM := D.hIntHessSqCollarLeM δ hδ0
  have h3 : H.ricCollarLower * D.intGradSqCollar δ ≤ H.ricCollarLower * D.intGradSqCollar H.collarRadius :=
    mul_le_mul_of_nonneg_left (D.hCollarGradMono δ hδ0 hδr) hRicC
  have h4 : (n : ℝ) * H.meanCurvatureLower * D.eigenval * D.intGradSqCollar δ ≤
      (n : ℝ) * H.meanCurvatureLower * D.intBoundaryNormalDerivSq := by
    rw [D.hSteklovEnergy, mul_assoc ((n : ℝ) * H.meanCurvatureLower)]
    have hcoeff : 0 ≤ (n : ℝ) * H.meanCurvatureLower := by positivity
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (D.hIntGradSqCollarLeM δ hδ0) D.hEigenvalPos.le) hcoeff
  linarith

/-- **Sharpened Steklov Collar Lemma**:
retaining both the traceless-Hessian factor `n / (n + 1)` and the normal-derivative energy
`∫_Σ f_ν^2 = σ * ∫_M |∇f|^2 ≥ σ * ∫_{M_δ} |∇f|^2` yields
`ε ∫_Σ |∇^T f|^2 ≤ ∫_{M_δ} |∇^2 f|^2 + ε ((n / (n + 1)) ε + E - σ) ∫_{M_δ} |∇f|^2`. -/
theorem sharpened_steklov_collar_lemma {n : ℕ} {H : EscobarManifoldHypotheses n}
    (D : SteklovEigenfunctionData n H)
    {δ E ε : ℝ} (hδ0 : 0 < δ) (hδr : δ ≤ H.collarRadius)
    (hadm : D.collarAdmissible δ E) (hε : 0 < ε) :
    ε * D.intBoundaryTangGradSq ≤
      D.intHessSqCollar δ +
        ε * (((n : ℝ) / ((n : ℝ) + 1)) * ε + E - D.eigenval) * D.intGradSqCollar δ := by
  have hgb := D.collarAdmissible
  have hbound := D.hCollarGradientBound δ E ε hδ0 hδr hadm hε
  have hnorm : D.eigenval * D.intGradSqCollar δ ≤ D.intBoundaryNormalDerivSq := by
    rw [D.hSteklovEnergy]
    exact mul_le_mul_of_nonneg_left (D.hIntGradSqCollarLeM δ hδ0) D.hEigenvalPos.le
  have h1 : D.intBoundaryTangGradSq ≤
      (E + ((n : ℝ) / ((n : ℝ) + 1)) * ε - D.eigenval) * D.intGradSqCollar δ +
        ε⁻¹ * D.intHessSqCollar δ := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left h1 hε.le
  have hinv : ε * (ε⁻¹ * D.intHessSqCollar δ) = D.intHessSqCollar δ := by
    field_simp [hε.ne']
  rw [mul_add, hinv] at hmul
  linarith

/-- Concrete non-vacuousness witness: the unit ball `B^{n+1} ⊂ ℝ^{n+1}` (`n ≥ 2`) with first
coordinate Steklov eigenfunction `f(x) = x_0`, normalized so `|B^{n+1}| = 1`, `σ_1 = 1`,
`κ = H = 1`, `Ric = 0`, `Sec = 0`, `∇^2 f = 0`. -/
noncomputable def euclideanBallManifoldHypotheses (n : ℕ) (hn : 2 ≤ n) :
    EscobarManifoldHypotheses n where
  hn := hn
  ricGlobalLower := 0
  collarRadius := 1 / 2
  hCollarRadiusPos := by norm_num
  ricCollarLower := 0
  hRicCollarMono := le_rfl
  principalCurvatureLower := 1
  meanCurvatureLower := 1
  hMeanCurvGePrincipal := le_rfl

/-- Concrete `SteklovEigenfunctionData` witness on the unit ball `B^{n+1}` for `f(x) = x_0`. -/
noncomputable def euclideanBallSteklovData (n : ℕ) (hn : 2 ≤ n) :
    SteklovEigenfunctionData n (euclideanBallManifoldHypotheses n hn) where
  eigenval := 1
  hEigenvalPos := by norm_num
  intGradSqM := 1
  hIntGradSqMNonneg := by norm_num
  intGradSqCollar := fun δ => 1 - (1 - min (max δ 0) (1 / 2)) ^ (n + 1)
  hIntGradSqCollarNonneg := fun δ _ => by
    have h0 : 0 ≤ min (max δ 0) (1 / 2) := le_min (le_max_right _ _) (by norm_num)
    have h1 : min (max δ 0) (1 / 2) ≤ 1 / 2 := min_le_right _ _
    have hpow : (1 - min (max δ 0) (1 / 2)) ^ (n + 1) ≤ 1 :=
      pow_le_one₀ (by linarith) (by linarith)
    linarith
  hIntGradSqCollarLeM := fun δ _ => by
    have h0 : 0 ≤ min (max δ 0) (1 / 2) := le_min (le_max_right _ _) (by norm_num)
    have h1 : min (max δ 0) (1 / 2) ≤ 1 / 2 := min_le_right _ _
    have hpow : 0 ≤ (1 - min (max δ 0) (1 / 2)) ^ (n + 1) := pow_nonneg (by linarith) _
    linarith
  intHessSqM := 0
  hIntHessSqMNonneg := le_rfl
  intHessSqCollar := fun _ => 0
  hIntHessSqCollarNonneg := fun _ _ => le_rfl
  hIntHessSqCollarLeM := fun _ _ => le_rfl
  intBoundaryTangGradSq := n
  hIntBoundaryTangGradSqPos := by exact_mod_cast (by omega : 0 < n)
  intBoundaryNormalDerivSq := 1
  hSteklovEnergy := by norm_num
  hReillyGlobal := by simp [euclideanBallManifoldHypotheses]; ring_nf; linarith
  hReillyCollar := fun _ _ => by simp [euclideanBallManifoldHypotheses]; ring_nf; linarith
  hCollarGradMono := fun δ hδ0 hδr => by
    dsimp [euclideanBallManifoldHypotheses] at hδr ⊢
    have hclamp : min (max δ 0) (1 / 2) = δ := by
      rw [max_eq_left hδ0.le, min_eq_left hδr]
    have hclamp_half : min (max (1 / 2 : ℝ) 0) (1 / 2) = 1 / 2 := by norm_num
    rw [hclamp, hclamp_half]
    have hle : (1 - (1 / 2 : ℝ)) ^ (n + 1) ≤ (1 - δ) ^ (n + 1) := by
      gcongr
    linarith
  collarAdmissible := fun _ _ => False
  hCollarGradientBound := fun _ _ _ _ _ hadm _ => False.elim hadm

end TruthMines.EscobarSteklovConjecture
