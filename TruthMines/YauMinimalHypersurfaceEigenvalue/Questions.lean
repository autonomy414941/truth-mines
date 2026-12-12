import TruthMines.Frontier
import TruthMines.YauMinimalHypersurfaceEigenvalue.ThirdOrderBochnerAndChernGapBounds
import Mathlib.Topology.Connected.Basic

/-!
# Named Questions and Frontier for Yau's First Eigenvalue Conjecture on Minimal Hypersurfaces

Registers the general open **Yau First Eigenvalue Conjecture** (S.-T. Yau 1982, Problem 100:
`λ₁(Σ^m) = m` for every closed connected embedded minimal hypersurface `Σ^m ⊂ S^{m+1}`) together
with five pure-kernel settled propositions separating unconditional algebraic/radial-trace advances
from conditional PDE-model bounds, in relation to H. I. Choi and A. N. Wang (*J. Diff. Geom.* 18,
1983), J. Duncan, Y. Sire, and J. Spruck (*IMRN* 2024), A. Jiménez, C. Tapia Chinchay, and H. Zhou
(*Rev. Mat. Iberoam.* 42, 2026), Y. Zhao (`arXiv:2603.20890v2`, March 2026), J. Yu
(`arXiv:2606.10962v2`, June 2026), Ruihan Chen (`arXiv:2611.26893v2`), and C. Zeng
(`arXiv:2508.06123`, unverified claimed general resolution):

* **Open frontier conjecture**:
  - `YauMinimalHypersurfaceFirstEigenvalueConjecture`: Yau's 1982 First Eigenvalue Conjecture
    `λ₁(Σ^m) = m` across **general** (variable-`|A|`) closed connected embedded `C²` minimal
    hypersurfaces `Σ^m ⊂ S^{m+1}`. Note that by the Gauss equation `R = m (m - 1) - |A|²` for
    minimal hypersurfaces in `S^{m+1}`, constant `|A|²` is equivalent to constant scalar curvature,
    for which Ruihan Chen (`arXiv:2611.26893v2`) reports `λ₁(Σ^m) = m` via spherical single-layer
    potentials and heat-kernel bounds; accordingly, the constant-`|A|` eigenvalue case is not
    presented as open here. (Zeng's `arXiv:2508.06123` claims a general proof whose status remains
    unverified in the literature.)
* **Settled unconditional advances, conditional PDE-model bounds, and methodological barriers**:
  - `TelescopingFocalTubeTraceImprovementOverZhao` (**unconditional**): degree-four telescoping
    focal-tube radial trace theorem `Φ(0) ≤ C_{tele}(m, Λ) I_Φ(d₀) + I_G(d₀)` with exact envelope
    `C_{tele}(m, Λ) ≤ sharpTelescopingSlope m * Λ < (45 / 53) * zhaoTubeTraceConst m Λ`, strictly
    improving Y. Zhao (`arXiv:2603.20890v1`, Proposition 2.2) across all `m ≥ 2`, `Λ ≥ √m`.
  - `SharpenedSecondOrderReillyKatoImprovementOverYu` (**conditional on `SecondOrderReillyTubeModel`
    + unconditional algebraic improvement**): slicewise `(m + 1)`-dimensional harmonic two-jet Kato
    ODE bounds strictly improving J. Yu (`arXiv:2606.10962v2`, Theorem 1.2) for all `m ≥ 2`, `Λ ≥ 0`.
  - `SecondOrderReillyKatoQuadraticCurvatureBarrier` (**unconditional ODE barrier for both
    constant-coefficient and variable-coefficient Riccati hypotheses**): explicit smooth exponential
    witnesses (`η'' + 2 Λ η' = 0`, `λ₁ = m / 2 + m (m + 1) / (8 Λ²)`) and polynomial focal-horizon
    witnesses (`η(t) = 1 - t / d₀`, meeting the full variable-coefficient Riccati inequality
    `hRiccatiOde` on `(0, d₀)` with `λ₁ ≤ m / 2 + m² (m + 1) / (6 (m - 1) Λ²)`).
  - `SimultaneousThirdOrderEigenvalueImprovementOverZhaoAndYu` (**conditional on
    `TwoDomainThirdOrderMinimalModel` with continuous-function `SurfaceIntegralFunctional` and
    derived focal-tube + three-jet trace bridge, paired with unconditional closed-form strict
    domination**): proves `sharpenedGeneralMinimalEigenvalueBound m |A|_{min} Λ ≤ λ₁` conditionally
    on the model and proves unconditionally that `sharpenedGeneralMinimalEigenvalueBound` strictly
    exceeds Zhao's Theorem 1.1, Zhao's Eq. (68), and Yu's Theorem 1.2 for all `m ≥ 2`,
    `0 ≤ |A|_{min} ≤ Λ`, `m ≤ Λ²`.
  - `SharpenedConstantCurvatureChernGapAndSteklovBound` (**conditional Bochner-Reilly method and
    Steklov ratio bound + unconditional constant comparisons**): within `TwoDomainThirdOrderMinimalModel`
    with constant `|A|`, sharpens Zhao's local third-order Bochner-Reilly method coefficient from
    `c_{Zhao}(m) < 211 / 5000` to `c_m^⋆ > 71 / 1000` (`c_4^⋆ > 3 / 40`, distinct from Chen's
    non-local single-layer potential resolution `λ₁ = m` in `arXiv:2611.26893v2`) and improves
    Zhao's constant-`|A|` Dirichlet-to-Neumann / Steklov energy and volume constant
    `0 < sharpenedConstantCurvEnergyConst m < zhaoConstantCurvEnergyConst m` (`arXiv:2603.20890v1`,
    Lemma 5.1 & Theorem 1.4).
-/

set_option autoImplicit false

namespace TruthMines.YauMinimalHypersurfaceEigenvalue

open scoped BigOperators

/-! ## Section: Coordinate-Exact `C²` Embedded Minimal Hypersurfaces in `S^{m+1} ⊂ ℝ^{m+2}` -/

/-- Twice continuously differentiable ambient real-valued function on `ℝ^d = Fin d → ℝ` specified
by its value, continuous Euclidean gradient, and continuous symmetric Euclidean Hessian via first-
and second-order directional `HasDerivAt` along all affine lines. -/
structure TwiceDiffAmbientFunction (d : ℕ) where
  val : (Fin d → ℝ) → ℝ
  grad : (Fin d → ℝ) → Fin d → ℝ
  hess : (Fin d → ℝ) → Fin d → Fin d → ℝ
  grad_continuous : Continuous grad
  hess_continuous : Continuous hess
  hess_symm : ∀ (x : Fin d → ℝ) (i j : Fin d), hess x i j = hess x j i
  hasDerivAt_val : ∀ (x v : Fin d → ℝ),
    HasDerivAt (fun t : ℝ => val (fun i => x i + t * v i))
      (∑ i : Fin d, grad x i * v i) 0
  hasDerivAt_grad : ∀ (x v : Fin d → ℝ) (i : Fin d),
    HasDerivAt (fun t : ℝ => grad (fun j => x j + t * v j) i)
      (∑ j : Fin d, hess x i j * v j) 0

/-- Tangential spherical gradient `(∇^{S} Φ)(x) = ∇Φ(x) - ⟨∇Φ(x), x⟩ x` on `S^{d-1} ⊂ ℝ^d`. -/
def sphereGradientVec {d : ℕ} (Phi : TwiceDiffAmbientFunction d) (x : Fin d → ℝ) (i : Fin d) : ℝ :=
  Phi.grad x i - (∑ j : Fin d, Phi.grad x j * x j) * x i

/-- Unit normal vector `n(x) = ∇^{S} Φ(x) / ‖∇^{S} Φ(x)‖` to `{Φ = 0} ⊂ S^{d-1}` in `T_x S^{d-1}`. -/
noncomputable def sphereUnitNormalVec {d : ℕ}
    (Phi : TwiceDiffAmbientFunction d) (x : Fin d → ℝ) (i : Fin d) : ℝ :=
  sphereGradientVec Phi x i / Real.sqrt (vecNormSq (sphereGradientVec Phi x))

/-- Orthogonal projector `(P_x)_{ij} = δ_{ij} - x_i x_j - n_i(x) n_j(x)` from `ℝ^d` onto `T_x Σ`. -/
noncomputable def tangentialProjectorEntry {d : ℕ}
    (Phi : TwiceDiffAmbientFunction d) (x : Fin d → ℝ) (i j : Fin d) : ℝ :=
  (if i = j then (1 : ℝ) else 0) -
    x i * x j -
    sphereUnitNormalVec Phi x i * sphereUnitNormalVec Phi x j

/-- Ambient matrix representation `A_{ij}(x)` of the second fundamental form of `{Φ = 0} ⊂ S^{m+1}`
(extended by zero on `span{x, n(x)}`):
`A_{ij}(x) = (-(P_x (D²Φ(x)) P_x)_{ij} + ⟨∇Φ(x), x⟩ (P_x)_{ij}) / ‖∇^{S} Φ(x)‖`. -/
noncomputable def shapeOperatorEntry {m : ℕ}
    (Phi : TwiceDiffAmbientFunction (m + 2)) (x : Fin (m + 2) → ℝ)
    (i j : Fin (m + 2)) : ℝ :=
  (-(∑ k : Fin (m + 2), ∑ l : Fin (m + 2),
      tangentialProjectorEntry Phi x i k * Phi.hess x k l *
        tangentialProjectorEntry Phi x l j) +
    (∑ k : Fin (m + 2), Phi.grad x k * x k) * tangentialProjectorEntry Phi x i j) /
  Real.sqrt (vecNormSq (sphereGradientVec Phi x))

/-- Squared norm `|A(x)|² = ∑_{i,j} A_{ij}(x)²` of the second fundamental form on `Σ^m ⊂ S^{m+1}`. -/
noncomputable def shapeOperatorFrobSq {m : ℕ}
    (Phi : TwiceDiffAmbientFunction (m + 2)) (x : Fin (m + 2) → ℝ) : ℝ :=
  ∑ i : Fin (m + 2), ∑ j : Fin (m + 2), (shapeOperatorEntry Phi x i j) ^ 2

/-- Scaled mean curvature `‖∇^{S} Φ(x)‖ * H_Σ(x)` of `{Φ = 0} ⊂ S^{m+1}`:
`-(tr D²Φ(x) - D²Φ(x)(x, x) - D²Φ(x)(n(x), n(x))) + m ⟨∇Φ(x), x⟩`. -/
noncomputable def scaledMeanCurvatureExpr {m : ℕ}
    (Phi : TwiceDiffAmbientFunction (m + 2)) (x : Fin (m + 2) → ℝ) : ℝ :=
  -((∑ i : Fin (m + 2), Phi.hess x i i) -
      (∑ i : Fin (m + 2), ∑ j : Fin (m + 2), x i * Phi.hess x i j * x j) -
      (∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
        sphereUnitNormalVec Phi x i * Phi.hess x i j * sphereUnitNormalVec Phi x j)) +
    (m : ℝ) * (∑ i : Fin (m + 2), Phi.grad x i * x i)

/-- Intrinsic Laplace-Beltrami operator `(Δ_Σ (f|_Σ))(x)` of an ambient `C²` function `f` restricted
to a minimal hypersurface `Σ^m = {x ∈ S^{m+1} | Φ(x) = 0}` (`H_Σ(x) = 0`):
`(tr D²f(x) - D²f(x)(x, x) - D²f(x)(n(x), n(x))) - m ⟨∇f(x), x⟩`. -/
noncomputable def minimalSurfaceLaplaceBeltrami {m : ℕ}
    (Phi f : TwiceDiffAmbientFunction (m + 2)) (x : Fin (m + 2) → ℝ) : ℝ :=
  ((∑ i : Fin (m + 2), f.hess x i i) -
    (∑ i : Fin (m + 2), ∑ j : Fin (m + 2), x i * f.hess x i j * x j) -
    (∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
      sphereUnitNormalVec Phi x i * f.hess x i j * sphereUnitNormalVec Phi x j)) -
  (m : ℝ) * (∑ i : Fin (m + 2), f.grad x i * x i)

/-- Closed connected embedded `C²` minimal hypersurface `Σ^m = {x ∈ S^{m+1} | Φ(x) = 0} ⊂ S^{m+1}`
(automatically real-analytic `C^∞` and compact, since `S^{m+1}` is compact and `Φ` is continuous). -/
structure EmbeddedMinimalSphereHypersurface (m : ℕ) where
  Phi : TwiceDiffAmbientFunction (m + 2)
  hDim : 2 ≤ m
  hConnected : IsConnected {x : Fin (m + 2) → ℝ | vecNormSq x = 1 ∧ Phi.val x = 0}
  hRegular : ∀ x : Fin (m + 2) → ℝ,
    vecNormSq x = 1 → Phi.val x = 0 → 0 < vecNormSq (sphereGradientVec Phi x)
  hMinimal : ∀ x : Fin (m + 2) → ℝ,
    vecNormSq x = 1 → Phi.val x = 0 → scaledMeanCurvatureExpr Phi x = 0

/-- Coordinate linear function `x ↦ x_a` on `ℝ^d` as a `TwiceDiffAmbientFunction d`. -/
def ambientCoordFunction {d : ℕ} (a : Fin d) : TwiceDiffAmbientFunction d where
  val := fun x => x a
  grad := fun _ i => if i = a then 1 else 0
  hess := fun _ _ _ => 0
  grad_continuous := continuous_const
  hess_continuous := continuous_const
  hess_symm := fun _ _ _ => rfl
  hasDerivAt_val := fun x v => by
    have hlin : HasDerivAt (fun t : ℝ => x a + t * v a) (v a) 0 := by
      have hm := (hasDerivAt_id' (0 : ℝ)).mul_const (v a)
      exact ((hasDerivAt_const (0 : ℝ) (x a)).add hm).congr_deriv (by ring)
    have hsum : (∑ i : Fin d, (if i = a then (1 : ℝ) else 0) * v i) = v a := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
      have hoff : ∑ i ∈ Finset.univ.erase a, (if i = a then (1 : ℝ) else 0) * v i = 0 := by
        refine Finset.sum_eq_zero (fun i hi => ?_)
        simp [Finset.ne_of_mem_erase hi]
      rw [hoff, add_zero]; simp
    rw [hsum]
    exact hlin
  hasDerivAt_grad := fun _ _ _ => by
    simp only [zero_mul, Finset.sum_const_zero]
    exact hasDerivAt_const (0 : ℝ) _

/-- **Takahashi Coordinate Eigenvalue Verification**:
For any defining function `Phi` and coordinate `a : Fin (m + 2)`, the ambient coordinate function
`f_a(x) = x_a` satisfies `Δ_Σ f_a(x) + m f_a(x) = 0` identically, confirming the exact sign and
normalization `λ = m` of `minimalSurfaceLaplaceBeltrami`. -/
theorem takahashi_coordinate_eigenvalue_identity {m : ℕ}
    (Phi : TwiceDiffAmbientFunction (m + 2)) (a : Fin (m + 2)) (x : Fin (m + 2) → ℝ) :
    minimalSurfaceLaplaceBeltrami Phi (ambientCoordFunction a) x +
      (m : ℝ) * (ambientCoordFunction a).val x = 0 := by
  unfold minimalSurfaceLaplaceBeltrami ambientCoordFunction
  dsimp only
  simp only [mul_zero, zero_mul, Finset.sum_const_zero, sub_zero, zero_sub]
  have hsum : (∑ i : Fin (m + 2), (if i = a then (1 : ℝ) else 0) * x i) = x a := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
    have hoff : ∑ i ∈ Finset.univ.erase a, (if i = a then (1 : ℝ) else 0) * x i = 0 := by
      refine Finset.sum_eq_zero (fun i hi => ?_)
      simp [Finset.ne_of_mem_erase hi]
    rw [hoff, add_zero]; simp
  rw [hsum]
  ring

/-! ## Section: Open Frontier Conjecture -/

/-- **Yau's First Eigenvalue Conjecture (S.-T. Yau 1982, Problem 100)**:
For every dimension `m ≥ 2` and every general (variable-`|A|`) closed connected embedded minimal
hypersurface `Σ^m ⊂ S^{m+1}` (`S : EmbeddedMinimalSphereHypersurface m`), every nonconstant `C²`
eigenfunction `f` on `Σ^m` (`Δ_Σ f + λ f = 0` on `Σ^m` with `λ > 0`) satisfies `(m : ℝ) ≤ λ`
(so that together with `takahashi_coordinate_eigenvalue_identity`, `λ₁(Σ^m) = m`).
Note: under constant scalar curvature `R = m (m - 1) - |A|²` (equivalently constant `|A|²`),
X. Chen (`arXiv:2611.26893v2`) reports `λ₁(Σ^m) = m`; the general variable-`|A|` conjecture
remains open. -/
@[open_question, search_keys "Yau first eigenvalue conjecture" "embedded minimal hypersurface unit sphere" "2603.20890" "2606.10962" "Choi Wang minimal hypersurface"]
def YauMinimalHypersurfaceFirstEigenvalueConjecture : Prop :=
  ∀ (m : ℕ) (S : EmbeddedMinimalSphereHypersurface m)
    (f : TwiceDiffAmbientFunction (m + 2)) (lam : ℝ),
    0 < lam →
    (∃ x y : Fin (m + 2) → ℝ,
      vecNormSq x = 1 ∧ S.Phi.val x = 0 ∧
      vecNormSq y = 1 ∧ S.Phi.val y = 0 ∧ f.val x ≠ f.val y) →
    (∀ x : Fin (m + 2) → ℝ,
      vecNormSq x = 1 → S.Phi.val x = 0 →
      minimalSurfaceLaplaceBeltrami S.Phi f x + lam * f.val x = 0) →
    (m : ℝ) ≤ lam

/-! ## Section: Settled Pure-Kernel Advances and Methodological Barriers -/

/-- **Degree-Four Telescoping Focal-Tube Radial Trace Theorem and Strict `45 / 53` Factor
Improvement Over Y. Zhao (`arXiv:2603.20890v1`, Proposition 2.2)**:
Across every dimension `m ≥ 2` and curvature bound `Λ ≥ √m` (`0 ≤ Λ`, `m ≤ Λ²`), the degree-four
telescoping cutoff proves the universal focal-tube radial trace inequality
`Φ(0) ≤ C_{tele}(m, Λ) * I_Φ(d₀) + I_G(d₀)` and satisfies the exact dimension-only envelope
`C_{tele}(m, Λ) ≤ sharpTelescopingSlope m * Λ` and strict universal improvement
`0 < C_{tele}(m, Λ) < (45 / 53) * zhaoTubeTraceConst m Λ < zhaoTubeTraceConst m Λ`. -/
@[open_question, search_keys "2603.20890" "Howard rolling theorem focal tube trace" "minimal hypersurface parallel mean curvature Riccati" "Yau first eigenvalue focal radius"]
def TelescopingFocalTubeTraceImprovementOverZhao : Prop :=
  (∀ (m : ℕ), 2 ≤ m →
    ∀ (Lam dzero : ℝ), 0 ≤ Lam → 0 ≤ dzero →
      parallelTubeFactor m Lam dzero = 0 →
      (∀ r ∈ Set.Ioo (0 : ℝ) dzero, 0 ≤ Real.sin r) →
      (∀ r ∈ Set.Ioo (0 : ℝ) dzero, 0 < parallelTubeFactor m Lam r) →
      ∀ (Phi Phi' IPhi IG G : ℝ → ℝ),
        (∀ r ∈ Set.Ioo (0 : ℝ) dzero, 0 ≤ Phi r) →
        (∀ r ∈ Set.Ioo (0 : ℝ) dzero, 0 ≤ G r) →
        (∀ r ∈ Set.Icc (0 : ℝ) dzero, HasDerivAt Phi (Phi' r) r) →
        (∀ r ∈ Set.Icc (0 : ℝ) dzero, HasDerivAt IPhi (Phi r) r) →
        (∀ r ∈ Set.Icc (0 : ℝ) dzero, HasDerivAt IG (G r) r) →
        IPhi 0 = 0 → IG 0 = 0 →
        (∀ r ∈ Set.Ioo (0 : ℝ) dzero,
          -Phi' r ≤ G r +
            ((((m : ℝ) + Lam ^ 2) * Real.sin r) / parallelTubeFactor m Lam r) * Phi r) →
        Phi 0 ≤ telescopingTubeTraceConst m Lam * IPhi dzero + IG dzero) ∧
  (∀ (m : ℕ), 2 ≤ m →
    ∀ (Lam : ℝ), 0 ≤ Lam → (m : ℝ) ≤ Lam ^ 2 →
      0 < telescopingTubeTraceConst m Lam ∧
      telescopingTubeTraceConst m Lam ≤ sharpTelescopingSlope m * Lam ∧
      telescopingTubeTraceConst m Lam < (45 / 53 : ℝ) * zhaoTubeTraceConst m Lam ∧
      telescopingTubeTraceConst m Lam < zhaoTubeTraceConst m Lam)

theorem telescopingFocalTubeTraceImprovementOverZhao_proved :
    TelescopingFocalTubeTraceImprovementOverZhao :=
  ⟨fun _ hm _ _ hLam hd0 hpsi0 hsin hpsi Phi Phi' IPhi IG G hP hG hdP hdIP hdIG hIP0 hIG0 hode =>
    sharpened_focal_tube_trace_theorem hm hLam hd0 hpsi0 hsin hpsi
      Phi Phi' IPhi IG G hP hG hdP hdIP hdIG hIP0 hIG0 hode,
   fun _ hm _ hLam hsim =>
    let ⟨hp, h45, hlt⟩ := telescopingTubeTraceConst_lt_zhaoTubeTraceConst hm hLam hsim
    ⟨hp, telescopingTubeTraceConst_le_sharpTelescopingSlope hm hLam hsim, h45, hlt⟩⟩

/-- **Sharpened Second-Order Reilly-Bochner-Kato Eigenvalue Bounds Strictly Improving
J. Yu (`arXiv:2606.10962v2`, June 2026, Theorem 1.2)**:
Combines ambient `(m + 1)`-dimensional harmonic two-jet Kato (`traceFreeSymm_matVec_normSq_bound`)
with variationally sharp slicewise Cauchy-Schwarz (`1 / 3 > 8 / 27`) and polynomial ODE integration
by parts to prove `λ₁ ≥ m / 2 + m (m + 1) / (24 (√(Λ² + 2 λ₁) + Λ)²)` (strictly exceeding Yu's
Theorem 1.2 by at least the factor `9 (m + 1) / (8 m) > 1` on `λ₁ - m / 2` for all `m ≥ 2`,
`Λ ≥ 0`, `0 < λ₁ ≤ m`) as well as the full-focal-tube telescoping-Riccati bound
`λ₁ ≥ m / 2 + m (m + 1) / (6 (C_{tele}(m, Λ) + 4 λ₁ d₀)²)`. -/
@[open_question, search_keys "2606.10962" "Reilly formula minimal hypersurface first eigenvalue" "refined Kato inequality harmonic extension sphere" "Duncan Sire Spruck minimal hypersurface"]
def SharpenedSecondOrderReillyKatoImprovementOverYu : Prop :=
  (∀ (m : ℕ) (mdl : SecondOrderReillyTubeModel m) (Lam : ℝ) (etaSecond : ℝ → ℝ),
    0 ≤ Lam → 0 < mdl.lamOne →
    (∀ t ∈ Set.Icc (0 : ℝ) mdl.tau, HasDerivAt mdl.etaDeriv (etaSecond t) t) →
    (∀ t ∈ Set.Ioo (0 : ℝ) mdl.tau, 0 ≤ etaSecond t) →
    (∀ t ∈ Set.Ioo (0 : ℝ) mdl.tau,
      etaSecond t + 2 * Lam * mdl.etaDeriv t ≤ 4 * mdl.lamOne * mdl.eta 0) →
    1 / (Real.sqrt (Lam ^ 2 + 2 * mdl.lamOne) + Lam) ≤ mdl.tau →
    sharpenedSecondOrderConstantTubeBound m Lam mdl.lamOne ≤ mdl.lamOne) ∧
  (∀ (m : ℕ) (Lam lamOne : ℝ),
    2 ≤ m → 0 ≤ Lam → 0 < lamOne → lamOne ≤ (m : ℝ) →
    yuSecondOrderLowerBound m Lam < sharpenedSecondOrderConstantTubeBound m Lam lamOne ∧
    (9 * ((m : ℝ) + 1)) / (8 * (m : ℝ)) * (yuSecondOrderLowerBound m Lam - (m : ℝ) / 2) ≤
      sharpenedSecondOrderConstantTubeBound m Lam lamOne - (m : ℝ) / 2) ∧
  (∀ (m : ℕ) (mdl : SecondOrderReillyTubeModel m) (Lam : ℝ) (etaSecond : ℝ → ℝ),
    0 ≤ Lam → 0 ≤ mdl.lamOne →
    parallelTubeFactor m Lam mdl.tau = 0 →
    (∀ r ∈ Set.Ioo (0 : ℝ) mdl.tau, 0 ≤ Real.sin r) →
    (∀ r ∈ Set.Ioo (0 : ℝ) mdl.tau, 0 < parallelTubeFactor m Lam r) →
    (∀ t ∈ Set.Icc (0 : ℝ) mdl.tau, HasDerivAt mdl.etaDeriv (etaSecond t) t) →
    (∀ t ∈ Set.Ioo (0 : ℝ) mdl.tau, 0 ≤ etaSecond t) →
    (∀ t ∈ Set.Ioo (0 : ℝ) mdl.tau,
      etaSecond t ≤ 4 * mdl.lamOne * mdl.eta 0 +
        ((((m : ℝ) + Lam ^ 2) * Real.sin t) / parallelTubeFactor m Lam t) * (-mdl.etaDeriv t)) →
    sharpenedSecondOrderTelescopingBound m Lam mdl.lamOne mdl.tau ≤ mdl.lamOne)

theorem sharpenedSecondOrderReillyKatoImprovementOverYu_proved :
    SharpenedSecondOrderReillyKatoImprovementOverYu :=
  ⟨fun _ mdl _ etaSecond hLam hlam hd hc hode htau =>
    (secondOrder_constantTube_kato_eigenvalue_bound mdl hLam hlam etaSecond hd hc hode htau).2,
   fun _ _ _ hm hLam hlam hTak =>
    secondOrder_strictly_improves_yu hm hLam hlam hTak,
   fun _ mdl _ etaSecond hLam hlam hpsi0 hsin hpsi hd hc hode =>
    (secondOrder_telescopingRiccati_kato_eigenvalue_bound
      mdl hLam hlam hpsi0 hsin hpsi etaSecond hd hc hode).2⟩

/-- **Methodological `O(m² / Λ²)` Second-Order Focal-Tube Barriers (Both Constant-Coefficient and
Variable-Coefficient Riccati Hypotheses)**:
1. Constant-coefficient tube ODE barrier: for every `m ≥ 2`, `Λ > 0`, `τ > 0`, explicit exponential
   boundary-layer profiles satisfy `SecondOrderReillyTubeModel m`, `η''(t) + 2 Λ η'(t) = 0`
   (`η''(t) > 0`), and exact slicewise Kato equality with `λ₁ = m / 2 + m (m + 1) / (8 Λ²)`.
2. Variable-coefficient Riccati focal-horizon barrier: on every Howard focal radius `dzero > 0`
   (`parallelTubeFactor m Lam dzero = 0`, `sin r ≥ 0` and `parallelTubeFactor m Lam r > 0` on
   `(0, dzero)`), explicit polynomial profiles `η(t) = 1 - t / dzero` satisfy
   `SecondOrderReillyTubeModel m`, convexity `0 ≤ η''(t)`, exact slicewise Kato equality, **and the
   full variable-coefficient Riccati differential inequality `hRiccatiOde`** on `(0, dzero)` with
   `λ₁ = m / 2 + m (m + 1) dzero² / 6 ≤ m / 2 + m² (m + 1) / (6 (m - 1) Λ²)`. -/
@[open_question, search_keys "2606.10962" "Reilly formula minimal hypersurface barrier" "Jimenez Tapia Chinchay Zhou minimal hypersurface" "second order Bochner Kato boundary layer"]
def SecondOrderReillyKatoQuadraticCurvatureBarrier : Prop :=
  (∀ (m : ℕ) (Lam tau : ℝ), 2 ≤ m → 0 < Lam → 0 < tau →
    ∃ (mdl : SecondOrderReillyTubeModel m) (etaSecond : ℝ → ℝ),
      mdl.tau = tau ∧
      mdl.lamOne = (m : ℝ) / 2 + ((m : ℝ) * ((m : ℝ) + 1)) / (8 * Lam ^ 2) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) tau, HasDerivAt mdl.etaDeriv (etaSecond t) t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) tau, 0 < etaSecond t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) tau, etaSecond t + 2 * Lam * mdl.etaDeriv t = 0) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) tau,
        (m : ℝ) * ((m : ℝ) + 1) * (mdl.eta t) ^ 2 = mdl.hessShellDeriv t * (-mdl.etaDeriv t))) ∧
  (∀ (m : ℕ) (Lam dzero : ℝ), 2 ≤ m → 0 < Lam → 0 < dzero →
    parallelTubeFactor m Lam dzero = 0 →
    (∀ r ∈ Set.Ioo (0 : ℝ) dzero, 0 ≤ Real.sin r) →
    (∀ r ∈ Set.Ioo (0 : ℝ) dzero, 0 < parallelTubeFactor m Lam r) →
    ∃ (mdl : SecondOrderReillyTubeModel m) (etaSecond : ℝ → ℝ),
      mdl.tau = dzero ∧
      mdl.lamOne = (m : ℝ) / 2 + ((m : ℝ) * ((m : ℝ) + 1) * dzero ^ 2) / 6 ∧
      mdl.lamOne ≤
        (m : ℝ) / 2 + ((m : ℝ) ^ 2 * ((m : ℝ) + 1)) / (6 * ((m : ℝ) - 1) * Lam ^ 2) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) dzero, HasDerivAt mdl.etaDeriv (etaSecond t) t) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) dzero, 0 ≤ etaSecond t) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) dzero,
        etaSecond t ≤
          4 * mdl.lamOne * mdl.eta 0 +
            ((((m : ℝ) + Lam ^ 2) * Real.sin t) / parallelTubeFactor m Lam t) *
              (-mdl.etaDeriv t)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) dzero,
        (m : ℝ) * ((m : ℝ) + 1) * (mdl.eta t) ^ 2 = mdl.hessShellDeriv t * (-mdl.etaDeriv t)))

theorem secondOrderReillyKatoQuadraticCurvatureBarrier_proved :
    SecondOrderReillyKatoQuadraticCurvatureBarrier :=
  ⟨fun _ _ _ hm hLam htau => secondOrder_exponential_boundaryLayer_barrier hm hLam htau,
   fun _ _ _ hm hLam hdzero hpsi0 hsin hpsi =>
    secondOrder_riccati_focalHorizon_barrier hm hLam hdzero hpsi0 hsin hpsi⟩

/-- **Conditional General Two-Domain Third-Order Eigenvalue Bound and Unconditional Simultaneous
Strict Improvement Over Both Y. Zhao (`arXiv:2603.20890v1`, Theorem 1.1 & Eq. 68) and J. Yu
(`arXiv:2606.10962v2`, June 2026, Theorem 1.2)**:
Conditionally on `TwoDomainThirdOrderMinimalModel m Sigma` (with continuous-function
`SurfaceIntegralFunctional` on compact `Sigma` and derived focal-tube + three-jet trace bridge),
`sharpenedGeneralMinimalEigenvalueBound m |A|_{min} Λ ≤ λ₁`; and unconditionally across all
`m ≥ 2`, `0 ≤ A_{min} ≤ Λ`, `m ≤ Λ²`, `sharpenedGeneralMinimalEigenvalueBound m A_{min} Λ`
strictly exceeds Zhao's Theorem 1.1, Zhao's Eq. (68), and Yu's Theorem 1.2 simultaneously. -/
@[open_question, search_keys "2603.20890" "2606.10962" "Yau first eigenvalue embedded minimal hypersurface" "third order Bochner Reilly minimal hypersurface"]
def SimultaneousThirdOrderEigenvalueImprovementOverZhaoAndYu : Prop :=
  (∀ (m : ℕ) (Sigma : Type) [TopologicalSpace Sigma] [CompactSpace Sigma]
    (mdl : TwoDomainThirdOrderMinimalModel m Sigma),
    sharpenedGeneralMinimalEigenvalueBound m mdl.curvMin mdl.curvMax ≤ mdl.lamOne) ∧
  (∀ (m : ℕ) (Amin Lam : ℝ),
    2 ≤ m → 0 ≤ Amin → Amin ≤ Lam → (m : ℝ) ≤ Lam ^ 2 →
    zhaoMainTheoremEigenvalueBound m Amin Lam ≤ zhaoEqSixtyEightEigenvalueBound m Amin Lam ∧
    zhaoEqSixtyEightEigenvalueBound m Amin Lam < sharpenedGeneralMinimalEigenvalueBound m Amin Lam ∧
    yuSecondOrderLowerBound m Lam < sharpenedGeneralMinimalEigenvalueBound m Amin Lam)

theorem simultaneousThirdOrderEigenvalueImprovementOverZhaoAndYu_proved :
    SimultaneousThirdOrderEigenvalueImprovementOverZhaoAndYu :=
  ⟨fun _ _ _ _ mdl => thirdOrder_general_minimal_eigenvalue_theorem mdl,
   fun _ _ _ hm hAmin hle hsim =>
    sharpenedGeneralBound_strictly_improves_zhao_and_yu hm hAmin hle hsim⟩

/-- **Conditional Constant-`|A|` Third-Order Bochner-Reilly Method Coefficient (`c_m^⋆ > 71 / 1000`,
`c_4^⋆ > 3 / 40`) and Sharpened Dirichlet-to-Neumann / Steklov Energy Constant Over Y. Zhao
(`arXiv:2603.20890v1`, Theorem 1.2, Lemma 5.1 & Theorem 1.4)**:
1. Conditionally on `TwoDomainThirdOrderMinimalModel m Sigma` with constant `|A|`
   (`curvMin = curvMax`), `((1 / 2) + sharpenedChernConstantCurvCoeff m) * m ≤ λ₁`, where
   unconditionally `zhaoConstantCurvChernCoeff m < 211 / 5000 < 71 / 1000 < sharpenedChernConstantCurvCoeff m`
   and `3 / 40 < sharpenedChernConstantCurvCoeff 4` (quantifying the local third-order
   Bochner-Reilly method improvement over Zhao Theorem 1.2; in the geometric constant scalar
   curvature / constant-`|A|²` setting, X. Chen `arXiv:2611.26893v2` reports `λ₁ = m` via spherical
   single-layer potentials).
2. Conditionally on `TwoDomainThirdOrderMinimalModel m Sigma` with pointwise constant `|A|` and
   `0 < ∫_Σ f²`, `E_{dir} / ∫_Σ f² ≤ sharpenedConstantCurvEnergyConst m / curvMax`, where
   unconditionally `0 < sharpenedConstantCurvEnergyConst m < zhaoConstantCurvEnergyConst m` for
   every `m ≥ 2` (improving Zhao Lemma 5.1 & Theorem 1.4). -/
@[open_question, search_keys "2603.20890" "Chern problem constant second fundamental form first eigenvalue" "Steklov eigenvalue minimal hypersurface volume bound" "Yau first eigenvalue constant scalar curvature"]
def SharpenedConstantCurvatureChernGapAndSteklovBound : Prop :=
  (∀ (m : ℕ) (Sigma : Type) [TopologicalSpace Sigma] [CompactSpace Sigma]
    (mdl : TwoDomainThirdOrderMinimalModel m Sigma),
    mdl.curvMin = mdl.curvMax →
    ((1 / 2 : ℝ) + sharpenedChernConstantCurvCoeff m) * (m : ℝ) ≤ mdl.lamOne) ∧
  (∀ m : ℕ, 2 ≤ m →
    zhaoConstantCurvChernCoeff m < 211 / 5000 ∧
    (71 / 1000 : ℝ) < sharpenedChernConstantCurvCoeff m ∧
    (5 / 3 : ℝ) * zhaoConstantCurvChernCoeff m < sharpenedChernConstantCurvCoeff m ∧
    (3 / 40 : ℝ) < sharpenedChernConstantCurvCoeff 4) ∧
  (∀ (m : ℕ) (Sigma : Type) [TopologicalSpace Sigma] [CompactSpace Sigma]
    (mdl : TwoDomainThirdOrderMinimalModel m Sigma),
    (∀ p : Sigma, vecNormSq (mdl.mu p) = mdl.curvMax ^ 2) →
    0 < mdl.surf.eval (fun p => (mdl.eigenfun p) ^ 2) (mdl.hEigenfunCont.pow 2) →
    mdl.dirichletEnergy /
        mdl.surf.eval (fun p => (mdl.eigenfun p) ^ 2) (mdl.hEigenfunCont.pow 2) ≤
      sharpenedConstantCurvEnergyConst m / mdl.curvMax) ∧
  (∀ m : ℕ, 2 ≤ m →
    0 < sharpenedConstantCurvEnergyConst m ∧
    sharpenedConstantCurvEnergyConst m < zhaoConstantCurvEnergyConst m)

theorem sharpenedConstantCurvatureChernGapAndSteklovBound_proved :
    SharpenedConstantCurvatureChernGapAndSteklovBound :=
  ⟨fun _ _ _ _ mdl hconst => thirdOrder_constantCurvature_chern_gap_theorem mdl hconst,
   fun _ hm => sharpenedChernConstantCurvCoeff_exceeds_threshold_and_zhao hm,
   fun _ _ _ _ mdl hpt hf => (thirdOrder_constantCurvature_steklov_energy_and_volume_bound mdl hpt hf).1,
   fun _ hm => sharpenedConstantCurvEnergyConst_lt_zhaoConstantCurvEnergyConst hm⟩

end TruthMines.YauMinimalHypersurfaceEigenvalue
