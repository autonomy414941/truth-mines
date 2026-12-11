import TruthMines.Frontier
import TruthMines.YauMinimalHypersurfaceEigenvalue.ThirdOrderBochnerAndChernGapBounds
import Mathlib.Topology.Connected.Basic

/-!
# Named Questions and Frontier for Yau's First Eigenvalue Conjecture on Minimal Hypersurfaces

Registers the open frontier conjectures and five pure-kernel settled advances on
**Yau's First Eigenvalue Conjecture** (S.-T. Yau 1982, Problem 100: `λ₁(Σ^m) = m` for every closed
connected embedded minimal hypersurface `Σ^m ⊂ S^{m+1}`), building on and strictly advancing
H. I. Choi and A. N. Wang (*J. Diff. Geom.* 18, 1983), J. Duncan, Y. Sire, and J. Spruck
(*IMRN* 2024), A. Jiménez, C. Tapia Chinchay, and H. Zhou (*Rev. Mat. Iberoam.* 42, 2026),
Y. Zhao (`arXiv:2603.20890v1`, March 2026), and J. Yu (`arXiv:2606.10962v2`, June 2026):

* **Open frontier conjectures**:
  - `YauMinimalHypersurfaceFirstEigenvalueConjecture`: Yau's 1982 First Eigenvalue Conjecture
    `λ₁(Σ^m) = m` (i.e. `(m : ℝ) ≤ λ` for every positive Laplace-Beltrami eigenvalue `λ > 0` on
    every closed connected embedded `C²` minimal hypersurface `Σ^m ⊂ S^{m+1}`, matching Takahashi's
    coordinate eigenvalue `m`).
  - `ConstantCurvatureMinimalHypersurfaceThreeQuartersEigenvalueQuestion`: Y. Zhao's constant-`|A|`
    Chern-regime Open Problem (`arXiv:2603.20890v1`, lines 140-146: improving `λ₁(Σ^m) - m / 2`
    toward `m / 2`) specialized to the halfway milestone `λ₁(Σ^m) ≥ (3 / 4) m` across all closed
    connected embedded minimal hypersurfaces `Σ^m ⊂ S^{m+1}` of constant `|A|`.
* **Settled advances and methodological barriers**:
  - `TelescopingFocalTubeTraceImprovementOverZhao`: degree-four telescoping focal-tube radial trace
    theorem `Φ(0) ≤ C_{tele}(m, Λ) I_Φ(d₀) + I_G(d₀)` with exact envelope
    `C_{tele}(m, Λ) ≤ sharpTelescopingSlope m * Λ < (45 / 53) * zhaoTubeTraceConst m Λ`, strictly
    improving Y. Zhao (`arXiv:2603.20890v1`, Proposition 2.2) across all `m ≥ 2`, `Λ ≥ √m`.
  - `SharpenedSecondOrderReillyKatoImprovementOverYu`: slicewise `(m + 1)`-dimensional harmonic
    two-jet Kato bounds `λ₁ ≥ m / 2 + m (m + 1) / (24 (√(Λ² + 2 λ₁) + Λ)²)` and full-focal-tube
    telescoping-Riccati bound `λ₁ ≥ m / 2 + m (m + 1) / (6 (C_{tele}(m, Λ) + 4 λ₁ d₀)²)`, strictly
    improving J. Yu (`arXiv:2606.10962v2`, June 2026, Theorem 1.2) for all `m ≥ 2`, `Λ ≥ 0`.
  - `SecondOrderReillyKatoQuadraticCurvatureBarrier`: explicit smooth exponential boundary-layer
    witnesses proving that no second-order Reilly-Bochner-Kato tube bound can exceed
    `m / 2 + m (m + 1) / (8 Λ²) = m / 2 + O(m² / Λ²)` as `Λ → ∞`.
  - `SimultaneousThirdOrderEigenvalueImprovementOverZhaoAndYu`: closed-form two-domain third-order
    Bochner-Reilly-Kato lower bound `sharpenedGeneralMinimalEigenvalueBound m |A|_{min} Λ ≤ λ₁`
    simultaneously and strictly exceeding both Y. Zhao (`arXiv:2603.20890v1`, Theorem 1.1 & Eq. 68)
    and J. Yu (`arXiv:2606.10962v2`, Theorem 1.2) for all `m ≥ 2`, `0 ≤ |A|_{min} ≤ Λ`, `m ≤ Λ²`.
  - `SharpenedConstantCurvatureChernGapAndSteklovBound`: uniform constant-`|A|` dimension-only gap
    `λ₁ ≥ (1 / 2 + c_m^⋆) m` with `c_m^⋆ > 71 / 1000 > (5 / 3) * c_{Zhao}(m)` for all `m ≥ 2` and
    `c_4^⋆ > 3 / 40 = 0.075` at `m = 4`, together with sharpened constant-`|A|` Dirichlet-to-Neumann
    Steklov energy constant `0 < sharpenedConstantCurvEnergyConst m < zhaoConstantCurvEnergyConst m`
    strictly improving Y. Zhao (`arXiv:2603.20890v1`, Theorem 1.2, Lemma 5.1 & Theorem 1.4).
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

/-! ## Section: Open Frontier Conjectures -/

/-- **Yau's First Eigenvalue Conjecture (S.-T. Yau 1982, Problem 100)**:
For every dimension `m ≥ 2` and every closed connected embedded minimal hypersurface
`Σ^m ⊂ S^{m+1}` (`S : EmbeddedMinimalSphereHypersurface m`), every nonconstant `C²` eigenfunction
`f` on `Σ^m` (`Δ_Σ f + λ f = 0` on `Σ^m` with `λ > 0`) satisfies `(m : ℝ) ≤ λ` (so that together
with `takahashi_coordinate_eigenvalue_identity`, `λ₁(Σ^m) = m`). -/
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

/-- **Constant-`|A|` Chern-Regime Three-Quarters Eigenvalue Gap Question
(Advancing Y. Zhao `arXiv:2603.20890v1`, Open Problem, lines 140-146)**:
For every dimension `m ≥ 2` and every closed connected embedded minimal hypersurface
`Σ^m ⊂ S^{m+1}` (`S : EmbeddedMinimalSphereHypersurface m`) with constant squared norm `|A(x)|²`
of the second fundamental form across `Σ^m`, does every nonconstant eigenfunction on `Σ^m` with
`λ > 0` satisfy `((3 / 4 : ℝ) * (m : ℝ)) ≤ λ` (closing half the remaining gap from Choi-Wang
`(1 / 2) m`, Zhao `~0.542 m`, and our pure-kernel bound `((1 / 2) + c_m^⋆) m > (571 / 1000) m`
toward Yau's `m`)? -/
@[open_question, search_keys "Chern conjecture constant second fundamental form" "Yau first eigenvalue constant norm second fundamental form" "2603.20890" "isoparametric minimal hypersurface first eigenvalue"]
def ConstantCurvatureMinimalHypersurfaceThreeQuartersEigenvalueQuestion : Prop :=
  ∀ (m : ℕ) (S : EmbeddedMinimalSphereHypersurface m) (curvConstSq : ℝ)
    (f : TwiceDiffAmbientFunction (m + 2)) (lam : ℝ),
    (∀ x : Fin (m + 2) → ℝ,
      vecNormSq x = 1 → S.Phi.val x = 0 → shapeOperatorFrobSq S.Phi x = curvConstSq) →
    0 < lam →
    (∃ x y : Fin (m + 2) → ℝ,
      vecNormSq x = 1 ∧ S.Phi.val x = 0 ∧
      vecNormSq y = 1 ∧ S.Phi.val y = 0 ∧ f.val x ≠ f.val y) →
    (∀ x : Fin (m + 2) → ℝ,
      vecNormSq x = 1 → S.Phi.val x = 0 →
      minimalSurfaceLaplaceBeltrami S.Phi f x + lam * f.val x = 0) →
    ((3 / 4 : ℝ) * (m : ℝ)) ≤ lam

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

/-- **Methodological `O(m² / Λ²)` Boundary-Layer Barrier for All Second-Order Reilly-Bochner-Kato
Focal-Tube Bounds**:
For every dimension `m ≥ 2`, curvature scale `Λ > 0`, and focal-tube horizon `τ > 0`, explicit
exponential boundary-layer profiles satisfy every hypothesis of `SecondOrderReillyTubeModel m`,
the homogeneous tube ODE `η''(t) + 2 Λ η'(t) = 0` (`η''(t) > 0`), and exact slicewise Kato equality
with `λ₁ = m / 2 + m (m + 1) / (8 Λ²)`, proving that third- or higher-order Bochner-Reilly
identities are necessary to reach any `Λ`-independent constant-`|A|` Chern gap. -/
@[open_question, search_keys "2606.10962" "Reilly formula minimal hypersurface barrier" "Jimenez Tapia Chinchay Zhou minimal hypersurface" "second order Bochner Kato boundary layer"]
def SecondOrderReillyKatoQuadraticCurvatureBarrier : Prop :=
  ∀ (m : ℕ) (Lam tau : ℝ), 2 ≤ m → 0 < Lam → 0 < tau →
    ∃ (mdl : SecondOrderReillyTubeModel m) (etaSecond : ℝ → ℝ),
      mdl.tau = tau ∧
      mdl.lamOne = (m : ℝ) / 2 + ((m : ℝ) * ((m : ℝ) + 1)) / (8 * Lam ^ 2) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) tau, HasDerivAt mdl.etaDeriv (etaSecond t) t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) tau, 0 < etaSecond t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) tau, etaSecond t + 2 * Lam * mdl.etaDeriv t = 0) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) tau,
        (m : ℝ) * ((m : ℝ) + 1) * (mdl.eta t) ^ 2 = mdl.hessShellDeriv t * (-mdl.etaDeriv t))

theorem secondOrderReillyKatoQuadraticCurvatureBarrier_proved :
    SecondOrderReillyKatoQuadraticCurvatureBarrier :=
  fun _ _ _ hm hLam htau => secondOrder_exponential_boundaryLayer_barrier hm hLam htau

/-- **Simultaneous Universal Strict Improvement Over Both Y. Zhao (`arXiv:2603.20890v1`,
Theorem 1.1 & Eq. 68) and J. Yu (`arXiv:2606.10962v2`, June 2026, Theorem 1.2) for General Closed
Embedded Minimal Hypersurfaces**:
Every `TwoDomainThirdOrderMinimalModel m Sigma` satisfies
`sharpenedGeneralMinimalEigenvalueBound m |A|_{min} Λ ≤ λ₁`, and for all `m ≥ 2`, `0 ≤ A_{min} ≤ Λ`
with `m ≤ Λ²`, `sharpenedGeneralMinimalEigenvalueBound m A_{min} Λ` strictly exceeds Zhao's
Theorem 1.1, Zhao's Eq. (68), and Yu's Theorem 1.2 simultaneously. -/
@[open_question, search_keys "2603.20890" "2606.10962" "Yau first eigenvalue embedded minimal hypersurface" "third order Bochner Reilly minimal hypersurface"]
def SimultaneousThirdOrderEigenvalueImprovementOverZhaoAndYu : Prop :=
  (∀ (m : ℕ) (Sigma : Type) (mdl : TwoDomainThirdOrderMinimalModel m Sigma),
    sharpenedGeneralMinimalEigenvalueBound m mdl.curvMin mdl.curvMax ≤ mdl.lamOne) ∧
  (∀ (m : ℕ) (Amin Lam : ℝ),
    2 ≤ m → 0 ≤ Amin → Amin ≤ Lam → (m : ℝ) ≤ Lam ^ 2 →
    zhaoMainTheoremEigenvalueBound m Amin Lam ≤ zhaoEqSixtyEightEigenvalueBound m Amin Lam ∧
    zhaoEqSixtyEightEigenvalueBound m Amin Lam < sharpenedGeneralMinimalEigenvalueBound m Amin Lam ∧
    yuSecondOrderLowerBound m Lam < sharpenedGeneralMinimalEigenvalueBound m Amin Lam)

theorem simultaneousThirdOrderEigenvalueImprovementOverZhaoAndYu_proved :
    SimultaneousThirdOrderEigenvalueImprovementOverZhaoAndYu :=
  ⟨fun _ _ mdl => thirdOrder_general_minimal_eigenvalue_theorem mdl,
   fun _ _ _ hm hAmin hle hsim =>
    sharpenedGeneralBound_strictly_improves_zhao_and_yu hm hAmin hle hsim⟩

/-- **Sharpened Constant-`|A|` Chern-Problem Dimension-Only Eigenvalue Gap (`c_m^⋆ > 71 / 1000`,
`c_4^⋆ > 3 / 40`) and Steklov Volume/Energy Bound Strictly Improving Y. Zhao
(`arXiv:2603.20890v1`, Theorem 1.2, Open Problem, Lemma 5.1 & Theorem 1.4)**:
1. Every constant-`|A|` `TwoDomainThirdOrderMinimalModel m Sigma` (`curvMin = curvMax`) satisfies
   `((1 / 2) + sharpenedChernConstantCurvCoeff m) * m ≤ λ₁` uniformly across all `|A| ≥ √m`, with
   `zhaoConstantCurvChernCoeff m < 211 / 5000 < 71 / 1000 < sharpenedChernConstantCurvCoeff m` and
   `(5 / 3) * zhaoConstantCurvChernCoeff m < sharpenedChernConstantCurvCoeff m` across every
   dimension `m ≥ 2`, plus `3 / 40 < sharpenedChernConstantCurvCoeff 4` at `m = 4`.
2. Every pointwise constant-`|A|` model (`∀ p, vecNormSq (mu p) = curvMax²`) with `0 < ∫_Σ f²`
   satisfies `E_{dir} / ∫_Σ f² ≤ sharpenedConstantCurvEnergyConst m / curvMax` with
   `0 < sharpenedConstantCurvEnergyConst m < zhaoConstantCurvEnergyConst m` for every `m ≥ 2`. -/
@[open_question, search_keys "2603.20890" "Chern problem constant second fundamental form first eigenvalue" "Steklov eigenvalue minimal hypersurface volume bound" "Yau first eigenvalue constant scalar curvature"]
def SharpenedConstantCurvatureChernGapAndSteklovBound : Prop :=
  (∀ (m : ℕ) (Sigma : Type) (mdl : TwoDomainThirdOrderMinimalModel m Sigma),
    mdl.curvMin = mdl.curvMax →
    ((1 / 2 : ℝ) + sharpenedChernConstantCurvCoeff m) * (m : ℝ) ≤ mdl.lamOne) ∧
  (∀ m : ℕ, 2 ≤ m →
    zhaoConstantCurvChernCoeff m < 211 / 5000 ∧
    (71 / 1000 : ℝ) < sharpenedChernConstantCurvCoeff m ∧
    (5 / 3 : ℝ) * zhaoConstantCurvChernCoeff m < sharpenedChernConstantCurvCoeff m ∧
    (3 / 40 : ℝ) < sharpenedChernConstantCurvCoeff 4) ∧
  (∀ (m : ℕ) (Sigma : Type) (mdl : TwoDomainThirdOrderMinimalModel m Sigma),
    (∀ p : Sigma, vecNormSq (mdl.mu p) = mdl.curvMax ^ 2) →
    0 < mdl.surf.int (fun p => (mdl.eigenfun p) ^ 2) →
    mdl.dirichletEnergy / mdl.surf.int (fun p => (mdl.eigenfun p) ^ 2) ≤
      sharpenedConstantCurvEnergyConst m / mdl.curvMax) ∧
  (∀ m : ℕ, 2 ≤ m →
    0 < sharpenedConstantCurvEnergyConst m ∧
    sharpenedConstantCurvEnergyConst m < zhaoConstantCurvEnergyConst m)

theorem sharpenedConstantCurvatureChernGapAndSteklovBound_proved :
    SharpenedConstantCurvatureChernGapAndSteklovBound :=
  ⟨fun _ _ mdl hconst => thirdOrder_constantCurvature_chern_gap_theorem mdl hconst,
   fun _ hm => sharpenedChernConstantCurvCoeff_exceeds_threshold_and_zhao hm,
   fun _ _ mdl hpt hf => (thirdOrder_constantCurvature_steklov_energy_and_volume_bound mdl hpt hf).1,
   fun _ hm => sharpenedConstantCurvEnergyConst_lt_zhaoConstantCurvEnergyConst hm⟩

end TruthMines.YauMinimalHypersurfaceEigenvalue
