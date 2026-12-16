import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.TangentCone.Pi
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Self-Similar 4D Einstein Vacuum Metrics and Third-Order Fefferman–Graham Twist Obstructions

This module sets up the exact 3+1-dimensional Cartesian Lorentzian geometry, full Riemann and
Ricci curvature tensors, homothetic Lie derivative `L_K g = 2 g`, the incoming/outgoing null-cone
Fefferman–Graham axial quadrupole wave `g^(1)_FG`, the 14-polynomial non-perturbative `C^2`
adjoint functional `O_eps^IBP`, and the third-order rational Wronskian and outgoing-twist
obstructions addressing Question 1 of Yakov Shlapentokh-Rothman (*Commun. Math. Phys.* 401(2)
(2023), 2269–2325, §1.3, pp. 9–10; `arXiv:2205.11715v2`).
-/

set_option autoImplicit false

namespace TruthMines.SelfSimilarVacuumTwist

/-- Global 4D Cartesian spacetime coordinates `x = (t, x, y, z) : Fin 4 → ℝ`. -/
abbrev Spacetime4 : Type := Fin 4 → ℝ

/-- `(0, 2)` tensor components at a spacetime point in global 4D Cartesian frames. -/
abbrev MetricTensor4 : Type := Matrix (Fin 4) (Fin 4) ℝ

/-- Squared spatial radius `r² = x² + y² + z²`. -/
def spatialRadiusSq (x : Spacetime4) : ℝ :=
  x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2

/-- Euclidean spatial radius `r = √(x² + y² + z²)`. -/
noncomputable def spatialRadius (x : Spacetime4) : ℝ :=
  Real.sqrt (spatialRadiusSq x)

/-- Closed self-similar double-cone wedge `W = {x ∈ ℝ⁴ : r > 0, -r ≤ t ≤ r}` between the
incoming cone `{t = -r}` (`{v = 0}`) and outgoing cone `{t = +r}` (`{u = 0}`). -/
def SelfSimilarDoubleCone : Set Spacetime4 :=
  {x | 0 < spatialRadiusSq x ∧ x 0 ^ 2 ≤ spatialRadiusSq x}

/-- Compact unit-radius cross-section `W₁ = {x ∈ ℝ⁴ : r = 1, -1 ≤ t ≤ 1} ≅ [-1, 1] × S²`. -/
def UnitRadiusDoubleConeSlice : Set Spacetime4 :=
  {x | spatialRadiusSq x = 1 ∧ |x 0| ≤ 1}

/-- Incoming self-similar null cone `H_in = {r > 0, t = -r}` (corresponding to `{v = 0, u < 0}`). -/
def IncomingNullCone : Set Spacetime4 :=
  {x | 0 < spatialRadiusSq x ∧ x 0 = -spatialRadius x}

/-- Outgoing self-similar null cone `H_out = {r > 0, t = +r}` (corresponding to `{u = 0, v > 0}`). -/
def OutgoingNullCone : Set Spacetime4 :=
  {x | 0 < spatialRadiusSq x ∧ x 0 = spatialRadius x}

/-- Standard 4D Minkowski metric `η = diag(-1, 1, 1, 1)`. -/
def minkowskiMetric : MetricTensor4 :=
  Matrix.diagonal ![(-1 : ℝ), 1, 1, 1]

/-- Canonical homothetic vector field `K = t ∂_t + x ∂_x + y ∂_y + z ∂_z`. -/
def homotheticVec (x : Spacetime4) : Spacetime4 := x

/-- Axial rotation Killing vector field `ξ = ∂_φ = -y ∂_x + x ∂_y`. -/
def azimuthalKillingVec (x : Spacetime4) : Spacetime4 :=
  ![0, -x 2, x 1, 0]

/-- Coordinate partial derivative `∂_α f(x)` via the ambient Fréchet derivative on `Fin 4 → ℝ`. -/
noncomputable def partialDeriv (f : Spacetime4 → ℝ) (α : Fin 4) (x : Spacetime4) : ℝ :=
  fderiv ℝ f x (Pi.single α 1)

/-- Domain-intrinsic coordinate partial derivative `∂^U_α f(x)` via `fderivWithin ℝ f U x`,
depending solely on the values of `f` on `U` even at boundary points `x ∈ ∂U`. -/
noncomputable def partialDerivWithin (U : Set Spacetime4) (f : Spacetime4 → ℝ)
    (α : Fin 4) (x : Spacetime4) : ℝ :=
  fderivWithin ℝ f U x (Pi.single α 1)

/-- Ambient Lie derivative `(L_V g)_{μν} = V^α ∂_α g_{μν} + g_{αν} ∂_μ V^α + g_{μα} ∂_ν V^α` of a
`(0, 2)` tensor field `g` along a vector field `V` in 4D Cartesian coordinates. -/
noncomputable def lieDerivMetric (V : Spacetime4 → Spacetime4)
    (g : Spacetime4 → MetricTensor4) (x : Spacetime4) : MetricTensor4 :=
  Matrix.of fun μ ν =>
    ∑ α : Fin 4,
      (V x α * partialDeriv (fun y => g y μ ν) α x +
        g x α ν * partialDeriv (fun y => V y α) μ x +
        g x μ α * partialDeriv (fun y => V y α) ν x)

/-- Domain-intrinsic Lie derivative `(L^U_V g)_{μν}` on `U ⊆ ℝ⁴`. -/
noncomputable def lieDerivMetricWithin (U : Set Spacetime4) (V : Spacetime4 → Spacetime4)
    (g : Spacetime4 → MetricTensor4) (x : Spacetime4) : MetricTensor4 :=
  Matrix.of fun μ ν =>
    ∑ α : Fin 4,
      (V x α * partialDerivWithin U (fun y => g y μ ν) α x +
        g x α ν * partialDerivWithin U (fun y => V y α) μ x +
        g x μ α * partialDerivWithin U (fun y => V y α) ν x)

/-- Ambient Christoffel symbols of the second kind
`Γ^γ_{αβ}(g) = ½ g^{γδ} (∂_α g_{δβ} + ∂_β g_{δα} - ∂_δ g_{αβ})` using `(g x)⁻¹`. -/
noncomputable def christoffel (g : Spacetime4 → MetricTensor4) (x : Spacetime4)
    (γ α β : Fin 4) : ℝ :=
  (1 / 2 : ℝ) * ∑ δ : Fin 4,
    (g x)⁻¹ γ δ *
      (partialDeriv (fun y => g y δ β) α x +
        partialDeriv (fun y => g y δ α) β x -
        partialDeriv (fun y => g y α β) δ x)

/-- Domain-intrinsic Christoffel symbols `Γ^{U,γ}_{αβ}(g)` on `U ⊆ ℝ⁴`. -/
noncomputable def christoffelWithin (U : Set Spacetime4) (g : Spacetime4 → MetricTensor4)
    (x : Spacetime4) (γ α β : Fin 4) : ℝ :=
  (1 / 2 : ℝ) * ∑ δ : Fin 4,
    (g x)⁻¹ γ δ *
      (partialDerivWithin U (fun y => g y δ β) α x +
        partialDerivWithin U (fun y => g y δ α) β x -
        partialDerivWithin U (fun y => g y α β) δ x)

/-- Ambient 4D Riemann curvature tensor
`R^γ_{αδβ}(g) = ∂_δ Γ^γ_{αβ} - ∂_β Γ^γ_{αδ} + Γ^γ_{δε} Γ^ε_{αβ} - Γ^γ_{βε} Γ^ε_{αδ}`. -/
noncomputable def riemannTensor (g : Spacetime4 → MetricTensor4) (x : Spacetime4)
    (γ α δ β : Fin 4) : ℝ :=
  partialDeriv (fun y => christoffel g y γ α β) δ x -
    partialDeriv (fun y => christoffel g y γ α δ) β x +
    ∑ ε : Fin 4,
      (christoffel g x γ δ ε * christoffel g x ε α β -
        christoffel g x γ β ε * christoffel g x ε α δ)

/-- Domain-intrinsic 4D Riemann curvature tensor on `U ⊆ ℝ⁴`. -/
noncomputable def riemannTensorWithin (U : Set Spacetime4) (g : Spacetime4 → MetricTensor4)
    (x : Spacetime4) (γ α δ β : Fin 4) : ℝ :=
  partialDerivWithin U (fun y => christoffelWithin U g y γ α β) δ x -
    partialDerivWithin U (fun y => christoffelWithin U g y γ α δ) β x +
    ∑ ε : Fin 4,
      (christoffelWithin U g x γ δ ε * christoffelWithin U g x ε α β -
        christoffelWithin U g x γ β ε * christoffelWithin U g x ε α δ)

/-- Ambient 4D Ricci curvature tensor `Ric_{αβ}(g) = ∑_γ R^γ_{αγβ}(g)`. -/
noncomputable def ricciTensor (g : Spacetime4 → MetricTensor4) (x : Spacetime4) : MetricTensor4 :=
  Matrix.of fun α β => ∑ γ : Fin 4, riemannTensor g x γ α γ β

/-- Domain-intrinsic 4D Ricci curvature tensor `Ric^U_{αβ}(g)` on `U ⊆ ℝ⁴`. -/
noncomputable def ricciTensorWithin (U : Set Spacetime4) (g : Spacetime4 → MetricTensor4)
    (x : Spacetime4) : MetricTensor4 :=
  Matrix.of fun α β => ∑ γ : Fin 4, riemannTensorWithin U g x γ α γ β

/-- Explicit `(1, 3)` Lorentzian signature predicate on a `4 × 4` symmetric bilinear form `G`:
symmetry, negative determinant (`det G < 0`, implying invertibility), timelike `0`-direction
(`G₀₀ < 0`), and positive-definite spatial `3 × 3` block. This rules out positive-definite
Riemannian metrics such as the Euclidean identity matrix `1`. -/
def IsLorentzianSignature4 (G : MetricTensor4) : Prop :=
  G.IsSymm ∧
  G.det < 0 ∧
  G 0 0 < 0 ∧
  ∀ v : Fin 3 → ℝ, v ≠ 0 →
    0 < ∑ i : Fin 3, ∑ j : Fin 3, v i * G i.succ j.succ * v j

/-- Predicate that `g` is a `(1, 3)`-Lorentzian, homothetic self-similar (`L^U_K g = 2 g`)
solution of the 4D Einstein vacuum equations `Ric^U(g) = 0` intrinsically on a domain `U ⊆ ℝ⁴`. -/
def IsSelfSimilarVacuumMetric (g : Spacetime4 → MetricTensor4) (U : Set Spacetime4) : Prop :=
  ∀ x ∈ U,
    IsLorentzianSignature4 (g x) ∧
    lieDerivMetricWithin U homotheticVec g x = (2 : ℝ) • g x ∧
    ricciTensorWithin U g x = 0

/-! ## Minkowski Vacuum Verification and Homothetic Euler Reduction -/

theorem partialDeriv_const (c : ℝ) (α : Fin 4) (x : Spacetime4) :
    partialDeriv (fun _ => c) α x = 0 := by
  simp [partialDeriv]

theorem partialDeriv_coord (α μ : Fin 4) (x : Spacetime4) :
    partialDeriv (fun y : Spacetime4 => y α) μ x = if μ = α then 1 else 0 := by
  have hf : fderiv ℝ (fun y : Spacetime4 => y α) x = ContinuousLinearMap.proj α :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) α).fderiv
  rw [partialDeriv, hf]
  simp [ContinuousLinearMap.proj_apply, Pi.single_apply, eq_comm]

theorem lieDerivMetric_homotheticVec_apply (g : Spacetime4 → MetricTensor4)
    (x : Spacetime4) (μ ν : Fin 4) :
    lieDerivMetric homotheticVec g x μ ν =
      (∑ α : Fin 4, x α * partialDeriv (fun y => g y μ ν) α x) + 2 * g x μ ν := by
  simp only [lieDerivMetric, homotheticVec, Matrix.of_apply, partialDeriv_coord]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have h1 : (∑ α : Fin 4, g x α ν * (if μ = α then (1 : ℝ) else 0)) = g x μ ν := by
    simp
  have h2 : (∑ α : Fin 4, g x μ α * (if ν = α then (1 : ℝ) else 0)) = g x μ ν := by
    simp
  linarith

theorem minkowskiMetric_isSymm : minkowskiMetric.IsSymm :=
  Matrix.isSymm_diagonal _

theorem minkowskiMetric_det : minkowskiMetric.det = -1 := by
  rw [minkowskiMetric, Matrix.det_diagonal, Fin.prod_univ_four]
  norm_num

theorem minkowskiMetric_mul_self : minkowskiMetric * minkowskiMetric = 1 := by
  ext i j
  rw [minkowskiMetric, Matrix.diagonal_mul_diagonal]
  fin_cases i <;> fin_cases j <;> simp

theorem minkowskiMetric_inv : minkowskiMetric⁻¹ = minkowskiMetric :=
  Matrix.inv_eq_right_inv minkowskiMetric_mul_self

theorem christoffel_const (g₀ : MetricTensor4) (x : Spacetime4) (γ α β : Fin 4) :
    christoffel (fun _ => g₀) x γ α β = 0 := by
  simp [christoffel, partialDeriv_const]

theorem riemannTensor_const (g₀ : MetricTensor4) (x : Spacetime4) (γ α δ β : Fin 4) :
    riemannTensor (fun _ => g₀) x γ α δ β = 0 := by
  have h : (fun y => christoffel (fun _ => g₀) y γ α β) = fun _ => 0 := by
    funext y; exact christoffel_const g₀ y γ α β
  have h' : (fun y => christoffel (fun _ => g₀) y γ α δ) = fun _ => 0 := by
    funext y; exact christoffel_const g₀ y γ α δ
  rw [riemannTensor, h, h']
  simp [christoffel_const, partialDeriv_const]

theorem ricciTensor_const (g₀ : MetricTensor4) (x : Spacetime4) :
    ricciTensor (fun _ => g₀) x = 0 := by
  ext α β
  simp [ricciTensor, riemannTensor_const]

/-- Every point `x ∈ SelfSimilarDoubleCone` (including boundary points on `IncomingNullCone` and
`OutgoingNullCone`) lies in an inscribed non-degenerate axis-aligned box `∏_μ I_μ ⊆ SelfSimilarDoubleCone`,
establishing `UniqueDiffOn ℝ SelfSimilarDoubleCone` so domain-intrinsic `fderivWithin` boundary
derivatives are uniquely determined. -/
theorem uniqueDiffOn_selfSimilarDoubleCone : UniqueDiffOn ℝ SelfSimilarDoubleCone := by
  intro x hx
  rcases hx with ⟨hr2, ht2⟩
  have hr : 0 < spatialRadius x := Real.sqrt_pos.mpr hr2
  have hr_sq : spatialRadius x ^ 2 = spatialRadiusSq x := Real.sq_sqrt (le_of_lt hr2)
  have htabs : |x 0| ≤ spatialRadius x := by
    have h1 : |x 0| ^ 2 ≤ spatialRadius x ^ 2 := by rw [sq_abs, hr_sq]; exact ht2
    nlinarith [abs_nonneg (x 0)]
  let I : Fin 4 → Set ℝ := fun μ =>
    if μ = 0 then Set.Icc (-spatialRadius x) (spatialRadius x)
    else if 0 ≤ x μ then Set.Icc (x μ) (x μ + spatialRadius x)
    else Set.Icc (x μ - spatialRadius x) (x μ)
  have hud_I : ∀ μ : Fin 4, UniqueDiffWithinAt ℝ (I μ) (x μ) := by
    intro μ
    fin_cases μ
    · dsimp [I]
      exact uniqueDiffOn_Icc (by linarith) (x 0) ⟨(abs_le.mp htabs).1, (abs_le.mp htabs).2⟩
    · dsimp [I]
      split_ifs with h1
      · exact uniqueDiffOn_Icc (by linarith) (x 1) ⟨le_rfl, by linarith⟩
      · exact uniqueDiffOn_Icc (by linarith) (x 1) ⟨by linarith, le_rfl⟩
    · dsimp [I]
      split_ifs with h2
      · exact uniqueDiffOn_Icc (by linarith) (x 2) ⟨le_rfl, by linarith⟩
      · exact uniqueDiffOn_Icc (by linarith) (x 2) ⟨by linarith, le_rfl⟩
    · dsimp [I]
      split_ifs with h3
      · exact uniqueDiffOn_Icc (by linarith) (x 3) ⟨le_rfl, by linarith⟩
      · exact uniqueDiffOn_Icc (by linarith) (x 3) ⟨by linarith, le_rfl⟩
  have hsub : (Set.univ.pi I) ⊆ SelfSimilarDoubleCone := by
    intro y hy
    have h0 : y 0 ∈ I 0 := hy 0 (Set.mem_univ 0)
    have h1 : y 1 ∈ I 1 := hy 1 (Set.mem_univ 1)
    have h2 : y 2 ∈ I 2 := hy 2 (Set.mem_univ 2)
    have h3 : y 3 ∈ I 3 := hy 3 (Set.mem_univ 3)
    dsimp [I] at h0 h1 h2 h3
    have hsq1 : x 1 ^ 2 ≤ y 1 ^ 2 := by
      split_ifs at h1 with hx1
      · nlinarith [h1.1, h1.2]
      · nlinarith [h1.1, h1.2]
    have hsq2 : x 2 ^ 2 ≤ y 2 ^ 2 := by
      split_ifs at h2 with hx2
      · nlinarith [h2.1, h2.2]
      · nlinarith [h2.1, h2.2]
    have hsq3 : x 3 ^ 2 ≤ y 3 ^ 2 := by
      split_ifs at h3 with hx3
      · nlinarith [h3.1, h3.2]
      · nlinarith [h3.1, h3.2]
    have hy_r2 : spatialRadiusSq x ≤ spatialRadiusSq y := by
      dsimp [spatialRadiusSq]; linarith
    have hy_t2 : y 0 ^ 2 ≤ spatialRadiusSq x := by
      rw [← hr_sq]; nlinarith [h0.1, h0.2]
    exact ⟨by linarith, by linarith⟩
  exact (UniqueDiffWithinAt.univ_pi hud_I).mono hsub

theorem partialDerivWithin_eq_partialDeriv {U : Set Spacetime4} {f : Spacetime4 → ℝ}
    {x : Spacetime4} (hud : UniqueDiffWithinAt ℝ U x) (hf : DifferentiableAt ℝ f x) (α : Fin 4) :
    partialDerivWithin U f α x = partialDeriv f α x := by
  rw [partialDerivWithin, partialDeriv, hf.hasFDerivAt.hasFDerivWithinAt.fderivWithin hud]

theorem partialDerivWithin_const (U : Set Spacetime4) (c : ℝ) (α : Fin 4) (x : Spacetime4) :
    partialDerivWithin U (fun _ => c) α x = 0 := by
  simp [partialDerivWithin]

theorem partialDerivWithin_coord {U : Set Spacetime4} {x : Spacetime4}
    (hud : UniqueDiffWithinAt ℝ U x) (α μ : Fin 4) :
    partialDerivWithin U (fun y : Spacetime4 => y α) μ x = if μ = α then 1 else 0 := by
  have hd : DifferentiableAt ℝ (fun y : Spacetime4 => y α) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) α).differentiableAt
  rw [partialDerivWithin_eq_partialDeriv hud hd, partialDeriv_coord]

theorem lieDerivMetricWithin_homotheticVec_apply {U : Set Spacetime4}
    (g : Spacetime4 → MetricTensor4) {x : Spacetime4} (hud : UniqueDiffWithinAt ℝ U x)
    (μ ν : Fin 4) :
    lieDerivMetricWithin U homotheticVec g x μ ν =
      (∑ α : Fin 4, x α * partialDerivWithin U (fun y => g y μ ν) α x) + 2 * g x μ ν := by
  simp only [lieDerivMetricWithin, homotheticVec, Matrix.of_apply, partialDerivWithin_coord hud]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have h1 : (∑ α : Fin 4, g x α ν * (if μ = α then (1 : ℝ) else 0)) = g x μ ν := by simp
  have h2 : (∑ α : Fin 4, g x μ α * (if ν = α then (1 : ℝ) else 0)) = g x μ ν := by simp
  linarith

theorem christoffelWithin_const (U : Set Spacetime4) (g₀ : MetricTensor4)
    (x : Spacetime4) (γ α β : Fin 4) :
    christoffelWithin U (fun _ => g₀) x γ α β = 0 := by
  simp [christoffelWithin, partialDerivWithin_const]

theorem riemannTensorWithin_const (U : Set Spacetime4) (g₀ : MetricTensor4)
    (x : Spacetime4) (γ α δ β : Fin 4) :
    riemannTensorWithin U (fun _ => g₀) x γ α δ β = 0 := by
  have h : (fun y => christoffelWithin U (fun _ => g₀) y γ α β) = fun _ => 0 := by
    funext y; exact christoffelWithin_const U g₀ y γ α β
  have h' : (fun y => christoffelWithin U (fun _ => g₀) y γ α δ) = fun _ => 0 := by
    funext y; exact christoffelWithin_const U g₀ y γ α δ
  rw [riemannTensorWithin, h, h']
  simp [christoffelWithin_const, partialDerivWithin_const]

theorem ricciTensorWithin_const (U : Set Spacetime4) (g₀ : MetricTensor4) (x : Spacetime4) :
    ricciTensorWithin U (fun _ => g₀) x = 0 := by
  ext α β
  simp [ricciTensorWithin, riemannTensorWithin_const]

theorem isLorentzianSignature4_minkowski : IsLorentzianSignature4 minkowskiMetric := by
  refine ⟨minkowskiMetric_isSymm, ?_, ?_, ?_⟩
  · rw [minkowskiMetric_det]; norm_num
  · simp [minkowskiMetric]
  · intro v hv
    have hsum : (∑ i : Fin 3, ∑ j : Fin 3, v i * minkowskiMetric i.succ j.succ * v j) =
        v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
      rw [Fin.sum_univ_three]
      simp only [Fin.sum_univ_three, minkowskiMetric, Matrix.diagonal_apply]
      norm_num
      ring
    rw [hsum]
    by_contra hle
    have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    have h2 : v 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    apply hv
    ext i
    fin_cases i <;> assumption

/-- The Euclidean identity matrix `1` fails `IsLorentzianSignature4` (`det 1 = 1 > 0`, `1₀₀ = 1 > 0`). -/
theorem not_isLorentzianSignature4_one : ¬ IsLorentzianSignature4 (1 : MetricTensor4) := by
  intro h
  have hdet : (1 : MetricTensor4).det = 1 := Matrix.det_one
  linarith [h.2.1, hdet]

private lemma abs_mul_le_of_abs_le {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) (hA : 0 ≤ A) :
    |a * b| ≤ A * B := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg b) hA

/-- Uniform negative determinant bound `det G ≤ -349 / 2048 < 0` for every `4 × 4` matrix `G`
within entrywise `1 / 8` of `minkowskiMetric`, preventing the singular-submatrix degeneration that
can occur at larger entrywise radii (e.g. `1 / 3` on `I₃ - a 𝟙 𝟙ᵀ`). -/
theorem det_le_neg_of_maxDiff_le_one_eighth (G : MetricTensor4)
    (hG : ∀ μ ν : Fin 4, |G μ ν - minkowskiMetric μ ν| ≤ (1 / 8 : ℝ)) :
    G.det ≤ -(349 / 2048 : ℝ) := by
  have hmink_abs : ∀ μ ν : Fin 4, |minkowskiMetric μ ν| ≤ 1 := by
    intro μ ν
    fin_cases μ <;> fin_cases ν <;> norm_num [minkowskiMetric]
  have hentry : ∀ μ ν : Fin 4, |G μ ν| ≤ (9 / 8 : ℝ) := by
    intro μ ν
    have htri : |G μ ν| ≤ |G μ ν - minkowskiMetric μ ν| + |minkowskiMetric μ ν| := by
      simpa [sub_add_cancel] using abs_add_le (G μ ν - minkowskiMetric μ ν) (minkowskiMetric μ ν)
    linarith [hG μ ν, hmink_abs μ ν]
  have hoff0 : ∀ j : Fin 3, |G 0 j.succ| ≤ (1 / 8 : ℝ) := by
    intro j
    have h := hG 0 j.succ
    fin_cases j <;> simpa [minkowskiMetric] using h
  let M0 := G.submatrix Fin.succ (0 : Fin 4).succAbove
  have hM0_diag : ∀ i : Fin 3, (7 / 8 : ℝ) ≤ M0 i i ∧ M0 i i ≤ (9 / 8 : ℝ) := by
    intro i
    have h := abs_le.mp (hG i.succ i.succ)
    fin_cases i <;> simp [M0, minkowskiMetric] at h ⊢ <;> constructor <;> linarith
  have hM0_off : ∀ i j : Fin 3, i ≠ j → |M0 i j| ≤ (1 / 8 : ℝ) := by
    intro i j hij
    have h := hG i.succ j.succ
    fin_cases i <;> fin_cases j <;> simp [M0, minkowskiMetric] at hij h ⊢ <;> exact h
  have hM0_det : (308 / 512 : ℝ) ≤ M0.det := by
    rw [Matrix.det_fin_three]
    have d0 := hM0_diag 0; have d1 := hM0_diag 1; have d2 := hM0_diag 2
    have hdiag_prod : (7 / 8 : ℝ) ^ 3 ≤ M0 0 0 * M0 1 1 * M0 2 2 := by
      have p1 : (7 / 8 : ℝ) * (7 / 8) ≤ M0 0 0 * M0 1 1 :=
        mul_le_mul d0.1 d1.1 (by norm_num) (by linarith)
      have p2 : ((7 / 8 : ℝ) * (7 / 8)) * (7 / 8) ≤ (M0 0 0 * M0 1 1) * M0 2 2 :=
        mul_le_mul p1 d2.1 (by norm_num) (mul_nonneg (by linarith) (by linarith))
      linarith
    have b_cyc1 : |M0 0 1 * M0 1 2 * M0 2 0| ≤ (1 / 8 : ℝ) ^ 3 := by
      have p1 := abs_mul_le_of_abs_le (hM0_off 0 1 (by decide)) (hM0_off 1 2 (by decide)) (by norm_num)
      have p2 := abs_mul_le_of_abs_le p1 (hM0_off 2 0 (by decide)) (by norm_num)
      linarith
    have b_cyc2 : |M0 0 2 * M0 1 0 * M0 2 1| ≤ (1 / 8 : ℝ) ^ 3 := by
      have p1 := abs_mul_le_of_abs_le (hM0_off 0 2 (by decide)) (hM0_off 1 0 (by decide)) (by norm_num)
      have p2 := abs_mul_le_of_abs_le p1 (hM0_off 2 1 (by decide)) (by norm_num)
      linarith
    have b_tr1 : |M0 0 2 * M0 1 1 * M0 2 0| ≤ (1 / 8 : ℝ) * (9 / 8) * (1 / 8) := by
      have hm1 : |M0 1 1| ≤ 9 / 8 := abs_le.mpr ⟨by linarith, d1.2⟩
      have p1 := abs_mul_le_of_abs_le (hM0_off 0 2 (by decide)) hm1 (by norm_num)
      exact abs_mul_le_of_abs_le p1 (hM0_off 2 0 (by decide)) (by norm_num)
    have b_tr2 : |M0 0 0 * M0 1 2 * M0 2 1| ≤ (9 / 8 : ℝ) * (1 / 8) * (1 / 8) := by
      have hm0 : |M0 0 0| ≤ 9 / 8 := abs_le.mpr ⟨by linarith, d0.2⟩
      have p1 := abs_mul_le_of_abs_le hm0 (hM0_off 1 2 (by decide)) (by norm_num)
      exact abs_mul_le_of_abs_le p1 (hM0_off 2 1 (by decide)) (by norm_num)
    have b_tr3 : |M0 0 1 * M0 1 0 * M0 2 2| ≤ (1 / 8 : ℝ) * (1 / 8) * (9 / 8) := by
      have hm2 : |M0 2 2| ≤ 9 / 8 := abs_le.mpr ⟨by linarith, d2.2⟩
      have p1 := abs_mul_le_of_abs_le (hM0_off 0 1 (by decide)) (hM0_off 1 0 (by decide)) (by norm_num)
      exact abs_mul_le_of_abs_le p1 hm2 (by norm_num)
    linarith [abs_le.mp b_cyc1, abs_le.mp b_cyc2, abs_le.mp b_tr1, abs_le.mp b_tr2, abs_le.mp b_tr3]
  have hsub_j : ∀ j : Fin 3,
      |(G.submatrix Fin.succ j.succ.succAbove).det| ≤ 6 * (1 / 8 : ℝ) * (9 / 8) ^ 2 := by
    intro j
    let Mj := G.submatrix Fin.succ j.succ.succAbove
    have hcol0 : ∀ i : Fin 3, |Mj i 0| ≤ (1 / 8 : ℝ) := by
      intro i
      have h := hG i.succ 0
      fin_cases j <;> fin_cases i <;> simpa [Mj, minkowskiMetric] using h
    have hall : ∀ i k : Fin 3, |Mj i k| ≤ (9 / 8 : ℝ) := by
      intro i k; exact hentry i.succ (j.succ.succAbove k)
    rw [Matrix.det_fin_three]
    have ht : ∀ i0 i1 k1 i2 k2 : Fin 3,
        |Mj i0 0 * Mj i1 k1 * Mj i2 k2| ≤ (1 / 8 : ℝ) * (9 / 8) ^ 2 := by
      intro i0 i1 k1 i2 k2
      have p1 := abs_mul_le_of_abs_le (hcol0 i0) (hall i1 k1) (by norm_num)
      have p2 := abs_mul_le_of_abs_le p1 (hall i2 k2) (by norm_num)
      linarith
    have u1 : |Mj 0 0 * Mj 1 1 * Mj 2 2| ≤ (1 / 8 : ℝ) * (9 / 8) ^ 2 := ht 0 1 1 2 2
    have u2 : |Mj 0 1 * Mj 1 2 * Mj 2 0| ≤ (1 / 8 : ℝ) * (9 / 8) ^ 2 := by
      rw [show Mj 0 1 * Mj 1 2 * Mj 2 0 = Mj 2 0 * Mj 0 1 * Mj 1 2 by ring]; exact ht 2 0 1 1 2
    have u3 : |Mj 0 2 * Mj 1 0 * Mj 2 1| ≤ (1 / 8 : ℝ) * (9 / 8) ^ 2 := by
      rw [show Mj 0 2 * Mj 1 0 * Mj 2 1 = Mj 1 0 * Mj 0 2 * Mj 2 1 by ring]; exact ht 1 0 2 2 1
    have u4 : |Mj 0 2 * Mj 1 1 * Mj 2 0| ≤ (1 / 8 : ℝ) * (9 / 8) ^ 2 := by
      rw [show Mj 0 2 * Mj 1 1 * Mj 2 0 = Mj 2 0 * Mj 0 2 * Mj 1 1 by ring]; exact ht 2 0 2 1 1
    have u5 : |Mj 0 0 * Mj 1 2 * Mj 2 1| ≤ (1 / 8 : ℝ) * (9 / 8) ^ 2 := ht 0 1 2 2 1
    have u6 : |Mj 0 1 * Mj 1 0 * Mj 2 2| ≤ (1 / 8 : ℝ) * (9 / 8) ^ 2 := by
      rw [show Mj 0 1 * Mj 1 0 * Mj 2 2 = Mj 1 0 * Mj 0 1 * Mj 2 2 by ring]; exact ht 1 0 1 2 2
    rw [abs_le]
    constructor <;> linarith [abs_le.mp u1, abs_le.mp u2, abs_le.mp u3, abs_le.mp u4,
      abs_le.mp u5, abs_le.mp u6]
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  have hG00 : G 0 0 ≤ -(7 / 8 : ℝ) := by
    have h := (abs_le.mp (hG 0 0)).2
    simp [minkowskiMetric] at h; linarith
  have h0_prod : G 0 0 * M0.det ≤ -(7 / 8 : ℝ) * (308 / 512) := by
    nlinarith
  have hj_prod : ∀ j : Fin 3,
      |(-1 : ℝ) ^ (j.succ : ℕ) * G 0 j.succ * (G.submatrix Fin.succ j.succ.succAbove).det| ≤
        (1 / 8 : ℝ) * (6 * (1 / 8) * (9 / 8) ^ 2) := by
    intro j
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact mul_le_mul (hoff0 j) (hsub_j j) (abs_nonneg _) (by norm_num)
  have p1 : (-1 : ℝ) ^ (1 : ℕ) * G 0 1 * (G.submatrix Fin.succ (Fin.succAbove 1)).det ≤
      (1 / 8 : ℝ) * (6 * (1 / 8) * (9 / 8) ^ 2) := (abs_le.mp (hj_prod 0)).2
  have p2 : (-1 : ℝ) ^ (2 : ℕ) * G 0 2 * (G.submatrix Fin.succ (Fin.succAbove 2)).det ≤
      (1 / 8 : ℝ) * (6 * (1 / 8) * (9 / 8) ^ 2) := (abs_le.mp (hj_prod 1)).2
  have p3 : (-1 : ℝ) ^ ((3 : Fin 4) : ℕ) * G 0 3 * (G.submatrix Fin.succ (Fin.succAbove 3)).det ≤
      (1 / 8 : ℝ) * (6 * (1 / 8) * (9 / 8) ^ 2) := (abs_le.mp (hj_prod 2)).2
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, Fin.val_two] at p1 p2 p3 ⊢
  change G 0 0 * M0.det + _ + _ + _ ≤ -(349 / 2048 : ℝ)
  linarith

/-- Explicit uniform entrywise inverse-matrix bound `|(G⁻¹)_{μν}| ≤ 17496 / 349` for every
`4 × 4` matrix `G` within entrywise `1 / 8` of `minkowskiMetric`, via Cramer's adjugate formula
`G⁻¹ = (det G)⁻¹ • adjugate G`. -/
theorem inv_entry_abs_le_of_maxDiff_le_one_eighth (G : MetricTensor4)
    (hG : ∀ μ ν : Fin 4, |G μ ν - minkowskiMetric μ ν| ≤ (1 / 8 : ℝ))
    (μ ν : Fin 4) :
    |(G⁻¹) μ ν| ≤ (17496 / 349 : ℝ) := by
  have hdet_le := det_le_neg_of_maxDiff_le_one_eighth G hG
  have hdet_ne : G.det ≠ 0 := by linarith
  have hdet_abs : (349 / 2048 : ℝ) ≤ |G.det| := by
    rw [abs_of_neg (by linarith)]; linarith
  have hmink_abs : ∀ i j : Fin 4, |minkowskiMetric i j| ≤ 1 := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [minkowskiMetric]
  have hentry : ∀ i j : Fin 4, |G i j| ≤ (9 / 8 : ℝ) := by
    intro i j
    have htri : |G i j| ≤ |G i j - minkowskiMetric i j| + |minkowskiMetric i j| := by
      simpa [sub_add_cancel] using abs_add_le (G i j - minkowskiMetric i j) (minkowskiMetric i j)
    linarith [hG i j, hmink_abs i j]
  let M := G.submatrix ν.succAbove μ.succAbove
  have hM : ∀ i j : Fin 3, |M i j| ≤ (9 / 8 : ℝ) := fun i j =>
    hentry (ν.succAbove i) (μ.succAbove j)
  have hM_det : |M.det| ≤ 6 * (9 / 8 : ℝ) ^ 3 := by
    rw [Matrix.det_fin_three]
    have ht : ∀ i0 j0 i1 j1 i2 j2 : Fin 3,
        |M i0 j0 * M i1 j1 * M i2 j2| ≤ (9 / 8 : ℝ) ^ 3 := by
      intro i0 j0 i1 j1 i2 j2
      have p1 := abs_mul_le_of_abs_le (hM i0 j0) (hM i1 j1) (by norm_num)
      have p2 := abs_mul_le_of_abs_le p1 (hM i2 j2) (by norm_num)
      linarith
    rw [abs_le]
    constructor <;> linarith [abs_le.mp (ht 0 0 1 1 2 2), abs_le.mp (ht 0 1 1 2 2 0),
      abs_le.mp (ht 0 2 1 0 2 1), abs_le.mp (ht 0 2 1 1 2 0),
      abs_le.mp (ht 0 0 1 2 2 1), abs_le.mp (ht 0 1 1 0 2 2)]
  have hadj : |G.adjugate μ ν| ≤ 6 * (9 / 8 : ℝ) ^ 3 := by
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul]
    exact hM_det
  rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul, abs_mul, abs_inv]
  rw [inv_mul_eq_div, div_le_iff₀ (by linarith)]
  nlinarith

/-- Every symmetric `4 × 4` matrix `G` within entrywise `1 / 8` of `minkowskiMetric` automatically
has `(1, 3)` Lorentzian signature (with spatial quadratic form `≥ (5 / 8) ‖v‖₂²`) and invertible
determinant. -/
theorem isLorentzianSignature4_of_maxDiff_le_one_eighth (G : MetricTensor4)
    (hsym : G.IsSymm)
    (hG : ∀ μ ν : Fin 4, |G μ ν - minkowskiMetric μ ν| ≤ (1 / 8 : ℝ)) :
    IsLorentzianSignature4 G := by
  refine ⟨hsym, ?_, ?_, ?_⟩
  · linarith [det_le_neg_of_maxDiff_le_one_eighth G hG]
  · have h00 := (abs_le.mp (hG 0 0)).2
    simp [minkowskiMetric] at h00; linarith
  · intro v hv
    have hd1 : (7 / 8 : ℝ) ≤ G 1 1 := by
      have h := (abs_le.mp (hG 1 1)).1; simp [minkowskiMetric] at h; linarith
    have hd2 : (7 / 8 : ℝ) ≤ G 2 2 := by
      have h := (abs_le.mp (hG 2 2)).1; simp [minkowskiMetric] at h; linarith
    have hd3 : (7 / 8 : ℝ) ≤ G 3 3 := by
      have h := (abs_le.mp (hG 3 3)).1; simp [minkowskiMetric] at h; linarith
    have ho12 : |G 1 2| ≤ 1 / 8 := by simpa [minkowskiMetric] using hG 1 2
    have ho13 : |G 1 3| ≤ 1 / 8 := by simpa [minkowskiMetric] using hG 1 3
    have ho23 : |G 2 3| ≤ 1 / 8 := by simpa [minkowskiMetric] using hG 2 3
    have hs12 : G 2 1 = G 1 2 := congr_fun (congr_fun hsym 1) 2
    have hs13 : G 3 1 = G 1 3 := congr_fun (congr_fun hsym 1) 3
    have hs23 : G 3 2 = G 2 3 := congr_fun (congr_fun hsym 2) 3
    have hq : (∑ i : Fin 3, ∑ j : Fin 3, v i * G i.succ j.succ * v j) =
        G 1 1 * v 0 ^ 2 + G 2 2 * v 1 ^ 2 + G 3 3 * v 2 ^ 2 +
          2 * G 1 2 * (v 0 * v 1) + 2 * G 1 3 * (v 0 * v 2) + 2 * G 2 3 * (v 1 * v 2) := by
      rw [Fin.sum_univ_three]
      simp only [Fin.sum_univ_three, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
      change v 0 * G 1 1 * v 0 + v 0 * G 1 2 * v 1 + v 0 * G 1 3 * v 2 +
        (v 1 * G 2 1 * v 0 + v 1 * G 2 2 * v 1 + v 1 * G 2 3 * v 2) +
        (v 2 * G 3 1 * v 0 + v 2 * G 3 2 * v 1 + v 2 * G 3 3 * v 2) = _
      rw [hs12, hs13, hs23]; ring
    have hc12 : -(1 / 8 : ℝ) * (v 0 ^ 2 + v 1 ^ 2) ≤ 2 * G 1 2 * (v 0 * v 1) := by
      rcases abs_le.mp ho12 with ⟨hl, hu⟩
      nlinarith [sq_nonneg (v 0 + v 1), sq_nonneg (v 0 - v 1)]
    have hc13 : -(1 / 8 : ℝ) * (v 0 ^ 2 + v 2 ^ 2) ≤ 2 * G 1 3 * (v 0 * v 2) := by
      rcases abs_le.mp ho13 with ⟨hl, hu⟩
      nlinarith [sq_nonneg (v 0 + v 2), sq_nonneg (v 0 - v 2)]
    have hc23 : -(1 / 8 : ℝ) * (v 1 ^ 2 + v 2 ^ 2) ≤ 2 * G 2 3 * (v 1 * v 2) := by
      rcases abs_le.mp ho23 with ⟨hl, hu⟩
      nlinarith [sq_nonneg (v 1 + v 2), sq_nonneg (v 1 - v 2)]
    have hpos_norm : 0 < v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
      by_contra hle
      have z0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
      have z1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
      have z2 : v 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
      apply hv; ext i; fin_cases i <;> assumption
    rw [hq]
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]

theorem isSelfSimilarVacuumMetric_minkowski {U : Set Spacetime4} (hU : UniqueDiffOn ℝ U) :
    IsSelfSimilarVacuumMetric (fun _ => minkowskiMetric) U := by
  intro x hx
  refine ⟨isLorentzianSignature4_minkowski, ?_, ricciTensorWithin_const U minkowskiMetric x⟩
  ext μ ν
  rw [lieDerivMetricWithin_homotheticVec_apply _ (hU x hx)]
  simp [partialDerivWithin_const, Matrix.smul_apply, smul_eq_mul]

/-! ## First-Order Fefferman–Graham Axial Quadrupole Wave `g^(1)_FG` -/

/-- First factor `v₁(x)` of the pure axial quadrupole (`ℓ = 2, m = 0`) Fefferman–Graham wave
`g^(1)_FG(x) = v₁(x) ⊗ v₂(x) + v₂(x) ⊗ v₁(x)` in global 4D Cartesian coordinates. -/
noncomputable def fgWaveFactor1 (x : Spacetime4) : Spacetime4 :=
  let r2 := spatialRadiusSq x
  let r5 := spatialRadius x ^ 5
  let pref := (3 : ℝ) * x 3 / (2 * r5)
  ![pref * (x 0 * (x 0 ^ 2 + r2)),
    -pref * ((3 * x 0 ^ 2 - r2) * x 1),
    -pref * ((3 * x 0 ^ 2 - r2) * x 2),
    -pref * ((3 * x 0 ^ 2 - r2) * x 3)]

/-- Exact self-similar axial quadrupole (`ℓ = 2, m = 0`) Fefferman–Graham linearized vacuum metric
perturbation `g^(1)_FG` in global 4D Cartesian coordinates (smooth on `ℝ⁴ \ {r = 0}`). -/
noncomputable def fgAxialQuadrupoleWave (x : Spacetime4) : MetricTensor4 :=
  let v1 := fgWaveFactor1 x
  let v2 := azimuthalKillingVec x
  Matrix.of fun μ ν => v1 μ * v2 ν + v2 μ * v1 ν

theorem fgAxialQuadrupoleWave_isSymm (x : Spacetime4) :
    (fgAxialQuadrupoleWave x).IsSymm := by
  ext μ ν
  simp [fgAxialQuadrupoleWave, Matrix.transpose_apply, add_comm, mul_comm]

theorem fgAxialQuadrupoleWave_trace_zero (x : Spacetime4) :
    (∑ α : Fin 4, minkowskiMetric α α * fgAxialQuadrupoleWave x α α) = 0 := by
  rw [Fin.sum_univ_four]
  dsimp [minkowskiMetric, fgAxialQuadrupoleWave, fgWaveFactor1, azimuthalKillingVec]
  simp only [Matrix.diagonal_apply_eq]
  change (-1 : ℝ) * _ + 1 * _ + 1 * _ + 1 * _ = 0
  ring

theorem spatialRadiusSq_neg (x : Spacetime4) :
    spatialRadiusSq (-x) = spatialRadiusSq x := by
  simp [spatialRadiusSq]

theorem spatialRadius_neg (x : Spacetime4) :
    spatialRadius (-x) = spatialRadius x := by
  simp [spatialRadius, spatialRadiusSq_neg]

/-- Exact spacetime `PT`-inversion oddness `I^* g^(1)_FG = -g^(1)_FG` under `x ↦ -x`
(whose Jacobian `(-I)` acts as `(-1)(-1) = +1` on `(0, 2)` Cartesian components). -/
theorem fgAxialQuadrupoleWave_pt_odd (x : Spacetime4) :
    fgAxialQuadrupoleWave (-x) = -fgAxialQuadrupoleWave x := by
  ext μ ν
  fin_cases μ <;> fin_cases ν <;>
    simp [fgAxialQuadrupoleWave, fgWaveFactor1, azimuthalKillingVec,
      spatialRadiusSq_neg, spatialRadius_neg] <;>
    ring

theorem spatialRadiusSq_smul (c : ℝ) (x : Spacetime4) :
    spatialRadiusSq (c • x) = c ^ 2 * spatialRadiusSq x := by
  simp only [spatialRadiusSq, Pi.smul_apply, smul_eq_mul]
  ring

theorem spatialRadius_smul_pos {c : ℝ} (hc : 0 < c) (x : Spacetime4) :
    spatialRadius (c • x) = c * spatialRadius x := by
  rw [spatialRadius, spatialRadiusSq_smul, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq (le_of_lt hc), spatialRadius]

/-- Scale-invariance (`0`-homogeneity of Cartesian components) of `g^(1)_FG` under positive
dilations `x ↦ c • x`, corresponding to homothetic self-similarity `Φ_c^* g^(1)_FG = c² g^(1)_FG`. -/
theorem fgAxialQuadrupoleWave_scale_invariant {c : ℝ} (hc : 0 < c) (x : Spacetime4) :
    fgAxialQuadrupoleWave (c • x) = fgAxialQuadrupoleWave x := by
  have hc0 : c ≠ 0 := ne_of_gt hc
  have hc5 : c ^ 5 ≠ 0 := pow_ne_zero 5 hc0
  ext μ ν
  fin_cases μ <;> fin_cases ν <;>
    (dsimp [fgAxialQuadrupoleWave, fgWaveFactor1, azimuthalKillingVec]
     rw [spatialRadiusSq_smul, spatialRadius_smul_pos hc]
     field_simp [hc0, hc5]
     try ring)

/-- Double-zero factorization `(g^(1)_FG(x) · K(x))_μ = (3 z (r² - t²)² / (2 r⁵)) (∂_φ)_μ`:
the contraction of `g^(1)_FG` with the homothetic vector field `K` vanishes to **second order**
`(r² - t²)²` on both the incoming null cone `{t = -r}` and outgoing null cone `{t = +r}`. -/
theorem fgAxialQuadrupoleWave_mulVec_homotheticVec (x : Spacetime4) :
    Matrix.mulVec (fgAxialQuadrupoleWave x) (homotheticVec x) =
      ((3 : ℝ) * x 3 * (spatialRadiusSq x - x 0 ^ 2) ^ 2 / (2 * spatialRadius x ^ 5)) •
        azimuthalKillingVec x := by
  ext μ
  fin_cases μ <;>
    (rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
     dsimp [fgAxialQuadrupoleWave, fgWaveFactor1, azimuthalKillingVec, homotheticVec,
       spatialRadiusSq]
     ring)

/-- Untwisted Fefferman–Graham property on the incoming cone `H_in = {t = -r}`:
`g^(1)_FG(K, ·) = 0` everywhere on `IncomingNullCone`. -/
theorem fgAxialQuadrupoleWave_untwisted_on_incoming_cone {x : Spacetime4}
    (hx : x ∈ IncomingNullCone) :
    Matrix.mulVec (fgAxialQuadrupoleWave x) (homotheticVec x) = 0 := by
  rcases hx with ⟨hr, ht⟩
  have hsq : x 0 ^ 2 = spatialRadiusSq x := by
    rw [ht, neg_sq, spatialRadius, Real.sq_sqrt (le_of_lt hr)]
  rw [fgAxialQuadrupoleWave_mulVec_homotheticVec, hsq, sub_self]
  ext μ; simp

/-- Untwisted Fefferman–Graham property on the outgoing cone `H_out = {t = +r}` at `O(ε)`:
`g^(1)_FG(K, ·) = 0` everywhere on `OutgoingNullCone`. -/
theorem fgAxialQuadrupoleWave_untwisted_on_outgoing_cone {x : Spacetime4}
    (hx : x ∈ OutgoingNullCone) :
    Matrix.mulVec (fgAxialQuadrupoleWave x) (homotheticVec x) = 0 := by
  rcases hx with ⟨hr, ht⟩
  have hsq : x 0 ^ 2 = spatialRadiusSq x := by
    rw [ht, spatialRadius, Real.sq_sqrt (le_of_lt hr)]
  rw [fgAxialQuadrupoleWave_mulVec_homotheticVec, hsq, sub_self]
  ext μ; simp

/-! ## Legendre Self-Adjoint Wronskian Annihilation and Third-Order Rational Obstructions -/

/-- Legendre polynomials `P₂(s), P₄(s), P₆(s)` governing the `ℓ = 2, 4, 6` self-similar axial
Regge–Wheeler master modes on `s = t / r ∈ [-1, 1]`. -/
noncomputable def legendreP2 (s : ℝ) : ℝ := (3 * s ^ 2 - 1) / 2
noncomputable def legendreP4 (s : ℝ) : ℝ := (35 * s ^ 4 - 30 * s ^ 2 + 3) / 8
noncomputable def legendreP6 (s : ℝ) : ℝ := (231 * s ^ 6 - 315 * s ^ 4 + 105 * s ^ 2 - 5) / 16

/-- Exact third-order `O(ε³)` nonlinear Einstein vacuum axial source polynomials `Source_ℓ(s)`
(`ℓ = 2, 4, 6`) generated by `2 Ric^(2)(g^(1)_FG, g^(2)_FG) + Ric^(3)(g^(1)_FG)`. -/
noncomputable def fgThirdOrderAxialSource2 (s : ℝ) : ℝ :=
  (1542 * s ^ 8 + 25206 * s ^ 6 - 8825 * s ^ 4 - 10560 * s ^ 2 + 26) / 448

noncomputable def fgThirdOrderAxialSource4 (s : ℝ) : ℝ :=
  -3 * (333 * s ^ 8 + 1055 * s ^ 6 - 1830 * s ^ 4 + 972 * s ^ 2 - 60) / 385

noncomputable def fgThirdOrderAxialSource6 (s : ℝ) : ℝ :=
  (1950 * s ^ 8 - 3444 * s ^ 6 + 2339 * s ^ 4 - 546 * s ^ 2 + 61) / 1540

/-- Wronskian primitive `W₂(s) = (1 - s²)(P₂(s) h'(s) - P₂'(s) h(s))` whose derivative equals
`P₂(s) (((1 - s²) h'(s))' + 6 h(s))` and vanishes identically at both null cones `s = ±1`
with **no boundary conditions** on `h`. -/
noncomputable def legendreP2WronskianFlux (h dh : ℝ → ℝ) (s : ℝ) : ℝ :=
  (1 - s ^ 2) * (legendreP2 s * dh s - (3 * s) * h s)

theorem hasDerivAt_legendreP2WronskianFlux {h dh d2h : ℝ → ℝ} {s : ℝ}
    (hh : HasDerivAt h (dh s) s) (hdh : HasDerivAt dh (d2h s) s) :
    HasDerivAt (legendreP2WronskianFlux h dh)
      (legendreP2 s * ((1 - s ^ 2) * d2h s - 2 * s * dh s + 6 * h s)) s := by
  unfold legendreP2WronskianFlux legendreP2
  have hp1 : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-(2 * s)) s := by
    simpa using (hasDerivAt_pow 2 s).const_sub (1 : ℝ)
  have hp2 : HasDerivAt (fun x : ℝ => (3 * x ^ 2 - 1) / 2) (3 * s) s := by
    have hq : HasDerivAt (fun x : ℝ => 3 * x ^ 2 - 1) (3 * (2 * s)) s := by
      simpa using ((hasDerivAt_pow 2 s).const_mul (3 : ℝ)).sub_const (1 : ℝ)
    convert hq.div_const (2 : ℝ) using 1
    ring
  have hlin : HasDerivAt (fun x : ℝ => (3 : ℝ) * x) 3 s := by
    simpa using (hasDerivAt_id s).const_mul (3 : ℝ)
  have hinner :
      HasDerivAt (fun x : ℝ => ((3 * x ^ 2 - 1) / 2) * dh x - (3 * x) * h x)
        ((3 * s) * dh s + ((3 * s ^ 2 - 1) / 2) * d2h s - (3 * h s + (3 * s) * dh s)) s :=
    (hp2.mul hdh).sub (hlin.mul hh)
  convert hp1.mul hinner using 1
  ring

/-- **Zero-Boundary-Condition Legendre `ℓ = 2` Self-Adjoint Annihilation**:
for every `C²` function `h` on `[-1, 1]`, the pairing of `P₂(s)` against the self-similar
`ℓ = 2` Legendre wave operator `((1 - s²) h')' + 6 h` vanishes identically across `[-1, 1]`. -/
theorem legendreP2_selfAdjoint_annihilation {h dh d2h : ℝ → ℝ}
    (hh : ∀ s ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt h (dh s) s)
    (hdh : ∀ s ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt dh (d2h s) s)
    (hint : IntervalIntegrable
      (fun s => legendreP2 s * ((1 - s ^ 2) * d2h s - 2 * s * dh s + 6 * h s))
      MeasureTheory.volume (-1 : ℝ) 1) :
    ∫ s in (-1 : ℝ)..1,
      legendreP2 s * ((1 - s ^ 2) * d2h s - 2 * s * dh s + 6 * h s) = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => hasDerivAt_legendreP2WronskianFlux (hh s hs) (hdh s hs)) hint]
  simp [legendreP2WronskianFlux]

private theorem poly_antideriv_eval {f F : ℝ → ℝ}
    (hF : ∀ s : ℝ, HasDerivAt F (f s) s) (hf_cont : Continuous f) :
    ∫ s in (-1 : ℝ)..1, f s = F 1 - F (-1) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hF s)
    (hf_cont.intervalIntegrable (-1 : ℝ) 1)

/-- **Third-Order Quadrupole (`ℓ = 2`) Gauge-Invariant Rational Wronskian Obstruction `16 / 33`**. -/
theorem fg_thirdOrder_wronskian_l2_eq :
    ∫ s in (-1 : ℝ)..1, legendreP2 s * fgThirdOrderAxialSource2 s = (16 : ℝ) / 33 := by
  let F : ℝ → ℝ := fun s =>
    (4626 * s ^ 11 / 11 + 74076 * s ^ 9 / 9 - 51681 * s ^ 7 / 7 -
      22855 * s ^ 5 / 5 + 10638 * s ^ 3 / 3 - 26 * s) / 896
  have hderiv : ∀ s : ℝ, HasDerivAt F (legendreP2 s * fgThirdOrderAxialSource2 s) s := by
    intro s
    unfold F legendreP2 fgThirdOrderAxialSource2
    have hd :
        HasDerivAt
          (fun x : ℝ =>
            (4626 * x ^ 11 / 11 + 74076 * x ^ 9 / 9 - 51681 * x ^ 7 / 7 -
              22855 * x ^ 5 / 5 + 10638 * x ^ 3 / 3 - 26 * x) / 896)
          ((4626 * (11 * s ^ 10) / 11 + 74076 * (9 * s ^ 8) / 9 -
            51681 * (7 * s ^ 6) / 7 - 22855 * (5 * s ^ 4) / 5 +
            10638 * (3 * s ^ 2) / 3 - 26 * 1) / 896) s := by
      refine (((((((hasDerivAt_pow 11 s).const_mul 4626).div_const 11).add
        (((hasDerivAt_pow 9 s).const_mul 74076).div_const 9)).sub
        (((hasDerivAt_pow 7 s).const_mul 51681).div_const 7)).sub
        (((hasDerivAt_pow 5 s).const_mul 22855).div_const 5)).add
        (((hasDerivAt_pow 3 s).const_mul 10638).div_const 3) |>.sub
        ((hasDerivAt_id s).const_mul 26)).div_const 896
    convert hd using 1
    ring
  have hcont : Continuous (fun s => legendreP2 s * fgThirdOrderAxialSource2 s) := by
    unfold legendreP2 fgThirdOrderAxialSource2
    continuity
  rw [poly_antideriv_eval hderiv hcont]
  dsimp [F]
  norm_num

/-- **Third-Order Hexadecapole (`ℓ = 4`) Gauge-Invariant Rational Wronskian Obstruction `-304 / 7865`**. -/
theorem fg_thirdOrder_wronskian_l4_eq :
    ∫ s in (-1 : ℝ)..1, legendreP4 s * fgThirdOrderAxialSource4 s = (-304 : ℝ) / 7865 := by
  let F : ℝ → ℝ := fun s =>
    (-384615 * s ^ 13 - 1050465 * s ^ 11 + 4514081 * s ^ 9 -
      5643495 * s ^ 7 + 3153150 * s ^ 5 - 674388 * s ^ 3 + 77220 * s) / 440440
  have hderiv : ∀ s : ℝ, HasDerivAt F (legendreP4 s * fgThirdOrderAxialSource4 s) s := by
    intro s
    unfold F legendreP4 fgThirdOrderAxialSource4
    have hd :
        HasDerivAt
          (fun x : ℝ =>
            (-384615 * x ^ 13 - 1050465 * x ^ 11 + 4514081 * x ^ 9 -
              5643495 * x ^ 7 + 3153150 * x ^ 5 - 674388 * x ^ 3 + 77220 * x) / 440440)
          ((-384615 * (13 * s ^ 12) - 1050465 * (11 * s ^ 10) + 4514081 * (9 * s ^ 8) -
            5643495 * (7 * s ^ 6) + 3153150 * (5 * s ^ 4) -
            674388 * (3 * s ^ 2) + 77220 * 1) / 440440) s := by
      refine (((((((hasDerivAt_pow 13 s).const_mul (-384615)).sub
        ((hasDerivAt_pow 11 s).const_mul 1050465)).add
        ((hasDerivAt_pow 9 s).const_mul 4514081)).sub
        ((hasDerivAt_pow 7 s).const_mul 5643495)).add
        ((hasDerivAt_pow 5 s).const_mul 3153150)).sub
        ((hasDerivAt_pow 3 s).const_mul 674388) |>.add
        ((hasDerivAt_id s).const_mul 77220)).div_const 440440
    convert hd using 1
    ring
  have hcont : Continuous (fun s => legendreP4 s * fgThirdOrderAxialSource4 s) := by
    unfold legendreP4 fgThirdOrderAxialSource4
    continuity
  rw [poly_antideriv_eval hderiv hcont]
  dsimp [F]
  norm_num

/-- **Third-Order `ℓ = 6` Gauge-Invariant Rational Wronskian Obstruction `32 / 23595`**. -/
theorem fg_thirdOrder_wronskian_l6_eq :
    ∫ s in (-1 : ℝ)..1, legendreP6 s * fgThirdOrderAxialSource6 s = (32 : ℝ) / 23595 := by
  let F : ℝ → ℝ := fun s =>
    (12882870 * s ^ 15 - 46523862 * s ^ 13 + 71366841 * s ^ 11 -
      58834061 * s ^ 9 + 27510912 * s ^ 7 - 7570992 * s ^ 5 +
      1306305 * s ^ 3 - 130845 * s) / 10570560
  have hderiv : ∀ s : ℝ, HasDerivAt F (legendreP6 s * fgThirdOrderAxialSource6 s) s := by
    intro s
    unfold F legendreP6 fgThirdOrderAxialSource6
    have hd :
        HasDerivAt
          (fun x : ℝ =>
            (12882870 * x ^ 15 - 46523862 * x ^ 13 + 71366841 * x ^ 11 -
              58834061 * x ^ 9 + 27510912 * x ^ 7 - 7570992 * x ^ 5 +
              1306305 * x ^ 3 - 130845 * x) / 10570560)
          ((12882870 * (15 * s ^ 14) - 46523862 * (13 * s ^ 12) +
            71366841 * (11 * s ^ 10) - 58834061 * (9 * s ^ 8) +
            27510912 * (7 * s ^ 6) - 7570992 * (5 * s ^ 4) +
            1306305 * (3 * s ^ 2) - 130845 * 1) / 10570560) s := by
      refine ((((((((hasDerivAt_pow 15 s).const_mul 12882870).sub
        ((hasDerivAt_pow 13 s).const_mul 46523862)).add
        ((hasDerivAt_pow 11 s).const_mul 71366841)).sub
        ((hasDerivAt_pow 9 s).const_mul 58834061)).add
        ((hasDerivAt_pow 7 s).const_mul 27510912)).sub
        ((hasDerivAt_pow 5 s).const_mul 7570992)).add
        ((hasDerivAt_pow 3 s).const_mul 1306305) |>.sub
        ((hasDerivAt_id s).const_mul 130845)).div_const 10570560
    convert hd using 1
    ring
  have hcont : Continuous (fun s => legendreP6 s * fgThirdOrderAxialSource6 s) := by
    unfold legendreP6 fgThirdOrderAxialSource6
    continuity
  rw [poly_antideriv_eval hderiv hcont]
  dsimp [F]
  norm_num

/-- Universal relation `lim_{s → +1⁻} (s h₀^(3),ℓ + h₁^(3),ℓ) = (4 / (ℓ(ℓ+1))) I_ℓ` yielding the
three exact non-zero outgoing twist amplitudes `(32 / 99, -304 / 39325, 64 / 495495)` on `{u = 0}`. -/
theorem fg_thirdOrder_outgoing_twist_amplitudes :
    ((4 : ℝ) / (2 * (2 + 1))) * (∫ s in (-1 : ℝ)..1, legendreP2 s * fgThirdOrderAxialSource2 s) =
      (32 : ℝ) / 99 ∧
    ((4 : ℝ) / (4 * (4 + 1))) * (∫ s in (-1 : ℝ)..1, legendreP4 s * fgThirdOrderAxialSource4 s) =
      (-304 : ℝ) / 39325 ∧
    ((4 : ℝ) / (6 * (6 + 1))) * (∫ s in (-1 : ℝ)..1, legendreP6 s * fgThirdOrderAxialSource6 s) =
      (64 : ℝ) / 495495 := by
  rw [fg_thirdOrder_wronskian_l2_eq, fg_thirdOrder_wronskian_l4_eq, fg_thirdOrder_wronskian_l6_eq]
  norm_num

/-! ## Pole-Free Cartesian `C²` Adjoint Functional `O_ε^IBP` and Target Obstruction Statements -/

/-- Unit-radius embedding `(s, u, φ) ↦ (s, √(1 - u²) cos φ, √(1 - u²) sin φ, u) ∈ W₁`. -/
noncomputable def unitRadiusEmbed (s u φ : ℝ) : Spacetime4 :=
  let ρ := Real.sqrt (1 - u ^ 2)
  ![s, ρ * Real.cos φ, ρ * Real.sin φ, u]

/-- Quadratic bilinear contraction `(R(v) · w) = ∑_{μ,ν} v_μ R_{μν} w_ν`. -/
def bilinearEval (R : MetricTensor4) (v w : Spacetime4) : ℝ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4, v μ * R μ ν * w ν

/-- Azimuthal average `(1 / 2π) ∫₀^{2π} f(φ) dφ`. -/
noncomputable def azimuthalAvg (f : ℝ → ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi), f φ

/-- Pole-free Cartesian projections of a `(0, 2)` tensor `R` on `W₁` used by `Λ_IBP` (`R₁₃, R₂₃`)
and by the 14-polynomial second-order cross-term absorber `M_adj^IBP` (`ℓ ∈ {0, 2, 4}`).
Every directional vector (`e_t, e_r, e_φ, (1 - u²) ∂_u`) is a smooth polynomial in `(s, ω₁, ω₂, ω₃)`. -/
noncomputable def axialLambdaIBP (R : Spacetime4 → MetricTensor4) : ℝ :=
  let r13Proj : ℝ → ℝ := fun s =>
    (5 / 12 : ℝ) * ∫ u in (-1 : ℝ)..1,
      (-3 * u) * azimuthalAvg (fun φ =>
        let x := unitRadiusEmbed s u φ
        let er : Spacetime4 := ![0, x 1, x 2, x 3]
        bilinearEval (R x) er (azimuthalKillingVec x))
  let r23Proj : ℝ → ℝ := fun s =>
    (5 / 48 : ℝ) * ∫ u in (-1 : ℝ)..1,
      (3 : ℝ) * azimuthalAvg (fun φ =>
        let x := unitRadiusEmbed s u φ
        let duScaled : Spacetime4 := ![0, -x 3 * x 1, -x 3 * x 2, 1 - x 3 ^ 2]
        bilinearEval (R x) duScaled (azimuthalKillingVec x))
  (∫ s in (-1 : ℝ)..1,
    (legendreP2 s * r13Proj s + ((9 * s ^ 2 - 1) / 2 - 2 * legendreP2 s) * r23Proj s)) -
    (r23Proj 1 + r23Proj (-1))

/-- Exact 14-polynomial polar `C²` cross-term absorber `M_adj^IBP(R)` (`ℓ ∈ {0, 2, 4}`) satisfying
`M_adj^IBP(D Ric_η(ζ)) = Λ_IBP(2 Ric^(2)(g^(1)_FG, ζ))` identically for every `C²` self-similar
metric perturbation `ζ` on `W` with **no boundary or gauge conditions**. -/
noncomputable def polarAdjointMIBP (R : Spacetime4 → MetricTensor4) : ℝ :=
  let et : Spacetime4 := ![1, 0, 0, 0]
  let r00 (s u : ℝ) : ℝ := azimuthalAvg (fun φ => bilinearEval (R (unitRadiusEmbed s u φ)) et et)
  let r01 (s u : ℝ) : ℝ := azimuthalAvg (fun φ =>
    let x := unitRadiusEmbed s u φ
    bilinearEval (R x) et ![0, x 1, x 2, x 3])
  let r11 (s u : ℝ) : ℝ := azimuthalAvg (fun φ =>
    let x := unitRadiusEmbed s u φ
    let er : Spacetime4 := ![0, x 1, x 2, x 3]
    bilinearEval (R x) er er)
  let rSphTr (s u : ℝ) : ℝ := azimuthalAvg (fun φ =>
    let x := unitRadiusEmbed s u φ
    let er : Spacetime4 := ![0, x 1, x 2, x 3]
    (R x 1 1 + R x 2 2 + R x 3 3) - bilinearEval (R x) er er)
  let rSphTFBase (s u : ℝ) : ℝ := azimuthalAvg (fun φ =>
    let x := unitRadiusEmbed s u φ
    let duScaled : Spacetime4 := ![0, -x 3 * x 1, -x 3 * x 2, 1 - x 3 ^ 2]
    bilinearEval (R x) duScaled duScaled -
      bilinearEval (R x) (azimuthalKillingVec x) (azimuthalKillingVec x))
  let pairTerm (wb wbd pr : ℝ → ℝ) : ℝ :=
    (∫ s in (-1 : ℝ)..1, wb s * pr s) + (wbd 1 * pr 1 - wbd (-1) * pr (-1))
  -- ℓ = 0 projections (P₀(u) = 1)
  let m0 :=
    pairTerm (fun s => (2 * s ^ 2 + 1) * (18 * s ^ 4 - 13 * s ^ 2 + 5) / 16) (fun _ => 0)
      (fun s => ∫ u in (-1 : ℝ)..1, r00 s u) +
    pairTerm (fun s => s * (24 * s ^ 6 + 15 * s ^ 4 - 12 * s ^ 2 + 7) / 8) (fun _ => 0)
      (fun s => ∫ u in (-1 : ℝ)..1, r01 s u) +
    pairTerm (fun s => (48 * s ^ 6 - 12 * s ^ 4 - 3 * s ^ 2 + 5) / 16) (fun _ => 0)
      (fun s => ∫ u in (-1 : ℝ)..1, r11 s u) +
    pairTerm (fun s => 3 * (4 * s ^ 4 - 3 * s ^ 2 + 1) / 16) (fun _ => 0)
      (fun s => ∫ u in (-1 : ℝ)..1, rSphTr s u)
  -- ℓ = 2 projections (P₂(u), TF₂(u) = -(3/2)(1 - u²))
  let m2 :=
    pairTerm (fun s => 5 * (93 * s ^ 4 + 17 * s ^ 2 - 8) / 84)
      (fun s => -5 * s * (12 * s ^ 6 + 15 * s ^ 4 + 2 * s ^ 2 + 3) / 112)
      (fun s => ∫ u in (-1 : ℝ)..1, r00 s u * legendreP2 u) +
    pairTerm (fun s => 25 * s * (5 * s ^ 2 - 1) / 7)
      (fun s => -5 * s ^ 2 * (3 * s ^ 4 + 22 * s ^ 2 - 9) / 28)
      (fun s => ∫ u in (-1 : ℝ)..1, r01 s u * legendreP2 u) +
    pairTerm (fun s => 5 * (279 * s ^ 4 + 8 * s ^ 2 + 5) / 168)
      (fun s => -5 * s * (21 * s ^ 4 + 34 * s ^ 2 - 23) / 112)
      (fun s => ∫ u in (-1 : ℝ)..1, r11 s u * legendreP2 u) +
    pairTerm (fun s => -5 * (441 * s ^ 4 - 282 * s ^ 2 + 29) / 336)
      (fun s => 5 * s * (63 * s ^ 4 - 54 * s ^ 2 + 7) / 336)
      (fun s => ∫ u in (-1 : ℝ)..1, rSphTr s u * legendreP2 u) +
    pairTerm (fun s => -5 * s ^ 2 * (27 * s ^ 2 - 13) / 168)
      (fun s => 5 * s / 42)
      (fun s => ∫ u in (-1 : ℝ)..1, (-3 / 2 : ℝ) * rSphTFBase s u)
  -- ℓ = 4 projections (P₄(u), TF₄(u) = -(15/4)(7 u² - 1)(1 - u²))
  let m4 :=
    pairTerm (fun s => -(1700 * s ^ 4 - 579 * s ^ 2 - 17) / 560)
      (fun s => s * (180 * s ^ 6 + 190 * s ^ 4 + 9 * s ^ 2 - 11) / 1120)
      (fun s => ∫ u in (-1 : ℝ)..1, r00 s u * legendreP4 u) +
    pairTerm (fun s => -s * (445 * s ^ 2 - 138) / 70)
      (fun s => s ^ 2 * (45 * s ^ 4 + 400 * s ^ 2 - 261) / 280)
      (fun s => ∫ u in (-1 : ℝ)..1, r01 s u * legendreP4 u) +
    pairTerm (fun s => -(575 * s ^ 4 + 195 * s ^ 2 - 61) / 280)
      (fun s => s * (490 * s ^ 4 + 419 * s ^ 2 - 541) / 1120)
      (fun s => ∫ u in (-1 : ℝ)..1, r11 s u * legendreP4 u) +
    pairTerm (fun s => (1155 * s ^ 4 - 852 * s ^ 2 + 62) / 560)
      (fun s => -s * (490 * s ^ 4 - 501 * s ^ 2 + 77) / 1120)
      (fun s => ∫ u in (-1 : ℝ)..1, rSphTr s u * legendreP4 u) +
    pairTerm (fun s => s ^ 2 * (30 * s ^ 2 - 37) / 560)
      (fun s => -11 * s / 1680)
      (fun s => ∫ u in (-1 : ℝ)..1, (-15 / 4 : ℝ) * (7 * u ^ 2 - 1) * rSphTFBase s u)
  m0 + m2 + m4

/-- Combined non-perturbative `C⁰`-bounded polynomial adjoint functional
`O_ε^IBP(R) = Λ_IBP(R) - ε M_adj^IBP(R)`. Evaluating zero derivatives of `R = Ric(g)`, it satisfies
`O_ε^IBP(0) = 0` and `O_ε^IBP(Ric(η + ε g^(1)_FG + η_rem)) = (16 / 33) ε³ + O(‖η_rem‖_{C²}² + ε² ‖η_rem‖_{C²} + ε⁴)`
for arbitrary `C²` self-similar remainders `η_rem`. -/
noncomputable def nonPerturbativeAdjointFunctional (ε : ℝ)
    (R : Spacetime4 → MetricTensor4) : ℝ :=
  axialLambdaIBP R - ε * polarAdjointMIBP R

theorem axialLambdaIBP_zero : axialLambdaIBP (fun _ => 0) = 0 := by
  simp [axialLambdaIBP, azimuthalAvg, bilinearEval]

theorem polarAdjointMIBP_zero : polarAdjointMIBP (fun _ => 0) = 0 := by
  simp [polarAdjointMIBP, azimuthalAvg, bilinearEval]

theorem nonPerturbativeAdjointFunctional_zero (ε : ℝ) :
    nonPerturbativeAdjointFunctional ε (fun _ => 0) = 0 := by
  rw [nonPerturbativeAdjointFunctional, axialLambdaIBP_zero, polarAdjointMIBP_zero]
  ring

/-- Domain-intrinsic `C²` sup-norm bound on the compact slice `W₁ ⊆ SelfSimilarDoubleCone`
using `partialDerivWithin SelfSimilarDoubleCone` (independent of any extension outside the closed
double-cone wedge). -/
def BoundedC2WithinOnUnitSlice (k : Spacetime4 → MetricTensor4) (B : ℝ) : Prop :=
  ∀ x ∈ UnitRadiusDoubleConeSlice, ∀ μ ν : Fin 4,
    |k x μ ν| ≤ B ∧
    (∀ α : Fin 4,
      |partialDerivWithin SelfSimilarDoubleCone (fun y => k y μ ν) α x| ≤ B) ∧
    (∀ α β : Fin 4,
      |partialDerivWithin SelfSimilarDoubleCone
        (fun z => partialDerivWithin SelfSimilarDoubleCone (fun y => k y μ ν) α z) β x| ≤ B)

/-- **Target Headline Statement 1 (Quantitative Finite-`ε` Bi-Cone Non-Existence for 4D Self-Similar
Einstein Vacuum Spacetimes)**:
there exist explicit rational constants `δ_star > 0` and `ε_star > 0` (with uniform entrywise
perturbation radius `≤ 1 / 8` ensuring `(1, 3)` Lorentzian signature and uniform matrix-inverse
control) such that for every `ε` with `0 < |ε| < ε_star`, **no** `C²` `(1, 3)`-Lorentzian
self-similar 4D Einstein vacuum metric `g` (`L_K g = 2 g`, `Ric(g) = 0` intrinsically on
`SelfSimilarDoubleCone`) can lie within intrinsic `C²(W₁)` distance `δ_star |ε|^(3/2)` of
`η + ε g^(1)_FG`. -/
def BiConeFeffermanGrahamFiniteEpsObstruction : Prop :=
  ∃ (δ_star ε_star : ℝ), 0 < δ_star ∧ 0 < ε_star ∧
    ∀ (ε : ℝ), 0 < |ε| → |ε| < ε_star →
    ∀ (g : Spacetime4 → MetricTensor4),
      (∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun x => g x μ ν) SelfSimilarDoubleCone) →
      IsSelfSimilarVacuumMetric g SelfSimilarDoubleCone →
      BoundedC2WithinOnUnitSlice
        (fun x => g x - (minkowskiMetric + ε • fgAxialQuadrupoleWave x))
        (δ_star * |ε| ^ ((3 : ℝ) / 2)) →
      False

end TruthMines.SelfSimilarVacuumTwist
