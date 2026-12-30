module

public import TruthMines.Core.Geometry.Lorentzian.CurvatureTensor
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Complex.Basic

/-!
# Actual two-screen fields in four-dimensional null geometry

These are the common component vocabulary of the existing Cauchy-horizon
proofs: the directional scalar derivative, null second fundamental form,
screen rotation, trace-free shear, and tidal curvature. The metric and
covariant derivative are the existing intrinsic structures, and the tidal
components are evaluations of the actual curvature tensor. No spacetime
field equation, nullity, or frame property is built into the definitions.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Bundle
open scoped Manifold ContDiff

namespace TruthMines.Core.Geometry.Lorentzian.NullOptics

open CurvatureOperator

local notation "Vec4" => EuclideanSpace ℝ (Fin 4)
local notation "I₄" => 𝓘(ℝ, Vec4)

/-- Smoothness on `U ⊆ M` of a tangent vector field `X` on a 4-manifold `M`. -/
abbrev SmoothTangentFieldOn4 {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    (U : Set M) (X : PseudoRiemannianMetric.TangentField I₄ M) : Prop :=
  ContMDiffOn I₄ (𝓘(ℝ, Vec4)).tangent ∞
    (fun q => TotalSpace.mk' Vec4 (E := TangentSpace I₄) q (X q)) U

/-- Differentiability at `p ∈ M` of a tangent vector field `X` on a 4-manifold `M`. -/
abbrev MDiffTangentFieldAt4 {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    (X : PseudoRiemannianMetric.TangentField I₄ M) (p : M) : Prop :=
  MDifferentiableAt I₄ (𝓘(ℝ, Vec4)).tangent
    (fun q => TotalSpace.mk' Vec4 (E := TangentSpace I₄) q (X q)) p

/-- Directional derivative of a real-valued scalar field `f : M → ℝ` along `v ∈ T_p M`. -/
abbrev scalarRate4 {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M]
    (f : M → ℝ) (p : M) (v : TangentSpace I₄ p) : ℝ :=
  mfderiv I₄ 𝓘(ℝ, ℝ) f p v

/-- Two-element screen frame selector `0 ↦ E₁`, `1 ↦ E₂`. -/
def screenField4 {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M]
    (E₁ E₂ : PseudoRiemannianMetric.TangentField I₄ M) :
    Fin 2 → PseudoRiemannianMetric.TangentField I₄ M
  | 0 => E₁
  | 1 => E₂

@[simp] lemma screenField4_zero {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M]
    (E₁ E₂ : PseudoRiemannianMetric.TangentField I₄ M) :
    screenField4 E₁ E₂ 0 = E₁ := rfl

@[simp] lemma screenField4_one {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M]
    (E₁ E₂ : PseudoRiemannianMetric.TangentField I₄ M) :
    screenField4 E₁ E₂ 1 = E₂ := rfl

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]

/-- Null second fundamental form `χ_{AB}(p) = g(∇_{E_A} e₄, E_B)(p)` on the `2`-screen `(E₁, E₂)`. -/
def chiScreen4 (g : LorentzianMetric I₄ M)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _))
    (e₄ E₁ E₂ : PseudoRiemannianMetric.TangentField I₄ M) (A B : Fin 2) (p : M) : ℝ :=
  g.form p (along D (screenField4 E₁ E₂ A) e₄ p) (screenField4 E₁ E₂ B p)

/-- Null expansion `tr χ = χ₁₁ + χ₂₂`. -/
def trChi4 (g : LorentzianMetric I₄ M)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _))
    (e₄ E₁ E₂ : PseudoRiemannianMetric.TangentField I₄ M) (p : M) : ℝ :=
  chiScreen4 g D e₄ E₁ E₂ 0 0 p + chiScreen4 g D e₄ E₁ E₂ 1 1 p

/-- Diagonal component `χ̂₁₁ = (1/2)(χ₁₁ - χ₂₂)` of the symmetric trace-free null shear. -/
def chiHat11_4 (g : LorentzianMetric I₄ M)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _))
    (e₄ E₁ E₂ : PseudoRiemannianMetric.TangentField I₄ M) (p : M) : ℝ :=
  (1 / 2 : ℝ) * (chiScreen4 g D e₄ E₁ E₂ 0 0 p - chiScreen4 g D e₄ E₁ E₂ 1 1 p)

/-- Off-diagonal symmetric component `χ̂₁₂ = (1/2)(χ₁₂ + χ₂₁)` of the trace-free null shear. -/
def chiHat12_4 (g : LorentzianMetric I₄ M)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _))
    (e₄ E₁ E₂ : PseudoRiemannianMetric.TangentField I₄ M) (p : M) : ℝ :=
  (1 / 2 : ℝ) * (chiScreen4 g D e₄ E₁ E₂ 0 1 p + chiScreen4 g D e₄ E₁ E₂ 1 0 p)

/-- Screen spin connection coefficient `ω_spin(p) = g(∇_{e₄} E₁, E₂)(p)` along `e₄`. -/
def omegaSpin4 (g : LorentzianMetric I₄ M)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _))
    (e₄ E₁ E₂ : PseudoRiemannianMetric.TangentField I₄ M) (p : M) : ℝ :=
  g.form p (along D e₄ E₁ p) (E₂ p)

/-- Complex trace-free null shear scalar `Ψ_χ(p) = χ̂₁₁(p) + i χ̂₁₂(p)`. -/
def psiChi4 (g : LorentzianMetric I₄ M)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _))
    (e₄ E₁ E₂ : PseudoRiemannianMetric.TangentField I₄ M) (p : M) : ℂ :=
  ⟨chiHat11_4 g D e₄ E₁ E₂ p, chiHat12_4 g D e₄ E₁ E₂ p⟩

/-- Null tidal curvature matrix `α_{AB}(p) = g(R(e₄, E_A) e₄, E_B)(p)`. -/
def alphaTidal4 (g : LorentzianMetric I₄ M)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _))
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn Vec4 ∞ D.toFun U)
    (ht : D.torsion = 0)
    (e₄ E₁ E₂ : PseudoRiemannianMetric.TangentField I₄ M) (A B : Fin 2) (p : M) : ℝ :=
  g.form p (curvatureTensor D hs ht p (e₄ p) (screenField4 E₁ E₂ A p) (e₄ p))
    (screenField4 E₁ E₂ B p)

/-- Complex trace-free tidal curvature scalar
`Ψ_α^{tf}(p) = (1/2)(α₁₁ - α₂₂) + i · (1/2)(α₁₂ + α₂₁)`. -/
def psiAlphaTf4 (g : LorentzianMetric I₄ M)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _))
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn Vec4 ∞ D.toFun U)
    (ht : D.torsion = 0)
    (e₄ E₁ E₂ : PseudoRiemannianMetric.TangentField I₄ M) (p : M) : ℂ :=
  ⟨(1 / 2 : ℝ) * (alphaTidal4 g D hs ht e₄ E₁ E₂ 0 0 p - alphaTidal4 g D hs ht e₄ E₁ E₂ 1 1 p),
   (1 / 2 : ℝ) * (alphaTidal4 g D hs ht e₄ E₁ E₂ 0 1 p + alphaTidal4 g D hs ht e₄ E₁ E₂ 1 0 p)⟩

end TruthMines.Core.Geometry.Lorentzian.NullOptics
