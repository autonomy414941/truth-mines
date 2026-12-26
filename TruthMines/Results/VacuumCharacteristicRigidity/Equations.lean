module
public import TruthMines.Results.VacuumCharacteristicRigidity.Statement
public import TruthMines.Results.VacuumCharacteristicRigidity.Commutator

/-! # Scalar consequences of the vacuum equations used for the estimates -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Filter
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Results.VacuumSimilarityRigidity
namespace TruthMines.Results.VacuumCharacteristicRigidity
local notation "I₄" => 𝓘(ℝ, V)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold I₄ ∞ M]
local notation "Fld" => PseudoRiemannianMetric.TangentField I₄ M
local notation "Conn" => CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _)

/-- Pointwise data for use inside the proof. The two families are
coupled by the same contraction C of the two shears. We will cancel
this term exactly, before making any estimate on its size. -/
structure Equations (A : Marking M) (ε : ℝ) (p : M) where
  C : ℝ
  W : ℝ
  Q : ℝ
  Z : ℝ
  B : ℝ
  P : ℝ
  norm : 0 ≤ A.X p
  normH : 0 ≤ A.Y p
  trace : A.a p ^ 2 ≤ 2*A.X p
  product : C ^ 2 ≤ A.X p * A.Y p
  bW : A.z p * |W| ≤ 16*ε
  bQ : A.z p * |Q| ≤ 16*ε
  bZ : A.z p * |Z| ≤ 16*ε
  bB : (A.z p * B)^2 ≤ (32*ε)^2 * A.Y p
  bP : (A.z p * P)^2 ≤ (64*ε)^2 * A.X p
  f : Rate (A.out p) A.f (A.a p)
  a : Rate (A.out p) A.a (-A.X p)
  l : Rate (A.out p) A.l (-A.a p * A.l p + W)
  shift : Rate (A.out p) (fun y => A.e y - A.l y) Q
  shear : Rate (A.out p) A.Y (-A.a p * A.Y p - A.l p * C + B)
  lapse : Rate (A.out p) A.κ (A.a p * A.l p / 2 - C + Z)
  slope : Rate (A.out p) A.F (A.κ p)
  f_in : Rate (A.inc p) A.f (A.e p)
  x_in : Rate (A.inc p) A.X (-(2+2*A.κ p+A.l p)*A.X p -
    A.l p * A.a p^2 / 2 - A.a p * C + P)
  z_in : Rate (A.inc p) A.z ((A.z p^4 - A.F p) / (4*A.z p^3))

structure Coverage (A : Marking M) (S : Set M) (d : ℝ) : Prop extends Longitudinal A S d where
  outgoing : ∀ p ∈ S, ∃ γ : ℝ → M, Generator A S d γ ∧ p ∈ γ '' Ico 0 1

/-- Scalar hypotheses in the proof after evaluating the equations. -/
structure Band (A : Marking M) (S : Set M) (d ε : ℝ) : Prop where
  width : 0 < d
  small : d ≤ ε
  size : 10^8 * ε ≤ 1
  scales : ∀ p ∈ S, 0 < A.z p ∧ A.z p ≤ d
  cut : ∀ p ∈ S, A.z p = d → CutData A d ε p
  flow : Coverage A S d
  laws : ∀ p ∈ S, Nonempty (Equations A ε p)

end TruthMines.Results.VacuumCharacteristicRigidity
