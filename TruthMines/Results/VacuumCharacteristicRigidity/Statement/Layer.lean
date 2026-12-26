module
public import TruthMines.Results.VacuumCharacteristicRigidity.Statement.Frame

/-! # Geometry of a layer between one interior cut and the incoming side -/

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

/-- Velocity in a genuine manifold. -/
def Moves (γ : ℝ → M) (t : ℝ) (v : TangentSpace I₄ (γ t)) : Prop :=
  HasMFDerivAt 𝓘(ℝ,ℝ) I₄ γ t ((ContinuousLinearMap.id ℝ ℝ).smulRight v)

/-- The scaled affine fields and global scalars, identified locally below.
Here r = -u, z⁴ = -w/r, and the two scaled null directions are rR and rL.
The area density is normalized to 1 at the incoming end of each R ray.
We write f for its logarithm and e for the derivative of f along rL. -/
structure Marking (M : Type*) [TopologicalSpace M] [ChartedSpace V M] where
  u : M → ℝ
  w : M → ℝ
  z : M → ℝ
  F : M → ℝ
  R : PseudoRiemannianMetric.TangentField I₄ M
  L : PseudoRiemannianMetric.TangentField I₄ M
  f : M → ℝ
  e : M → ℝ
  a : M → ℝ
  l : M → ℝ
  X : M → ℝ
  Y : M → ℝ
  κ : M → ℝ

namespace Marking

variable (A : Marking M)

def r (x : M) : ℝ := -A.u x

def out : Fld := fun x => A.r x • A.R x
def inc : Fld := fun x => A.r x • A.L x

/-- The vector along the cylinder z = constant, in logarithmic time. -/
def cyl : Fld := fun x => A.inc x + (A.z x ^ 4 - A.F x) • A.out x

end Marking

/-- The angular smallness required inside the layer. Bounds on intrinsic
Gaussian curvature, angular derivatives of the torsion and the indicated
angular derivative of relative area allow a z⁻¹ loss. The torsion itself may
also grow. The angular derivative of F enters later, on ParallelRay. -/
def Angular (s : Spin ℝ) (d : Fin 4 → Spin ℝ) (z ε v₁ v₂ : ℝ) : Prop :=
  z*s.torsionSq ≤ ε ∧
  z*|s.gauss d| ≤ ε ∧
  z*|s.t₁₁ d| ≤ ε ∧ z*|s.t₁₂ d| ≤ ε ∧ z*|s.t₂₁ d| ≤ ε ∧ z*|s.t₂₂ d| ≤ ε ∧
  z*|s.p*v₁+s.q*v₂| ≤ ε

/-- Data at the single cut.
The incoming shear is small there. The outgoing shear can be large. -/
def CutData (A : Marking M) (d ε : ℝ) (p : M) : Prop :=
  d^2 * A.X p ≤ ε^2 ∧ |A.l p+2| ≤ ε ∧ A.Y p ≤ ε^2 ∧ |A.κ p| ≤ ε ∧ |A.F p| ≤ d^4

/-- These germs fix a single geometric meaning for the global optical
scalars, without tying the rotating screen bases to one another. No
curvature identity or optical evolution equation is an input. -/
structure Calibrated (g : LorentzianMetric I₄ M) (D : Conn) (T : Fld)
    (A : Marking M) (ε : ℝ) (p : M) (B : Frame g D A.r p) : Prop where
  out : B.E 0 =ᶠ[𝓝 p] A.out
  inc : B.E 1 =ᶠ[𝓝 p] A.inc
  observer : ∀ᶠ x in 𝓝 p, A.r x • T x = (1/2 : ℝ) • (B.E 0 x + B.E 1 x)
  f_smooth : ∀ᶠ x in 𝓝 p, ContMDiffAt I₄ 𝓘(ℝ,ℝ) ∞ A.f x
  e_diff : MDifferentiableAt I₄ 𝓘(ℝ,ℝ) A.e p
  area : ∀ᶠ x in 𝓝 p, mvfderiv I₄ A.f x (B.E 0 x) = A.a x
  area_inc : ∀ᶠ x in 𝓝 p, mvfderiv I₄ A.f x (B.E 1 x) = A.e x
  tr_out : A.a =ᶠ[𝓝 p] B.c.a
  tr_inc : A.l =ᶠ[𝓝 p] B.c.l
  optic : A.X =ᶠ[𝓝 p] fun x => (B.c.map (fun f => f x)).square
  shear : A.Y =ᶠ[𝓝 p] fun x => (B.c.map (fun f => f x)).shear
  inaffinity : A.κ =ᶠ[𝓝 p] B.c.κ
  F_diff : MDifferentiableAt I₄ 𝓘(ℝ,ℝ) A.F p
  F_rate : B.rate 0 A.F = A.κ p
  F₁ : B.rate 2 A.F = B.val.f
  F₂ : B.rate 3 A.F = B.val.g
  screen : Angular B.val B.jet (A.z p) ε (B.rate 2 A.f) (B.rate 3 A.f)

/-- A full affine generator, parameterized by z=d(1-t) for 0≤t<1.
All end conditions are per generator. There is no rate or uniformity
in the approach to the face. A smooth face at each regular scale gives
these normalizations with f the relative log area. -/
structure Generator (A : Marking M) (S : Set M) (d : ℝ) (γ : ℝ → M) : Prop where
  stays : MapsTo γ (Ico 0 1) S
  location : ∀ t ∈ Ico (0:ℝ) 1, A.z (γ t) = d*(1-t)
  moves : ∀ t ∈ Ico (0:ℝ) 1, Moves γ t ((4*d*(A.z (γ t))^3) • A.out (γ t))
  area : Tendsto (A.f ∘ γ) (𝓝[<] 1) (𝓝 0)
  longitudinal : Tendsto (A.e ∘ γ) (𝓝[<] 1) (𝓝 0)
  scaled_expansion : Tendsto (fun t => A.z (γ t)^4*A.a (γ t)) (𝓝[<] 1) (𝓝 0)
  aligned : Tendsto (A.F ∘ γ) (𝓝[<] 1) (𝓝 0)

/-- A single outgoing generator with a parallel screen on neighboring rays.
The frame can be chosen separately for every generator. The angular
rotation coefficients are tested only on the chosen ray. This is a
first-angular-derivative condition. No radial rate of change of the
angular connection has been prescribed. -/
structure ParallelRay (g : LorentzianMetric I₄ M) (D : Conn) (T : Fld)
    (A : Marking M) (ε : ℝ) (γ : ℝ → M) (c : Spin (M → ℝ)) : Prop where
  initial : c.p (γ 0)^2 + c.q (γ 0)^2 ≤ ε^2
  gradient : ∀ t ∈ Ico (0:ℝ) 1, c.f (γ t)^2 + c.g (γ t)^2 ≤ ε^2
  frame : ∀ t ∈ Ico (0:ℝ) 1, ∃ B : Frame g D A.r (γ t),
    Calibrated g D T A ε (γ t) B ∧ B.c = c ∧
    (∀ᶠ x in 𝓝 (γ t), c.w₀ x = 0) ∧ |c.w₂ (γ t)| ≤ ε ∧ |c.w₃ (γ t)| ≤ ε

/-- Coverage in the whole layer 0 < z ≤ d. For the two longitudinal
flows we only ask for segments, up to any prescribed logarithmic time
or to the cut if met first by rL. No escape speed is assumed. -/
structure Longitudinal (A : Marking M) (S : Set M) (d : ℝ) : Prop where
  cylinder : ∀ p ∈ S, A.z p = d → ∀ b : ℝ, 0 < b →
    ∃ γ : ℝ → M, γ 0 = p ∧ ∀ t ∈ Icc 0 b,
      γ t ∈ S ∧ A.z (γ t) = d ∧ Moves γ t (A.cyl (γ t))
  incoming : ∀ p ∈ S, ∀ b : ℝ, 0 < b →
    ∃ (s : ℝ) (γ : ℝ → M), 0 ≤ s ∧ γ 0 = p ∧
      (∀ t ∈ Icc 0 s, γ t ∈ S ∧ Moves γ t (A.inc (γ t))) ∧
      (A.z (γ s) = d ∨ b ≤ s)

/-- A collar of positive width d⁴. Only at the cut z = d do we assume
bounds on the two optical matrices, κ or F. -/
structure Layer (g : LorentzianMetric I₄ M) (D : Conn) (T : Fld)
    (A : Marking M) (S : Set M) (d ε : ℝ) : Prop where
  width : 0 < d
  small : d ≤ ε
  size : 10^8 * ε ≤ 1
  scales : ∀ p ∈ S, 0 < A.r p ∧ 0 < A.z p ∧ A.z p ≤ d
  rays : ∀ p ∈ S, ∃ (γ : ℝ → M) (c : Spin (M → ℝ)), Generator A S d γ ∧
    ParallelRay g D T A ε γ c ∧ p ∈ γ '' Ico 0 1
  cut : ∀ p ∈ S, A.z p = d → CutData A d ε p
  flow : Longitudinal A S d
  z_diff : ∀ p ∈ S, MDifferentiableAt I₄ 𝓘(ℝ,ℝ) A.z p
  fourth : ∀ p ∈ S, ∀ᶠ y in 𝓝 p, A.r y * A.z y ^ 4 = -A.w y

end TruthMines.Results.VacuumCharacteristicRigidity
