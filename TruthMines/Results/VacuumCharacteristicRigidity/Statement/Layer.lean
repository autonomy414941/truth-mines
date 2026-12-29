module
public import TruthMines.Results.VacuumCharacteristicRigidity.Statement.Screen

/-! # Small angular charts transported by an affine null field -/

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


/-- A local system of angular coordinates (s,n) transported with U.
The two coordinate vectors in the scaled screen are b E₂ and k E₂ + m E₃.
The parameter t runs in the direction U and q decreases at unit speed. -/
structure Grid (M : Type*) where
  point : ℝ → ℝ → ℝ → M
  spin : Spin (M → ℝ)
  b : ℝ → ℝ → ℝ → ℝ
  k : ℝ → ℝ → ℝ → ℝ
  m : ℝ → ℝ → ℝ → ℝ

namespace Grid
variable (P : Grid M)

def val (t s n : ℝ) : Spin ℝ := P.spin.map (fun f => f (P.point t s n))
def turn (t s : ℝ) : ℝ := P.spin.w₀ (P.point t s 0)

/-- The kinematics of the three commuting coordinate fields. The equations
for b, k, m and the time rotation just spell out [U,∂s] = [U,∂n] = 0
in the connection table. No estimate of a null derivative is imposed. -/
structure Adapted (g : LorentzianMetric I₄ M) (D : Conn) (T : Fld)
    (A : Marking M) (ε t s n : ℝ) (B : Frame g D A.r (P.point t s n)) : Prop where
  cal : Calibrated g D T A ε (P.point t s n) B
  coeff : B.c = P.spin
  time : Moves (fun u => P.point u s n) t (A.out (P.point t s n))
  first : Moves (fun x => P.point t x n) s (P.b t s n • B.E 2 (P.point t s n))
  second : Moves (P.point t s) n
    (P.k t s n • B.E 2 (P.point t s n) + P.m t s n • B.E 3 (P.point t s n))
  rotation : (P.val t s n).w₀ = (P.val t s n).y
  rate_b : HasDerivAt (fun u => P.b u s n)
    (P.b t s n * ((P.val t s n).a/2 + (P.val t s n).x)) t
  rate_k : HasDerivAt (fun u => P.k u s n)
    (P.k t s n * ((P.val t s n).a/2 + (P.val t s n).x) +
      2 * P.m t s n * (P.val t s n).y) t
  rate_m : HasDerivAt (fun u => P.m u s n)
    (P.m t s n * ((P.val t s n).a/2 - (P.val t s n).x)) t

/-- First-order Taylor remainder at just one angular separation. -/
def error (f : ℝ → ℝ) (x h : ℝ) : ℝ :=
  |f (x+h) - f x - h * deriv f x|

/-- The first equality is the E₂ component of [∂s,∂n] = 0.
The last two tests specify angular regularity of the coframe. For
uniformly C² angular metrics both errors are O(z⁴). -/
structure Bend (ε z t s : ℝ) : Prop where
  identity : deriv (fun x => P.k t x 0) s - deriv (P.b t s) 0 =
    P.b t s 0 * P.m t s 0 * (P.val t s 0).w₂
  rotation : z * (P.val t s 0).w₂^2 ≤ ε
  first : error (fun x => P.k t x 0) s (z^2) ≤ ε*z^3
  second : error (P.b t s) 0 (z^2) ≤ ε*z^3

/-- An angular rectangle on each cut of a short affine tube. The
orientation at its terminal corner makes E₃ point along torsion.
Only angular Taylor remainders of F are bounded. Both angular
derivatives of F at this point are estimated in the proof. -/
structure Box (g : LorentzianMetric I₄ M) (D : Conn) (T : Fld)
    (A : Marking M) (S : Set M) (ε z Z : ℝ) (p : M) : Prop where
  corner : P.point (Z^4-z^4) 0 0 = p
  orthogonal : P.k (Z^4-z^4) 0 0 = 0
  aligned : P.spin.p p = 0 ∧ 0 ≤ P.spin.q p
  grid : ∀ t ∈ Icc 0 (Z^4-z^4), ∀ s ∈ Icc 0 (2*z^2), ∀ n ∈ Icc 0 (z^2),
    P.point t s n ∈ S ∧ A.z (P.point t s n)^4 = Z^4-t ∧
    P.b t s n ∈ Icc (1/2) 2 ∧ P.m t s n ∈ Icc (1/2) 2 ∧ |P.k t s n| ≤ 2 ∧
    ∃ B, P.Adapted g D T A ε t s n B
  bend : ∀ t ∈ Icc 0 (Z^4-z^4), ∀ s ∈ Icc 0 (z^2), P.Bend ε z t s
  regular : ContinuousOn (fun x : ℝ × ℝ => deriv (P.turn x.2) x.1)
    (Icc 0 (z^2) ×ˢ Icc 0 (Z^4-z^4))
  first : error (fun s => A.F (P.point (Z^4-z^4) s 0)) 0 (z^2) ≤ ε/16*z^2
  second : error (fun n => A.F (P.point (Z^4-z^4) 0 n)) 0 (z^2) ≤ ε/16*z^2

end Grid

/-- A collar of positive width d⁴. No size bound on the null second
fundamental forms, κ or F itself is imposed away from the cut.
Weighted angular tests and local angular boxes are required throughout. -/
structure Layer (g : LorentzianMetric I₄ M) (D : Conn) (T : Fld)
    (A : Marking M) (S : Set M) (d ε : ℝ) : Prop where
  width : 0 < d
  small : d ≤ ε
  size : 10^8 * ε ≤ 1
  scales : ∀ p ∈ S, 0 < A.r p ∧ 0 < A.z p ∧ A.z p ≤ d
  rays : ∀ p ∈ S, ∃ γ : ℝ → M, Generator A S d γ ∧ p ∈ γ '' Ico 0 1
  boxes : ∀ p ∈ S, ∃ P : Grid M, P.Box g D T A S ε (A.z p) (min (2*A.z p) d) p
  cut : ∀ p ∈ S, A.z p = d → CutData A d ε p ∧
    ∃ B : Frame g D A.r p, Calibrated g D T A ε p B ∧ B.val.torsionSq ≤ ε^2
  flow : Longitudinal A S d
  z_diff : ∀ p ∈ S, MDifferentiableAt I₄ 𝓘(ℝ,ℝ) A.z p
  fourth : ∀ p ∈ S, ∀ᶠ y in 𝓝 p, A.r y * A.z y ^ 4 = -A.w y

end TruthMines.Results.VacuumCharacteristicRigidity
