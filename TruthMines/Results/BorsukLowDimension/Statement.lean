module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import TruthMines.Core.Geometry.QuaternionRotation

/-!
# Statements for Four-Dimensional Borsuk Bounds, Four-Contact Strip, and Three-Contact Adaptive Frames

Defines the shared vocabulary entering the eight settled claims and declares:

* `Claim.fourContactHyperplaneStripFiveCover`
* `Claim.minimalCircumballFourContactStripFiveContactReduction`
* `Claim.planeTwoRotInvariantAllAngleAdaptiveSplit`
* `Claim.polarAcuteCapThreeContactAdaptiveSplit`
* `Claim.equilateralThreeContactChebyshevAndUnifiedFiveCover`
* `Claim.equilateralThreeContactConnectedArcAndPinholeObstruction`
* `Claim.equilateralThreeContactTwoContactObstruction`
* `Claim.orthogonalDoubleTriangleEnlargedFiveCover`
-/

@[expose] public section

set_option autoImplicit false

open Set
open TruthMines.Core.Geometry.QuaternionRotation (mk4 mk4_0 mk4_1 mk4_2 mk4_3 norm_sq_eq_four)

noncomputable section

namespace TruthMines.BorsukLowDimension.DoubleTriangleSectors

/-- The two centred unit equilateral triangles in orthogonal coordinate planes. -/
def contact (b : Bool) (i : Fin 3) : EuclideanSpace ℝ (Fin 4) :=
  let a : ℝ := ![Real.sqrt 3 / 3, -Real.sqrt 3 / 6, -Real.sqrt 3 / 6] i
  let c : ℝ := ![0, 1 / 2, -1 / 2] i
  if b then mk4 0 0 a c else mk4 a c 0 0

end TruthMines.BorsukLowDimension.DoubleTriangleSectors

namespace TruthMines.BorsukLowDimension.ThreeContactAdaptiveFrames

open DoubleTriangleSectors (contact)

/-- Scaled frame coordinates `(a, b, c, d)` of `x` in frame `(k, θ)`. -/
def frameCoords (k : Fin 3) (θ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : Fin 4 → ℝ :=
  let α : ℝ := 2 * Real.pi * (k : ℕ) / 3
  ![2 * Real.sqrt 3 * (Real.cos α * x 0 + Real.sin α * x 1),
    2 * (-Real.sin α * x 0 + Real.cos α * x 1),
    2 * Real.sqrt 3 * (Real.cos θ * x 2 + Real.sin θ * x 3),
    2 * (-Real.sin θ * x 2 + Real.cos θ * x 3)]

/-- The five double-triangle scores in frame `(k, θ)`. -/
def score (k : Fin 3) (θ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : Fin 5 → ℝ :=
  let y := frameCoords k θ x
  ![-2 * y 0 + 4 * y 1 + y 2, -2 * y 0 - 4 * y 1 + y 2,
    y 0 - 2 * y 2 + 4 * y 3, y 0 - 2 * y 2 - 4 * y 3,
    2 * y 0 + 2 * y 2 - 3 / 10]

/-- Closed cell `j`: score `j` is maximal. Ties belong to every maximal cell. -/
def cell (k : Fin 3) (θ : ℝ) (j : Fin 5) : Set (EuclideanSpace ℝ (Fin 4)) :=
  {x | ∀ j', score k θ x j' ≤ score k θ x j}

/-- A compact convex body of diameter at most one in `H₃(1/3)`. -/
def Admissible (K : Set (EuclideanSpace ℝ (Fin 4))) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (∀ x ∈ K, ‖x‖ ^ 2 ≤ 1 / 3) ∧
    (∀ i, contact false i ∈ K) ∧ ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ 1

/-- The five closed cells of frame `(k, θ)` meet `K` with a uniform diameter bound below one. -/
def FrameSplits (K : Set (EuclideanSpace ℝ (Fin 4))) (k : Fin 3) (θ : ℝ) : Prop :=
  ∃ d : ℝ, d < 1 ∧ ∀ j, ∀ x ∈ K, ∀ y ∈ K, x ∈ cell k θ j → y ∈ cell k θ j → dist x y ≤ d

/-- The adaptive-frame claim restricted to two distinguished contacts `k₁, k₂`.
False for every pair `(k₁, k₂)` (`TwoContactFrameBlocker`). -/
def TwoContactStatement (k₁ k₂ : Fin 3) : Prop :=
  ∀ K : Set (EuclideanSpace ℝ (Fin 4)), Admissible K → ∃ θ, FrameSplits K k₁ θ ∨ FrameSplits K k₂ θ

end TruthMines.BorsukLowDimension.ThreeContactAdaptiveFrames

namespace TruthMines.BorsukLowDimension.DoubleTriangleFiveCover

open DoubleTriangleSectors (contact)

/-- The certificate uses only the enclosing ball and six slightly enlarged contact balls. -/
def enlargedHull : Set (EuclideanSpace ℝ (Fin 4)) := {x | ‖x‖ ^ 2 ≤ 1 / 3 ∧
  ∀ b i, dist x (contact b i) ^ 2 ≤ 385 / 384}

end TruthMines.BorsukLowDimension.DoubleTriangleFiveCover

namespace TruthMines.BorsukLowDimension.FourContactJungDeficit

/-- `B̄(c, R)` is a closed enclosing ball of `S ⊆ ℝ⁴`. -/
def IsEnclosingBall (S : Set (EuclideanSpace ℝ (Fin 4))) (c : EuclideanSpace ℝ (Fin 4)) (R : ℝ) : Prop :=
  0 ≤ R ∧ ∀ x ∈ S, ‖x - c‖ ≤ R

/-- `B̄(c₀, R)` is a minimal-radius enclosing closed ball (circumball) of `S ⊆ ℝ⁴`. -/
def IsMinimalCircumball (S : Set (EuclideanSpace ℝ (Fin 4))) (c0 : EuclideanSpace ℝ (Fin 4)) (R : ℝ) : Prop :=
  IsEnclosingBall S c0 R ∧ ∀ c r, IsEnclosingBall S c r → R ≤ r

/-- An affinely independent boundary contact simplex of size `m` in `closure S` containing `c₀`
in its strict relative interior. -/
structure IsContactSimplex (S : Set (EuclideanSpace ℝ (Fin 4))) (c0 : EuclideanSpace ℝ (Fin 4)) (R : ℝ) (m : ℕ)
    (p : Fin m → EuclideanSpace ℝ (Fin 4)) (lam : Fin m → ℝ) : Prop where
  mem_closure : ∀ i, p i ∈ closure S
  norm_eq : ∀ i, ‖p i - c0‖ = R
  pairwise_le : ∀ i j, ‖p i - p j‖ ≤ 1
  affine_indep : AffineIndependent ℝ p
  lam_pos : ∀ i, 0 < lam i
  lam_sum : ∑ i, lam i = 1
  barycenter_eq : ∑ i, lam i • p i = c0

/-- A (not necessarily affinely independent) 4-contact configuration around `c₀` of radius `R`
for a unit-diameter set `S ⊆ B̄(c₀, R)`. -/
structure IsFourContactConfig (S : Set (EuclideanSpace ℝ (Fin 4))) (c0 : EuclideanSpace ℝ (Fin 4)) (R : ℝ)
    (p : Fin 4 → EuclideanSpace ℝ (Fin 4)) (lam : Fin 4 → ℝ) : Prop where
  rad_nonneg : 0 ≤ R
  enclosing : ∀ x ∈ S, ‖x - c0‖ ≤ R
  diam_le : ∀ x ∈ S, ∀ y ∈ S, ‖x - y‖ ≤ 1
  norm_eq : ∀ i, ‖p i - c0‖ = R
  pairwise_le : ∀ i j, ‖p i - p j‖ ≤ 1
  contact_dist_le : ∀ i, ∀ x ∈ S, ‖x - p i‖ ≤ 1
  lam_nonneg : ∀ i, 0 ≤ lam i
  lam_sum : ∑ i, lam i = 1
  barycenter_eq : ∑ i, lam i • p i = c0

end TruthMines.BorsukLowDimension.FourContactJungDeficit

namespace TruthMines.BorsukLowDimension.PlaneTwoRotationallyInvariantSplit

def rotSecondPlaneFun (φ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  mk4 (x 0) (x 1) (Real.cos φ * x 2 - Real.sin φ * x 3) (Real.sin φ * x 2 + Real.cos φ * x 3)

/-- Rigid `SO(2)` rotation of the second coordinate plane by `+φ`, fixing the first plane. -/
def rotSecondPlane (φ : ℝ) : EuclideanSpace ℝ (Fin 4) ≃ᵢ EuclideanSpace ℝ (Fin 4) where
  toEquiv :=
    { toFun := rotSecondPlaneFun φ
      invFun := rotSecondPlaneFun (-φ)
      left_inv := fun x => by
        have hsc := Real.sin_sq_add_cos_sq φ
        ext j; fin_cases j <;> simp [rotSecondPlaneFun, Real.cos_neg, Real.sin_neg]
        · linear_combination x 2 * hsc
        · linear_combination x 3 * hsc
      right_inv := fun x => by
        have hsc := Real.sin_sq_add_cos_sq φ
        ext j; fin_cases j <;> simp [rotSecondPlaneFun, Real.cos_neg, Real.sin_neg]
        · linear_combination x 2 * hsc
        · linear_combination x 3 * hsc }
  isometry_toFun := Isometry.of_dist_eq fun x y => by
    have hsc := Real.sin_sq_add_cos_sq φ
    have hsq : dist (rotSecondPlaneFun φ x) (rotSecondPlaneFun φ y) ^ 2 = dist x y ^ 2 := by
      rw [dist_eq_norm_sub, dist_eq_norm_sub, norm_sq_eq_four, norm_sq_eq_four]
      simp only [rotSecondPlaneFun, PiLp.sub_apply, mk4_0, mk4_1, mk4_2, mk4_3]
      linear_combination ((x 2 - y 2) ^ 2 + (x 3 - y 3) ^ 2) * hsc
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hsq

/-- An admissible body (or subset of `ℝ⁴`) invariant under all Plane-2 `SO(2)` rotations. -/
def PlaneTwoRotInvariant (K : Set (EuclideanSpace ℝ (Fin 4))) : Prop :=
  ∀ x ∈ K, ∀ φ : ℝ, rotSecondPlane φ x ∈ K

end TruthMines.BorsukLowDimension.PlaneTwoRotationallyInvariantSplit

namespace TruthMines.BorsukLowDimension.ChebyshevJungStaircase

/-- `(c₂, c₃, ρ)` is a Plane-2 enclosing disk of `K ⊆ ℝ⁴`. -/
def IsPlane2EnclosingDisk (K : Set (EuclideanSpace ℝ (Fin 4))) (c2 c3 rho : ℝ) : Prop :=
  0 ≤ rho ∧ ∀ x ∈ K, (x 2 - c2) ^ 2 + (x 3 - c3) ^ 2 ≤ rho ^ 2

/-- `(c₂, c₃, ρ)` is a minimal-radius (Chebyshev) Plane-2 enclosing disk of `K ⊆ ℝ⁴`. -/
def IsPlane2ChebyshevDisk (K : Set (EuclideanSpace ℝ (Fin 4))) (c2 c3 rho : ℝ) : Prop :=
  IsPlane2EnclosingDisk K c2 c3 rho ∧
    ∀ c2' c3' rho' : ℝ, IsPlane2EnclosingDisk K c2' c3' rho' → rho ≤ rho'

end TruthMines.BorsukLowDimension.ChebyshevJungStaircase

namespace TruthMines.Results.BorsukLowDimension

open _root_.TruthMines.BorsukLowDimension
open ThreeContactAdaptiveFrames (Admissible FrameSplits)
open PlaneTwoRotationallyInvariantSplit (PlaneTwoRotInvariant)
open ChebyshevJungStaircase (IsPlane2ChebyshevDisk)
open FourContactJungDeficit (IsMinimalCircumball IsContactSimplex IsFourContactConfig)

/-- **Five-Part Hyperplane-Slab Cover Across the Four-Contact Strip `R² ∈ [93 / 250, 3 / 8]`**. -/
def Claim.fourContactHyperplaneStripFiveCover : Prop :=
  ∀ (S : Set (EuclideanSpace ℝ (Fin 4))) (c0 : EuclideanSpace ℝ (Fin 4)) (R : ℝ)
    (p : Fin 4 → EuclideanSpace ℝ (Fin 4)) (lam : Fin 4 → ℝ),
    IsFourContactConfig S c0 R p lam →
    ((R ^ 2 = 3 / 8 →
      ∃ parts : Fin 5 → Set (EuclideanSpace ℝ (Fin 4)),
        (S ⊆ ⋃ i, parts i) ∧
        ∀ i, ∀ x ∈ parts i, ∀ y ∈ parts i,
          dist x y ≤ Real.sqrt (985 / 1000) ∧ dist x y ≤ 199 / 200) ∧
     (93 / 250 ≤ R ^ 2 →
      ∃ parts : Fin 5 → Set (EuclideanSpace ℝ (Fin 4)),
        (S ⊆ ⋃ i, parts i) ∧
        ∀ i, ∀ x ∈ parts i, ∀ y ∈ parts i,
          dist x y ≤ Real.sqrt (999 / 1000) ∧ Real.sqrt (999 / 1000) < 1))

/-- **Minimal-Circumball Jung–Gram Contact Stratification and Reduction to Five-Contact Simplices
on `R² ∈ [93 / 250, 3 / 8]`**. -/
def Claim.minimalCircumballFourContactStripFiveContactReduction : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin 4)),
    S.Nonempty →
    (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1) →
    ∃ (c0 : EuclideanSpace ℝ (Fin 4)) (R : ℝ),
      IsMinimalCircumball S c0 R ∧
      R ^ 2 ≤ 2 / 5 ∧
      (∃ (m : ℕ), 1 ≤ m ∧ m ≤ 5 ∧
        ∃ (p : Fin m → EuclideanSpace ℝ (Fin 4)) (lam : Fin m → ℝ),
          IsContactSimplex S c0 R m p lam) ∧
      (93 / 250 ≤ R ^ 2 → R ^ 2 ≤ 3 / 8 →
        (∃ parts : Fin 5 → Set (EuclideanSpace ℝ (Fin 4)),
          (S ⊆ ⋃ i, parts i) ∧
          ∀ i, ∀ x ∈ parts i, ∀ y ∈ parts i,
            dist x y ≤ Real.sqrt (999 / 1000) ∧ Real.sqrt (999 / 1000) < 1) ∨
        (∃ (p : Fin 5 → EuclideanSpace ℝ (Fin 4)) (lam : Fin 5 → ℝ),
          IsContactSimplex S c0 R 5 p lam))

/-- **All-Angle Adaptive-Frame Splitting for Plane-2 `SO(2)`-Invariant Bodies on `H₃(1/3)`**. -/
def Claim.planeTwoRotInvariantAllAngleAdaptiveSplit : Prop :=
  ∀ K : Set (EuclideanSpace ℝ (Fin 4)),
    Admissible K → PlaneTwoRotInvariant K → ∀ θ : ℝ, ∃ k : Fin 3, FrameSplits K k θ

/-- **Polar Acute-Cap Adaptive-Frame Splitting (`ρ ≥ 23 / 40`) on `H₃(1/3)`**. -/
def Claim.polarAcuteCapThreeContactAdaptiveSplit : Prop :=
  ∀ K : Set (EuclideanSpace ℝ (Fin 4)), Admissible K →
    ∀ c2 c3 rho : ℝ, IsPlane2ChebyshevDisk K c2 c3 rho →
      23 / 40 ≤ rho → ∃ k : Fin 3, ∃ θ : ℝ, FrameSplits K k θ

/-- **Plane-2 Chebyshev Pythagorean & Acute Jung Laws and Unified Five-Part Cover on `H₃(1/3)`**. -/
def Claim.equilateralThreeContactChebyshevAndUnifiedFiveCover : Prop :=
  ∀ K : Set (EuclideanSpace ℝ (Fin 4)), Admissible K →
    (∃ c2 c3 rho : ℝ, IsPlane2ChebyshevDisk K c2 c3 rho ∧
      c2 ^ 2 + c3 ^ 2 + rho ^ 2 ≤ 1 / 3 ∧
      (1 / 2 ≤ rho →
        Real.sqrt (c2 ^ 2 + c3 ^ 2) + Real.sqrt (rho ^ 2 - 1 / 4) ≤ 1 / (2 * Real.sqrt 3))) ∧
    (∀ c2 c3 rho : ℝ, IsPlane2ChebyshevDisk K c2 c3 rho →
      (Real.sqrt (c2 ^ 2 + c3 ^ 2) + rho ≤ 89 / 200 ∨
       ((3 / 50 : ℝ) ^ 2 ≤ c2 ^ 2 + c3 ^ 2 ∧ rho ≤ 47 / 100) ∨
       ((11 / 100 : ℝ) ^ 2 ≤ c2 ^ 2 + c3 ^ 2 ∧ rho ≤ 1 / 2) ∨
       (7 / 50 : ℝ) ^ 2 ≤ c2 ^ 2 + c3 ^ 2 ∨
       23 / 40 ≤ rho ∨
       PlaneTwoRotInvariant K) →
      ∃ (parts : Fin 5 → Set (EuclideanSpace ℝ (Fin 4))) (d : ℝ),
        d < 1 ∧ (K ⊆ ⋃ i, parts i) ∧
        ∀ i, ∀ x ∈ parts i, ∀ y ∈ parts i, dist x y ≤ d)

/-- **Connected-Arc `< 8 arctan(1/3)` Bound, Three-Chord Circle Minimality, and Unsplit-Angle
Dichotomy on `H₃(1/3)`**. -/
def Claim.equilateralThreeContactConnectedArcAndPinholeObstruction : Prop :=
  ∀ K : Set (EuclideanSpace ℝ (Fin 4)), Admissible K →
    (∀ (k : Fin 3) (j : Fin 5) {θ₁ θ₂ : ℝ} {p q : EuclideanSpace ℝ (Fin 4)},
      p ∈ K → q ∈ K →
      (∀ θ ∈ Set.Icc θ₁ θ₂,
        p ∈ ThreeContactAdaptiveFrames.cell k θ j ∧ q ∈ ThreeContactAdaptiveFrames.cell k θ j) →
      dist p q = 1 → θ₂ - θ₁ < 8 * Real.arctan (1 / 3)) ∧
    (∀ (k₁ k₂ : Fin 3) (j₁ j₂ : Fin 5) (θ₀ a₁ a₂ b₁ b₂ : ℝ)
      {p₁ q₁ p₂ q₂ : EuclideanSpace ℝ (Fin 4)},
      p₁ ∈ K → q₁ ∈ K → dist p₁ q₁ = 1 →
      (∀ θ ∈ Set.Icc a₁ a₂,
        p₁ ∈ ThreeContactAdaptiveFrames.cell k₁ θ j₁ ∧
        q₁ ∈ ThreeContactAdaptiveFrames.cell k₁ θ j₁) →
      p₂ ∈ K → q₂ ∈ K → dist p₂ q₂ = 1 →
      (∀ θ ∈ Set.Icc b₁ b₂,
        p₂ ∈ ThreeContactAdaptiveFrames.cell k₂ θ j₂ ∧
        q₂ ∈ ThreeContactAdaptiveFrames.cell k₂ θ j₂) →
      ¬ Set.Icc θ₀ (θ₀ + 2 * Real.pi) ⊆ Set.Icc a₁ a₂ ∪ Set.Icc b₁ b₂) ∧
    (∀ {θ : ℝ}, (∀ k : Fin 3, ¬ FrameSplits K k θ) →
      (∃ k₁ k₂ : Fin 3, k₁ ≠ k₂ ∧ ∃ j₁ j₂ : Fin 5, ∃ p₁ ∈ K, ∃ q₁ ∈ K, ∃ p₂ ∈ K, ∃ q₂ ∈ K,
        p₁ ∈ ThreeContactAdaptiveFrames.cell k₁ θ j₁ ∧
        q₁ ∈ ThreeContactAdaptiveFrames.cell k₁ θ j₁ ∧
        dist p₁ q₁ = 1 ∧
        p₂ ∈ ThreeContactAdaptiveFrames.cell k₂ θ j₂ ∧
        q₂ ∈ ThreeContactAdaptiveFrames.cell k₂ θ j₂ ∧
        dist p₂ q₂ = 1 ∧
        ({p₁, q₁} : Set (EuclideanSpace ℝ (Fin 4))) ≠ {p₂, q₂}) ∨
      (∃ p ∈ K, ∃ q ∈ K, dist p q = 1 ∧
        ∃ j : Fin 5, (j = 2 ∨ j = 3) ∧
          (∀ k : Fin 3,
            p ∈ ThreeContactAdaptiveFrames.cell k θ j ∧
            q ∈ ThreeContactAdaptiveFrames.cell k θ j) ∧
          (∀ θ' : ℝ, Real.cos (θ' - θ) ≤ 7 / 8 →
            ¬ (p ∈ ThreeContactAdaptiveFrames.cell 0 θ' j ∧
               q ∈ ThreeContactAdaptiveFrames.cell 0 θ' j))))

/-- **Continuous All-Angle Two-Contact Adaptive-Frame Obstruction on `H₃(1/3)`**. -/
def Claim.equilateralThreeContactTwoContactObstruction : Prop :=
  ∀ k₁ k₂ : Fin 3, ¬ ThreeContactAdaptiveFrames.TwoContactStatement k₁ k₂

/-- **Enlarged Six-Contact Orthogonal Double-Triangle Five-Cover (`dist² ≤ 385/384`)**. -/
def Claim.orthogonalDoubleTriangleEnlargedFiveCover : Prop :=
  ∃ colour : EuclideanSpace ℝ (Fin 4) → Fin 5,
    ∀ x ∈ DoubleTriangleFiveCover.enlargedHull,
      ∀ y ∈ DoubleTriangleFiveCover.enlargedHull,
        colour x = colour y → dist x y ≤ 999 / 1000

end TruthMines.Results.BorsukLowDimension

end
