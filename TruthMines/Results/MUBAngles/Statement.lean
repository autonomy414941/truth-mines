module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Order.Group.Defs

/-!
# Statement: Irrational geometric phases in complete mutually unbiased bases

States `Claim.marked_ray_irrational_phase` and `Claim.complete_mub_irrational_phase`:
in any dimension `d ≡ 2 (mod 4)` outside the four small square classes
(`d`, `2d`, `3d`, `6d` non-squares), every complete set of `d + 1` complex
mutually unbiased orthonormal bases (and even `d` bases plus one unbiased ray)
forces a normalized three-point Bargmann invariant outside `μ_∞ · ℚ(i)`.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.MUBAngles

open scoped InnerProductSpace

universe u

/-- The usual unbiasedness equations for a family of complex orthonormal bases. -/
def MutuallyUnbiased {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {d : ℕ} {I : Type*} (B : I → OrthonormalBasis (Fin d) ℂ E) : Prop :=
  ∀ i j, i ≠ j → ∀ a b, (d : ℝ) * ‖⟪B i a, B j b⟫_ℂ‖ ^ 2 = 1

/-- The normalized three-point Bargmann invariant. When the three pairwise
transition probabilities are `1 / d`, this is a phase independent of representatives. -/
def phase {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (d : ℕ) (x y z : E) : ℂ :=
  (Real.sqrt d : ℂ) ^ 3 * ⟪x, y⟫_ℂ * ⟪y, z⟫_ℂ * ⟪z, x⟫_ℂ

def OutsideSmallClasses (d : ℕ) : Prop :=
  ¬ IsSquare d ∧ ¬ IsSquare (2 * d) ∧ ¬ IsSquare (3 * d) ∧ ¬ IsSquare (6 * d)

/-- In a dimension divisible by two exactly once and outside the four small square
classes, `d` pairwise mutually unbiased bases and a single ray unbiased to them
all force a normalized Bargmann invariant which is not a rational point on
the circle even after rotation by any root of unity. -/
def Claim.marked_ray_irrational_phase : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ},
    d % 4 = 2 → OutsideSmallClasses d →
    ∀ {B : Fin d → OrthonormalBasis (Fin d) ℂ E}, MutuallyUnbiased B →
    ∀ {x : E}, (∀ i a, (d : ℝ) * ‖⟪x, B i a⟫_ℂ‖ ^ 2 = 1) →
      ∃ (i j a b : Fin d), i ≠ j ∧ ‖phase d x (B i a) (B j b)‖ = 1 ∧
        ∀ w : ℂ, IsOfFinOrder w → ∀ s t : ℚ,
          phase d x (B i a) (B j b) ≠ w * ((s : ℂ) + t * Complex.I)

/-- Every ray of any complete family in these dimensions lies on a triangle
whose phase has no rational rotation representation. Its three rays are in different bases. -/
def Claim.complete_mub_irrational_phase : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ},
    d % 4 = 2 → OutsideSmallClasses d →
    ∀ {B : Fin (d + 1) → OrthonormalBasis (Fin d) ℂ E}, MutuallyUnbiased B →
    ∀ (k : Fin (d + 1)) (c : Fin d),
      ∃ (i j : Fin (d + 1)) (a b : Fin d), i ≠ k ∧ j ≠ k ∧ i ≠ j ∧
        ‖phase d (B k c) (B i a) (B j b)‖ = 1 ∧
        ∀ w : ℂ, IsOfFinOrder w → ∀ s t : ℚ,
          phase d (B k c) (B i a) (B j b) ≠ w * ((s : ℂ) + t * Complex.I)

end TruthMines.Results.MUBAngles
