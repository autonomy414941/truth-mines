module

public import TruthMines.Results.UnitLengths.Peaks
public import Mathlib.LinearAlgebra.Matrix.SemiringInverse

/-!
# Transport along rational orthogonal intertwiners
-/

@[expose] public noncomputable section

namespace TruthMines.Results.UnitLengths
open MulAction Matrix

/-- An isometry preserving the constant direction and compatible with the group. -/
structure Transport (G X Y : Type*) [Group G] [MulAction G X] [MulAction G Y]
    [Fintype X] [Fintype Y] where
  map : (Y → ℚ) → (X → ℚ)
  mass : ∀ u, ∑ x, map u x = ∑ y, u y
  dot : ∀ u v, map u ⬝ᵥ map v = u ⬝ᵥ v
  move : ∀ g : G, ∀ u, map (fun y => u (g • y)) = fun x => map u (g • x)

variable {G X Y : Type*} [Group G] [MulAction G X] [MulAction G Y]
    [Fintype X] [Fintype Y]

/-- Row orthogonality suffices when the two sets have the same size. -/
def ofRows [DecidableEq X] (h : Fintype.card X = Fintype.card Y)
    (B : Matrix X Y ℚ) (hm : ∀ i, ∑ j, B i j = 1)
    (ho : ∀ i k, B i ⬝ᵥ B k = if i = k then 1 else 0)
    (hi : ∀ g : G, ∀ i j, B (g • i) (g • j) = B i j) :
    Transport G X Y := by
  classical
  have hb : B * Bᵀ = 1 := by
    ext i k
    rw [Matrix.one_apply]
    exact ho i k
  have hb' : Bᵀ * B = 1 := (Matrix.mul_eq_one_comm_of_card_eq X Y ℚ h).mp hb
  have hd (u v : Y → ℚ) : (B *ᵥ u) ⬝ᵥ (B *ᵥ v) = u ⬝ᵥ v := by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec,hb',one_mulVec]
  refine ⟨B.mulVec, ?_, hd, ?_⟩
  · intro u
    have hc : B *ᵥ (fun _ => 1) = fun _ => 1 := by
      ext i
      simpa only [mulVec, dotProduct, mul_one] using hm i
    simpa only [hc,dotProduct,mul_one] using hd u (fun _ => 1)
  · intro g u
    ext i
    change (∑ j, B i j * u (g • j)) = ∑ j, B (g • i) j * u j
    exact Fintype.sum_equiv (toPerm g) _ _ (fun j => by simp [hi])

end TruthMines.Results.UnitLengths
