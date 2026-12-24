module

public import TruthMines.QuinticMass.Norm
public import TruthMines.Core.Geometry.Hodge.ComplexTori.HodgeRiemann

/-!
# A unitary frame adapted to the two real places
-/

@[expose] public section

namespace TruthMines.QuinticMass

noncomputable section

open TruthMines.Core.Geometry.Hodge
open scoped ComplexConjugate
open Module
open TorusLefschetzFrame TorusHodgeRiemann

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
  [IsScalarTower ℝ ℂ V]


/-- Two consecutive real coordinates of the same complex axis. -/
def Axis (i j : Fin 8) : Prop := i.val % 2 = 0 ∧ j.val = i.val + 1

instance (i j : Fin 8) : Decidable (Axis i j) := by unfold Axis; infer_instance

abbrev frame (B : Basis (Fin 4) ℂ V) : Fin 8 → V := realFrame B

namespace Blocks
variable (s : Blocks V) (θ : V → V → ℝ) (B : Basis (Fin 4) ℂ V)

/-- A complex basis diagonalizing the finite action with symplectic
real frame. The first two axes belong to P and the other two to Q. -/
structure Adapted : Prop where
  low : ∀ i : Fin 8, i.val < 4 → s.P (frame B i) = frame B i
  high : ∀ i : Fin 8, 4 ≤ i.val → s.Q (frame B i) = frame B i
  matrix : ∀ i j : Fin 8, i < j → θ (frame B i) (frame B j) = if Axis i j then 1 else 0
  diagonal : ∀ i j : Fin 8, Axis i j → ∃ c r : ℝ, c^2+r^2=1 ∧
    s.T (frame B i) = c • frame B i + r • frame B j ∧
    s.T (frame B j) = (-r) • frame B i + c • frame B j

namespace Adapted

variable {s θ B} (f : s.Adapted θ B)

def unitAreas : s.Units θ where
  x := frame B 0
  y := frame B 1
  z := frame B 4
  t := frame B 5
  left := by
    rw [f.low _ (by decide),f.low _ (by decide),f.matrix _ _ (by decide),ite_eq_left (by decide)]
  right := by
    rw [f.high _ (by decide),f.high _ (by decide),f.matrix _ _ (by decide),ite_eq_left (by decide)]

include f

theorem coeff (w : Cov V) :
    f.unitAreas.coeff w = val4 w (frame B 0) (frame B 1) (frame B 4) (frame B 5) := by
  simp only [Units.coeff,unitAreas,f.low 0 (by decide),f.low 1 (by decide),
    f.high 4 (by decide),f.high 5 (by decide)]

theorem lowRot {i : Fin 8} (hi : i.val < 4) : Rotation s.T s.a (frame B i) := by
  rw [← f.low i hi]
  exact s.rotP _

theorem highRot {i : Fin 8} (hi : 4 ≤ i.val) : Rotation s.T s.b (frame B i) := by
  rw [← f.high i hi]
  exact s.rotQ _

theorem both (w : Cov V) {i j : Fin 8} (h : Axis i j) (x y : V) :
    val4 w x y (s.T (frame B i)) (s.T (frame B j)) =
    val4 w x y (frame B i) (frame B j) := by
  obtain ⟨c,r,e,hi,hj⟩ := f.diagonal i j h
  rw [hi,hj]
  simp only [val4_add₃,val4_add₄,val4_smul₃,val4_smul₄,rep34,
    val4_last w x y (frame B i) (frame B j)]
  linear_combination val4 w x y (frame B i) (frame B j) * e

theorem three {w : Cov V} (hw : Fixed w s.T) {i j k l : Fin 8}
    (h : Axis i j) (hk : k.val < 4) (hl : 4 ≤ l.val) :
    val4 w (frame B k) (frame B l) (frame B i) (frame B j) = 0 := by
  have e : ∀ x y, val4 w (s.T x) (s.T y) (frame B i) (frame B j) =
      val4 w x y (frame B i) (frame B j) := by
    intro x y
    rw [← f.both w h,hw _ _ _ _]
  exact orthogonal (slots w (frame B i) (frame B j)) e (sub_ne_zero.mp s.d_ne)
    (f.lowRot hk) (f.highRot hl)

end Adapted
end Blocks

end

end TruthMines.QuinticMass
