module

public import TruthMines.QuinticMass.Frame

/-!
# The four mixed and two pure frame periods are the only possible nonzero ones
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


def minor (B : Basis (Fin 4) ℂ V) (w : Cov V) (i j k l : Fin 8) : ℝ :=
  val4 w (frame B i) (frame B j) (frame B k) (frame B l)

namespace Blocks.Adapted
variable {s : Blocks V} {θ : V → V → ℝ} {L : Submodule ℤ V} [DiscreteTopology L]
  [IsZLattice ℝ L] {w : Cov V} {B : Basis (Fin 4) ℂ V}
  (f : s.Adapted θ B) (h : s.Data L θ w) {i j k l : Fin 8}

include h f

omit [DiscreteTopology L] [IsZLattice ℝ L] in
theorem middle_three (hi : i.val < 4) (hl : 4 ≤ l.val) (e : Axis j k) :
    minor B w i j k l = 0 := by
  unfold minor
  rw [val4_last w (frame B i) (frame B j) (frame B l) (frame B k),
    val4_cross w (frame B i) (frame B l) (frame B j) (frame B k),neg_neg]
  exact f.three h.fixed e hi hl

theorem two_two (hij : i < j) (hkl : k < l) (hj : j.val < 4) (hk : 4 ≤ k.val) :
    minor B w i j k l = f.unitAreas.coeff w *
      (if Axis i j then 1 else 0) * (if Axis k l then 1 else 0) := by
  have e := h.factor f.unitAreas (frame B i) (frame B j) (frame B k) (frame B l)
  rw [f.low i (by omega),f.low j hj,f.high k hk,f.high l (by omega),
    f.matrix i j hij,f.matrix k l hkl] at e
  exact e

theorem support (hij : i < j) (hjk : j < k) (hkl : k < l)
    (no : ¬(Axis i j ∧ Axis k l)) :
    minor B w i j k l = 0 := by
  have hi : i.val < 4 := by
    unfold Axis at no
    omega
  have hl : 4 ≤ l.val := by
    unfold Axis at no
    omega
  by_cases hj : j.val < 4
  · by_cases hk : 4 ≤ k.val
    · rw [f.two_two h hij hkl hj hk]
      by_cases e : Axis i j
      · rw [ite_eq_right (fun e' => no ⟨e,e'⟩),mul_zero]
      · rw [ite_eq_right e,mul_zero,zero_mul]
    · have e : Axis i j ∨ Axis j k := by unfold Axis; omega
      rcases e with e|e
      · unfold minor
        rw [val4_pairs w (frame B k) (frame B l)]
        exact f.three h.fixed e (by omega) hl
      · exact f.middle_three h hi hl e
  · have e : Axis j k ∨ Axis k l := by unfold Axis; omega
    rcases e with e|e
    · exact f.middle_three h hi hl e
    · exact f.three h.fixed e hi (by omega)

theorem equal_mixed (hij : i < j) (hkl : k < l) (hj : j.val < 4) (hk : 4 ≤ k.val)
    (e : Axis i j) (g : Axis k l) : minor B w i j k l = f.unitAreas.coeff w := by
  rw [f.two_two h hij hkl hj hk,ite_eq_left e,ite_eq_left g,mul_one,mul_one]

end Blocks.Adapted

end

end TruthMines.QuinticMass
