import TruthMines.ReciprocalIsotropy.Angular
import TruthMines.ReciprocalIsotropy.Sharpness
import TruthMines.Frontier

/-!
# Best constant in two-sided weighted strong polarization

The threshold is one for unit normals with positive weights of total
mass one. Measure the departures on its two sides at critical directions
of the weighted logarithmic product. What is the largest universal
multiple of the planar energy defect guaranteed by their product?
-/

open scoped RealInnerProductSpace

noncomputable section

namespace TruthMines.ReciprocalIsotropy

def Admissible (c : ℝ) : Prop :=
  ∀ (ι E : Type) [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A : Arrangement ι E), ∃ x y : E, A.Critical x ∧ A.Critical y ∧
      A.potential x ≤ 1 ∧ 1 ≤ A.potential y ∧
      c * A.imbalance ≤ (1 - A.potential x) * (A.potential y - 1)

/-- The optimal product bound for the positive and negative departures
from the strong polarization threshold at logarithmic critical points. -/
@[open_question, search_keys "weighted strong polarization" "sharp stability"
  "hyperplane arrangements" "fourth moments"]
def SharpCriticalPolarization : Prop := IsGreatest {c : ℝ | Admissible c} 4

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private def examplePair : Arrangement Bool Plane where
  v := fun i => if i then !₂[1, 0] else !₂[3/5, 4/5]
  unit := by
    intro i
    cases i <;> norm_num [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  distinct := by
    intro i j h r he
    have h₀ := congrArg (fun z : Plane => z 0) he
    have h₁ := congrArg (fun z : Plane => z 1) he
    cases i <;> cases j
    · exact h rfl
    · norm_num at h₁
    · norm_num at h₀ h₁
      linarith
    · exact h rfl
  w := fun _ => 1/2
  pos := fun _ => by norm_num
  mass := by norm_num

theorem sharpCriticalPolarization_proved : SharpCriticalPolarization := by
  constructor
  · intro ι E _ _ _ _ _ A
    exact A.strong_polarization
  · intro c hc
    obtain ⟨x, y, hx, hy, hx', hy', he⟩ := hc Bool Plane examplePair
    have hg : ⟪examplePair.v true, examplePair.v false⟫ ≠ 0 := by
      norm_num [examplePair, PiLp.inner_apply, Fin.sum_univ_two]
    obtain ⟨hpos, heq⟩ := examplePair.sharp_two hg hx hy hx' hy'
    exact le_of_mul_le_mul_right (he.trans_eq heq) hpos

end TruthMines.ReciprocalIsotropy
