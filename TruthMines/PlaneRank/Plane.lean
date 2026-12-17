import Mathlib.Combinatorics.Configuration

/-! # Incidence and complementary incidence in a finite projective plane -/

open Configuration Configuration.ProjectivePlane Matrix Finset
open scoped Classical

noncomputable section

namespace TruthMines.PlaneRank

variable (K P L : Type*) [Field K] [Membership P L]

/-- The point-by-line incidence matrix over the given field. -/
def incidence : Matrix P L K := .of fun x l => if x ∈ l then 1 else 0

/-- Complementary incidence removes the constant direction. -/
def outside : Matrix P L K := .of fun x l => if x ∈ l then 0 else 1

variable {P L}

theorem outside_eq (x : P) (l : L) :
    outside K P L x l = 1 - incidence K P L x l := by
  by_cases h : x ∈ l <;> simp [outside, incidence, h]

variable [Fintype P] [Fintype L] [ProjectivePlane P L]

theorem pencil_sum (h : (order P L : K) = 0) (x : P) :
    ∑ l, incidence K P L x l = 1 := by
  have he : (univ.filter fun l : L => x ∈ l).card = order P L + 1 := by
    rw [← lineCount_eq L x, lineCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp [incidence, he, h]

theorem line_sum (h : (order P L : K) = 0) (l : L) :
    ∑ x, incidence K P L x l = 1 :=
  pencil_sum K (P := Dual L) (L := Dual P) (by rwa [ProjectivePlane.Dual.order]) l

theorem point_sum (h : (order P L : K) = 0) :
    (Fintype.card P : K) = 1 := by
  rw [card_points P L]
  simp [h]

theorem outside_rank_lt (h : (order P L : K) = 0) :
    (outside K P L).rank < (incidence K P L).rank := by
  let A := incidence K P L
  let E := outside K P L
  let J : Matrix L L K := .of fun _ _ => 1
  have he : E = A * (J - 1) := by
    rw [Matrix.mul_sub, Matrix.mul_one]
    ext x l
    simp [J, E, A, outside_eq, mul_apply, pencil_sum K h]
  apply Submodule.finrank_lt_finrank_of_lt
  change LinearMap.range E.mulVecLin < LinearMap.range A.mulVecLin
  refine lt_of_le_of_ne ?_ ?_
  · rw [he, Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  intro heq
  have ha : (fun _ : P => (1 : K)) ∈ LinearMap.range A.mulVecLin := by
    refine ⟨fun _ => 1, ?_⟩
    ext x
    simp [A, mulVec, dotProduct, pencil_sum K h]
  obtain ⟨v, hv⟩ := heq.symm ▸ ha
  have hz : ∑ x, E.mulVecLin v x = 0 := by
    simp only [mulVecLin_apply, mulVec, dotProduct]
    rw [sum_comm]
    simp [E, outside_eq, ← sum_mul, sum_sub_distrib, line_sum K h, point_sum K h]
  rw [hv] at hz
  simp [point_sum K h] at hz

end TruthMines.PlaneRank
