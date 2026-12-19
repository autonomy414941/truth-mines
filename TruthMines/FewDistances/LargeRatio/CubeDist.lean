import Mathlib.Tactic
namespace TruthMines.FewDistances.LargeRatio
namespace SWCubeDist

def binaryPoint {n : ℕ} (b : Fin n → Bool) (i : Fin n) : ℝ := if b i then 1 else 0

/-- No point has the same sup distance >1/2 to all binary vertices. -/
theorem no_equal_far_point_to_cube
    {n : ℕ} (x : Fin n → ℝ) (R : ℝ) (hR : 1/2<R)
    (le : ∀ (b : Fin n → Bool) i, |x i-binaryPoint b i|≤R)
    (eq : ∀ b : Fin n → Bool, ∃ i, |x i-binaryPoint b i|=R) : False := by
  classical
  let b (i : Fin n) : Bool := decide (1/2 < x i)
  have z0 (i) := le (fun _ => false) i
  have z1 (i) := le (fun _ => true) i
  have V (i : Fin n) : |x i-binaryPoint b i|<R := by
    have L := abs_le.mp (by simpa [binaryPoint] using z0 i)
    have H := abs_le.mp (by simpa [binaryPoint] using z1 i)
    by_cases B : 1/2 < x i
    · have bt : b i=true := decide_eq_true B
      rw [binaryPoint,if_pos bt]
      exact abs_lt.mpr ⟨by linarith,by linarith [L.2]⟩
    · have bf : b i≠true := fun H => B (of_decide_eq_true H)
      rw [binaryPoint,if_neg bf,sub_zero]
      exact abs_lt.mpr ⟨by linarith [H.1],by linarith [not_lt.mp B]⟩
  obtain ⟨i,I⟩ := eq b
  linarith [V i]

/-- A point strictly less than one from a cube vertex, and at sup distance
one from every neighboring vertex, is that vertex. -/
theorem near_cube_vertex_singleton
    {n : ℕ} (x : Fin n → ℝ) (b : Fin n → Bool)
    (close : ∀ i, |x i-binaryPoint b i|<1)
    (eq : ∀ i : Fin n,∃ j, |x j-binaryPoint (Function.update b i (!b i)) j|=1) :
    ∀ i,x i=binaryPoint b i := by
  classical
  intro i
  obtain ⟨j,Q⟩ := eq i
  have J : j=i := by
    by_contra N
    rw [binaryPoint,Function.update_of_ne N,←binaryPoint] at Q
    linarith [close j]
  subst j
  rw [binaryPoint,Function.update_self] at Q
  have H := close i
  cases E : b i
  · simp [E] at Q
    simp [binaryPoint,E] at H ⊢
    rcases (abs_eq (show (0:ℝ)≤1 by norm_num)).mp Q with Z|Z
    · linarith [le_abs_self (x i)]
    · linarith
  · simp [E] at Q
    simp [binaryPoint,E] at H ⊢
    rcases (abs_eq (show (0:ℝ)≤1 by norm_num)).mp Q with Z|Z
    · exact Z
    · linarith [neg_le_abs (x i-1)]

#print axioms no_equal_far_point_to_cube
#print axioms near_cube_vertex_singleton
end SWCubeDist
end TruthMines.FewDistances.LargeRatio
