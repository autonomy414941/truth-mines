import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Tactic
namespace TruthMines.FewDistances.LargeRatio
namespace SWCubeNorm

theorem norm_affine_segment_in_unit_ball
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u v : E) (lo : ‖u-v‖≤1 ∧ ‖u+v‖≤1) (t : ℝ)
    (tlo : -1≤t) (thi : t≤1) : ‖u+t • v‖≤1 := by
  let s := (1+t)/2
  have sp : 0≤s := by dsimp [s]; linarith
  have sq : 0≤1-s := by dsimp [s]; linarith
  have Q : u+t • v=s • (u+v)+(1-s) • (u-v) := by dsimp [s]; module
  rw [Q]
  have H := norm_add_le (s • (u+v)) ((1-s) • (u-v))
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg sp,abs_of_nonneg sq] at H
  linarith [mul_le_mul_of_nonneg_left lo.2 sp,mul_le_mul_of_nonneg_left lo.1 sq]

theorem cube_in_unit_ball_of_corner_differences
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u v w : E)
    (D : ∀ x y z : ℝ,(x = -1 ∨ x=1) → (y = -1 ∨ y=1) → (z = -1 ∨ z=1) →
       ‖x • u+y • v+z • w‖≤1) :
    ∀ x y z : ℝ, |x|≤1 → |y|≤1 → |z|≤1 → ‖x • u+y • v+z • w‖≤1 := by
  have one (x y z : ℝ) (hx : |x|≤1) (hy : y = -1 ∨ y=1) (hz : z = -1 ∨ z=1) :
      ‖x • u+y • v+z • w‖≤1 := by
    have L := D (-1) y z (Or.inl rfl) hy hz
    have R := D 1 y z (Or.inr rfl) hy hz
    have E1 : ‖y • v+z • w-u‖≤1 := by
      convert L using 2 <;> module
    have E2 : ‖y • v+z • w+u‖≤1 := by
      convert R using 2 <;> module
    have H := norm_affine_segment_in_unit_ball (y • v+z • w) u ⟨E1,E2⟩ x
      (abs_le.mp hx).1 (abs_le.mp hx).2
    convert H using 2 <;> abel
  have two (x y z : ℝ) (hx : |x|≤1) (hy : |y|≤1) (hz : z = -1 ∨ z=1) :
      ‖x • u+y • v+z • w‖≤1 := by
    have L := one x (-1) z hx (Or.inl rfl) hz
    have R := one x 1 z hx (Or.inr rfl) hz
    have E1 : ‖x • u+z • w-v‖≤1 := by convert L using 2 <;> module
    have E2 : ‖x • u+z • w+v‖≤1 := by convert R using 2 <;> module
    have H := norm_affine_segment_in_unit_ball (x • u+z • w) v ⟨E1,E2⟩ y
      (abs_le.mp hy).1 (abs_le.mp hy).2
    convert H using 2 <;> abel
  intro x y z hx hy hz
  have L := two x y (-1) hx hy (Or.inl rfl)
  have R := two x y 1 hx hy (Or.inr rfl)
  have E1 : ‖x • u+y • v-w‖≤1 := by convert L using 2 <;> module
  have E2 : ‖x • u+y • v+w‖≤1 := by convert R using 2 <;> module
  exact norm_affine_segment_in_unit_ball (x • u+y • v) w ⟨E1,E2⟩ z
    (abs_le.mp hz).1 (abs_le.mp hz).2

#print axioms cube_in_unit_ball_of_corner_differences
end SWCubeNorm
end TruthMines.FewDistances.LargeRatio
