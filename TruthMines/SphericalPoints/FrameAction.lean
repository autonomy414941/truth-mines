import TruthMines.SphericalPoints.Triangular

/-!
# The oriented integral action on primitive vectors
-/

namespace SphericalPoints.Frame

variable (M N : Frame) (u : ℤ × ℤ)

def apply := act M.u M.v u

@[simp] lemma base_apply : base.apply u = u := act_base _

@[simp] lemma mul_apply : (M.mul N).apply u = M.apply (N.apply u) := act_assoc ..

lemma mul_u : (M.mul N).u = M.apply N.u := rfl
lemma mul_v : (M.mul N).v = M.apply N.v := rfl

@[simp] lemma apply_left : M.apply (1,0) = M.u := act_left ..

@[simp] lemma apply_right : M.apply (0,1) = M.v := act_right ..

@[simp] lemma cancel : M.apply (M.inv.apply u) = u := by rw [← mul_apply, mul_inv, base_apply]

@[simp] lemma inv_cancel : M.inv.apply (M.apply u) = u := by
  rw [← mul_apply, inv_mul, base_apply]

@[simp] lemma cancel_mul : M.mul (M.inv.mul N) = N := by rw [← mul_assoc, mul_inv, base_mul]

@[simp] lemma inv_cancel_mul : M.inv.mul (M.mul N) = N := by
  rw [← mul_assoc, inv_mul, base_mul]

lemma inj : Function.Injective M.apply := Function.LeftInverse.injective M.inv_cancel

lemma shear_eq (h : M.u = (1,0)) : M = shear M.v.1 := by
  have he := M.oriented
  simp [det,h] at he
  exact ext h (Prod.ext rfl he)

lemma same {M N : Frame} (h : N.u = M.u) : ∃ a : ℤ, N = M.mul (shear a) := by
  have he : (M.inv.mul N).u = (1,0) := by
    rw [mul_u,h,← mul_u,inv_mul]
    rfl
  refine ⟨(M.inv.mul N).v.1, ?_⟩
  rw [← shear_eq _ he, cancel_mul]

end SphericalPoints.Frame
