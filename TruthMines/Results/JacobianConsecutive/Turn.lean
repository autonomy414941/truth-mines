module

public import TruthMines.Results.JacobianConsecutive.Stage
public import TruthMines.Results.JacobianConsecutive.Numerator


/-!
# The transverse derivative under a change of chart
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianConsecutive

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn

noncomputable section

variable {K : Type*} [Field K]

/-- Follow one root. The derivative has a weight shift, while its leading
coefficient is unaffected by the Jacobian-preserving rescaling. -/
structure Turn (r s u v : ℤ) (z : K) where
  f : LaurentPolyY K →+* LaurentPolyY K
  L : LaurentPolyY K
  hu : 0 < u
  sum : u+v = r+s
  constants : ∀ c, f (C c) = C c
  pair : ∀ {m : ℕ} {P Q}, Pair m (m+1) P Q → Pair m (m+1) (f P) (f Q)
  push : ∀ {w F}, Bound r s w F → Bound u v w (f F)
  leading : ∀ {w F}, Bound r s w F →
    face u v w (f F) = (face r s w F).comp (Polynomial.X + Polynomial.C z)
  dy : ∀ F, pderivY (f F) = L * f (pderivY F)
  bl : Bound u v (s-v) L
  fl : face u v (s-v) L = 1

variable {m b k : ℕ} {r s u v d D I : ℤ} {P Q H : LaurentPolyY K}
variable {B : Polynomial K} {z : K} {a : ℕ → K}

def Turn.atZero (hr : 0 < r) (s : ℤ) : Turn r s r s (0:K) where
  f := RingHom.id _
  L := 1
  hu := hr
  sum := rfl
  constants _ := rfl
  pair h := h
  push h := h
  leading _ := by simp
  dy _ := by simp
  bl := by rw [sub_self]; exact bound_one _ _
  fl := by rw [sub_self]; exact face_one _ _

theorem fixed_constants (r : ℤ) (c : K) : ramify r (C c) = C c := by
  simp only [C_eq_monom,ramify_monom,Nat.cast_zero,mul_zero,add_zero]

theorem dy_shift (k : ℤ) (z : K) (F : LaurentPolyY K) :
    pderivY (shearAut k z F) = shearAut k z (pderivY F) := by
  rw [pderivY_comp_ringHom _ (shearAut_C k z),shearAut_X,pderivY_X,shearAut_Y,map_add,
    pderivY_Y,pderivY_monom,ite_eq_left rfl,mul_zero,zero_add,add_zero,mul_one]

theorem dy_ramify (r : ℤ) (F : LaurentPolyY K) :
    pderivY (ramify r F) = monom (1-r) 0 1 * ramify r (pderivY F) := by
  rw [pderivY_comp_ringHom _ (fixed_constants r)]
  simp [X,Y,ramify_monom,pderivY_monom,mul_comm]

def Turn.translated [CharZero K] (hr : 0 < r) (s : ℤ) (z : K) :
    Turn r s 1 (r+s-1) z := by
  let k := -(r+s-1)
  have he : 1 * -k = r+s-1 := by simp [k]
  have hL : Bound 1 (r+s-1) (s-(r+s-1)) (monom (1-r) 0 (1:K)) := by
    apply (bound_monom _ _ _ _ _).weaken
    simp
    omega
  refine ⟨(shearAut k z).comp (ramify r),shearAut k z (monom (1-r) 0 1),
    by decide,by ring,?_,?_,?_,?_,?_,hL.shear he.le z,?_⟩
  · intro c
    rw [RingHom.comp_apply,fixed_constants,shearAut_C]
  · intro n F G h
    rw [RingHom.comp_apply,RingHom.comp_apply]
    exact (h.ramify hr).shear k z
  · intro w F h
    rw [RingHom.comp_apply]
    exact (ramify_bound h).shear he.le z
  · intro w F h
    rw [RingHom.comp_apply,(ramify_bound h).shear_face he.le,ite_eq_left he,ramify_face h]
  · intro F
    rw [RingHom.comp_apply,RingHom.comp_apply,dy_shift,dy_ramify,map_mul]
  rw [hL.shear_face he.le,show s-(r+s-1) = 1*(1-r)+(r+s-1)*↑(0:ℕ) by simp; ring,
    face_monom]
  simp

theorem Turn.defect_eq (t : Turn r s u v z) :
    defect (t.f P) (t.f Q) (t.f H) = t.L*t.f (defect P Q H) := by
  rw [defect,defect,t.dy,t.dy,map_sub,map_mul]
  ring

theorem Turn.num_eq (t : Turn r s u v z) :
    num m a (t.f P) (t.f Q) = t.L^(m+1)*t.f (num m a P Q) := by
  rw [num,num,t.dy,t.dy,map_add,map_sub,bin_map t.f t.constants,bin_scale]
  simp only [map_mul,map_pow,mul_pow,pow_succ]
  ring

theorem Turn.shift (t : Turn r s u v z) (j : ℕ) {w : ℤ} (h : Bound r s w P) :
    Bound u v (j*(s-v)+w) (t.L^j*t.f P) ∧
    face u v (j*(s-v)+w) (t.L^j*t.f P) =
      (face r s w P).comp (Polynomial.X + Polynomial.C z) := by
  refine ⟨(t.bl.pow j).mul (t.push h),?_⟩
  rw [(t.bl.pow j).face_mul (t.push h),t.bl.face_pow,t.fl,one_pow,one_mul,t.leading h]

theorem Turn.push_num (t : Turn r s u v z) {j : ℤ}
    (h : Bound r s ((m+1)*(m*d-s)+j) (num m a P Q)) :
    Bound u v ((m+1)*(m*d-v)+j) (num m a (t.f P) (t.f Q)) ∧
    face u v ((m+1)*(m*d-v)+j) (num m a (t.f P) (t.f Q)) =
      (face r s ((m+1)*(m*d-s)+j) (num m a P Q)).comp (Polynomial.X + Polynomial.C z) := by
  rw [t.num_eq,show (↑m+1)*(m*d-v)+j =
    (↑(m+1:ℕ):ℤ)*(s-v)+((m+1)*(m*d-s)+j) by push_cast;ring]
  exact t.shift _ h

theorem Turn.fit (t : Turn r s u v z) (h : Fitted m r s d a P Q) :
    Fitted m u v d a (t.f P) (t.f Q) := by
  simpa only [Fitted,add_zero] using
    (t.push_num (m:=m) (d:=d) (j:=0) (a:=a) (P:=P) (Q:=Q) (by rw [add_zero];exact h)).1

end
end TruthMines.JacobianConsecutive
