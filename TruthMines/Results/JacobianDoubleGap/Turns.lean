module

public import TruthMines.Results.JacobianDoubleGap.Strict

/-!
# Changes of chart on the field of transverse fractions
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianDoubleGap

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive

noncomputable section

variable {K : Type*} [Field K]

variable {m b k n : ℕ} {r s u v d D i w j : ℤ}
variable {P Q H V F G R T Y Z : LaurentPolyY K}
variable {B I J : Polynomial K} {z : K} {x y : RatY K}

theorem Sharp.turn (h : Sharp r s w F) (t : Turn r s u v z) :
    Sharp u v w (t.f F) := by
  refine ⟨t.push h.lim,?_⟩
  rw [t.leading h.lim,ne_eq,Polynomial.comp_X_add_C_eq_zero_iff]
  exact h.top

theorem turn_inj (hr : 0<r) (t : Turn r s u v z) : Function.Injective t.f := by
  rw [injective_iff_map_eq_zero]
  intro F hf
  by_contra hn
  exact ((sharp_exact hr.ne' s hn).turn t).ne hf

def liftAt (hr : 0<r) (t : Turn r s u v z) : RatY K →+* RatY K :=
  IsFractionRing.lift (g:=inc.comp t.f) (injective_inc.comp (turn_inj hr t))

variable (hr : 0<r) (t : Turn r s u v z)

theorem lift_inc (F : LaurentPolyY K) : liftAt hr t (inc F) = inc (t.f F) :=
  IsFractionRing.lift_algebraMap (g:=inc.comp t.f) (K:=RatY K)
    (injective_inc.comp (turn_inj hr t)) F

theorem lift_con (c : K) : liftAt hr t (con c) = con c := by
  rw [← inc_C,lift_inc,t.constants]

theorem lift_ev (x : RatY K) (I : Polynomial K) :
    liftAt hr t (ev x I) = ev (liftAt hr t x) I := by
  have he : (liftAt hr t).comp (ev x) = ev (liftAt hr t x) := by
    apply Polynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply,ev_C,ev_C,lift_con]
    rw [RingHom.comp_apply,ev_X,ev_X]
  exact DFunLike.congr_fun he I

theorem turn_subAt (F : LaurentPolyY K) (I : Polynomial K) :
    t.f (subAt F I) = subAt (t.f F) I := by
  rw [subAt_val F le_rfl,subAt_val (t.f F) le_rfl,val_hom _ t.constants]

theorem turn_lower (P V H : LaurentPolyY K) (I : Polynomial K) :
    t.f (lower I P V H) = lower I (t.f P) (t.f V) (t.f H) := by
  rw [lower,lower,map_add,map_sub,map_mul,turn_subAt]

theorem turn_upper (P Q H : LaurentPolyY K) (I J : Polynomial K) :
    t.f (upper I J P Q H) = upper I J (t.f P) (t.f Q) (t.f H) := by
  simp only [upper,map_add,map_sub,map_mul,map_ofNat,map_pow,turn_subAt]

theorem Small.turn (h : Small r s w x) : Small u v w (liftAt hr t x) := by
  obtain ⟨G,F,a,hg,he,hf⟩ := h
  refine ⟨_,_,_,hg.turn t,?_,t.push hf⟩
  rw [← lift_inc hr,← map_mul,he,lift_inc]

theorem OrderAt.turn (h : OrderAt r s w x) : OrderAt u v w (liftAt hr t x) := by
  refine ⟨h.lim.turn hr t,fun hh => h.high ?_⟩
  obtain ⟨G,F,a,hg,he,hf⟩ := h.lim
  have he' : inc (t.f G)*liftAt hr t x=inc (t.f F) := by
    rw [← lift_inc hr,← map_mul,he,lift_inc]
  have hx := hh.clear t.hu.ne' (hg.turn t) he'
  have hl := hx.face_zero (by omega : a+(w-1)<a+w)
  rw [t.leading hf,Polynomial.comp_X_add_C_eq_zero_iff] at hl
  exact ⟨_,_,_,hg,he,(hf.drop hr.ne' hl).weaken (by omega)⟩

theorem turn_cross (P Q : LaurentPolyY K) :
    cross (t.f P) (t.f Q) = t.L^3*t.f (cross P Q) := by
  simp only [cross,t.dy,pderivY_mul,map_sub,map_mul]
  ring

theorem turn_L : t.L≠0 :=
  (show Sharp u v (s-v) t.L from ⟨t.bl,by rw [t.fl];exact one_ne_zero⟩).ne

theorem lift_first (hp : pderivY P ≠ 0) (Q : LaurentPolyY K) :
    liftAt hr t (first P Q) = first (t.f P) (t.f Q) := by
  have hx := (map_ne_zero_iff _ (turn_inj hr t)).mpr hp
  have ht : pderivY (t.f P)≠0 := by rw [t.dy];exact mul_ne_zero (turn_L t) hx
  apply mul_left_cancel₀ (inc_ne ht)
  rw [first_clear ht,t.dy,t.dy,map_mul,map_mul,mul_assoc,← lift_inc hr t (pderivY P),← map_mul,first_clear hp,lift_inc]

theorem lift_second (hp : pderivY P ≠ 0) (Q : LaurentPolyY K) :
    liftAt hr t (second P Q) = second (t.f P) (t.f Q) := by
  have hx := (map_ne_zero_iff _ (turn_inj hr t)).mpr hp
  have ht : pderivY (t.f P)≠0 := by rw [t.dy];exact mul_ne_zero (turn_L t) hx
  apply mul_left_cancel₀ (pow_ne_zero 3 (inc_ne ht))
  rw [second_clear ht,t.dy,turn_cross,map_mul,map_mul,mul_pow,map_pow,mul_assoc,
    ← lift_inc hr t (pderivY P),← map_pow (liftAt hr t),← map_mul (liftAt hr t),
    second_clear hp,lift_inc]

end
end TruthMines.JacobianDoubleGap
