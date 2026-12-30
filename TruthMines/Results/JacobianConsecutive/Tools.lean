module

public import TruthMines.Results.JacobianDegreeColumn.Cut
public import Mathlib.Tactic.LinearCombination


/-!
# Bounds for transverse differentiation and finite sums
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianConsecutive

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn

noncomputable section

variable {K : Type*} [Field K]

variable {r s a b : ℤ} {P Q : LaurentPolyY K}

theorem limit_sum {ι : Type*} (t : Finset ι) {f : ι → LaurentPolyY K}
    (h : ∀ i ∈ t, Bound r s a (f i)) : Bound r s a (∑ i ∈ t, f i) := by
  induction t using Finset.cons_induction with
  | empty => rw [Finset.sum_empty]; exact bound_zero _ _ _
  | cons i t hi ih =>
    rw [Finset.sum_cons]
    exact (h i (Finset.mem_cons_self _ _)).add
      (ih fun j hj => h j (Finset.mem_cons_of_mem hj))

theorem bracket_X (P : LaurentPolyY K) : laurentBracket X P = pderivY P := by
  rw [laurentBracket,pderivX_X,pderivY_X,one_mul,zero_mul,sub_zero]

theorem x_limit (r s : ℤ) : Bound r s r (X : LaurentPolyY K) := by
  simpa only [X, Nat.cast_zero, mul_one, mul_zero, add_zero] using
    (bound_monom r s 1 0 (1 : K))

theorem dy_limit (h : Bound r s a P) : Bound r s (a-s) (pderivY P) := by
  rw [← bracket_X,show a-s = r+a-(r+s) by ring]
  exact (x_limit _ _).bracket h

theorem face_dy (h : Bound r s a P) :
    face r s (a-s) (pderivY P) = (face r s a P).derivative := by
  have hx : IsWeightedHomog r s r (X : LaurentPolyY K) := by
    simpa only [X, weight, Nat.cast_zero, mul_one, mul_zero, add_zero] using
      isWeightedHomog_monom r s 1 0 (1 : K)
  rw [← bracket_X,show a-s = r+a-(r+s) by ring,face,(x_limit _ _).part_bracket h,
    homogPart_eq_self_of_isWeightedHomog hx,bracket_X,dehomX_pderivY,face]

theorem exact_limit (r s : ℤ) (P : LaurentPolyY K) : Bound r s (vWeight r s P) P :=
  fun _ hp => weight_le_vWeight hp

theorem exact_face (hr : r ≠ 0) (s : ℤ) (h : P ≠ 0) :
    face r s (vWeight r s P) P ≠ 0 := by
  intro hf
  have hx := (exact_limit r s P).drop hr hf
  obtain ⟨p,hp,he⟩ := exists_mem_support_weight_eq_vWeight r s h
  have := hx p hp
  omega

theorem limit_mul_cancel (h : Bound r s a P) (hp : face r s a P ≠ 0)
    (hr : r ≠ 0) (hm : Bound r s (a+b) (P*Q)) : Bound r s b Q := by
  by_cases hq : Q = 0
  · rw [hq]; exact bound_zero _ _ _
  apply (exact_limit r s Q).weaken
  by_contra! ht
  have hn := hm.face_zero (show a+b < a+vWeight r s Q by omega)
  rw [h.face_mul (exact_limit _ _ _)] at hn
  exact mul_ne_zero hp (exact_face hr s hq) hn

theorem face_one (r s : ℤ) : face r s 0 (1 : LaurentPolyY K) = 1 := by
  simpa only [C_one,map_one] using face_C r s (1 : K)

theorem limit_neg (h : Bound r s a P) : Bound r s a (-P) := by
  rw [← zero_sub]
  exact (bound_zero _ _ _).sub h

end
end TruthMines.JacobianConsecutive
