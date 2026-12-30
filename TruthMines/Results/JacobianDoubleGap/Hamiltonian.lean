module

public import TruthMines.Results.JacobianDoubleGap.Exact

/-!
# The bracket with a fixed polynomial on the fraction field
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianDoubleGap

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive

noncomputable section

variable {K : Type*} [Field K]

variable {r s a b w t : ℤ} {F G P Q T : LaurentPolyY K} {x y : RatY K}

theorem present (x : RatY K) :
    ∃ T F : LaurentPolyY K, T ≠ 0 ∧ inc T*x = inc F := by
  obtain ⟨F,T,ht,hy⟩ := IsFractionRing.div_surjective (LaurentPolyY K) x
  have hn := mem_nonZeroDivisors_iff_ne_zero.mp ht
  exact ⟨T,F,hn,(mul_comm _ _).trans ((eq_div_iff (inc_ne hn)).mp hy.symm)⟩

/-- The definition only uses a fraction presentation. -/
def ham (P : LaurentPolyY K) (x : RatY K) : RatY K :=
  let T := (present x).choose
  let F := (present x).choose_spec.choose
  (inc (laurentBracket P F)-inc (laurentBracket P T)*x)/inc T

theorem ham_eq (P : LaurentPolyY K) (_ht : T ≠ 0) (he : inc T*x=inc F) :
    inc T * ham P x + inc (laurentBracket P T)*x = inc (laurentBracket P F) := by
  let G := (present x).choose
  let Q := (present x).choose_spec.choose
  have h₀ : G ≠ 0 ∧ inc G*x=inc Q := (present x).choose_spec.choose_spec
  have hp : G*F=T*Q := by
    apply injective_inc
    rw [map_mul,map_mul,← he,← h₀.2,mul_left_comm]
  have hx := congrArg (fun U => inc (laurentBracket P U)) hp
  simp only [laurentBracket_mul_right,map_add,map_mul] at hx
  rw [← he,← h₀.2] at hx
  have hw : ham P x * inc G = inc (laurentBracket P Q)-inc (laurentBracket P G)*x :=
    div_mul_cancel₀ _ (inc_ne h₀.1)
  apply mul_left_cancel₀ (inc_ne h₀.1)
  linear_combination inc T * hw - hx

theorem ham_inc (P F : LaurentPolyY K) :
    ham P (inc F) = inc (laurentBracket P F) := by
  simpa only [map_one,laurentBracket_one_right,map_zero,zero_mul,one_mul,add_zero]
    using ham_eq P one_ne_zero (show inc (1:LaurentPolyY K)*inc F=inc F by simp)

theorem ham_con (P : LaurentPolyY K) (c : K) : ham P (con c) = 0 := by
  rw [← inc_C,ham_inc,laurentBracket_C_right,map_zero]

theorem ham_add (P : LaurentPolyY K) (x y : RatY K) : ham P (x+y)=ham P x+ham P y := by
  obtain ⟨T,F,ht,hf⟩ := present x
  obtain ⟨G,Q,hg,hq⟩ := present y
  have h := ham_eq P (mul_ne_zero ht hg) (show inc (T*G)*(x+y)=inc (F*G+T*Q) by
    rw [map_mul,map_add,map_mul,map_mul,← hf,← hq];ring)
  simp only [laurentBracket_mul_right,laurentBracket_add_right,map_mul,map_add] at h
  rw [← hf,← hq] at h
  apply mul_left_cancel₀ (mul_ne_zero (inc_ne ht) (inc_ne hg))
  linear_combination h - inc G * ham_eq P ht hf - inc T * ham_eq P hg hq

theorem ham_sub (P : LaurentPolyY K) (x y : RatY K) : ham P (x-y)=ham P x-ham P y := by
  have h := ham_add P (x-y) y
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

theorem ham_mul (P : LaurentPolyY K) (x y : RatY K) :
    ham P (x*y)=ham P x*y+x*ham P y := by
  obtain ⟨T,F,ht,hf⟩ := present x
  obtain ⟨G,Q,hg,hq⟩ := present y
  have h := ham_eq P (mul_ne_zero ht hg) (show inc (T*G)*(x*y)=inc (F*Q) by
    rw [map_mul,map_mul,← hf,← hq];ring)
  simp only [laurentBracket_mul_right,map_mul,map_add] at h
  rw [← hf,← hq] at h
  apply mul_left_cancel₀ (mul_ne_zero (inc_ne ht) (inc_ne hg))
  linear_combination h - inc G * y * ham_eq P ht hf - inc T * x * ham_eq P hg hq

theorem ham_two (P : LaurentPolyY K) : ham P 2 = 0 := by
  simpa only [map_ofNat] using ham_con P 2

theorem Small.bracket (h : Small r s a x) (hp : Bound r s b P) (hr : r ≠ 0) :
    Small r s (b+a-(r+s)) (ham P x) := by
  obtain ⟨T,F,t,ht,hf,he⟩ := h
  apply Small.cancel (x:=inc T) (a:=t) _ hr (ht.inc_order hr)
  rw [eq_sub_of_add_eq (ham_eq P ht.ne hf)]
  apply Small.sub
  · exact (small_inc (hp.bracket he)).weaken (by omega)
  exact ((small_inc (hp.bracket ht.lim)).mul (show Small r s a x from ⟨T,F,t,ht,hf,he⟩)).weaken
    (by omega)

theorem Small.dy (h : Small r s a x) (hr : r ≠ 0) :
    Small r s (a-s) (ham X x) := (h.bracket (x_limit r s) hr).weaken (by omega)

end
end TruthMines.JacobianDoubleGap
