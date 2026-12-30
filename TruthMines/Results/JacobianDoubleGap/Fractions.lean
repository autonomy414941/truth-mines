module

public import TruthMines.Results.JacobianConsecutive.Tools
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# Integer weight bounds for fractions
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianDoubleGap

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive

noncomputable section

variable {K : Type*} [Field K]

abbrev RatY (K : Type*) [Field K] := FractionRing (LaurentPolyY K)

abbrev inc : LaurentPolyY K →+* RatY K := algebraMap _ _
abbrev con : K →+* RatY K := inc.comp (algebraMap K (LaurentPolyY K))

theorem injective_inc : Function.Injective (inc (K:=K)) := IsFractionRing.injective _ _

theorem inc_ne {T : LaurentPolyY K} (ht : T ≠ 0) : inc T ≠ 0 :=
  (map_ne_zero_iff _ injective_inc).mpr ht

theorem inc_C (x : K) : inc (C x) = con x := rfl

instance [CharZero K] : CharZero (RatY K) where
  cast_injective n m e := Nat.cast_injective (R:=K)
    (con.injective (by rw [map_natCast,map_natCast,e]))

/-- The bound is attained. The polynomial giving the top layer is nonzero. -/
structure Sharp (r s a : ℤ) (T : LaurentPolyY K) : Prop where
  lim : Bound r s a T
  top : face r s a T ≠ 0

variable {r s a b w t : ℤ} {F G P Q T : LaurentPolyY K} {x y : RatY K}

theorem Sharp.ne (h : Sharp r s a T) : T ≠ 0 := by
  intro ht
  exact h.top (by rw [ht]; exact (bound_zero r s (a-1)).face_zero (by omega))

theorem Sharp.mul (h : Sharp r s a F) (j : Sharp r s b G) : Sharp r s (a+b) (F*G) :=
  ⟨h.lim.mul j.lim,by rw [h.lim.face_mul j.lim]; exact mul_ne_zero h.top j.top⟩

theorem Sharp.pow (h : Sharp r s a F) (n : ℕ) : Sharp r s (n*a) (F^n) :=
  ⟨h.lim.pow _,by rw [h.lim.face_pow];exact pow_ne_zero _ h.top⟩

theorem sharp_one (r s : ℤ) : Sharp r s 0 (1:LaurentPolyY K) :=
  ⟨bound_one _ _,by rw [face_one];exact one_ne_zero⟩

theorem sharp_exact (hr : r ≠ 0) (s : ℤ) (hn : T ≠ 0) : Sharp r s (vWeight r s T) T :=
  ⟨exact_limit _ _ _, exact_face hr s hn⟩

/-- Clear any nonzero denominator and remove its exact weight. -/
def Small (r s a : ℤ) (x : RatY K) : Prop :=
  ∃ (T F : LaurentPolyY K) (t : ℤ), Sharp r s t T ∧ inc T*x = inc F ∧ Bound r s (t+a) F

theorem small_inc (h : Bound r s a F) : Small r s a (inc F) :=
  ⟨1,F,0,sharp_one r s,by rw [map_one,one_mul],by rwa [zero_add]⟩

theorem small_zero (r s a : ℤ) : Small r s a (0:RatY K) := by
  rw [← map_zero (inc (K:=K))]
  exact small_inc (bound_zero _ _ _)

theorem small_con (r s : ℤ) (c : K) : Small r s 0 (con c) :=
  small_inc (bound_C _ _ c)

theorem Small.weaken (h : Small r s a x) (he : a ≤ b) : Small r s b x := by
  obtain ⟨T,F,t,ht,hf,hb⟩ := h
  exact ⟨T,F,t,ht,hf,hb.weaken (by omega)⟩

theorem Small.clear (h : Small r s a x) (hr : r ≠ 0)
    (ht : Sharp r s t T) (he : inc T*x=inc F) : Bound r s (t+a) F := by
  obtain ⟨G,P,w,hg,hp,hb⟩ := h
  have hx : G*F = T*P := by
    apply injective_inc
    rw [map_mul,map_mul,← he,← hp,mul_left_comm]
  apply limit_mul_cancel hg.lim hg.top hr
  rw [hx]
  exact (ht.lim.mul hb).weaken (by omega)

theorem Small.down (h : Small r s a (inc F)) (hr : r ≠ 0) : Bound r s a F := by
  simpa using h.clear hr (sharp_one r s) (show inc (1:LaurentPolyY K)*inc F=inc F by simp)

theorem Small.add (h : Small r s a x) (j : Small r s a y) : Small r s a (x+y) := by
  obtain ⟨F,P,b,hf,hp,he⟩ := h
  obtain ⟨G,Q,w,hg,hq,hh⟩ := j
  refine ⟨F*G,G*P+F*Q,b+w,hf.mul hg,?_,?_⟩
  · rw [map_mul,map_add,map_mul,map_mul,← hp,← hq]
    ring
  exact ((hg.lim.mul he).weaken (by omega)).add ((hf.lim.mul hh).weaken (by omega))

theorem Small.sub (h : Small r s a x) (j : Small r s a y) : Small r s a (x-y) := by
  rw [sub_eq_add_neg]
  apply h.add
  obtain ⟨T,F,t,ht,hf,hb⟩ := j
  exact ⟨T,-F,t,ht,by rwa [mul_neg,map_neg,neg_inj],limit_neg hb⟩

theorem Small.mul (h : Small r s a x) (j : Small r s b y) : Small r s (a+b) (x*y) := by
  obtain ⟨F,P,t,hf,hp,he⟩ := h
  obtain ⟨G,Q,w,hg,hq,hh⟩ := j
  refine ⟨F*G,P*Q,t+w,hf.mul hg,?_,(he.mul hh).weaken (by omega)⟩
  rw [map_mul,map_mul,← hp,← hq]
  ring

theorem Small.pow (h : Small r s a x) (n : ℕ) : Small r s (n*a) (x^n) := by
  obtain ⟨T,F,t,ht,hf,hb⟩ := h
  refine ⟨T^n,F^n,n*t,ht.pow n,?_,(hb.pow n).weaken (by ring_nf;exact le_rfl)⟩
  rw [map_pow,map_pow,← mul_pow,hf]

end
end TruthMines.JacobianDoubleGap
