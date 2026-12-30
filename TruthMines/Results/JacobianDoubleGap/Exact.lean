module

public import TruthMines.Results.JacobianDoubleGap.Fractions

/-!
# Sharp weights, products and cancellation
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianDoubleGap

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive

noncomputable section

variable {K : Type*} [Field K]

variable {r s a b w t : ℤ} {F G P Q T : LaurentPolyY K} {x y : RatY K}

structure OrderAt (r s a : ℤ) (x : RatY K) : Prop where
  lim : Small r s a x
  high : ¬Small r s (a-1) x

theorem Small.cancel (h : Small r s (a+b) (x*y)) (hr : r ≠ 0)
    (hx : OrderAt r s a x) : Small r s b y := by
  obtain ⟨F,P,t,hf,hp,he⟩ := hx.lim
  have hn : face r s (t+a) P ≠ 0 := by
    intro hw
    exact hx.high ⟨F,P,t,hf,hp,(he.drop hr hw).weaken (by omega)⟩
  obtain ⟨Q,T,ht,hy⟩ := IsFractionRing.div_surjective (LaurentPolyY K) y
  have hT := sharp_exact hr s (mem_nonZeroDivisors_iff_ne_zero.mp ht)
  have hq : inc T * y = inc Q :=
    (mul_comm _ _).trans ((eq_div_iff (inc_ne hT.ne)).mp hy.symm)
  have hw : inc (F*T)*(x*y) = inc (P*Q) := by
    rw [map_mul,map_mul,← hp,← hq]
    ring
  exact ⟨T,Q,_,hT,hq,limit_mul_cancel he hn hr
    ((h.clear hr (hf.mul hT) hw).weaken (by omega))⟩

theorem Sharp.inc_order (h : Sharp r s a T) (hr : r ≠ 0) : OrderAt r s a (inc T) :=
  ⟨small_inc h.lim,fun e => h.top ((e.down hr).face_zero (by omega))⟩

theorem OrderAt.mul (h : OrderAt r s a x) (j : OrderAt r s b y) (hr : r ≠ 0) :
    OrderAt r s (a+b) (x*y) :=
  ⟨h.lim.mul j.lim,fun he => j.high ((he.weaken (by omega : a+b-1 ≤ a+(b-1))).cancel hr h)⟩

theorem OrderAt.pow (h : OrderAt r s a x) (hr : r ≠ 0) (n : ℕ) :
    OrderAt r s (n*a) (x^n) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,zero_mul,pow_zero]
    simpa using (sharp_one (K:=K) r s).inc_order hr
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact ih.mul h hr

theorem OrderAt.sub_low (h : OrderAt r s a x) (j : Small r s b y) (hl : b<a) :
    OrderAt r s a (x-y) :=
  ⟨h.lim.sub (j.weaken hl.le),fun he =>
    h.high (by simpa using he.add (j.weaken (by omega : b≤a-1)))⟩

theorem high_of_excess (hr : r ≠ 0) (h : ¬Small r s a x) :
    ∃ b, a<b ∧ OrderAt r s b x := by
  obtain ⟨Q,T,ht,hy⟩ := IsFractionRing.div_surjective (LaurentPolyY K) x
  have hT := sharp_exact hr s (mem_nonZeroDivisors_iff_ne_zero.mp ht)
  have he : inc T * x = inc Q := by rw [mul_comm];exact (eq_div_iff (inc_ne hT.ne)).mp hy.symm
  have hn : Q ≠ 0 := by
    intro hz
    exact h ⟨T,Q,_,hT,he,by rw [hz]; exact bound_zero _ _ _⟩
  let b := vWeight r s Q-vWeight r s T
  have hb : Small r s b x :=
    ⟨T,Q,_,hT,he,(exact_limit _ _ _).weaken (by unfold b;omega)⟩
  refine ⟨b,lt_of_not_ge (fun e => h (hb.weaken e)),hb,fun j => ?_⟩
  exact exact_face hr s hn ((j.clear hr hT he).face_zero (by unfold b;omega))

theorem Small.scale (h : Small r s a x) (c : K) : Small r s a (con c*x) :=
  ((small_con _ _ c).mul h).weaken (by omega)

theorem small_num (r s : ℤ) (n : ℕ) : Small r s 0 (n:RatY K) := by
  simpa using small_con (K:=K) r s (n:K)

theorem Small.times (h : Small r s a x) (n : ℕ) [n.AtLeastTwo] :
    Small r s a (ofNat(n)*x) := by
  exact ((small_num _ _ n).mul h).weaken (by omega)

theorem Small.unscale [CharZero K] (hr : r ≠ 0) (n : ℕ) [n.AtLeastTwo]
    (h : Small r s a (ofNat(n)*x)) : Small r s a x := by
  have hn : (ofNat(n) : K) ≠ 0 := OfNat.ofNat_ne_zero n
  have ht : Sharp r s 0 (C (ofNat(n):K)) :=
    ⟨bound_C _ _ _,by rw [face_C]; exact Polynomial.C_ne_zero.mpr hn⟩
  have he := ht.inc_order hr
  rw [inc_C,map_ofNat] at he
  exact (h.weaken (by omega : a ≤ 0+a)).cancel hr he

end
end TruthMines.JacobianDoubleGap
