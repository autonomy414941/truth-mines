module

public import TruthMines.Results.JacobianDoubleGap.Scale

/-!
# Keeping track of powers of a common denominator
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianDoubleGap

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive

noncomputable section

variable {K : Type*} [Field K]

variable {m : ℕ} {r s u v d D L a b k w o : ℤ}
variable {P Q F G Z H S R A B E : LaurentPolyY K} {I J : Polynomial K}
variable {t z i j l n e f : ℤ} {T Y U V : LaurentPolyY K} {x y : RatY K}

/-- The fraction is a Laurent polynomial after multiplication by a
nonnegative power of T. -/
def Clears (T : LaurentPolyY K) (x : RatY K) : Prop :=
  ∃ (n : ℕ) (F : LaurentPolyY K), inc (T^n) * x = inc F

theorem clears_inc (T F : LaurentPolyY K) : Clears T (inc F) :=
  ⟨0,F,by rw [pow_zero,map_one,one_mul]⟩

theorem Clears.add (h : Clears T x) (g : Clears T y) : Clears T (x+y) := by
  obtain ⟨i,F,hf⟩ := h
  obtain ⟨j,G,hg⟩ := g
  refine ⟨i+j,T^j*F+T^i*G,?_⟩
  rw [pow_add,map_mul,map_add,map_mul,map_mul,← hf,← hg]
  ring

theorem Clears.sub (h : Clears T x) (g : Clears T y) : Clears T (x-y) := by
  obtain ⟨i,F,hf⟩ := h
  obtain ⟨j,G,hg⟩ := g
  refine ⟨i+j,T^j*F-T^i*G,?_⟩
  rw [pow_add,map_mul,map_sub,map_mul,map_mul,← hf,← hg]
  ring

theorem Clears.mul (h : Clears T x) (g : Clears T y) : Clears T (x*y) := by
  obtain ⟨i,F,hf⟩ := h
  obtain ⟨j,G,hg⟩ := g
  refine ⟨i+j,F*G,?_⟩
  rw [pow_add,map_mul,map_mul,← hf,← hg]
  ring

def clearScale (T : LaurentPolyY K) : Scale K where
  ok _ x := Clears T x
  zero _ := by simpa only [map_zero] using clears_inc T 0
  coeff c := clears_inc T (C c)
  add := Clears.add
  sub := Clears.sub
  mul := Clears.mul
  grow h _ := h

theorem Clears.eval (h : Clears T x) (I : Polynomial K) : Clears T (ev x I) :=
  (clearScale T).eval h I

/-- Simultaneous regular bounds in two directions, in units d and D. -/
structure Dual (T : LaurentPolyY K) (r s u v d D i : ℤ) (x : RatY K) : Prop where
  clear : Clears T x
  lim : Small r s (i*d) x
  prev : Small u v (i*D) x

def twin (T : LaurentPolyY K) (r s u v : ℤ) (hd : 0<d) (hD : 0<D) : Scale K where
  ok := Dual T r s u v d D
  zero _ := ⟨(clearScale T).zero 0,small_zero _ _ _,small_zero _ _ _⟩
  coeff c := ⟨clears_inc T (C c),by rw [zero_mul];exact small_con _ _ c,
    by rw [zero_mul];exact small_con _ _ c⟩
  add h g := ⟨h.clear.add g.clear,h.lim.add g.lim,h.prev.add g.prev⟩
  sub h g := ⟨h.clear.sub g.clear,h.lim.sub g.lim,h.prev.sub g.prev⟩
  mul h g := ⟨h.clear.mul g.clear,(h.lim.mul g.lim).weaken (by rw [add_mul]),
    (h.prev.mul g.prev).weaken (by rw [add_mul])⟩
  grow h hl := ⟨h.clear,h.lim.weaken (mul_le_mul_of_nonneg_right hl hd.le),
    h.prev.weaken (mul_le_mul_of_nonneg_right hl hD.le)⟩

theorem dual_var (T : LaurentPolyY K) (hf : Bound r s d F) (ho : Bound u v D F) :
    Dual T r s u v d D 1 (inc F) :=
  ⟨clears_inc T F,by rw [one_mul];exact small_inc hf,by rw [one_mul];exact small_inc ho⟩

end
end TruthMines.JacobianDoubleGap
