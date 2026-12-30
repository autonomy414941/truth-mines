module

public import TruthMines.Results.AbsoluteFormLifting.Statement

/-! The Cartan operator, regularity, lifting and normal form. -/

public section

namespace TruthMines.Results.AbsoluteFormLifting

variable {A : Type*} [AddCommGroup A]

namespace Operators

variable (C : Operators A) {k w : ℤ} {x z : A}

theorem cartan (x : A) : C.F x = C.D (C.i x) + C.i (C.D x) := rfl

theorem reg : Function.Injective C.F := C.regular

theorem D_F (x : A) : C.D (C.F x) = C.F (C.D x) := by
  rw [cartan, map_add, dd, zero_add, cartan, dd, map_zero, add_zero]

theorem i_F (x : A) : C.i (C.F x) = C.F (C.i x) := by
  rw [cartan, map_add, ii, add_zero, cartan, ii, map_zero, zero_add]

theorem cancel (he : C.D x = C.F z) : C.D z = 0 := by
  apply C.reg
  rw [map_zero, ← C.D_F, ← he, dd]

theorem recover (hi : C.i x = 0) (he : C.D x = C.F z) : C.i z = x := by
  apply C.reg
  rw [← C.i_F, ← he, C.cartan x, hi, map_zero, zero_add]

theorem D_contract (hz : C.D z = 0) : C.D (C.i z) = C.F z := by
  rw [cartan, hz, map_zero, add_zero]

theorem inject_closed (hx : C.D x = 0) (hz : C.D z = 0)
    (he : C.i x = C.i z) : x = z := by
  apply C.reg
  rw [← C.D_contract hx, he, C.D_contract hz]

theorem lift (hx : x ∈ C.horizontal k w) : ∃! z, z ∈ C.closed k w ∧ C.i z = x := by
  obtain ⟨_, hi, z, hz, he⟩ := hx
  refine ⟨z, ⟨⟨hz, C.cancel he⟩, C.recover hi he⟩, ?_⟩
  rintro y ⟨⟨_, hy⟩, hi'⟩
  exact C.inject_closed hy (C.cancel he) (hi'.trans (C.recover hi he).symm)

theorem reduce (e : A) : C.i (C.D e) = C.F e - C.D (C.i e) := by
  rw [cartan]
  abel

theorem normalize (h : ExactAt C k w) (hx : x ∈ C.horizontal k w) :
    ∃ e ∈ C.piece k (w - C.d), x = C.F e - C.D (C.i e) := by
  obtain ⟨z, ⟨hz, hzx⟩, _⟩ := C.lift hx
  obtain ⟨e, he, hze⟩ := h z hz
  exact ⟨e, he, by rw [← hzx, hze, C.reduce]⟩

theorem first (hi : ∀ e ∈ C.piece k 0, C.i e = 0)
    (h : ExactAt C k C.d) (hx : x ∈ C.horizontal k C.d) :
    ∃ e ∈ C.piece k 0, x = C.F e := by
  obtain ⟨e, he, hxe⟩ := C.normalize h hx
  rw [sub_self] at he
  exact ⟨e, he, by rw [hxe, hi e he, map_zero, sub_zero]⟩

/-- A boundary relation even with an unrestricted primitive implies exactness. -/
theorem detect {e y : A} (hz : C.D z = 0) (he : C.i z = C.F e + C.D y) : z = C.D e := by
  apply C.reg
  rw [← C.D_contract hz, he, map_add, dd, add_zero, D_F]

theorem contract_mem (hz : z ∈ C.closed k w) : C.i z ∈ C.horizontal k w := by
  obtain ⟨h, he⟩ := hz
  exact ⟨by simpa using C.lower h, C.ii z, z, h, C.D_contract he⟩

end Operators

end TruthMines.Results.AbsoluteFormLifting
