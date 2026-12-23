module

public import TruthMines.OddTrace.AtRoot

/-!
# Matching evaluations in the two sheets of a quadratic field

If two maps from a common field take one element to two proposed
values then those values vanish simultaneously. For the two choices
of the root of a quadratic polynomial this relates all rational
expressions over the original field.
-/

@[expose] public section


namespace TruthMines.OddTrace


noncomputable section

namespace Twist

namespace Graph

variable {M L : Type*} [Field M] [Field L]

def Match (f g : M →+* L) (x y : L) : Prop := ∃ z, f z = x ∧ g z = y

namespace Match

variable {f g : M →+* L} {x y X Y : L}

theorem zero_iff (h : Match f g x y) : x = 0 ↔ y = 0 := by
  obtain ⟨t,rfl,rfl⟩ := h
  rw [map_eq_zero_iff _ f.injective,map_eq_zero_iff _ g.injective]

theorem add (h : Match f g x y) (h' : Match f g X Y) : Match f g (x+X) (y+Y) := by
  obtain ⟨a,rfl,rfl⟩ := h
  obtain ⟨b,rfl,rfl⟩ := h'
  exact ⟨a+b,map_add f a b,map_add g a b⟩

theorem sub (h : Match f g x y) (h' : Match f g X Y) : Match f g (x-X) (y-Y) := by
  obtain ⟨a,rfl,rfl⟩ := h
  obtain ⟨b,rfl,rfl⟩ := h'
  exact ⟨a-b,map_sub f a b,map_sub g a b⟩

theorem mul (h : Match f g x y) (h' : Match f g X Y) : Match f g (x*X) (y*Y) := by
  obtain ⟨a,rfl,rfl⟩ := h
  obtain ⟨b,rfl,rfl⟩ := h'
  exact ⟨a*b,map_mul f a b,map_mul g a b⟩

theorem div (h : Match f g x y) (h' : Match f g X Y) : Match f g (x/X) (y/Y) := by
  obtain ⟨a,rfl,rfl⟩ := h
  obtain ⟨b,rfl,rfl⟩ := h'
  exact ⟨a/b,map_div₀ f a b,map_div₀ g a b⟩

theorem pow (h : Match f g x y) (n : ℕ) : Match f g (x^n) (y^n) := by
  obtain ⟨a,rfl,rfl⟩ := h
  exact ⟨a^n,map_pow f a n,map_pow g a n⟩

theorem two : Match f g 2 2 := ⟨2,map_ofNat f 2,map_ofNat g 2⟩

universe u

theorem quadratic {F : Type u} [Field F] (i j : F →+* L) [CharZero L]
    {w : F} (hd : ¬ IsSquare (w^2-4))
    (hx : x^2+1 = i w*x) (hy : y^2+1 = j w*y) :
    ∃ (K : Type u) (_ : Field K) (u v : K →+* L),
      (∀ a : F, Match u v (i a) (j a)) ∧ Match u v x y := by
  let d := w^2-4
  let _ : Fact (¬ IsSquare d) := ⟨hd⟩
  have hsq {t : L} (f : F →+* L) (ht : t^2+1 = f w*t) :
      (2*t-f w)^2 = algebraMap L L (f d) := by
    change _ = f (w^2-4)
    rw [map_sub,map_pow,map_ofNat]
    linear_combination 4*ht
  let u := extend i (hsq i hx)
  let v := extend j (hsq j hy)
  have h : ∀ a : F, Match u v (i a) (j a) := by
    intro a
    exact ⟨⟨a,0⟩,by simp [u,extend_apply],by simp [v,extend_apply]⟩
  have he : Match u v (2*x-i w) (2*y-j w) :=
    ⟨⟨0,1⟩,by simp [u,extend_apply],by simp [v,extend_apply]⟩
  refine ⟨QuadraticAlgebra F d 0,inferInstance,u,v,h,?_⟩
  have eq := (he.add (h w)).div two
  rwa [sub_add_cancel,sub_add_cancel,mul_div_cancel_left₀ _ two_ne_zero,
    mul_div_cancel_left₀ _ two_ne_zero] at eq

end Match

end Graph

end Twist

end

end TruthMines.OddTrace
