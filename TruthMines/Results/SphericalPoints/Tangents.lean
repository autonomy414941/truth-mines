module

public import TruthMines.Results.SphericalPoints.Chart

/-!
# Integral tangent data at a primitive solution

A Bézout vector for the first two coordinates splits the cross product.
All integral choices differ by an integral multiple of the solution.
-/

@[expose] public section

namespace SphericalPoints

variable {s : Signature} {e : Equation} {x y z : Slot → ℤ}

def summand (s : Signature) (e : Equation) (x : Slot → ℤ) (i : Slot) :=
  e.A i * x i^s.p i

def Primitive (s : Signature) (e : Equation) (x : Slot → ℤ) : Prop :=
  IsCoprime (summand s e x .a) (summand s e x .b)

lemma Primitive.cop (h : Primitive s e x) : IsCoprime (x .a) (x .b) := by
  have hd (i : Slot) : x i ∣ summand s e x i :=
    dvd_mul_of_dvd_right (dvd_pow_self _ (s.ppos i).ne') _
  exact (IsCoprime.of_isCoprime_of_dvd_left h (hd .a)).of_isCoprime_of_dvd_right (hd .b)

def dot (u v : Slot → ℤ) := u .a*v .a + u .b*v .b + u .c*v .c

lemma triple_product (u v w : Slot → ℤ) (i : Slot) :
    cross u (cross v w) i = v i * dot u w - w i * dot u v := by
  cases i <;> simp only [cross, Slot.next, Slot.prev, dot] <;> ring

lemma Primitive.bezout (h : Primitive s e x) : ∃ w, dot w x = 1 ∧ dot x w = 1 := by
  obtain ⟨a,b,he⟩ := h.cop
  exact ⟨vec a b 0, by simpa [dot, vec] using he, by simpa [dot, vec, mul_comm] using he⟩

theorem Primitive.tangent (h : Primitive s e x) (he : Relation s e.A x) :
    ∃ y : Slot → ℤ, Tangent s e.A x y := by
  obtain ⟨w,_,hw⟩ := h.bezout
  have hz : dot x (Gradient s e.A x) = 0 := by
    have hh (i : Slot) : x i * Gradient s e.A x i = e.A i * x i^s.p i := by
      rw [Gradient, mul_left_comm, ← pow_succ', Nat.sub_add_cancel (s.ppos i)]
    rw [dot, hh, hh, hh]
    exact he
  refine ⟨cross (Gradient s e.A x) w,fun i => ?_⟩
  rw [triple_product, hz, hw, mul_one, mul_zero, sub_zero]

theorem Primitive.tangent_unique (h : Primitive s e x) (hy : Tangent s e.A x y)
    (hz : Tangent s e.A x z) : ∃ a : ℤ, ∀ i, z i = y i + a * x i := by
  obtain ⟨w,hw,_⟩ := h.bezout
  refine ⟨dot w z - dot w y,fun i => ?_⟩
  have he := congrArg (fun t => cross w t i) ((funext hy).trans (funext hz).symm)
  simp only [triple_product, hw] at he
  linear_combination he

lemma tangent_cast : Tangent s e.A x y ↔ Tangent s (cast e.A) (cast x) (cast y) := by
  unfold Tangent cross Gradient cast
  norm_cast

end SphericalPoints
