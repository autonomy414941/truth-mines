module

public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Order.Zorn
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

open scoped Classical
namespace TruthMines.Results.LexicographicSpectrum

/-!
## A separating total preorder

We use the algebraic maximal-preorder method for Strassen duality
(compare Zuiddam's thesis, Chapter 2). We only need weak separation.
Keep the comparison of x to y impossible even after a common
nonzero multiplier and a common summand. In a maximal such preorder,
either orientation of a new comparison can be tested using a single
multiplier. If neither orientation is allowed, eliminate the two
multipliers against each other.
-/

namespace Separation

variable {S : Type*} [CommSemiring S] {r : S → S → Prop} {x y a b : S}

structure Compatible (r : S → S → Prop) : Prop where
  refl : ∀ a, r a a
  trans : ∀ {a b c}, r a b → r b c → r a c
  add : ∀ {a b}, r a b → ∀ c, r (a + c) (b + c)
  mul : ∀ {a b}, r a b → ∀ c, r (a * c) (b * c)

theorem Compatible.plus (h : Compatible r) {u v : S}
    (p : r a b) (q : r u v) : r (a+u) (b+v) := by
  apply h.trans (h.add p u)
  rw [add_comm b, add_comm b]
  exact h.add q b

theorem Compatible.times (h : Compatible r) {u v : S}
    (p : r a b) (q : r u v) : r (a*u) (b*v) := by
  apply h.trans (h.mul p u)
  rw [mul_comm b, mul_comm b]
  exact h.mul q b

def Avoids (x y : S) (r : S → S → Prop) : Prop :=
  ∀ c : S, c ≠ 0 → ∀ u, ¬r (c*x+u) (c*y+u)

private def extend (r : S → S → Prop) (a b : S) (v w : S) : Prop :=
  ∃ k u : S, r (v+k*b+u) (w+k*a+u)

private theorem extends_old : r ≤ extend r a b := by
  intro v w h
  exact ⟨0, 0, by simpa using h⟩

private theorem extended (h : Compatible r) (a b : S) : Compatible (extend r a b) where
  refl v := extends_old _ _ (h.refl v)
  trans := by
    rintro v w z ⟨k, u, p⟩ ⟨l, t, q⟩
    refine ⟨k+l, u+t+w, ?_⟩
    convert h.plus p q using 1 <;> ring
  add := by
    rintro v w ⟨k, u, p⟩ c
    refine ⟨k, u, ?_⟩
    convert h.add p c using 1 <;> ring
  mul := by
    rintro v w ⟨k, u, p⟩ c
    refine ⟨k*c, u*c, ?_⟩
    convert h.mul p c using 1 <;> ring

private theorem choose_direction [NoZeroDivisors S]
    (hn : ∀ u v : S, u ≠ 0 → u+v ≠ 0) (h : Compatible r)
    (hx : Avoids x y r) (a b : S) :
    Avoids x y (extend r a b) ∨ Avoids x y (extend r b a) := by
  by_contra! e
  unfold Avoids extend at e
  push Not at e
  obtain ⟨⟨c, hc, u, k, v, p⟩, ⟨f, hf, w, l, z, q⟩⟩ := e
  have hl : l ≠ 0 := by
    rintro rfl
    exact hx f hf (w+z) (by simpa [add_assoc] using q)
  apply hx (c*l+f*k) (hn _ _ (mul_ne_zero hc hl))
    (u*l+v*l+w*k+z*k+k*l*(a+b))
  convert h.plus (h.mul p l) (h.mul q k) using 1 <;> ring

private theorem maximal (h : Compatible r) (hx : Avoids x y r) :
    ∃ z, r ≤ z ∧ Maximal (fun s => Compatible s ∧ Avoids x y s) z := by
  refine zorn_le_nonempty₀ {s | Compatible s ∧ Avoids x y s} ?_ r ⟨h, hx⟩
  intro C hc chain q hq
  let z : S → S → Prop := fun u v => ∃ s ∈ C, s u v
  refine ⟨z, ⟨?_, ?_⟩, fun s hs u v p => ⟨s, hs, p⟩⟩
  · constructor
    · exact fun a => ⟨q, hq, (hc hq).1.refl a⟩
    · rintro a b c ⟨s, hs, p⟩ ⟨t, ht, k⟩
      rcases chain.total hs ht with d|d
      · exact ⟨t, ht, (hc ht).1.trans (d _ _ p) k⟩
      · exact ⟨s, hs, (hc hs).1.trans p (d _ _ k)⟩
    · rintro a b ⟨s, hs, p⟩ c
      exact ⟨s, hs, (hc hs).1.add p c⟩
    · rintro a b ⟨s, hs, p⟩ c
      exact ⟨s, hs, (hc hs).1.mul p c⟩
  · rintro c hc' u ⟨s, hs, p⟩
    exact (hc hs).2 c hc' u p

theorem total_extension [NoZeroDivisors S]
    (hn : ∀ u v : S, u ≠ 0 → u+v ≠ 0) (h : Compatible r) (hx : Avoids x y r) :
    ∃ z, r ≤ z ∧ Compatible z ∧ Avoids x y z ∧ ∀ a b, z a b ∨ z b a := by
  obtain ⟨z, hr, hz⟩ := maximal h hx
  refine ⟨z, hr, hz.1.1, hz.1.2, ?_⟩
  have force (a b : S) (e : Avoids x y (extend z a b)) : z a b := by
    apply hz.le_of_ge ⟨extended hz.1.1 a b, e⟩ extends_old a b
    exact ⟨1, 0, by simp only [one_mul, add_zero, add_comm b a]; exact hz.1.1.refl _⟩
  intro a b
  exact (choose_direction hn hz.1.1 hz.1.2 a b).imp (force a b) (force b a)

end Separation
end TruthMines.Results.LexicographicSpectrum
