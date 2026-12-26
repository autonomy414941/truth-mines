module

public import TruthMines.Results.CycleSeparation.Shapes

/-!
# Orienting the two fixed sides

A binary transvection sends the first nonzero label to a prescribed
nonzero difference. Use the same linear change in the three coordinates
of a regular block and translations with zero sum. The second copy of
the middle axis can be relabelled independently.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical
open TruthMines.Results.TriangularCapacity
namespace TruthMines.Results.CycleSeparation

def spin (v x : V) : V :=
  let f := if v.1 ≠ 0 then x.1 else if v.2.1 ≠ 0 then x.1+x.2.1 else x.1+x.2.2
  if v = 0 ∨ f = 0 then x else x + (unitV + v)

set_option maxHeartbeats 600000 in
theorem spin_add (v x y : V) : spin v (x+y) = spin v x + spin v y :=
  (by decide +kernel : ∀ a b c : V, spin a (b+c) = spin a b + spin a c) v x y

theorem spin_inj (v : V) : Function.Injective (spin v) :=
  Function.LeftInverse.injective (g := spin v)
    ((by decide +kernel : ∀ a b : V, spin a (spin a b) = b) v)

theorem spin_zero (v : V) : spin v 0 = 0 :=
  (by decide +kernel : ∀ a : V, spin a 0 = 0) v

theorem spin_pair {x y : V} (h : x ≠ y) : spin (x+y) unitV + x = y :=
  (by decide +kernel : ∀ a b : V, a ≠ b → spin (a+b) unitV + a = b) x y h

namespace Strip

def color (r : Strip) (i : D) (v : V) : V :=
  spin (r.z+r.z') v + tri 0 r.z r.z i

def extra (r : Strip) (v : V) : V :=
  spin (r.y + r.y'.getD 0) v + r.y

theorem color_inj (r : Strip) (i : D) : Function.Injective (r.color i) :=
  fun _ _ h => spin_inj _ (add_right_cancel h)

theorem extra_inj (r : Strip) : Function.Injective r.extra :=
  fun _ _ h => spin_inj _ (add_right_cancel h)

def recolor (r : Strip) (w : Word Small) (i : D) : Small :=
  (w i).map (r.color i)

theorem color_normal (r : Strip) {w : Word Small} (h : Normal w) : Normal (r.recolor w) := by
  have E (i) : r.recolor w i = none ↔ w i = none := by simp [recolor]
  refine ⟨⟨?_,?_⟩,fun i j a b => h.2 i j ((E _).mp a) ((E _).mp b)⟩
  · obtain ⟨i,p⟩ := h.1.1
    exact ⟨i,mt (E i).mp p⟩
  · intro hn
    have H (i) : w i ≠ none := mt (E i).mpr (hn i)
    have W (i) : (r.recolor w i).getD 0 = r.color i ((w i).getD 0) := by
      have := H i
      cases h' : w i <;> simp [h',recolor] at this ⊢
    have ne := h.1.2 H
    rw [sum_tri] at ne ⊢
    simp_rw [W,color]
    simp only [tri, show (1 : D) ≠ 0 by decide, show (2 : D) ≠ 0 by decide,
      show (2 : D) ≠ 1 by decide, ite_false, ite_true, add_zero,
      ← add_assoc]
    have hn' := (spin_inj (r.z+r.z')).ne ne
    rw [spin_zero,spin_add,spin_add] at hn'
    intro eq
    apply hn'
    convert eq using 1
    rw [← add_zero (spin _ _ + spin _ _ + spin _ _), ← twiceV r.z]
    ac_rfl

end Strip

end TruthMines.Results.CycleSeparation
