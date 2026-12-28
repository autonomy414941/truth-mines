module

public import TruthMines.Results.SphericalPoints.Orbits

/-!
# Exact multiplicity of a lifted solution

The stabilizer acts freely and transitively on the preimages in any
one chart. We use its cardinal only when there is a lift, in which
case a bounded region gives a finite nonempty fiber.
-/

@[expose] public section

noncomputable section

open Finset

namespace SphericalPoints

variable {s : Signature} {e : Equation} {x : Slot → ℤ}
variable {f : Chart s e} {u : ℤ × ℤ}

def Stabilizer (f : Chart s e) := {M : Frame // f.move M = f}

def Chart.mult (f : Chart s e) := Nat.card (Stabilizer f)

lemma Lift.stable (h : Lift f u x) (P : Stabilizer f) :
    Lift f (P.val.apply u) x := by
  apply Lift.act
  rw [P.property]
  exact h

lemma Lift.injective (h : Lift f u x) (hn : x .a ≠ 0) :
    Function.Injective (fun M : Stabilizer f => M.val.apply u) := by
  intro M N he
  change M.val.apply u = N.val.apply u at he
  have hm : f.move M.val.inv = f := by
    calc
      _ = (f.move M.val).move M.val.inv := by rw [M.property]
      _ = _ := by rw [Chart.move_mul, Frame.mul_inv, Chart.move_base]
  have hs : f.move (M.val.inv.mul N.val) = f := by
    rw [← Chart.move_mul, hm, N.property]
  have ht : (M.val.inv.mul N.val).apply u = u := by
    rw [Frame.mul_apply, ← he, Frame.inv_cancel]
  have hj := h.free hn hs ht
  apply Subtype.ext
  exact (M.val.mul_base).symm.trans (by rw [← hj, Frame.cancel_mul])

theorem Lift.multiplicity (h : Lift f u x) (hp : Primitive s e x) (hn : x .a ≠ 0)
    (D : Finset (ℤ × ℤ)) (hd : ∀ v, v ∈ D ↔ Lift f v x) : #D = f.mult := by
  let j (M : Stabilizer f) : D := ⟨_,(hd _).mpr (h.stable M)⟩
  have hi : Function.Injective j := by
    intro M N he
    exact h.injective hn (congrArg Subtype.val he)
  have ho : Function.Surjective j := by
    intro v
    obtain ⟨M,hs,hm⟩ := ((hd v.val).mp v.property).transport h hp hn
    exact ⟨⟨M,hs⟩,Subtype.ext hm⟩
  have hc := Nat.card_congr (Equiv.ofBijective j ⟨hi,ho⟩)
  rwa [Nat.card_eq_fintype_card (α := ↥D), Fintype.card_coe, eq_comm] at hc

end SphericalPoints
