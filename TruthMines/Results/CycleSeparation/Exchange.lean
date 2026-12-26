module

public import TruthMines.Results.CycleSeparation.Trade
public import TruthMines.Results.CycleSeparation.PatchTrue
public import TruthMines.Results.CycleSeparation.PatchFalse

/-!
# The cost of the extension

The two blocks normally supply 80 and 64 boxes. After reserving
two successive sections for the short piece, 143 boxes remain.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical
open TruthMines.Results.TriangularCapacity
namespace TruthMines.Results.CycleSeparation

private theorem reserved_combined (s : Bool) (w : Word Bool) :
    Combined (point (reserved s) w) := by
  let f := pair (0 : V) unitV
  by_cases e : s = true ∧ w 1 = true
  · let u := tri (some (f (w 0))) none (some (f (w 2)))
    have hu : Normal u := by
      apply Check.inNormal
      rfl
    refine Or.inl ⟨u,hu,?_⟩
    funext i
    fin_cases i
    · cases h : w 0 <;> simp [h,point,reserved,u,inside,tri,f,pair]
    · simp [point,reserved,u,inside,tri,pair,e.1,e.2]
    · cases h : w 2 <;> simp [h,point,reserved,u,inside,tri,f,pair]
  · refine Or.inr ⟨f (w 0), f (w 1), f (w 2), ?_⟩
    funext i
    fin_cases i
    · cases h : w 0 <;> simp [h,point,reserved,tri,f,pair]
    · cases s <;> cases h : w 1 <;> simp [h,point,reserved,tri,f,pair] at *
    · cases h : w 2 <;> simp [h,point,reserved,tri,f,pair]

namespace Strip

variable {G : Type} [AddCommGroup G] (r : Strip) (p : Word G) (h : G)

def endLetter (a : Bool) : Letter G :=
  some (p (r.order 0) + h, spin (r.z+r.z') (pair 0 unitV a))

def loan : Room G := fun w => ∃ a, r.crossSection p (r.endLetter p h a) w

private theorem send_first (a : Bool) :
    r.send p h 0 (reserved r.y'.isNone 0 a) = r.endLetter p h a := by
  cases a <;> simp [send, reserved, color, tri, pair, endLetter, last, mid, shift]

private theorem send_second (char : h+h = 0) (a : Bool) :
    r.send p h 1 (reserved r.y'.isNone 1 a) =
      place p (r.order 1) (pair (some r.y) r.y' a) := by
  cases a
  · simp [send, reserved, tri, pair, place, outside, extra, spin_zero, last, mid, shift,
      add_assoc,char]
  · cases e : r.y' with
    | none => simp [send, reserved, tri, pair, place]
    | some v =>
      have ne : r.y ≠ v := by simpa [e] using r.hy
      simp [send,reserved,tri,pair,place,e,outside,extra,spin_pair ne,last,mid,shift,add_assoc,char]

private theorem send_third (a : Bool) :
    r.send p h 2 (reserved r.y'.isNone 2 a) =
      place p (r.order 2) (pair (some r.z) (some r.z') a) := by
  cases a <;> simp [send,reserved,tri,pair,place,color,spin_zero,spin_pair r.hz,last,mid,shift]

theorem send_reserved (char : h+h = 0) (a b c : Bool) :
    act r.order (r.send p h) (point (reserved r.y'.isNone) (tri a b c)) =
      r.face p (r.endLetter p h a) b c := by
  funext i
  obtain ⟨i,rfl⟩ := r.order.surjective i
  simp only [act,face,point,Equiv.symm_apply_apply]
  fin_cases i
  · exact r.send_first p h a
  · exact r.send_second p h char b
  · exact r.send_third p h c

theorem loan_sub (char : h+h = 0) {w} (hw : r.loan p h w) : r.patch p h w := by
  obtain ⟨a,b,c,rfl⟩ := hw
  rw [← r.send_reserved p h char]
  exact r.send_patch _ _ char _ (reserved_combined _ _)

def balance : Room G := fun w => r.patch p h w ∧ ¬ r.loan p h w

theorem balance_rate (char : h+h = 0) (nh : h ≠ 0) : Rate (r.balance p h) 143 := by
  have supplies : ∀ s, Nonempty (Supply (Remains s) 143) := by
    rintro (_|_)
    · exact patchFalse
    · exact patchTrue
  obtain ⟨s⟩ := supplies r.y'.isNone
  have tr := s.transport (Q := r.balance p h) r.order (r.send p h) (r.send_inj p h nh) (by
    intro w hw
    refine ⟨r.send_patch p h char w hw.1, ?_⟩
    rintro ⟨a,b,c,he⟩
    rw [← r.send_reserved p h char] at he
    exact hw.2 _ (act_inj (r.send_inj p h nh) he))
  norm_num at tr
  exact tr

end Strip

end TruthMines.Results.CycleSeparation
