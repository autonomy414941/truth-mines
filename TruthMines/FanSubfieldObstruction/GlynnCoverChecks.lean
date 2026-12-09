import TruthMines.FanSubfieldObstruction.GlynnOrbitNodes
import TruthMines.FanSubfieldObstruction.GlynnChartMasks
import TruthMines.FanSubfieldObstruction.GlynnCoverRows

/-!
# Exhaustion of the admissible chart by orbit nodes

For each fixed origin, two unions of bit sets cover the direction chart.
The first union consists of directions sharing a forbidden hyperplane with
the origin. Every bit in the second comes with the index of an orbit node
whose two row codes equal the chart coordinates.
-/

namespace TruthMines.FanSubfieldObstruction.GlynnOrbitTable

open GlynnBoundary
namespace Cover
open GlynnChartCover

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def union (f : Nat → BitVec 729) : Nat → BitVec 729
  | 0 => 0
  | n+1 => union f n ||| f n

private theorem exists_of_bit {f : Nat → BitVec 729} (n : Nat) {b : Fin 729}
    (h : (union f n).getLsbD b.val = true) :
    ∃ i, i < n ∧ (f i).getLsbD b.val = true := by
  induction n with
  | zero => simp [union] at h
  | succ n ih =>
    rw [union, BitVec.getLsbD_or, Bool.or_eq_true] at h
    rcases h with hl | hr
    · obtain ⟨i,hi,hb⟩ := ih hl
      exact ⟨i,by omega,hb⟩
    · exact ⟨n,by omega,hr⟩

private def blocked (p : Fin 3) (a : Fin 729) :=
  union (fun s => let k := Fin.ofNat 210 s
                  if (zeros p false k).getLsbD a.val then zeros p true k else 0) 210

private def listed (p : Fin 3) (a : Fin 729) (w : Nat) : BitVec 729 :=
  let i := Fin.ofNat 19272 (w / 729)
  let b := Fin.ofNat 729 w
  if originCode i = origin p a ∧ directionCode i = direction p b then
    BitVec.twoPow 729 b.val else 0

private def nodes (p : Fin 3) (a : Fin 729) : BitVec 729 :=
  let k := p.val*729+a.val
  let start := GlynnCoverRows.start k
  union (fun j => listed p a (GlynnCoverRows.witness (start+j))) (GlynnCoverRows.start (k+1)-start)

private theorem listed_witness {p : Fin 3} {a b : Fin 729} (w : Nat)
    (h : (listed p a w).getLsbD b.val = true) :
    ∃ i, originCode i = origin p a ∧ directionCode i = direction p b := by
  unfold listed at h
  dsimp only at h
  split at h
  · rename_i he
    have hb : b = Fin.ofNat 729 w := by
      simpa [Fin.ext_iff, BitVec.getLsbD_twoPow,b.isLt,eq_comm] using h
    exact ⟨_,he.1,hb ▸ he.2⟩
  · simp at h

private def valid (p : Fin 3) := BitVec.ofNat 729 (2^numDirections p - 1)
private theorem valid_bit : ∀ p (b : Fin 729), b.val < numDirections p →
    (valid p).getLsbD b.val = true := by decide +kernel

private def checked (p : Fin 3) (a : Fin 729) : Prop :=
  (blocked p a ||| nodes p a) &&& valid p = valid p

private instance (p : Fin 3) (a : Fin 729) : Decidable (checked p a) :=
  inferInstanceAs (Decidable (_ = _))

private theorem check_rows : ∀ p a, checked p a := by
  suffices h : ∀ (p : Fin 3) (j : Fin 27) (i : Fin 27),
      checked p (Fin.ofNat 729 (27*j.val + i.val)) by
    intro p a
    let j : Fin 27 := ⟨a.val/27,by have := a.isLt; omega⟩
    let i : Fin 27 := ⟨a.val%27,Nat.mod_lt _ (by decide)⟩
    have he : Fin.ofNat 729 (27*j.val+i.val) = a := by
      apply Fin.ext
      change (27*(a.val/27)+a.val%27)%729 = a.val
      rw [Nat.div_add_mod,Nat.mod_eq_of_lt a.isLt]
    exact he ▸ h p j i
  intro p j
  fin_cases p <;> fin_cases j <;> decide +kernel

theorem complete (p : Fin 3) (a b : Fin 729) (hb : b.val < numDirections p)
    (ha : ∀ s, (zeros p false s).getLsbD a.val = true →
      (zeros p true s).getLsbD b.val ≠ true) :
    ∃ i, originCode i = origin p a ∧ directionCode i = direction p b := by
  have he := congrArg (fun v : BitVec 729 => v.getLsbD b.val) (check_rows p a)
  have hh : (blocked p a).getLsbD b.val = true ∨ (nodes p a).getLsbD b.val = true := by
    simpa [BitVec.getLsbD_and, BitVec.getLsbD_or,valid_bit p b hb] using he
  rcases hh with h | h
  · obtain ⟨i,_,hi⟩ := exists_of_bit _ h
    let s := Fin.ofNat 210 i
    change (if (zeros p false s).getLsbD a.val then zeros p true s else 0).getLsbD b.val = true at hi
    split at hi
    next hu => exact (ha s hu hi).elim
    next => simp at hi
  · obtain ⟨j,_,hj⟩ := exists_of_bit _ h
    exact listed_witness _ hj

end Cover
end TruthMines.FanSubfieldObstruction.GlynnOrbitTable
