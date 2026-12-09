import TruthMines.FanSubfieldObstruction.NrcOrbitNodes
import TruthMines.FanSubfieldObstruction.NrcForbiddenMasks
import TruthMines.FanSubfieldObstruction.NrcCoverData

/-!
# Exhaustion of the admissible three-pivot chart by the 21,585 orbit nodes
-/

set_option autoImplicit false

namespace TruthMines.FanSubfieldObstruction.NrcOrbitTable

open GlynnBoundary GlynnChartCover NrcSecant

namespace Cover

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def union (f : Nat → BitVec 729) : Nat → BitVec 729
  | 0 => 0
  | n + 1 => union f n ||| f n

private theorem exists_of_bit {f : Nat → BitVec 729} (n : Nat) {b : Fin 729}
    (h : (union f n).getLsbD b.val = true) :
    ∃ i, i < n ∧ (f i).getLsbD b.val = true := by
  induction n with
  | zero => simp [union] at h
  | succ n ih =>
    rw [union, BitVec.getLsbD_or, Bool.or_eq_true] at h
    rcases h with hl | hr
    · obtain ⟨i, hi, hb⟩ := ih hl
      exact ⟨i, by omega, hb⟩
    · exact ⟨n, by omega, hr⟩

private def blocked (p : Fin 3) (a : Fin 729) : BitVec 729 :=
  union (fun s => let k := Fin.ofNat 210 s
                  if (nrcZeros p false k).getLsbD a.val then nrcZeros p true k else 0) 210

private def listed (p : Fin 3) (a : Fin 729) (w : Nat) : BitVec 729 :=
  let i := Fin.ofNat 21585 (w / 729)
  let b := Fin.ofNat 729 w
  if nrcOriginCode i = GlynnChartCover.origin p a ∧
      nrcDirectionCode i = GlynnChartCover.direction p b then
    BitVec.twoPow 729 b.val else 0

private def nodes (p : Fin 3) (a : Fin 729) : BitVec 729 :=
  let k := p.val * 729 + a.val
  let st := NrcCoverData.start k
  union (fun j => listed p a (NrcCoverData.witness (st + j)))
    (NrcCoverData.start (k + 1) - st)

private theorem listed_witness {p : Fin 3} {a b : Fin 729} (w : Nat)
    (h : (listed p a w).getLsbD b.val = true) :
    ∃ i : Fin 21585, nrcOriginCode i = GlynnChartCover.origin p a ∧
      nrcDirectionCode i = GlynnChartCover.direction p b := by
  unfold listed at h
  dsimp only at h
  split at h
  · rename_i he
    have hb : b = Fin.ofNat 729 w := by
      simpa [Fin.ext_iff, BitVec.getLsbD_twoPow, b.isLt, eq_comm] using h
    exact ⟨_, he.1, hb ▸ he.2⟩
  · simp at h

private def valid (p : Fin 3) : BitVec 729 := BitVec.ofNat 729 (2 ^ numDirections p - 1)

private theorem valid_bit : ∀ (p : Fin 3) (b : Fin 729), b.val < numDirections p →
    (valid p).getLsbD b.val = true := by
  decide +kernel

private def checked (p : Fin 3) (a : Fin 729) : Prop :=
  (blocked p a ||| nodes p a) &&& valid p = valid p

private instance (p : Fin 3) (a : Fin 729) : Decidable (checked p a) :=
  inferInstanceAs (Decidable (_ = _))

private theorem check_rows : ∀ (p : Fin 3) (a : Fin 729), checked p a := by
  suffices h : ∀ (p : Fin 3) (j : Fin 27) (i : Fin 27),
      checked p (Fin.ofNat 729 (27 * j.val + i.val)) by
    intro p a
    let j : Fin 27 := ⟨a.val / 27, by have := a.isLt; omega⟩
    let i : Fin 27 := ⟨a.val % 27, Nat.mod_lt _ (by decide)⟩
    have he : Fin.ofNat 729 (27 * j.val + i.val) = a := by
      apply Fin.ext
      change (27 * (a.val / 27) + a.val % 27) % 729 = a.val
      rw [Nat.div_add_mod, Nat.mod_eq_of_lt a.isLt]
    exact he ▸ h p j i
  intro p j
  fin_cases p <;> fin_cases j <;> decide +kernel

theorem complete (p : Fin 3) (a b : Fin 729) (hb : b.val < numDirections p)
    (ha : ∀ s : Fin 210, (nrcZeros p false s).getLsbD a.val = true →
      (nrcZeros p true s).getLsbD b.val ≠ true) :
    ∃ i : Fin 21585, nrcOriginCode i = GlynnChartCover.origin p a ∧
      nrcDirectionCode i = GlynnChartCover.direction p b := by
  have he := congrArg (fun v : BitVec 729 => v.getLsbD b.val) (check_rows p a)
  have hh : (blocked p a).getLsbD b.val = true ∨ (nodes p a).getLsbD b.val = true := by
    simpa [BitVec.getLsbD_and, BitVec.getLsbD_or, valid_bit p b hb] using he
  rcases hh with h | h
  · obtain ⟨i, _, hi⟩ := exists_of_bit _ h
    let s := Fin.ofNat 210 i
    change (if (nrcZeros p false s).getLsbD a.val then nrcZeros p true s else 0).getLsbD b.val = true at hi
    split at hi
    next hu => exact (ha s hu hi).elim
    next => simp at hi
  · obtain ⟨j, _, hj⟩ := exists_of_bit _ h
    exact listed_witness _ hj

end Cover
end TruthMines.FanSubfieldObstruction.NrcOrbitTable
