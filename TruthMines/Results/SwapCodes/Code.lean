module

public import TruthMines.Results.SwapCodes.Separation

/-!
# A code with an additional word for the initial memory

Fix one process. Its solo run on a constant input can be replayed
when every other process proposes a different common value. The
ending word is the same. In the distance argument we choose that
common value separately for each pair of words, so even the initial
word has distance at least n−1 from every solo outcome.
-/

@[expose] public section

namespace TruthMines.Results.SwapCodes

open Finset Function
open MixedHammingCodes.BinarySections

namespace Protocol

variable {n b t q : ℕ} {S C : Type} {M : Protocol n b t q S C}
  {x y : State n b t S} {i j : Fin n} {v z : Fin q}

theorem witness (hs : M.Safe) (ht : M.SoloTerminating) (i : Fin n)
    (d : Option (Fin q)) :
    ∃ a : Word b t, ∀ e : Fin q, ∃ x,
      x.mem = a ∧ M.Forced x (d.getD e) ∧ ∀ j, j ≠ i → x.pc j = M.start j e := by
  cases d with
  | none =>
    exact ⟨M.initial,fun e => ⟨M.first (fun _ => e),rfl,
      ⟨_,M.reached_first _,.inl (fun _ => rfl)⟩,fun _ _ => rfl⟩⟩
  | some v =>
    let u : Fin n → Fin q := fun _ => v
    obtain ⟨w,z,ret⟩ := ht u _ (M.reached_first u) i
    obtain ⟨_,eq⟩ := (hs u _ ((M.reached_first u).solo i w) i z ret).1
    change v = z at eq
    subst z
    refine ⟨(M.solo (M.first u) i w).mem,?_⟩
    intro e
    let r : Fin n → Fin q := update (fun _ => e) i v
    obtain ⟨mem,pc⟩ := M.solo_copy (i := i) (x := M.first r) (y := M.first u) w rfl
      (by simp [first,r,u])
    refine ⟨_,mem,⟨r,(M.reached_first r).solo i w,.inr ⟨i,?_⟩⟩,?_⟩
    · exact (congrArg (M.output i) pc).trans ret
    intro j ne
    rw [M.untouched _ _ ne]
    simp [first,r,ne]

theorem distinguish (hq : 2 ≤ q) {a d : Option (Fin q)} (ne : a ≠ d) :
    ∃ e, a.getD e ≠ d.getD e := by
  have : Nontrivial (Fin q) := Fintype.one_lt_card_iff_nontrivial.mp (by simpa)
  cases a <;> cases d
  · contradiction
  · exact exists_ne _
  · obtain ⟨e,he⟩ := exists_ne (show Fin q from ‹Fin q›)
    exact ⟨e,he.symm⟩
  exact ⟨⟨0,by omega⟩,by simpa using ne⟩

theorem code (hn : 2 ≤ n) (hq : 2 ≤ q) (hs : M.Safe) (ht : M.SoloTerminating) :
    HasCode b t (n-1) (q+1) := by
  let i : Fin n := ⟨0,by omega⟩
  let key : Fin (q+1) ≃ Option (Fin q) := (Fintype.equivFinOfCardEq (by simp)).symm
  choose w hw using witness hs ht i
  refine ⟨fun a => w (key a),?_⟩
  intro a d ne
  obtain ⟨e,sep⟩ := distinguish hq (key.injective.ne ne)
  obtain ⟨x,mem,f,g⟩ := hw (key a) e
  obtain ⟨y,mem',f',g'⟩ := hw (key d) e
  have h := separation hs ht f f' sep (univ.erase i) (by
    intro j hj
    have ne := (mem_erase.mp hj).1
    exact (g j ne).trans (g' j ne).symm)
  simpa [mem,mem'] using h

end Protocol

end TruthMines.Results.SwapCodes
