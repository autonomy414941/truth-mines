module

public import TruthMines.ReadNext.Lower

/-!
# A bank of copies, with free ordinary registers
-/

@[expose] public noncomputable section

namespace TruthMines.ReadNext

open scoped Classical
open Finset Function

variable {A L J : Type} {E : A → A → Prop} {d : ℕ}

abbrev Place (L A J : Type) := (L × A) ⊕ J

/-- Left summands are vertices of the numbered copies. The right
summands are ordinary registers, with no neighbors. -/
def Bank (L J : Type) (E : A → A → Prop) : Place L A J → Place L A J → Prop
  | .inl (i,a), .inl (j,b) => i = j ∧ E a b
  | _, _ => False

theorem NoShort.bank (h : NoShort E d) (L J : Type) : NoShort (Bank L J E) d := by
  intro s ne lt
  classical
  by_contra fail
  push Not at fail
  obtain ⟨i,hi⟩ := ne
  rcases i with ⟨l,a⟩|u
  · let T := s.biUnion fun i => match i with
      | Sum.inl (_,b) => ({b} : Finset A)
      | Sum.inr _ => ∅
    have mem (b : A) : b ∈ T ↔ ∃ j : L, Sum.inl (j,b) ∈ s := by
      constructor
      · intro hb
        obtain ⟨⟨j,x⟩|x,hs,hb⟩ := mem_biUnion.mp hb
        · exact ⟨j,(show b = x from mem_singleton.mp hb).symm ▸ hs⟩
        contradiction
      rintro ⟨j,hj⟩
      exact mem_biUnion.mpr ⟨.inl (j,b),hj,mem_singleton_self _⟩
    have size : T.card ≤ s.card := by
      refine card_biUnion_le.trans ?_
      apply le_trans (sum_le_sum (g := fun _ => 1) ?_) (by simp)
      rintro (⟨j,x⟩|x) _ <;> simp
    obtain ⟨b,hb,hb'⟩ := h T ⟨a,(mem a).mpr ⟨l,hi⟩⟩ (size.trans_lt lt)
    obtain ⟨j,hj⟩ := (mem b).mp hb
    obtain ⟨⟨k,c⟩|u,hc,bad⟩ := fail _ hj
    · exact hb' c ((mem c).mpr ⟨k,hc⟩) bad.2
    exact bad
  obtain ⟨j,_,bad⟩ := fail _ hi
  cases j <;> exact bad

theorem bank_lower {P W D S : Type} [Fintype P] [LinearOrder P] [Fintype D]
    [DecidableEq (Place L A J)] {k : ℕ}
    (h : NoShort E d) (M : Program P D S (Bank L J E) W)
    (hs : M.machine.Safe k) (live : M.machine.WaitFree) (many : k < Fintype.card D) :
    Fintype.card P * (d-1) ≤ k * d :=
  lower (h.bank L J) hs live many

end TruthMines.ReadNext
