module

public import TruthMines.Results.ReadableSwap.Solo

/-!
# Forcing a decision or a new address

After all the fresh workers have run, either one decided or all
of them are fixed at swaps outside J. There are too many workers
for every outside address to have fewer than the new quota.
-/

@[expose] public section

namespace TruthMines.Results.ReadableSwap

open Finset Function
open TruthMines.Core.Distributed.ExecutionCells (Box)

variable {P A V S D : Type} [Fintype P] [LinearOrder P]
  [DecidableEq A] [DecidableEq S] [DecidableEq D]
  {M : Model P A V S D} {B : Box P D} {x y : Cell P A V S D}
  {i p : P} {a : A} {s t : Local D S} {c : Cut P D S} {k n : ℕ}

variable [Fintype A]

namespace Zone

variable (Z : Zone P A V S D)

noncomputable def team := runners Z.M Z.k Z.n Z.x

structure Queue (T : Finset P) (m : A → V) (y : Cell P A V S D) : Prop
    extends Z.Uniform m y where
  waiting : Keeps Z.x y (· ∈ T)
  parked : ∀ i ∈ Z.team, i ∉ T → Parked Z.M Z.J y i

variable {Z} {m : A → V}

theorem finished (hs : Z.n + 1 ≤ Fintype.card A + 1)
    (ht : threshold Z.k (Fintype.card A) ≤ Fintype.card P) (h : Z.Queue ∅ m y) :
    Z.target y := by
  by_cases hd : Done Z.M y
  · exact .inl hd
  refine .inr fun hn => ?_
  let U := (univ : Finset A) \ Z.J
  have he : Z.team ⊆ U.biUnion (writers Z.M y) := by
    intro i hi
    obtain ⟨b,hb,⟨d,hdec⟩ | ⟨a,v,f,hf,ha⟩⟩ := h.parked i hi (notMem_empty _)
    · exact (hd ⟨d,i,b,hb,hdec⟩).elim
    exact mem_biUnion.mpr ⟨a,mem_sdiff.mpr ⟨mem_univ _,ha⟩,mem_writers.mpr ⟨b,hb,v,f,hf⟩⟩
  have hl : Z.team.card ≤ Fintype.card A * quota Z.k (Fintype.card A + 1) := by
    refine (card_le_card he).trans (le_trans (union_bound ?_)
      (Nat.mul_le_mul_right _ (card_le_univ U)))
    intro a ha
    have hh : ¬ quota Z.k Z.n ≤ (writers Z.M y a).card :=
      fun hm => (mem_sdiff.mp ha).2 (hn (mem_covered.mpr hm))
    exact (lt_of_not_ge hh).le.trans (quota_mono (by omega))
  rw [team,runners_size hs ht Z.current.cost Z.current.dim,batch] at hl
  exact Nat.not_succ_le_self _ hl

theorem drive (hs : Z.n + 1 ≤ Fintype.card A + 1)
    (ht : threshold Z.k (Fintype.card A) ≤ Fintype.card P) (g : Z.M.ObstructionFree)
    (T : Finset P) (hT : T ⊆ Z.team) (m : A → V) : Z.Flow (Z.Queue T m) := by
  induction T using Finset.induction_on generalizing m with
  | empty => exact Flow.done fun _ h => finished hs ht h
  | @insert p T hp ih =>
    have hpt := hT (mem_insert_self ..)
    obtain ⟨⟨b,hb⟩,_,hn⟩ := runner hpt Z.J
    let K (y : Cell P A V S D) := Keeps Z.x y (· ∈ T) ∧
      ∀ i ∈ Z.team, i ∉ insert p T → Parked Z.M Z.J y i
    have inv (y z : Cell P A V S D) (h : K y) (eq : ∀ i, i ≠ p → z.box i = y.box i) :
        K z := by
      constructor
      · intro i hi t ht
        have hne : i ≠ p := by rintro rfl; contradiction
        exact (eq i hne).trans (h.1 i hi t ht)
      intro i hi he
      obtain ⟨u,hu,ho⟩ := h.2 i hi he
      exact ⟨u,(eq i (fun e => he (mem_insert.mpr (.inl e)))).trans hu,ho⟩
    refine Flow.restrict (R := Z.Run K p m b) ?_ (Flow.solo g inv hn ?_)
    · intro y h
      exact ⟨h.toUniform,⟨fun i hi => h.waiting i (mem_insert_of_mem hi),h.parked⟩,
        h.waiting p (mem_insert_self ..) b hb⟩
    intro r
    refine Flow.restrict ?_ (ih ((subset_insert ..).trans hT) r)
    rintro y ⟨hu,⟨hw,he⟩,hpark⟩
    refine ⟨hu,hw,fun i hi hne => ?_⟩
    by_cases ep : i = p
    · exact ep.symm ▸ hpark
    exact he _ hi (fun e => hne ((mem_insert.mp e).resolve_left ep))

end Zone

end TruthMines.Results.ReadableSwap
