module

public import TruthMines.Results.BlackwellTrim.Labels

/-!
# Sending the final intersection on the remaining positions

After decoding the two labels, both terminals know which
positions to omit, even if an observer of the public output
does not. Their last words are indexed by the same set.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Payload.Trim

open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel.Feedback Finset Real Feedback
open scoped Classical BigOperators
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

variable {n m j k t : ℕ}

def test (W : SetOf n) (t : ℕ) (S : SetOf n) : Word Bool t :=
  if h : W.card = t then fun v ↦ decide (((equivFinOfCardEq h).symm v).val ∈ S)
  else fun _ ↦ false

private theorem tested {W : SetOf n} {i : Fin n} (hw : W.card = t) (hi : i ∈ W) :
    ∃ v, ∀ S : SetOf n, test W t S v = decide (i ∈ S) := by
  refine ⟨equivFinOfCardEq hw ⟨i,hi⟩,fun S ↦ ?_⟩
  simp [test,hw]

variable (q : Slots n j k) (U : SetOf n)

def remaining (a b : Msg n m) := U \ (q.marks U a ∪ q.marks U b)

theorem remain_card (hu : U.card = m+j) (hj : j ≤ m) (hk : k ≤ j)
    {a b : Msg n m} (h : block a ∪ block b = U) :
    (remaining q U a b).card = m-j+2*k := by
  have ha : block a ⊆ U := h ▸ subset_union_left
  have hb : block b ⊆ U := h ▸ subset_union_right
  have hs : q.marks U a ∪ q.marks U b ⊆ U :=
    union_subset ((q.sub U a).trans sdiff_subset) ((q.sub U b).trans sdiff_subset)
  have hd : Disjoint (q.marks U a) (q.marks U b) :=
    disjoint_left.mpr fun _ hi hi' ↦ (mem_sdiff.mp (q.sub U a hi)).2 (inside q U h hi')
  rw [remaining,card_sdiff_of_subset hs,card_union_of_disjoint hd,hu,
    q.mark_count U (amount hu ha),q.mark_count U (amount hu hb)]
  omega

def send (z : Msg n m × Label n j k) :=
  test (U \ (q.marks U z.1 ∪ z.2.1)) (m-j+2*k) (block z.1)

def transcript (a b : Msg n m) :=
  output (send q U (a,label q U b)) (send q U (b,label q U a))

theorem identify (hu : U.card = m+j) (hj : j ≤ m) (hk : k ≤ j)
    {a b c : Msg n m} (hb : block a ∪ block b = U) (hc : block a ∪ block c = U)
    (he : label q U b = label q U c) (ht : transcript q U a b = transcript q U a c) :
    b = c := by
  refine unique q U (amount hu (show block b ⊆ U from hb ▸ subset_union_right)) ?_ he
  have hm : q.marks U b = q.marks U c := congrArg Prod.fst he
  ext i
  by_cases ha : i ∈ block a
  · by_cases hi : i ∈ q.marks U b
    · have h₁ := (mem_sdiff.mp (q.sub U b hi)).2
      have h₂ := (mem_sdiff.mp (q.sub U c (hm ▸ hi))).2
      simp [h₁,h₂]
    have hi' : i ∈ remaining q U a b := by
      refine mem_sdiff.mpr ⟨hb ▸ mem_union_left _ ha,?_⟩
      exact fun h ↦ (mem_union.mp h).elim
        (fun h' ↦ (mem_sdiff.mp (q.sub U a h')).2 ha) hi
    obtain ⟨v,hv⟩ := tested (remain_card q U hu hj hk hb) hi'
    have hh := congrFun ht v
    unfold transcript output send label at hh
    dsimp only at hh
    rw [← hm,union_comm (q.marks U b) (q.marks U a)] at hh
    unfold remaining at hv
    simpa only [hv,ha,decide_true,Bool.true_and,decide_eq_decide] using hh
  simpa only [mem_union,ha,false_or] using Finset.ext_iff.mp (hb.trans hc.symm) i

end TruthMines.BMC.Payload.Trim
