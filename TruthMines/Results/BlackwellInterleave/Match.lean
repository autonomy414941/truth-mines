module

public import TruthMines.Results.BlackwellInterleave.Tags

/-!
# Layout for the second rearrangement

Attach one singleton to each pair with opposite right mark. Every
additional singleton in the layout is an ordinary gap. At fixed
count the resulting source splits as a product of the constrained
combinations and an independent word of gaps.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Corner.Interleave

open Finset Filter Real
open scoped Classical

namespace Second

open Lists Tags
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

variable {k r : ℕ} (h : Fin (k+1))

abbrev Slots (k r : ℕ) := Fin k ⊕ Fin r

def rule (r : ℕ) : Layout (Fin k) (Slots k r) := fun u v ↦
  weight u = h.val ∧ (∀ i, u i ↔ ¬ v (.inl i)) ∧ ∀ j, ¬ v (.inr j)

theorem sizes (u v) (hu : rule h r u v) : weight u = h.val ∧ weight v = k - h.val := by
  refine ⟨hu.1,?_⟩
  have he : weight v = weight (fun i ↦ ¬ u i) := by
    rw [weight_sum,Fintype.sum_sum_type,weight_sum]
    have hz : ∑ j, (if v (.inr j) then 1 else (0 : ℕ)) = 0 := by
      apply sum_eq_zero
      exact fun j _ ↦ ite_eq_right (hu.2.2 j)
    rw [hz,add_zero]
    apply sum_congr rfl
    intro i _
    simp only [hu.2.1,not_not]
  rw [he,← hu.1]
  unfold weight
  rw [Fintype.card_subtype_compl,Fintype.card_fin]

abbrev Boxes (k r : ℕ) := Positions (Fin k) (Slots k r) Cell Spot

private def place (w : Plain h × Word Hole r) : Boxes k r :=
  (fun i ↦ (combine (w.1.val i)).1,
    Sum.elim (fun i ↦ (combine (w.1.val i)).2) (fun j ↦ .inr (w.2 j)))

private theorem place_mem (w : Plain h × Word Hole r) :
    layout inPair inSpot (rule h r) (place h w) := by
  have he : inPair ∘ (place h w).1 = inside ∘ w.1.val :=
    funext fun _ ↦ propext (combine_left _)
  refine ⟨?_,?_,fun _ ↦ Bool.false_ne_true⟩
  · rw [he]
    exact congrArg Fin.val w.1.property
  · intro i
    change inPair (combine _).1 ↔ ¬ inSpot (combine _).2
    rw [combine_left,combine_right,not_not]

private theorem place_inj : Function.Injective (place h (r := r)) := by
  intro w v hw
  have hl := congrArg Prod.fst hw
  have hr := congrArg Prod.snd hw
  apply Prod.ext
  · apply Subtype.ext
    funext i
    apply combine_inj
    exact Prod.ext (congrFun hl i) (congrFun hr (.inl i))
  · funext j
    exact Sum.inr_injective (congrFun hr (.inr j))

private theorem covers (z : Boxes k r) (hz : layout inPair inSpot (rule h r) z) :
    ∃ w, place h w = z := by
  choose v hv using fun i ↦ combine_cover (z.1 i) (z.2 (.inl i)) (hz.2.1 i)
  have he (j : Fin r) : ∃ t, Sum.inr t = z.2 (.inr j) := by
    have hh : ¬inSpot (z.2 (.inr j)) := hz.2.2 j
    cases hj : z.2 (.inr j) <;> simp [hj,inSpot] at hh ⊢
  choose t ht using he
  have hl : level inside v = h := by
    have hm : inside ∘ v = inPair ∘ z.1 := by
      funext i
      change inside (v i) = _
      rw [inside,← propext (combine_left (v i)),hv]
      rfl
    apply Fin.ext
    change weight (inside ∘ v) = _
    rw [hm]
    exact hz.1
  refine ⟨(⟨v,hl⟩,t),Prod.ext (funext fun i ↦ congrArg Prod.fst (hv i)) ?_⟩
  funext j
  cases j with
  | inl i => exact congrArg Prod.snd (hv i)
  | inr i => exact ht i

private def placement (r : ℕ) :
    Plain h × Word Hole r ≃ Subtype (layout inPair inSpot (rule h r)) :=
  branchEquiv (place h) (place_inj h) (place_mem h) (covers h)

theorem positive (r : ℕ) (hn : Nonempty (Plain h)) : ∃ u v, rule h r u v := by
  let w := Classical.arbitrary (Plain h × Word Hole r)
  exact ⟨_,_,place_mem h w⟩

private theorem left (r : ℕ) :
    Same (placement h r)
      (Prod.map (piece (level inside) h (block k cx)) (block r gx))
      (branch (layout inPair inSpot (rule h r)) (view _ _ px nx)) := by
  intro w v
  change _ ↔ view _ _ px nx (place h w) = view _ _ px nx (place h v)
  simp only [view,atIndices,Prod.map,Prod.mk.injEq,place,cx,piece,branch,block,
    Function.comp_apply,funext_iff,Sum.forall,Sum.elim_inl,Sum.elim_inr,forall_and]
  simp [nx,and_assoc]

private theorem right (r : ℕ) :
    Same (placement h r)
      (Prod.map (piece (level inside) h (block k cy)) (block r gy))
      (branch (layout inPair inSpot (rule h r)) (view _ _ py ny)) := by
  intro w v
  change _ ↔ view _ _ py ny (place h w) = view _ _ py ny (place h v)
  simp only [view,atIndices,Prod.map,Prod.mk.injEq,place,cy,piece,branch,block,
    Function.comp_apply,funext_iff,Sum.forall,Sum.elim_inl,Sum.elim_inr,forall_and]
  simp [ny,and_assoc]

theorem earn (r : ℕ) {d : ℝ} (hn : Nonempty (Marked h))
    (p : Profit (piece (level paired) h (block k tx)) (piece (level paired) h (block k ty)) d) :
    Profit (branch (layout inPair inSpot (rule h r)) (view _ _ px nx))
      (branch (layout inPair inSpot (rule h r)) (view _ _ py ny)) (d + r*gapGain) := by
  have := plain_nonempty hn
  have := Nonempty.map (placement h r) inferInstance
  exact ((untag hn p).product (ordinary_gap.repeat r)).relabel (left h r).symm (right h r).symm

end Second

end TruthMines.BMC.Corner.Interleave
