module

public import TruthMines.Core.Automata.PermutationWords.Placement.Exceptions

/-!
# Elimination of one support

Only a proper superset of the eliminated support can receive an
exceptional penalty. Such supersets have large orbits. This is the
reason to remove a minimal support at each step.
-/

@[expose] public section

open Finset TruthMines.Core.Automata TruthMines.Core.Automata.PermutationWords

namespace TruthMines.Core.Automata.PermutationWords.Placement

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}
    {s : Finset (Finset Q)} {f : Table Q} {c : Finset Q → ℚ} {B M L P M' t K : ℕ}
    {I : Finset Q} {b : ℚ}

structure Family (A : Automaton Q α) (s : Finset (Finset Q)) (L : ℕ) : Prop where
  union_mem : ∀ I ∈ s, ∀ J ∈ s, I ∪ J ∈ s
  large : ∀ I ∈ s, ∀ J ∈ s, I ⊂ J → L < #(orbit A J)

lemma Family.erase (H : Family A s L) (hi : ∀ J ∈ s, #I ≤ #J) :
    Family A (s.erase I) L := by
  refine ⟨?_,fun X hx Y hy => H.large X (mem_of_mem_erase hx) Y (mem_of_mem_erase hy)⟩
  intro X hx Y hy
  have hx' := mem_of_mem_erase hx
  refine mem_erase.mpr ⟨?_,H.union_mem X hx' Y (mem_of_mem_erase hy)⟩
  intro he
  have hu : X ⊆ I := he ▸ (subset_union_left : X ⊆ X ∪ Y)
  exact (mem_erase.mp hx).1 (eq_of_subset_of_card_le hu (hi X hx'))

def penalty (f : Table Q) (I : Finset Q) (B : ℕ) (bad : Finset (Finset Q)) : Table Q :=
  fun J V => if I ⊂ J ∧ V ∈ bad then (B:ℚ) else f J V

lemma Costs.penalize (H : Costs A s f c B M L) (F : Family A s L)
    (hi : I ∈ s) (bad : Finset (Finset Q)) (hm : M + #bad * B ≤ M') :
    Costs A (s.erase I) (penalty f I B bad) c B M' L := by
  constructor
  · intro J hJ V hv
    unfold penalty
    split
    · exact ⟨Nat.cast_nonneg _,le_rfl⟩
    exact H.bounds J (mem_of_mem_erase hJ) V hv
  · intro J hJ
    have hu (V) (hv : V ∈ orbit A J) :
        penalty f I B bad J V ≤ f J V + if V ∈ bad then (B:ℚ) else 0 := by
      unfold penalty
      split
      · rename_i h
        rw [ite_eq_left h.2]
        exact le_add_of_nonneg_left (H.bounds J (mem_of_mem_erase hJ) V hv).1
      exact le_add_of_nonneg_right (by split <;> positivity)
    have he := sum_le_sum hu
    rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul] at he
    have hl : #((orbit A J).filter (fun V => V ∈ bad)) ≤ #bad :=
      card_le_card (fun _ h => (mem_filter.mp h).2)
    refine he.trans ((add_le_add (H.mass J (mem_of_mem_erase hJ)) ?_).trans
      (show (M:ℚ)+#bad*B ≤ M' by exact_mod_cast hm))
    exact_mod_cast Nat.mul_le_mul_right B hl
  intro J hJ hj
  have hh : ¬ I ⊂ J := fun h => hj.not_gt (F.large I hi J (mem_of_mem_erase hJ) h)
  simpa only [penalty,hh,false_and,ite_false] using H.small J (mem_of_mem_erase hJ) hj

theorem eliminate (G : Permutes A) (H : Costs A s f c B M L)
    (F : Family A s L) (hi : I ∈ s) (hmin : ∀ J ∈ s, #I ≤ #J)
    (hc : 0 ≤ c I) (hm : M ≤ L) (hb : b ≤ B)
    (hk : #s ≤ K) (hm' : M + #s*(M*P)*B ≤ M')
    (hj : ∀ v : List α, v.length ≤ M → jump A s f v ≤ P)
    (ht : Floor A s f (t+M) b) :
    ∃ g, Costs A (s.erase I) g c B M' L ∧
      Floor A (s.erase I) g t (b-c I-K) := by
  classical
  obtain ⟨bad,hu,hw⟩ := exceptions G H hi hc hm hj
  let g := penalty f I B bad
  have H' : Costs A (s.erase I) g c B M' L := H.penalize F hi bad
    ((Nat.add_le_add_left (Nat.mul_le_mul_right _ hu) _).trans hm')
  refine ⟨g,H',?_⟩
  intro w hlen
  have hg (J) (hJ : J ∈ s.erase I) :
      0 ≤ g J (A.image J w) := (H'.bounds J hJ _ (mem_orbit.mpr ⟨w,rfl⟩)).1
  by_cases he : ∃ J ∈ s.erase I, I ⊂ J ∧ A.image J w ∈ bad
  · obtain ⟨J,hJ,hj'⟩ := he
    have h := single_le_sum (f := fun J => g J (A.image J w)) hg hJ
    apply le_trans _ h
    change _ ≤ penalty _ _ _ _ _ _
    rw [penalty,ite_eq_left hj']
    linarith only [hb,hc,Nat.cast_nonneg (α := ℚ) K]
  obtain ⟨v,hv,hl,hr⟩ := hw w
  have hu' (J) (hJ : J ∈ s.erase I) :
      f J (A.image J (w++v)) ≤ g J (A.image J w) + 1 := by
    obtain ⟨hne,hJ'⟩ := mem_erase.mp hJ
    have hle : f J (A.image J w) ≤ g J (A.image J w) := by
      unfold g penalty
      split
      · exact (H.bounds J hJ' _ (mem_orbit.mpr ⟨w,rfl⟩)).2
      exact le_rfl
    refine le_trans (le_of_not_gt ?_) (add_le_add_left hle 1)
    intro h
    have hne' : I ∪ J ≠ I := by
      intro e
      have hh : J ⊆ I := e ▸ (subset_union_right : J ⊆ I ∪ J)
      exact hne (eq_of_subset_of_card_le hh (hmin J hJ'))
    exact he ⟨I ∪ J,mem_erase.mpr ⟨hne',F.union_mem _ hi _ hJ'⟩,
      Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_left,Ne.symm hne'⟩,hr _ hJ' h⟩
  have hsum := sum_le_sum hu'
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at hsum
  have hfloor := ht (w++v) (by rw [List.length_append]; omega)
  rw [total,← add_sum_erase _ _ hi] at hfloor
  have hcard : (#(s.erase I):ℚ)+1 ≤ K := by
    exact_mod_cast (card_erase_add_one hi).trans_le hk
  unfold total
  linarith only [hfloor,hcard,hl,hsum]

end TruthMines.Core.Automata.PermutationWords.Placement
