module

public import TruthMines.Core.Automata.PermutationWords.Placement.Costs

/-!
# Recording exceptional simultaneous positions

Move one term to a position of low cost. A rise exceeding one in
another term then determines a bad position on the union of the
two supports. The total number of these positions is small, since
we move only from expensive starting positions and the squared
jump of the whole table is bounded.
-/

@[expose] public section

open Finset TruthMines.Core.Automata TruthMines.Core.Automata.PermutationWords

namespace TruthMines.Core.Automata.PermutationWords.Placement

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}
    {s : Finset (Finset Q)} {f : Table Q} {c : Finset Q → ℚ} {B M L P : ℕ}
    {I : Finset Q}

private lemma escape_cost (G : Permutes A) (H : Costs A s f c B M L)
    (hi : I ∈ s) (hc : 0 ≤ c I) (hm : M ≤ L) :
    ∃ (bad : Finset (Finset Q)) (w : Finset Q → List α),
      #bad ≤ M ∧ (∀ U ∈ orbit A I, c I + 1 < f I U → U ∈ bad) ∧
      ∀ U ∈ bad, (w U).length ≤ M ∧ f I (A.image U (w U)) ≤ c I + 1 := by
  classical
  let bad := (orbit A I).filter fun U => c I + 1 < f I U
  have hb : bad ⊆ orbit A I := filter_subset ..
  have hu : #bad ≤ M := by
    have hu : (#bad:ℚ) ≤ ∑ U ∈ bad, f I U := by
      have hh := sum_le_sum (s := bad) (f := fun _ => (1:ℚ)) (g := f I)
        (fun U h => by linarith only [hc,(mem_filter.mp h).2])
      simpa using hh
    have hl := sum_le_sum_of_subset_of_nonneg hb (f := f I)
      (fun U h _ => (H.bounds I hi U h).1)
    exact_mod_cast hu.trans (hl.trans (H.mass _ hi))
  have hl : #bad < #(orbit A I) := by
    by_contra! h
    have he := eq_of_subset_of_card_le hb h
    have h' := H.small I hi (h.trans (hu.trans hm))
    have hg : ∀ U ∈ orbit A I, c I < f I U := by
      intro U hU
      have hU' : U ∈ bad := he.symm ▸ hU
      exact lt_trans (lt_add_one _) (mem_filter.mp hU').2
    have ht := sum_lt_sum_of_nonempty (show (orbit A I).Nonempty from ⟨_,initial _ _⟩) hg
    rw [sum_const,nsmul_eq_mul] at ht
    exact ht.not_ge h'
  have hex (U) (hU : U ∈ bad) :
      ∃ w, w.length ≤ M ∧ f I (A.image U w) ≤ c I + 1 := by
    obtain ⟨w,hw,he⟩ := G.escape (hb hU) bad hl
    exact ⟨w,hw.trans hu,le_of_not_gt (fun h => he (mem_filter.mpr ⟨advance (hb hU) w,h⟩))⟩
  choose! w hw using hex
  exact ⟨bad,w,hu,fun _ h h' => mem_filter.mpr ⟨h,h'⟩,hw⟩

noncomputable def rising (A : Automaton Q α) (f : Table Q) (J : Finset Q)
    (v : List α) := (orbit A J).filter fun V => f J V + 1 < f J (A.image V v)

lemma rising_le {v : List α} (hj : jump A s f v ≤ P) (hi : I ∈ s) :
    #(rising A f I v) ≤ P := by
  let g := fun J V => (f J (A.image V v) - f J V)^2
  have h : (#(rising A f I v):ℚ) ≤ ∑ V ∈ rising A f I v, g I V := by
    have hu : ∀ V ∈ rising A f I v, 1 ≤ g I V := by
      intro V hV
      have hl := (mem_filter.mp hV).2
      have ht : 1 ≤ f I (A.image V v) - f I V := by linarith only [hl]
      exact one_le_pow₀ ht
    simpa using sum_le_sum hu
  have hl : (∑ V ∈ rising A f I v, g I V) ≤ ∑ V ∈ orbit A I, g I V :=
    sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => sq_nonneg _)
  have he : (∑ V ∈ orbit A I, g I V) ≤ jump A s f v :=
    single_le_sum (f := fun J => ∑ V ∈ orbit A J, g J V)
      (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) hi
  exact_mod_cast h.trans (hl.trans (he.trans hj))

/-- If the term being removed is expensive, we can make it cheap
and control every other rise except at a small list of unions. -/
theorem exceptions (G : Permutes A) (H : Costs A s f c B M L)
    (hi : I ∈ s) (hc : 0 ≤ c I) (hm : M ≤ L)
    (hj : ∀ v : List α, v.length ≤ M → jump A s f v ≤ P) :
    ∃ bad : Finset (Finset Q), #bad ≤ #s*(M*P) ∧
      ∀ w : List α, ∃ v : List α, v.length ≤ M ∧ f I (A.image I (w++v)) ≤ c I + 1 ∧
        ∀ J ∈ s, f J (A.image J w) + 1 < f J (A.image J (w++v)) →
          A.image (I ∪ J) w ∈ bad := by
  classical
  obtain ⟨U,p,hu,hh,hp⟩ := escape_cost G H hi hc hm
  let E := fun J V => (rising A f J (p V)).image fun W => V ∪ W
  let D := fun J => U.biUnion (E J)
  refine ⟨s.biUnion D,?_,?_⟩
  · have hd (J) (hJ : J ∈ s) : #(D J) ≤ M*P := by
      refine card_biUnion_le.trans ?_
      have he (V) (hV : V ∈ U) : #(E J V) ≤ P :=
        card_image_le.trans (rising_le (hj _ (hp V hV).1) hJ)
      have ht := sum_le_sum he
      rw [sum_const,nsmul_eq_mul,Nat.cast_id] at ht
      exact ht.trans (Nat.mul_le_mul_right _ hu)
    refine card_biUnion_le.trans ?_
    simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using sum_le_sum hd
  intro w
  by_cases h : c I + 1 < f I (A.image I w)
  · have hv := hh _ (mem_orbit.mpr ⟨w,rfl⟩) h
    refine ⟨p _,(hp _ hv).1,by rw [Automaton.image_append]; exact (hp _ hv).2,?_⟩
    intro J hJ e
    rw [Automaton.image_append] at e
    refine mem_biUnion.mpr ⟨J,hJ,mem_biUnion.mpr ⟨_,hv,Finset.mem_image.mpr
      ⟨A.image J w,mem_filter.mpr ⟨mem_orbit.mpr ⟨w,rfl⟩,e⟩,?_⟩⟩⟩
    exact (Finset.image_union ..).symm
  exact ⟨[],Nat.zero_le _,by simpa using le_of_not_gt h,by simp⟩

end TruthMines.Core.Automata.PermutationWords.Placement
