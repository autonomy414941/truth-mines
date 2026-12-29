module

public import TruthMines.Results.SquarefulTriples.Fourfold
public import TruthMines.Results.SquarefulTriples.ConicMain

/-!
# The conic coefficient and its positivity on represented triples
-/

open Finset TruthMines.Core.NumberTheory ABC.Effective

@[expose] public noncomputable section

namespace SquarefulTriples.Form

variable {f : Form} {X : ℝ} {t : RawTriple}

/-- Quarter of the signed density for a squarefree coefficient triple.
Insoluble conics and non-squarefree labels are given mass zero. -/
def coefficient (f : Form) : ℝ := by
  classical
  exact if h : f.Reduced ∧ Nonempty (Seed f) then (Classical.choice h.2).leading / 4 else 0

lemma coefficient_nonneg (f : Form) : 0 ≤ f.coefficient := by
  unfold coefficient
  split
  · exact div_nonneg (Seed.leading_nonneg _) (by norm_num)
  · exact le_rfl

lemma represented_seed (ht : Good t) (he : key t = f) : f.Reduced ∧ Nonempty (Seed f) := by
  subst f
  obtain ⟨h,h',_⟩ := lift_valid ht (false,false)
  exact ⟨key_reduced _,small_seed h h'⟩

lemma Seed.classes_nonempty (s : Seed f) (hX : 0 < X)
    (ht : (f.fiber (X^4)).Nonempty) : s.classes.Nonempty := by
  by_contra! h
  have he : #(s.samples X) = 0 := by
    rw [s.sample_card]
    exact sum_eq_zero fun i _ => False.elim
      ((nonempty_iff_ne_empty.mp (show s.classes.Nonempty from ⟨i.val,i.property⟩)) h)
  have hl := f.four_le X
  have hu := s.sample_upper hX
  have hh := card_pos.mpr ht
  omega

lemma coefficient_pos (hX : 0 < X) (ht : t ∈ f.fiber (X^4)) : 0 < f.coefficient := by
  obtain ⟨h,_,he⟩ := mem_fiber.mp ht
  have h' := represented_seed h he
  rw [coefficient,dite_eq_left h']
  let s := Classical.choice h'.2
  exact div_pos (s.leading_pos (s.classes_nonempty hX ⟨t,ht⟩)) (by norm_num)

lemma no_seed_empty (h : ¬(f.Reduced ∧ Nonempty (Seed f))) (B : ℝ) : f.fiber B = ∅ := by
  apply eq_empty_of_forall_notMem
  intro t ht
  obtain ⟨ht,_,he⟩ := mem_fiber.mp ht
  exact h (represented_seed ht he)

end SquarefulTriples.Form
