import TruthMines.SquarefulTriples.Squareful
import TruthMines.Core.NumberTheory.AbcCounting.Triples

/-!
# Primitive triples of positive squareful numbers

Triples are ordered. The height bound is inclusive on the sum.
-/

open Finset TruthMines.Core.NumberTheory ABC.Effective TruthMines.Core.NumberTheory.AbcCounting

noncomputable section

namespace SquarefulTriples

namespace Form
export TruthMines.Core.NumberTheory.Campana.Form (ext)
end Form

def key (t : RawTriple) : Form :=
  ⟨part t.1,part t.2.1,part t.2.2,part_pos _,part_pos _,part_pos _⟩

def Form.Reduced (f : Form) := Squarefree f.a ∧ Squarefree f.b ∧ Squarefree f.c

lemma key_reduced (t : RawTriple) : (key t).Reduced :=
  ⟨part_squarefree _,part_squarefree _,part_squarefree _⟩

def Good (t : RawTriple) : Prop :=
  Admissible t ∧ Squareful t.1 ∧ Squareful t.2.1 ∧ Squareful t.2.2

def triples (B : ℝ) : Finset RawTriple := by
  classical
  let s := range (⌊B⌋₊+1)
  exact (s ×ˢ s ×ˢ s).filter fun t => Good t ∧ (t.2.2 : ℝ) ≤ B

lemma mem_triples {B : ℝ} {t : RawTriple} :
    t ∈ triples B ↔ Good t ∧ (t.2.2 : ℝ) ≤ B := by
  classical
  rw [triples,mem_filter,and_iff_right_of_imp]
  rintro ⟨⟨ht,_⟩,h⟩
  have hc := Nat.le_floor h
  have he := ht.2.2.1
  simp only [mem_product,mem_range]
  omega

def Form.fiber (f : Form) (B : ℝ) := (triples B).filter fun t => key t = f

lemma Form.mem_fiber {f : Form} {B : ℝ} {t : RawTriple} :
    t ∈ f.fiber B ↔ Good t ∧ (t.2.2 : ℝ) ≤ B ∧ key t = f := by
  rw [fiber,mem_filter,mem_triples,and_assoc]

lemma Form.fiber_empty {f : Form} (h : ¬f.Reduced) (B : ℝ) : f.fiber B = ∅ := by
  apply eq_empty_of_forall_notMem
  intro t ht
  have he := (mem_fiber.mp ht).2.2
  exact h (he ▸ key_reduced t)

end SquarefulTriples
