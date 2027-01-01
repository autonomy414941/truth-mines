module

public import TruthMines.Results.BoundedCycleReset.Cycles
public import TruthMines.Core.Automata.LetterCycles.Flow

/-!
# Averaging over a common list of rotations

Take one independent residue for each cycle and rotate by their sum.
The list of residues keeps multiplicities, even when different lists
give the same rotation. The length bound does not use a common period.
-/

@[expose] public section

open Finset TruthMines.Core.Automata TruthMines.Core.Automata.LetterCycles

namespace TruthMines.Results.BoundedCycleReset

variable {Q α ι : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}
    {c : α} {X : ι → Finset Q}

private def cons : (ℕ × List ℕ) ↪ List ℕ where
  toFun p := p.1 :: p.2
  inj' := by rintro ⟨i,u⟩ ⟨j,v⟩ h; simpa using h

private lemma cons_sum (p : ℕ × List ℕ) : (cons p).sum = p.1 + p.2.sum :=
  List.sum_cons

private lemma uniform_aux (H : Decomposition A c X) (s : Finset ι) :
    ∃ U : Finset (List ℕ), (∃ t ∈ U, t.sum = 0) ∧
      (∀ t ∈ U, t.sum ≤ #s * Fintype.card Q) ∧
      ∀ i ∈ s, ∀ x ∈ X i, ∀ F : Finset Q,
        (∑ t ∈ U, if turn A c x t.sum ∈ F then (1:ℚ) else 0) = #U * density (X i) F := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨{[]}, by simp⟩
  | @insert j s hj ih =>
    obtain ⟨U,⟨t,ht,he⟩,hl,ha⟩ := ih
    let V := range #(X j) ×ˢ U
    have hp := card_pos.mpr (H.cycle j).nonempty
    refine ⟨V.map cons,⟨cons (0,t),mem_map.mpr ⟨(0,t),mem_product.mpr
      ⟨mem_range.mpr hp,ht⟩,rfl⟩,by simp [cons_sum,he]⟩,?_,?_⟩
    · intro u hu
      obtain ⟨⟨k,v⟩,hkv,rfl⟩ := mem_map.mp hu
      obtain ⟨hk,hv⟩ := mem_product.mp hkv
      have hk' := (mem_range.mp hk).le.trans (card_le_univ _)
      rw [card_insert_of_notMem hj,Nat.succ_mul,add_comm]
      exact Nat.add_le_add hk' (hl v hv)
    intro i hi x hx F
    simp only [V,sum_map,cons_sum,
      sum_product,card_map,card_product,card_range,Nat.cast_mul]
    rcases mem_insert.mp hi with rfl|hi
    · rw [sum_comm]
      rw [sum_congr (s₁ := U) rfl (fun t _ => (H.cycle i).indicator hx F t.sum)]
      simp [mul_left_comm,mul_assoc]
    have hu (k) : (∑ t ∈ U, if turn A c x (k+t.sum) ∈ F then (1:ℚ) else 0) =
        #U * density (X i) F := by
      simp only [turn_add]
      exact ha i hi _ ((H.cycle i).turn_mem hx k) F
    simp only [hu,sum_const,card_range,nsmul_eq_mul,mul_assoc]

variable [Fintype ι]

structure Grid (A : Automaton Q α) (c : α) (X : ι → Finset Q) (U : Finset (List ℕ)) :
    Prop where
  zero : ∃ t ∈ U, t.sum = 0
  size : ∀ t ∈ U, t.sum ≤ Fintype.card ι * Fintype.card Q
  uniform : ∀ i, ∀ x ∈ X i, ∀ F : Finset Q,
    (∑ t ∈ U, if turn A c x t.sum ∈ F then (1:ℚ) else 0) = #U * density (X i) F

theorem Decomposition.grid (H : Decomposition A c X) : ∃ U, Grid A c X U := by
  obtain ⟨U,hz,hl,ha⟩ := uniform_aux H univ
  rw [card_univ] at hl
  exact ⟨U,hz,hl,fun i => ha i (mem_univ i)⟩

def segment (Q : Type*) [Fintype Q] (c : α) (u : List α) (t : List ℕ) :=
  u ++ List.replicate (Fintype.card Q + t.sum) c

def width (Q ι : Type*) [Fintype Q] [Fintype ι] :=
  (Fintype.card ι + 2) * Fintype.card Q

variable {U : Finset (List ℕ)}

lemma Grid.short (G : Grid A c X U) {u : List α} (hu : u.length ≤ Fintype.card Q)
    {t} (ht : t ∈ U) :
    (segment Q c u t).length ≤ width Q ι := by
  simp only [segment,List.length_append,List.length_replicate,width,add_mul]
  have := G.size t ht
  omega

omit [DecidableEq Q] in
lemma segment_eval (A : Automaton Q α) (c : α) (u : List α) (x : Q) (t : List ℕ) :
    A.eval x (segment Q c u t) = turn A c (land A c u x) t.sum := by
  unfold land
  rw [← turn_add]
  simp [segment,turn]

end TruthMines.Results.BoundedCycleReset
