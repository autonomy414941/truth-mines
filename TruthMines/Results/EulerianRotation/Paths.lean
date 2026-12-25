module

public import TruthMines.Results.EulerianRotation.Residues

/-!
# Paths of constant length

For each D the two exceptional positions split the list of indices
0,...,2n-1 into two paths. A growth lands at index 2u or 2u+1.
Both indices are on the same path. Only that path is needed for
tracking consecutive growth steps.
-/

@[expose] public section

open TruthMines.Results.EulerianBinary (small_zero move unit_step)

namespace TruthMines.Results.EulerianRotation

variable {n u d D : ℕ} {k : ℤ}

def index (D : ℕ) (k : ℤ) := if k%2 = 0 then -(k/2) else (k+1)/2-D

def lo (u D : ℕ) : ℤ := if u < D then 0 else 2*(D:ℤ)

def hi (n u D : ℕ) : ℤ := if u < D then 2*(D:ℤ)-1 else 2*(n:ℤ)-1

def onPath (n u D : ℕ) (k : ℤ) := lo u D ≤ k ∧ k ≤ hi n u D

def atEnd (n u D : ℕ) (k : ℤ) := k = lo u D ∨ k = hi n u D

def lands (u : ℕ) (k : ℤ) := k = 2*(u:ℤ) ∨ k = 2*(u:ℤ)+1

lemma entry_lands (u D : ℕ) : lands u (entry u D) := by
  unfold lands entry
  split <;> tauto

lemma entry_path (hn : 2*u+2 ≤ n) (hk : lands u k) : onPath n u D k := by
  unfold lands at hk
  unfold onPath lo hi
  split_ifs <;> omega

lemma left_index (u D : ℕ) : index D (2*(u:ℤ)) = -(u:ℤ) := by
  unfold index
  split <;> omega

lemma right_index (u D : ℕ) : index D (2*(u:ℤ)+1) = (u:ℤ)+1-D := by
  unfold index
  split <;> omega

lemma index_move (n D : ℕ) (k : ℤ) (b : Bool) :
    turn n b-((index D k : ZMod n)+D) = (index D (move k (!b)) : ZMod n) := by
  have he : (if b then (1:ℤ) else 0) - (index D k + D) = index D (move k (!b)) := by
    cases b <;> simp only [move,index,Bool.not_false,Bool.not_true,
      Bool.false_eq_true,ite_true,ite_false] <;> split_ifs <;> omega
  rw [← he,Int.cast_sub,Int.cast_add,Int.cast_natCast]
  cases b <;> simp [turn]

private lemma detect {i : ℤ} (ha : -(n:ℤ) < i) (hb : i ≤ n) :
    (i : ZMod n) = 0 ↔ i = 0 ∨ i = n := by
  constructor
  · intro he
    rcases hb.eq_or_lt with h|h
    · exact .inr h
    exact .inl (small_zero ha h he)
  rintro (rfl|rfl) <;> simp

lemma contact (hd : 1 ≤ D) (hn : D < n) (hp : onPath n u D k) :
    ((index D k : ZMod n) = 0 ↔ atEnd n u D k ∧ u < D) ∧
    ((index D k : ZMod n) + D = 0 ↔ atEnd n u D k ∧ ¬ u < D) := by
  have hk : 0 ≤ k ∧ k ≤ 2*(n:ℤ)-1 := by
    unfold onPath lo hi at hp
    split_ifs at hp <;> omega
  have hh : -(n:ℤ) < index D k ∧ index D k+D ≤ n := by
    unfold index
    split <;> omega
  rw [← Int.cast_natCast D,← Int.cast_add,detect hh.1 (by omega),detect (by omega) hh.2]
  unfold onPath lo hi at hp
  unfold atEnd lo hi index
  split_ifs at hp ⊢ <;> omega

variable [NeZero n] {s z : ZMod n} {w : List Bool}

def PathFiber (s : ZMod n) (u : ℕ) (z : ZMod n) (w : List Bool) (k : ℤ) (d : ℕ) :=
  Fiber s z w (index (residue n u d) k) d

lemma travel (h : Parameters s u) (hd : 1 ≤ d) (hn : d < n)
    (hp : onPath n u (residue n u d) k) (he : ¬ atEnd n u (residue n u d) k)
    (H : PathFiber s u z w k d) (b : Bool) :
    onPath n u (residue n u d) (move k (!b)) ∧ PathFiber s u z (b::w) (move k (!b)) d := by
  constructor
  · have := unit_step k (!b)
    unfold onPath at *
    unfold atEnd at he
    omega
  obtain ⟨hl,hr⟩ := contact (h.positive hd hn) (residue_lt ..) hp
  have ha := fun hh => he (hl.mp hh).1
  have hb := fun hh => he (hr.mp hh).1
  apply Fiber.next h H
  · simpa only [slip,ite_eq_right hb,Int.cast_zero,mul_zero,add_zero] using
      index_move n (residue n u d) k b
  simp only [slip,ite_eq_right ha,ite_eq_right hb,add_zero,sub_zero]

end TruthMines.Results.EulerianRotation
