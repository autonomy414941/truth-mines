module

public import TruthMines.Results.RoundAverage.Dictionary

/-!
# Overlapping short words force a long common segment
-/

@[expose] public section

namespace TruthMines.Results.RoundAverage

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace CircularTrace
open scoped ComplexConjugate

variable {x y w u U V : Bits} {p : Parameter} {i j k l m n N R M r s d : ℕ}
variable {a b c t δ ε E H B L K A S X Y : ℝ} {z v q α β γ : ℂ}
variable {P Q : Experiment Bits} {f g : Test} {σ τ : Sym}

/-- No equal length-m windows in this part of the linear source. -/
def distinct (N m : ℕ) (V : Bits) :=
  ∀ i ≤ N+1, ∀ j ≤ N+1, slice i m V = slice j m V → i = j

def shared (R : ℕ) (x y : Bits) :=
  ∃ a b, List.IsRotated x a ∧ List.IsRotated y b ∧ a.take R = b.take R

lemma slice_shift (x : Bits) (i m : ℕ) :
    (slice i (m+1) x).drop 1 = slice (i+1) m x := by
  simp [slice,List.drop_take,List.drop_drop]

lemma slice_extend (h : slice i (m+1) x = slice j (m+1) y) :
    slice i m x = slice j m y := by
  simpa only [slice,List.take_take,Nat.min_eq_left (Nat.le_succ m)] using
    congrArg (List.take m) h

lemma consecutive (hd : distinct N m V) (hu : ∀ i ≤ R, ¬ foreign N (m+1) V (u.drop i)) :
    ∃ j, ∀ i ≤ R, j+i ≤ N ∧ slice (j+i) (m+1) V = slice i (m+1) u := by
  have he (i : ℕ) (hi : i ≤ R) : ∃ t ≤ N, slice t (m+1) V = slice i (m+1) u := by
    obtain ⟨t,ht,hh⟩ := mem_image.mp (of_not_not (hu i hi))
    exact ⟨t,Nat.le_of_lt_succ (mem_range.mp ht),hh⟩
  obtain ⟨j,hj,h⟩ := he 0 (by omega)
  refine ⟨j,fun i hi => ?_⟩
  induction i with
  | zero => exact ⟨hj,h⟩
  | succ i ih =>
    obtain ⟨t,ht,hh⟩ := he _ hi
    obtain ⟨hn,hg⟩ := ih (by omega)
    have h₁ := congrArg (List.drop 1) hg
    rw [slice_shift,slice_shift] at h₁
    have h₂ := hd _ (by omega) _ (by omega) (h₁.trans (slice_extend hh).symm)
    rw [← Nat.add_assoc,h₂]
    exact ⟨ht,hh⟩

lemma assemble (hv : N+(m+1) ≤ V.length) (hd : distinct N m V)
    (hu : ∀ i ≤ R, ¬ foreign N (m+1) V (u.drop i)) :
    ∃ j, R ≤ u.length ∧ j+R ≤ V.length ∧ (V.drop j).take R = u.take R := by
  obtain ⟨j,hj⟩ := consecutive hd hu
  obtain ⟨hn,he⟩ := hj _ le_rfl
  have hl := congrArg List.length he
  simp only [slice,List.length_take,List.length_drop] at hl
  refine ⟨j,by omega,by omega,?_⟩
  clear hn he hl
  induction R with
  | zero => simp
  | succ R ih =>
    have h₁ := ih (fun i hi => hu i (by omega)) (fun i hi => hj i (by omega))
    have h₂ := congrArg (List.take 1) (hj R (by omega)).2
    simp only [slice,List.take_take,Nat.min_eq_left (by omega : 1 ≤ m+1)] at h₂
    rw [List.take_add,List.take_add (l := u),h₁,List.drop_drop,h₂]

lemma share_from_suffix {a' : Bits} (he : x = U++(V++w)) (hy : List.IsRotated y (a'++u))
    (hv : N+(m+1) ≤ V.length) (hd : distinct N m V)
    (hu : ∀ i ≤ R, ¬ foreign N (m+1) V (u.drop i)) : shared R x y := by
  obtain ⟨j,h₁,h₂,h₃⟩ := assemble hv hd hu
  have hx : x = (U++V.take j) ++ (V.drop j ++ w) := by
    rw [List.append_assoc,← List.append_assoc (V.take j),List.take_append_drop,he]
  refine ⟨(V.drop j ++ w) ++ (U++V.take j),u++a',by rw [hx]; exact List.isRotated_append,hy.trans List.isRotated_append,?_⟩
  rw [List.append_assoc,List.take_append_of_le_length (by rw [List.length_drop]; omega),
    List.take_append_of_le_length h₁,h₃]

end

end TruthMines.Results.RoundAverage
