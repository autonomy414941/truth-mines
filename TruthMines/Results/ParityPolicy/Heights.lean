module

public import TruthMines.Results.ParityPolicy.Tables

/-! Degree bounds during evaluation, including the two matrix indices. -/

@[expose] public section

open Polynomial TruthMines.AlternatingRank

namespace TruthMines.ParityPolicy.Tables

noncomputable section

variable {ι J τ : Type} [Fintype ι] [DecidableEq ι]
variable (T : Tables ι J τ)

theorem step_height {u : Vec ι} {g : State J τ Poly} {L H : ℕ}
    (hu : ∀ i, (u i).natDegree ≤ H) (hg : ∀ p, (g p).natDegree ≤ L)
    (p : J × Bits τ) : (T.step u g p).natDegree ≤ H+L := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact natDegree_mul_le.trans (Nat.add_le_add (hu i)
    (natDegree_add_le_of_degree_le (hg _) (hg _)))

theorem walk_height {l : Word ι} {H : ℕ} (h : Small H l) (p : J × Bits τ) :
    (T.walk l (C ∘ T.data : State J τ Poly) p).natDegree ≤ l.length * H := by
  induction l generalizing p with
  | nil => simp [walk]
  | cons u l ih =>
    rw [small_cons] at h
    rw [walk,List.length_cons,Nat.succ_mul,add_comm]
    exact T.step_height h.1 (fun q => ih h.2 q) p

private theorem unit_height {g : State J τ Poly} {L : ℕ}
    (hg : ∀ p, (g p).natDegree ≤ L) (i : ι) (p : J × Bits τ) :
    (T.step (Pi.single i 1) g p).natDegree ≤ L := by
  have he (j : ι) : ((Pi.single i 1 : Vec ι) j).natDegree ≤ 0 := by
    rw [Pi.single_apply]; split <;> simp
  simpa only [zero_add] using T.step_height he hg p

variable [Fintype J]

theorem evaluate_height {l : Word ι} {H : ℕ} (h : Small H l) :
    (T.evaluate l).natDegree ≤ l.length * H :=
  natDegree_sum_le_of_forall_le _ _ (fun j _ => T.walk_height h (j,0))

theorem matrix_height {l : Word ι} {H : ℕ} (h : Small H l) (i j : ι) :
    (matrix T.value l i j).natDegree ≤ l.length * H := by
  rw [← T.evaluate_matrix]
  exact natDegree_sum_le_of_forall_le _ _ (fun a _ =>
    T.unit_height (T.unit_height (T.walk_height h) j) i (a,0))

end

end TruthMines.ParityPolicy.Tables
