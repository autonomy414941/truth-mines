module

public import Mathlib.Combinatorics.HalesJewett
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import TruthMines.VanDerWaerdenSeventeen.Palette

/-!
# The least forcing length

Sum the letters of a Hales–Jewett word and add one. Along a combinatorial
line the sum increases by the number of variable coordinates, and all sums
stay in a common finite interval. This supplies existence for `Nat.find`.
-/

@[expose] public section

namespace TruthMines.VanDerWaerdenSeventeen

theorem exists_forcing_length (r : ℕ) (k : ℕ := 17) : ∃ n, Forces r n k := by
  cases k with
  | zero => exact ⟨1, fun _ => ⟨1, 1, by decide, by decide, by decide, by simp⟩⟩
  | succ k =>
    obtain ⟨ι, _, hj⟩ :=
      Combinatorics.Line.exists_mono_in_high_dimension (Fin (k+1)) (Fin r)
    refine ⟨1 + ∑ _ : ι, k, ?_⟩
    intro f
    obtain ⟨l, c, hl⟩ := hj (fun v => f (1 + ∑ j, (v j).val))
    let a := 1 + ∑ j, (l 0 j).val
    let d := ∑ j, if l.idxFun j = none then 1 else (0 : ℕ)
    have hd : 0 < d := by
      obtain ⟨j, hj⟩ := l.proper
      exact Finset.sum_pos' (fun _ _ => Nat.zero_le _)
        ⟨j, Finset.mem_univ _, by simp [hj]⟩
    have term (x : Fin (k+1)) : a + x.val*d = 1 + ∑ j, (l x j).val := by
      unfold a d
      rw [add_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      cases h : l.idxFun j <;> simp [h]
    refine ⟨a, d, by unfold a; omega, hd, ?_, ?_⟩
    · have last : a + k*d = 1 + ∑ j, (l (Fin.last k) j).val := term (Fin.last k)
      change a + k*d ≤ _
      rw [last]
      exact Nat.add_le_add_left
        (Finset.sum_le_sum fun j _ => Nat.le_of_lt_succ (l (Fin.last k) j).isLt) 1
    · intro i hi
      have e : a + i*d = 1 + ∑ j, (l ⟨i, hi⟩ j).val := term ⟨i, hi⟩
      rw [e]
      exact (hl ⟨i, hi⟩).trans (hl 0).symm

open Classical in
/-- The diagonal van der Waerden number `W(r,k)`, with the number of colours first. -/
noncomputable def W (r : ℕ) (k : ℕ := 17) : ℕ :=
  Nat.find (exists_forcing_length r k)

theorem forces_W (r : ℕ) (k : ℕ := 17) : Forces r (W r k) k := by
  classical
  exact Nat.find_spec (exists_forcing_length r k)

theorem lt_W_iff {n r k : ℕ} : n < W r k ↔ Avoids r n k := by
  classical
  refine ⟨fun hn => ?_, fun h => h.lt_of_forces (forces_W r k)⟩
  have neg := Nat.find_min (exists_forcing_length r k) hn
  unfold Forces at neg
  obtain ⟨f, hf⟩ := not_forall.mp neg
  refine ⟨fun j => f (j+1), ?_⟩
  intro a d hd he same
  apply hf
  refine ⟨a+1, d, by omega, hd, by omega, ?_⟩
  intro i hi
  rw [show a+1+i*d = a+i*d+1 by omega]
  exact same i hi

end TruthMines.VanDerWaerdenSeventeen
