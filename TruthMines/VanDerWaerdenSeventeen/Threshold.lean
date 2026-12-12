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

theorem exists_forcing_length (r : ℕ) : ∃ n, Forces r n := by
  obtain ⟨ι, _, hj⟩ :=
    Combinatorics.Line.exists_mono_in_high_dimension (Fin 17) (Fin r)
  refine ⟨1 + ∑ _ : ι, (16 : ℕ), ?_⟩
  intro f
  obtain ⟨l, c, hl⟩ := hj (fun v => f (1 + ∑ j, (v j).val))
  let a := 1 + ∑ j, (l 0 j).val
  let d := ∑ j, if l.idxFun j = none then 1 else (0 : ℕ)
  have hd : 0 < d := by
    obtain ⟨j, hj⟩ := l.proper
    exact Finset.sum_pos' (fun _ _ => Nat.zero_le _)
      ⟨j, Finset.mem_univ _, by simp [hj]⟩
  have term (x : Fin 17) : a + x.val*d = 1 + ∑ j, (l x j).val := by
    unfold a d
    rw [add_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    cases h : l.idxFun j <;> simp [h]
  refine ⟨a, d, by unfold a; omega, hd, ?_, ?_⟩
  · have last : a + 16*d = 1 + ∑ j, (l 16 j).val := term 16
    rw [last]
    exact Nat.add_le_add_left (Finset.sum_le_sum fun j _ => Nat.le_of_lt_succ (l 16 j).isLt) 1
  · intro i hi
    have e : a + i*d = 1 + ∑ j, (l ⟨i, hi⟩ j).val := term ⟨i, hi⟩
    rw [e]
    exact (hl ⟨i, hi⟩).trans (hl 0).symm

open Classical in
/-- The diagonal van der Waerden number `W(r,17)`, with the number of colours first. -/
noncomputable def W (r : ℕ) : ℕ := Nat.find (exists_forcing_length r)

theorem forces_W (r : ℕ) : Forces r (W r) := by
  classical
  exact Nat.find_spec (exists_forcing_length r)

theorem lt_W_iff {n r : ℕ} : n < W r ↔ Avoids r n := by
  classical
  refine ⟨fun hn => ?_, fun h => h.lt_of_forces (forces_W r)⟩
  have neg := Nat.find_min (exists_forcing_length r) hn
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
