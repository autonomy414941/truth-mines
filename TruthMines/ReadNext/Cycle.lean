module

public import TruthMines.ReadNext.Model

/-!
# Directed cycles of a prescribed length
-/

@[expose] public noncomputable section

namespace TruthMines.ReadNext

open scoped Classical
open Finset Function

variable {d : ℕ}

theorem advance_ne (hd : 2 ≤ d) (i : Fin d) : advance i ≠ i := by
  intro eq
  have he : (i.val + 1) % d = i.val := congrArg Fin.val eq
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt i.isLt) with h|h
  · rw [show i.val + 1 = d from h,Nat.mod_self] at he; omega
  rw [Nat.mod_eq_of_lt h] at he; omega

theorem predecessor (i : Fin d) : ∃ j, advance j = i := by
  by_cases z : i.val = 0
  · refine ⟨⟨d-1,by omega⟩,Fin.ext ?_⟩
    change (d-1+1)%d = i.val
    rw [show d-1+1 = d by omega,Nat.mod_self,z]
  refine ⟨⟨i.val-1,by omega⟩,Fin.ext ?_⟩
  change (i.val-1+1)%d = i.val
  rw [show i.val-1+1 = i.val by omega,Nat.mod_eq_of_lt i.isLt]

def Next (i j : Fin d) := advance i = j

theorem next_bound (d : ℕ) : NoShort (@Next d) d := by
  intro s ne lt
  by_contra fail
  push Not at fail
  have step (i : Fin d) (hi : i ∈ s) : advance i ∈ s := by
    obtain ⟨j,hj,h⟩ := fail i hi
    exact (show advance i = j from h).symm ▸ hj
  obtain ⟨i,hi⟩ := ne
  have hd : 0 < d := by omega
  have all (r : ℕ) : (⟨(i.val+r)%d,Nat.mod_lt _ hd⟩ : Fin d) ∈ s := by
    induction r with
    | zero => simpa [Nat.mod_eq_of_lt i.isLt] using hi
    | succ r ih =>
      have he := step _ ih
      simpa [advance,Nat.mod_add_mod,Nat.add_assoc] using he
  have he : s = univ := by
    ext j
    refine iff_of_true ?_ (mem_univ j)
    have h := all (d-i.val+j.val)
    simpa [show i.val+(d-i.val+j.val) = d+j.val by omega,
      Nat.add_mod, Nat.mod_eq_of_lt j.isLt] using h
  simp [he] at lt

theorem next_girth (hd : 2 ≤ d) : Girth (@Next d) d :=
  ⟨hd,next_bound d,⟨⟨Embedding.refl _,fun _ => rfl⟩⟩⟩

end TruthMines.ReadNext
