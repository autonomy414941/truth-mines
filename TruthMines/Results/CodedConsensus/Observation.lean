module

public import TruthMines.Results.CodedConsensus.Algorithm

/-!
# Errors on the coordinates collected so far

A clean scanner counts only the positions already collected. Reading
the next bit cannot increase this error count. A data write by another
process increases it by at most one.
-/

@[expose] public section

namespace TruthMines.Results.CodedConsensus

open Finset Function

variable {n : ℕ} {X : Type} [Fintype X] [DecidableEq X]

variable {C : Code n X} {a : Input n} {c : Config n X} {i j v : Fin n}

def observed (u m : Bits X) (todo : List X) :=
  (errors u m).filter (fun x => x ∉ todo)

def Phase.slip (C : Code n X) (m : Bits X) : Phase n X → ℕ
  | .scan todo u => (observed u m todo).card
  | .consult u => gap u m
  | .confirm d => gap (C.word d) m
  | _ => 0

@[simp] theorem observed_nil (u m : Bits X) : observed u m [] = errors u m := by
  ext; simp [observed]

@[simp] theorem observed_all (u m : Bits X) : observed u m univ.toList = ∅ := by
  ext; simp [observed]

theorem observed_read (u m : Bits X) (x : X) (xs : List X) :
    (observed (update u x (m x)) m xs).card ≤ (observed u m (x :: xs)).card := by
  apply card_le_card
  intro y h
  by_cases e : y = x
  · simp [observed,e] at h
  simpa [observed,e] using h

theorem observed_write (u m : Bits X) (xs : List X) (x : X) (b : Bool) :
    (observed u (update m x b) xs).card ≤ (observed u m xs).card + 1 := by
  apply le_trans _ (card_insert_le x (observed u m xs))
  apply card_le_card
  intro y h
  by_cases e : y = x
  · exact mem_insert.mpr (.inl e)
  exact mem_insert.mpr (.inr (by simpa [observed,e] using h))

theorem Phase.slip_change (s : Phase n X) (C : Code n X) (m : Bits X) (x : X) (b : Bool) :
    s.slip C (update m x b) ≤ s.slip C m + 1 := by
  have H (u : Bits X) : gap u (update m x b) ≤ gap u m + 1 := by
    simpa [gap] using observed_write u m [] x b
  cases s <;> simp only [slip] <;> first | exact observed_write .. | exact H _ | omega

theorem plan_slip (C : Code n X) (u m : Bits X) (d : Fin n) :
    (C.plan u d).slip C m ≤ gap u m := by
  rcases C.plan_cases u d with ⟨he,h⟩ | ⟨x,_,h⟩
  · rw [h,he]; exact le_rfl
  rw [h]; exact Nat.zero_le _

namespace Config

def CleanAt (c : Config n X) (C : Code n X) (i : Fin n) (k : ℕ) :=
  c.dirty i = false → (c.pc i).slip C c.data ≤ k

theorem own_clean {k : ℕ} (h : c.CleanAt C i k) (a : Input n) :
    (c.step C a i).CleanAt C i k := by
  unfold CleanAt at *
  unfold step
  split <;> rename_i hp <;> rw [hp] at h
  · simp [announce,set,Phase.slip]
  · simp [notify,set,Phase.slip]
  · simp [clear,set,Phase.slip]
  · simp only [set,update_self,Phase.slip] at h ⊢
    exact fun hd => (observed_read ..).trans (h hd)
  · intro hd
    change c.dirty i = false at hd
    simpa [set,Phase.slip,hd,gap] using h hd
  · simp only [set,update_self,Phase.slip] at h ⊢
    exact fun hd => (plan_slip ..).trans (h hd)
  · simp [store,set,Phase.slip]
  · cases hh : c.dirty i <;> simp [set,Phase.slip,hh]
  · simp [hp,Phase.slip]

end Config

end TruthMines.Results.CodedConsensus
