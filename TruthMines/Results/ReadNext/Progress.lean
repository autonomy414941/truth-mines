module

public import TruthMines.Results.ReadNext.Execution

/-!
# Each process finishes in at most three steps
-/

@[expose] public noncomputable section

namespace TruthMines.Results.ReadNext

open scoped Classical
open Finset Function

open Interference

variable {P A D : Type} {E : A → A → Prop} {g d : ℕ} [DecidableEq P]
  [DecidableEq (Place (Fin g) A P)]
  {F : Assignment P g d} {C : Ring E d}
  {x : Snapshot P A D g d} {i : P}

def left : Phase P D g d → ℕ
  | .publish _ => 3
  | .ring _ _ => 2
  | .fetch _ _ => 1
  | .result _ => 0

theorem decreases (C : Ring E d) (F : Assignment P g d)
    (h : ∀ v, (run D C F).next i (x.pc i) ≠ .done v) :
    left (((run D C F).step i x).pc i) < left (x.pc i) := by
  cases e : x.pc i with
  | publish v =>
    simp [Protocol.step,e,run,Program.machine,Flags.expand,algorithm,Instruction.expand,
      Op.encode,left,waiting]
    cases seat F i <;> simp
  | ring a v =>
    simp [Protocol.step,e,run,Program.machine,Flags.expand,algorithm,Instruction.expand,
      Op.encode,left]
    split_ifs <;> simp
  | fetch j v =>
    simp [Protocol.step,e,run,Program.machine,Flags.expand,algorithm,Instruction.expand,
      Op.encode,left]
  | result v => exact (h v (by rw [e]; rfl)).elim

theorem live (D : Type) (C : Ring E d) (F : Assignment P g d) :
    (run D C F).WaitFree := by
  intro u s x _ tick i often
  by_contra fail
  push Not at fail
  let r (n : ℕ) := left ((x n).pc i)
  have falls (n : ℕ) (e : s n = i) : r (n+1) < r n := by
    unfold r
    rw [tick,e]
    exact decreases _ _ (fail n)
  have mono : Antitone r := by
    apply antitone_nat_of_succ_le
    intro n
    by_cases eq : s n = i
    · exact (falls n eq).le
    unfold r
    rw [tick,Protocol.other _ _ _ _ (Ne.symm eq)]
  have exists_min : ∃ k, ∃ n, r n = k := ⟨_,0,rfl⟩
  obtain ⟨n,hn⟩ := Nat.find_spec exists_min
  obtain ⟨t,le,e⟩ := often n
  have lt := (falls _ e).trans_le (mono le)
  rw [hn] at lt
  exact (Nat.find_min exists_min lt) ⟨_,rfl⟩

end TruthMines.Results.ReadNext
