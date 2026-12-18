module

public import TruthMines.EqualPower.Serial

/-!
# Serial histories of the product
-/

@[expose] public section

namespace TruthMines.EqualPower

open Function
open scoped Classical
open Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus

namespace Client


open Role Phase

structure Shadow where
  cell : Cell
  phase : Board
  reply : Role → Letter

namespace Shadow

def initial : Shadow := ⟨(.empty,.fresh),fun _ => one,fun _ => 0⟩

/-- Apply the specified joint operation atomically. -/
def tick (y : Shadow) (p : Role) : Shadow :=
  let v := product.run (job p (y.phase p)) y.cell
  ⟨v.1,heighten y.phase p,update y.reply p v.2⟩

def won (y : Shadow) := winner y.cell.2

structure Correct (y : Shadow) : Prop where
  empty : y.cell.1 = .empty
  good : Good y.phase y.cell.2
  decided : ∀ p, y.phase p = over → y.won = some (y.reply p)

theorem base : initial.Correct := by
  refine ⟨rfl,.inl rfl,?_⟩
  intro p h; cases h

variable {y : Shadow} {p : Role}

theorem Correct.next (h : y.Correct) (en : ready y.phase p) :
    (y.tick p).Correct ∧ stays y.won (y.tick p).won := by
  obtain ⟨a,b,c⟩ := rule h.good en
  have he : y.cell = (.empty,y.cell.2) := by rw [← h.empty]
  have e : (y.tick p).cell.2 = (perform y.phase y.cell.2 p).1 := by
    unfold tick
    rw [he]; rfl
  refine ⟨⟨?_,by rw [e]; exact a,?_⟩,by unfold won; rw [e]; exact b⟩
  · simp only [tick]; rw [he]
    cases j : job p (y.phase p) with
    | reveal | enroll => rfl
    | base op =>
      unfold job at j
      split at j <;> contradiction
  · intro j hj
    unfold won; rw [e]
    by_cases ne : j = p
    · subst j
      have hh : later (y.phase p) = over := by simpa [tick,heighten] using hj
      have hp : y.phase p = peek := by
        have hn := en.1
        cases u : y.phase p <;> simp [u,later] at hh hn ⊢
      simp only [tick,update_self]; rw [he]
      exact c hp
    · have hp : y.phase j = over := by simpa [tick,heighten,update_of_ne ne] using hj
      have hr : (y.tick p).reply j = y.reply j := update_of_ne ne _ _
      rw [hr]; exact b.keep (h.decided j hp)

end Shadow

end Client

end TruthMines.EqualPower
