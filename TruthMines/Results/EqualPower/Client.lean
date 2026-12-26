module

public import TruthMines.Results.EqualPower.Statement
public import TruthMines.Results.SubConsensus.Power

/-!
# A finite three-client test of the product
-/

@[expose] public section

namespace TruthMines.Results.EqualPower

open Function
open scoped Classical
open Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus

namespace Client


open Role Phase

theorem dist_later (t : Phase) : dist t ≤ dist (later t) := by cases t <;> decide

def ahead (s t : Board) := ∀ p, dist (s p) ≤ dist (t p)

theorem ready.mono {s t : Board} {p : Role} (h : ready s p) (e : s p = t p)
    (u : ahead s t) : ready t p := by
  refine ⟨e ▸ h.1,?_⟩
  have v := h.2
  cases p <;> simp only [← e] <;> exact v.imp (fun g => g.trans (u _)) (fun g => g.trans (u _))

def layout (x y z : Phase) : Board
  | a => x
  | b => y
  | c => z

private theorem two_open : ∀ x y z : Phase, x ≠ over → y ≠ over → z ≠ over →
    let s := layout x y z
    (ready s a ∧ ready s b) ∨ (ready s a ∧ ready s c) ∨ (ready s b ∧ ready s c) := by
  decide +kernel

/-- Until a reveal returns, at least two actors are released. -/
theorem available (s : Board) (h : ∀ p, s p ≠ over) :
    ∃ p q, p ≠ q ∧ ready s p ∧ ready s q := by
  have v := two_open _ _ _ (h a) (h b) (h c)
  have he : layout (s a) (s b) (s c) = s := by funext p; cases p <;> rfl
  dsimp only at v
  rw [he] at v
  rcases v with v | v | v
  · exact ⟨a,b,by decide,v⟩
  · exact ⟨a,c,by decide,v⟩
  · exact ⟨b,c,by decide,v⟩

theorem leader {s : Board} {p : Role} (h : p ≠ c) (e : s p = one) : ready s p := by
  cases p with
  | a | b => exact ⟨by simp [e], .inl (by simp [e,threshold,dist])⟩
  | c => contradiction

end Client

end TruthMines.Results.EqualPower
