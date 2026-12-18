module

public import TruthMines.EqualPower.Objects

/-!
# A finite three-client test of the product
-/

@[expose] public section

namespace TruthMines.EqualPower

open Function
open scoped Classical
open Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus

namespace Client


inductive Role
  | a | b | c
  deriving DecidableEq

inductive Phase
  | one | two | peek | over
  deriving DecidableEq

open Role Phase

instance : Fintype Role := ⟨{a,b,c},by intro p; cases p <;> simp⟩
instance : Fintype Phase := ⟨{one,two,peek,over},by intro p; cases p <;> simp⟩

def dist : Phase → ℕ
  | one => 0
  | two => 1
  | peek => 2
  | over => 3

def later : Phase → Phase
  | one => two
  | two => peek
  | peek | over => over

theorem dist_later (t : Phase) : dist t ≤ dist (later t) := by cases t <;> decide

/-- Only three calls per client. No further calls after the reveal. -/
def job : Role → Phase → Command
  | a, one => .enroll .t0
  | b, one => .enroll .t1
  | c, one => .enroll .t2
  | a, two => .enroll .t3
  | b, two => .enroll .t4
  | c, two => .enroll .t5
  | _, _ => .reveal

abbrev Board := Role → Phase

def ahead (s t : Board) := ∀ p, dist (s p) ≤ dist (t p)

def threshold : Role → Phase → ℕ
  | c, one => 1
  | c, two => 2
  | c, _ => 0
  | _, t => dist t

/-- The two leaders wait after their enrollments. The third process waits
before each enrollment. Only the scheduler observes this release rule. -/
def ready (s : Board) (p : Role) : Prop :=
  s p ≠ over ∧
  match p with
  | a => threshold a (s a) ≤ dist (s b) ∨ threshold a (s a) ≤ dist (s c)
  | b => threshold b (s b) ≤ dist (s a) ∨ threshold b (s b) ≤ dist (s c)
  | c => threshold c (s c) ≤ dist (s a) ∨ threshold c (s c) ≤ dist (s b)

instance (s : Board) (p : Role) : Decidable (ready s p) := by
  unfold ready; cases p <;> exact inferInstanceAs (Decidable (_ ∧ (_ ∨ _)))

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

end TruthMines.EqualPower
