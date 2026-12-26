module

public import TruthMines.Results.EqualPower.Outcome

/-!
# Leaving out the client whose step was erased
-/

@[expose] public section

namespace TruthMines.Results.EqualPower.Client

open Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus
open scoped Classical
open Role Phase

namespace Library

variable {I K V S : Type} {M : Library I K V S} {x y : Scene I K V S} {p q : Role} {n : ℕ}
  {c d : Request Role device I K V} {f : c.Result → Local S} {g : d.Result → Local S}

theorem step_eq (hp : M.machine.next p (x.pc p) = .ask c f) :
    M.machine.step x p =
    ⟨(c.eval p x.mem).1,@update Role (fun _ => Local S) (Classical.typeDecidableEq Role)
      x.pc p (f (c.eval p x.mem).2)⟩ := by
  simp only [System.step,hp]
  congr 1

def Meet (M : Library I K V S) (x y : Scene I K V S) :=
  ∃ d, M.Possible x d ∧ M.Possible y d

theorem Meet.swap (h : M.Meet x y) : M.Meet y x := by
  obtain ⟨d,l,r⟩ := h
  exact ⟨d,r,l⟩

/-- Only the omitted client may differ. The other processes are
enabled at least as early on the right, and their steps still match. -/
structure Except (p : Role) (x y : Scene I K V S) : Prop where
  mem : x.mem = y.mem
  rest : ∀ q, q ≠ p → x.pc q = y.pc q
  moving : board x p ≠ over
  order : dist (board x p) ≤ dist (board y p)

theorem Except.allows (h : Except p x y) (ne : q ≠ p) (e : ready (board x) q) :
    ready (board y) q := by
  apply e.mono (by unfold board; rw [h.rest q ne])
  intro j
  by_cases hj : j = p
  · subst j; exact h.order
  · simp only [board,h.rest j hj,le_refl]

theorem Except.next (h : Except p x y) (ne : q ≠ p) (en : ready (board x) q)
    (M : Library I K V S) : Except p (M.machine.step x q) (M.machine.step y q) := by
  obtain ⟨c,f,e,_⟩ := M.can_step en
  have e' : M.machine.next q (y.pc q) = .ask c f := by rw [← h.rest q ne,e]
  constructor
  · rw [step_eq e,step_eq e',h.mem]
  · intro j hj
    by_cases v : j = q
    · subst j; rw [step_eq e,step_eq e',h.mem]; simp only [update_self]
    · rw [M.machine.other x v,M.machine.other y v,h.rest j hj]
  · unfold board; rw [M.machine.other x ne.symm]; exact h.moving
  · unfold board; rw [M.machine.other x ne.symm,M.machine.other y ne.symm]; exact h.order

theorem omit_one (h : Except p x y) (hf : M.machine.Depth x n) : M.Meet x y := by
  induction n using Nat.strong_induction_on generalizing x y with
  | h n ih =>
    rcases open_or_done x with ⟨d,j,hj,u⟩ | ⟨r,s,ne,er,es⟩
    · have nj : j ≠ p := by rintro rfl; exact h.moving hj
      refine ⟨d,.here ⟨j,hj,u⟩,.here ⟨j,?_,?_⟩⟩
      · unfold board; rw [← h.rest j nj]; exact hj
      · rw [← h.rest j nj,u]
    have active : ∃ q, q ≠ p ∧ ready (board x) q := by
      by_cases e : r = p
      · subst r; exact ⟨s,ne.symm,es⟩
      · exact ⟨r,e,er⟩
    obtain ⟨q,nq,en⟩ := active
    obtain ⟨m,hm,hf'⟩ := hf.next (M.active en)
    obtain ⟨d,l,r⟩ := ih m hm (h.next nq en M) hf'
    exact ⟨d,.next en l,.next (h.allows nq en) r⟩

theorem wipe (ne : p ≠ q) (ep : ready (board x) p) (eq : ready (board x) q)
    (hp : M.machine.next p (x.pc p) = .ask c f)
    (hq : M.machine.next q (x.pc q) = .ask d g) (w : Call.Wipes x.mem p c q d)
    (hf : M.machine.Depth x n) : M.Meet (M.machine.step x p) (M.machine.step x q) := by
  have hq' : M.machine.next q ((M.machine.step x p).pc q) = .ask d g := by
    rw [M.machine.other _ ne.symm,hq]
  have h : Except p (M.machine.step x q) (M.machine.step (M.machine.step x p) q) := by
    constructor
    · rw [step_eq hq,step_eq hq',step_eq hp]; exact (congrArg Prod.fst w).symm
    · intro j hj
      by_cases e : j = q
      · subst j; rw [step_eq hq,step_eq hq',step_eq hp]
        simp only [update_self]; exact congrArg g (congrArg Prod.snd w).symm
      · rw [M.machine.other _ e,M.machine.other _ e,M.machine.other x hj]
    · unfold board; rw [M.machine.other _ ne]; exact ep.1
    · unfold board; rw [M.machine.other _ ne,M.machine.other _ ne]; exact M.advances x p p
  obtain ⟨_,_,hf'⟩ := hf.next (M.active eq)
  obtain ⟨v,l,r⟩ := omit_one h hf'
  exact ⟨v,.next (M.remains ne.symm eq) r,l⟩

end Library

end TruthMines.Results.EqualPower.Client
