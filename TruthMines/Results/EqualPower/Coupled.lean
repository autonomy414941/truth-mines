module

public import TruthMines.Results.EqualPower.Omit

/-!
# Matching reveal replies after a race on one pulse cell
-/

@[expose] public section

namespace TruthMines.Results.EqualPower.Client

open Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus
open scoped Classical
open Role Phase

namespace Library

variable {I K V S : Type} {M : Library I K V S} {x y : Scene I K V S} {p q : Role} {n : ℕ}
  {c d : Request Role device I K V} {f : c.Result → Local S} {g : d.Result → Local S}

theorem match_pc (e : x.pc = y.pc) (hp : M.machine.next p (x.pc p) = .ask c f)
    (er : (c.eval p x.mem).2 = (c.eval p y.mem).2) :
    (M.machine.step x p).pc = (M.machine.step y p).pc := by
  have hp' : M.machine.next p (y.pc p) = .ask c f := by rw [← e,hp]
  rw [step_eq hp,step_eq hp',e,er]

theorem same_ready (e : x.pc = y.pc) (en : ready (board x) p) : ready (board y) p := by
  unfold board at *; rw [← e]; exact en

/-- While no client has completed a reveal, at least two are ready.
Take one or two steps to restore the relation on the disputed cell.
If the first of a pair returns, its reply persists through the second. -/
theorem paired_meet {i : I} (e : x.pc = y.pc) (h : Close paired i x.mem y.mem)
    (hf : M.machine.Depth x n) : M.Meet x y := by
  induction n using Nat.strong_induction_on generalizing x y with
  | h n ih =>
    rcases open_or_done x with ⟨d,hf⟩ | ⟨p,q,ne,ep,eq⟩
    · exact ⟨d,.here hf,.here (by unfold Finished board at *; rw [← e]; exact hf)⟩
    obtain ⟨c,f,hp,_⟩ := M.can_step ep
    obtain ⟨d,g,hq,_⟩ := M.can_step eq
    have hp' : M.machine.next p (y.pc p) = .ask c f := by rw [← e,hp]
    have hq' : M.machine.next q (y.pc q) = .ask d g := by rw [← e,hq]
    obtain ⟨m,hm,hf'⟩ := hf.next (M.active ep)
    rcases h.advance p q c d with ⟨r,l⟩ | ⟨r,l⟩ | ⟨r,t,l⟩
    · obtain ⟨v,a,b⟩ := ih m hm (match_pc e hp r) (by rw [step_eq hp,step_eq hp']; exact l) hf'
      exact ⟨v,.next ep a,.next (same_ready e ep) b⟩
    · obtain ⟨k,hk,hf''⟩ := hf.next (M.active eq)
      obtain ⟨v,a,b⟩ := ih k hk (match_pc e hq r) (by rw [step_eq hq,step_eq hq']; exact l) hf''
      exact ⟨v,.next eq a,.next (same_ready e eq) b⟩
    · have hq₁ : M.machine.next q ((M.machine.step x p).pc q) = .ask d g := by
        rw [M.machine.other x ne.symm,hq]
      have hq₂ : M.machine.next q ((M.machine.step y p).pc q) = .ask d g := by
        rw [M.machine.other y ne.symm,hq']
      have e' := match_pc e hp r
      have ex := M.remains ne.symm eq
      obtain ⟨k,hk,hf''⟩ := hf'.next (M.active ex)
      have e'' := match_pc e' hq₁ (by rw [step_eq hp,step_eq hp']; exact t)
      obtain ⟨v,a,b⟩ := ih k (hk.trans hm) e''
        (by rw [step_eq hq₁,step_eq hq₂,step_eq hp,step_eq hp']; exact l) hf''
      exact ⟨v,.next ep (.next ex a),.next (same_ready e ep) (.next (same_ready e' ex) b)⟩

abbrev Store (I K V : Type) := Mem Role device I K V

def Related (x y : Store I K V) := x = y ∨ ∃ i : I, Close paired i x y

structure Exchange (m : Store I K V) (p : Role) (c : Request Role device I K V)
    (q : Role) (d : Request Role device I K V) : Prop where
  left : (c.eval p m).2 = (c.eval p (d.eval q m).1).2
  right : (d.eval q (c.eval p m).1).2 = (d.eval q m).2
  related : Related (d.eval q (c.eval p m).1).1 (c.eval p (d.eval q m).1).1

theorem exchange (ne : p ≠ q) (ep : ready (board x) p) (eq : ready (board x) q)
    (hp : M.machine.next p (x.pc p) = .ask c f)
    (hq : M.machine.next q (x.pc q) = .ask d g) (w : Exchange x.mem p c q d)
    (hf : M.machine.Depth x n) : M.Meet (M.machine.step x p) (M.machine.step x q) := by
  have hp' : M.machine.next p ((M.machine.step x q).pc p) = .ask c f := by
    rw [M.machine.other _ ne,hp]
  have hq' : M.machine.next q ((M.machine.step x p).pc q) = .ask d g := by
    rw [M.machine.other _ ne.symm,hq]
  let a := M.machine.step (M.machine.step x p) q
  let b := M.machine.step (M.machine.step x q) p
  have pc : a.pc = b.pc := by
    unfold a b
    rw [step_eq hq',step_eq hp',step_eq hp,step_eq hq]
    simp only [w.left,w.right]
    let : DecidableEq Role := Classical.typeDecidableEq Role
    exact update_comm ne _ _ _
  have mem : Related a.mem b.mem := by
    unfold a b
    rw [step_eq hq',step_eq hp',step_eq hp,step_eq hq]
    exact w.related
  obtain ⟨_,_,u⟩ := hf.next (M.active ep)
  obtain ⟨_,_,v⟩ := u.next (M.active (M.remains ne.symm eq))
  have meet : M.Meet a b := by
    rcases mem with e | ⟨i,h⟩
    · have he : a = b := congrArg₂ World.mk e pc
      obtain ⟨d,l⟩ := live v
      exact ⟨d,l,he ▸ (show M.Possible a d from l)⟩
    · exact paired_meet pc h v
  obtain ⟨d,l,r⟩ := meet
  exact ⟨d,.next (M.remains ne.symm eq) l,.next (M.remains ne ep) r⟩

end Library

end TruthMines.Results.EqualPower.Client
