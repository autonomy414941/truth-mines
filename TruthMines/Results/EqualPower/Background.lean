module

public import TruthMines.Results.EqualPower.Frames

/-!
# Advancing through operations which ignore a hidden state
-/

@[expose] public section

namespace TruthMines.Results.EqualPower

open Function
open scoped Classical
open Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus

namespace Joint

variable {I K V : Type}

variable {x y : C I K V} {p q : Bool} {i : I} {s t : Dor} {n : ℕ}
  {a b : Ticket} {f g : Letter → Code I K V}

theorem reset_go (x : C I K V) (p : Bool) (f : Letter → Code I K V) (z : Code I K V)
    (e : x.pc p = z) : setPC (go x p f) p z = x := by
  rw [← e]
  simp [setPC,go]

theorem set_go (x : C I K V) (p : Bool) (f : Letter → Code I K V) (z : Code I K V) :
    go (setPC x p z) p f = go x p f := by simp [setPC,go]

theorem pc_at (x : C I K V) (p : Bool) (z : Code I K V) : (setPC x p z).pc p = z := by
  simp [setPC]

theorem pc_away (x : C I K V) (e : p ≠ q) (z : Code I K V) :
    (setPC x q z).pc p = x.pc p :=
  @update_of_ne _ _ (Classical.typeDecidableEq _) _ _ e _ _

theorem pc_move (x : C I K V) (e : p ≠ q) (z : Code I K V) :
    (setPC x q z).move p = setPC (x.move p) q z := by
  have eq := pc_away x e z
  cases h : x.pc p with
  | done =>
    rw [Config.frozen h,Config.frozen (eq.trans h)]
  | ask c k =>
    rw [Config.moved h,Config.moved (eq.trans h)]
    exact congrArg (Config.mk (c.eval p x.mem).1)
      (@update_comm Bool (Classical.typeDecidableEq Bool) (fun _ => Code I K V)
        _ _ e.symm z (k (c.eval p x.mem).2) x.pc)

def Away (i : I) : Cmd I K V → Prop
  | .use j (.enroll _) | .use j .reveal => j ≠ i
  | _ => True

theorem away_move {c : Cmd I K V} {k : c.Result → Code I K V} (e : x.pc p = .ask c k)
    (ha : Away i c) (s : Dor) :
    (setD x i s).move p = setD (x.move p) i s := by
  have he : (setD x i s).pc p = .ask c k := e
  rw [Config.moved e,Config.moved he]
  cases c with
  | read | write => rfl
  | post j v =>
    simp only [Call.eval,setD,atP]
    split <;> rfl
  | use j z =>
    by_cases hj : j = i
    · subst j
      change Command at z
      cases z with
      | enroll | reveal => exact (ha rfl).elim
      | base a =>
        simp only [Call.eval,joint,kit,product,step,setD,atP,update_self,update_idem]
    · simp only [Call.eval,setD,atP,update_of_ne hj,update_of_ne (Ne.symm hj),
        update_comm (Ne.symm hj)]

def Pale (skip : Bool) (s : Dor) := s.reveal = 1 ∧ (skip = true → s.add .t5 = s)

def Target (x : C I K V) (i : I) (p skip : Bool) :=
  ∃ a, Pending x i p a ∧ (skip = true → a ≠ .t5)

theorem advance {skip : Bool} (h : ¬ Target x i p skip)
    (e : ∃ c f, x.pc p = .ask c f) :
    ∃ y, y = (setD x i .dead).move p ∧
      ∀ r, Pale skip r → (setD x i r).move p = setD y i r := by
  obtain ⟨c,k,hk⟩ := e
  refine ⟨_,rfl,?_⟩
  intro r hr
  by_cases a : Away i c
  · rw [away_move hk a,away_move hk a,set_set]
  cases c <;> try exact (a trivial).elim
  rename_i j z
  change Command at z
  cases z with
  | base => exact (a trivial).elim
  | reveal =>
    obtain rfl : j = i := by_contra a
    rw [reveal_set hk,reveal_set hk,set_set,hr.1]; rfl
  | enroll t =>
    obtain rfl : j = i := by_contra a
    have hg : ¬ (skip = true → t ≠ .t5) := fun ht => h ⟨_,⟨k,hk⟩,ht⟩
    push Not at hg
    obtain ⟨hs,rfl⟩ := hg
    rw [enroll_set hk,enroll_set hk,set_set,hr.2 hs]

end Joint

end TruthMines.Results.EqualPower
