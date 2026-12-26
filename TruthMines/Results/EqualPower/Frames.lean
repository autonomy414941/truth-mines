module

public import TruthMines.Results.EqualPower.Statement
public import TruthMines.Results.SubConsensus.Power

/-!
# Varying the hidden component of one joint object
-/

@[expose] public section

namespace TruthMines.Results.EqualPower

open Function
open scoped Classical
open Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus

namespace Joint

variable {I K V : Type}

abbrev C (I K V : Type) := Config Bool (joint I K V) Bool
abbrev Code (I K V : Type) := Tree Bool (joint I K V) Bool
abbrev Cmd (I K V : Type) := Call Bool (joint I K V)

def put (i : I) (a : Ticket) : Cmd I K V := .use i (.enroll a)
def peek (i : I) : Cmd I K V := .use i .reveal

def atD (x : C I K V) (i : I) : Dor := (x.mem.cells i).2
def atP (x : C I K V) (i : I) : State := (x.mem.cells i).1

noncomputable def setD (x : C I K V) (i : I) (s : Dor) : C I K V :=
  {x with mem := {x.mem with cells := update x.mem.cells i (atP x i,s)}}

noncomputable def setPC (x : C I K V) (p : Bool) (z : Code I K V) : C I K V :=
  {x with pc := @update _ _ (Classical.typeDecidableEq Bool) x.pc p z}

noncomputable def go (x : C I K V) (p : Bool) (f : Letter → Code I K V) : C I K V :=
  setPC x p (f 0)

def Fixed (x : C I K V) (v : Bool) := ∀ d, x.Possible d → d = v

def Opp (x : C I K V) (i : I) (s t : Dor) :=
  ∃ v, Fixed (setD x i s) v ∧ Fixed (setD x i t) (!v)

def Pending (x : C I K V) (i : I) (p : Bool) (a : Ticket) :=
  ∃ f, x.pc p = .ask (put i a) f

variable {x y : C I K V} {p q : Bool} {i : I} {s t : Dor} {n : ℕ}
  {a b : Ticket} {f g : Letter → Code I K V}

@[simp] theorem set_pc : (setD x i s).pc = x.pc := rfl
@[simp] theorem at_set : atD (setD x i s) i = s := by simp [setD,atD]
@[simp] theorem set_set : setD (setD x i s) i t = setD x i t := by simp [setD,atP]
@[simp] theorem set_here : setD x i (atD x i) = x := by simp [setD,atD,atP]

theorem go_set : go (setD x i s) p f = setD (go x p f) i s := rfl

theorem go_other (h : q ≠ p) : (go x p f).pc q = x.pc q := by
  simp only [go,setPC]; exact @update_of_ne _ _ (Classical.typeDecidableEq _) _ _ h _ _

theorem go_comm (h : p ≠ q) :
    go (go x p f) q g = go (go x q g) p f := by
  exact congrArg (Config.mk x.mem) (@update_comm Bool (Classical.typeDecidableEq Bool)
    (fun _ => Code I K V) _ _ h (f 0) (g 0) x.pc)

theorem enroll (e : x.pc p = .ask (put i a) f) :
    x.move p = setD (go x p f) i ((atD x i).add a) := by
  rw [Config.moved e]
  rfl

theorem enroll_set (e : x.pc p = .ask (put i a) f) (s : Dor) :
    (setD x i s).move p = setD (go x p f) i (s.add a) := by
  have he : (setD x i s).pc p = .ask (put i a) f := e
  rw [enroll he,at_set,go_set,set_set]

theorem reveal_set (e : x.pc p = .ask (peek i) f) (s : Dor) :
    (setD x i s).move p =
      setD (setPC x p (f s.reveal)) i s := by
  have he : (setD x i s).pc p = .ask (peek i) f := e
  rw [Config.moved he]
  simp only [peek,Call.eval,joint,kit,product,step,setD,update_self,update_idem]
  rfl

theorem Fixed.next {d : Bool} (h : Fixed x d) (p : Bool) : Fixed (x.move p) d :=
  fun e he => h e he.of_next

theorem Fixed.apart {d : Bool} (h : Fixed x d) (h' : Fixed y (!d))
    (hm : x.mem = y.mem) (he : x.pc p = y.pc p) (hb : (x.pc p).Short n) : False := by
  obtain ⟨b,hl,hr⟩ := Config.common hm he hb
  have eq := (h b hl).symm.trans (h' b hr)
  cases d <;> contradiction

theorem Opp.ne (h : Opp x i s t) (hb : x.Bound n) : s ≠ t := by
  rintro rfl
  obtain ⟨d,a,b⟩ := h
  exact a.apart b rfl rfl (hb true)

theorem Opp.step (h : Opp x i s t) (e : x.pc p = .ask (put i a) f) :
    Opp (go x p f) i (s.add a) (t.add a) := by
  obtain ⟨d,l,r⟩ := h
  exact ⟨d,by rw [← enroll_set e]; exact l.next p,by rw [← enroll_set e]; exact r.next p⟩

theorem go_fuel (h : Fuel x n) (e : x.pc p = .ask (put i a) f) :
    ∃ k < n, Fuel (go x p f) k := by
  obtain ⟨k,hk,h'⟩ := h.step e
  rw [enroll e] at h'
  exact ⟨k,hk,h'⟩

end Joint

end TruthMines.Results.EqualPower
