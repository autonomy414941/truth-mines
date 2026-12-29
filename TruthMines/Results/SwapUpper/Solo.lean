module

public import TruthMines.Results.SwapUpper.Program

/-!
# Projecting a solo execution

Track the physical bank and the running process's own flag.
Notifications directed elsewhere ignore the returned value. A
finite derivation of Finishes gives an actual finite solo schedule.
-/

@[expose] public section

namespace TruthMines.Results.SwapUpper

open Finset Function
open CodedConsensus
  (Bits gap errors gap_self gap_comm gap_triangle gap_change gap_correct mem_errors)

variable {n q l : ℕ} {i j : Fin n} {v d : Fin q}

noncomputable section

variable {B : Book n q l} {a : Input n q} {c c' : Config n q l}
  {u w : Bank n l} {x y : Addr n l} {s : Phase n q l}

inductive Finishes (B : Book n q l) (i : Fin n) (d : Fin q) :
    Bank n l → Bool → Phase n q l → Prop
  | done {u b v} : Finishes B i d u b (.done v)
  | swap {u b s x r f} (op : B.machine.next i d s = .swap x r f)
      (rest : Finishes B i d (update u x r) b (f (u x))) : Finishes B i d u b s
  | check {u b s f} (op : B.machine.next i d s = .signal i false f)
      (rest : Finishes B i d u false (f b)) : Finishes B i d u b s
  | ping {u b s j s'} (op : B.machine.next i d s = .signal j true (fun _ => s'))
      (rest : Finishes B i d u (if i = j then true else b) s') : Finishes B i d u b s

variable {b : Bool}

theorem Finishes.realize (h : Finishes B i (a i) u b s)
    (mem : c.mem = u) (bit : c.flags i = b) (pc : c.pc i = s) :
    ∃ t v, B.machine.next i (a i) (((List.replicate t i).foldl (B.machine.step a) c).pc i) =
      .done v := by
  induction h generalizing c with
  | @done u b v =>
    refine ⟨0,v,?_⟩
    simp [pc,Book.machine]
  | swap op _ ih | check op _ ih | ping op _ ih =>
    obtain ⟨t,v,out⟩ := ih (c := B.machine.step a c i)
      (by simp [Protocol.step,pc,op,mem]) (by simp [Protocol.step,pc,op,update_apply,bit])
      (by simp [Protocol.step,pc,op,mem,bit])
    exact ⟨t+1,v,by rwa [List.replicate_succ,List.foldl_cons]⟩

variable {xs : List (Addr n l)} {js : List (Fin n)}

theorem send (no : i ∉ js) (h : Finishes B i d u false (.scan xs w)) :
    Finishes B i d u false (.tell x js xs w) := by
  induction js with
  | nil => exact .check rfl h
  | cons j js ih =>
    simp only [List.mem_cons,not_or] at no
    have ne := no.1
    exact .ping rfl (by rw [ite_eq_right ne]; exact ih no.2)

theorem clean_probe (h : Finishes B i d u false (.scan xs (update w x (u x)))) :
    Finishes B i d u false (.scan (x::xs) w) := by
  apply Finishes.swap rfl
  cases e : u x with
  | false =>
    rw [e] at h
    have eq : update u x false = u := by rw [← e,update_eq_self]
    rw [eq]
    exact send (by simp) h
  | true =>
    apply Finishes.swap rfl
    rw [e] at h
    have eq : update (update u x false) x true = u := by rw [update_idem,← e,update_eq_self]
    rw [eq]
    exact send (by simp) h

theorem clean_pass (ok : ∀ x ∉ xs, w x = u x) (h : Finishes B i d u false (B.plan d u)) :
    Finishes B i d u false (.scan xs w) := by
  induction xs generalizing w with
  | nil =>
    have eq := funext fun x => ok x (by simp)
    subst w
    exact .check rfl h
  | cons x xs ih =>
    apply clean_probe
    apply ih
    intro y hy
    by_cases e : y = x
    · simp [e]
    rw [update_of_ne e]
    exact ok y (by simp [e,hy])

theorem after_put (h : Finishes B i d (update u x b) false (fresh n q l)) :
    Finishes B i d u false (.put x b) := by
  apply Finishes.swap rfl
  exact send (by simp) h

end

end TruthMines.Results.SwapUpper
