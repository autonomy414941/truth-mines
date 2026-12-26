module

public import TruthMines.Results.TwoShot.Pause

/-!
# Agreement away from the distinguished address
-/

@[expose] public section

namespace TruthMines.Results.TwoShot

open Function

open scoped Classical

variable {P : Type} {K : Kit} {i : K.Id} {p : P}
  {m w : Memory P K} {c : Call P K} {x y : Config P K Bool}

def Away (i : K.Id) (m w : Memory P K) : Prop :=
  ∀ s, Memory.mk (update m.cells i s) m.regs m.logs =
    (Memory.mk (update w.cells i s) w.regs w.logs : Memory P K)

theorem Away.refl (m : Memory P K) (i : K.Id) : Away i m m := fun _ => rfl

theorem Away.symm (h : Away i m w) : Away i w m := fun _ => (h _).symm

theorem Away.trans {u : Memory P K} (h : Away i m w) (g : Away i w u) :
    Away i m u := fun _ => (h _).trans (g _)

theorem Away.set (h : Away i m w) (s : (K.obj i).State) :
    Away i {m with cells := update m.cells i s} w := by
  intro t
  simp only [update_idem]
  exact h t

theorem Away.eval (h : Away i m w) (p : P) (ha : ¬ c.Here i) :
    Away i (c.eval p m).1 (c.eval p w).1 ∧ (c.eval p m).2 = (c.eval p w).2 ∧
    (c.eval p m).1.cells i = m.cells i := by
  have he := h (m.cells i)
  simp only [Memory.mk.injEq] at he
  obtain ⟨hc,hr,hl⟩ := he
  cases c with
  | read => exact ⟨h,hr,rfl⟩
  | write k v =>
    refine ⟨fun s => ?_,rfl,rfl⟩
    have hs := h s
    simp only [Memory.mk.injEq] at hs
    simp only [Call.eval,hs.1,hr,hl]
  | post e v =>
    by_cases pe : p = e
    · simp [Call.eval,pe,h]; rfl
    · refine ⟨fun s => ?_,by simp [Call.eval,pe,hl]; rfl,by simp [Call.eval,pe]⟩
      have hs := h s
      simp only [Memory.mk.injEq] at hs
      simp [Call.eval,pe,hs]
  | use j a =>
    have hj : j ≠ i := by rintro rfl; exact ha (Call.use_here _)
    have hji := Ne.symm hj
    have eq := congrFun hc j
    simp only [update_of_ne hj] at eq
    refine ⟨fun s => ?_,by simp [Call.eval,eq]; rfl,by simp [Call.eval,hji]⟩
    have hs := h s
    simp only [Memory.mk.injEq] at hs
    simp only [Call.eval,Memory.mk.injEq,hr,hl,and_self,and_true,eq]
    rw [update_comm hj, update_comm hj,hs.1]

theorem Away.use (h : Away i m w) (a : (K.obj i).Op) (p : P) :
    Away i ((Call.use i a).eval p m).1 w := h.set _

/-- After the last allowed access, a solo decision cannot depend on the
remaining state at that address. -/
theorem Away.common {n : ℕ} (hm : Away i x.mem y.mem) (he : x.pc p = y.pc p)
    (h : (x.pc p).Short n) (hl : (x.pc p).Limit i 0) :
    ∃ d, x.Possible d ∧ y.Possible d := by
  induction n generalizing x y with
  | zero =>
    cases e : x.pc p with
    | done d => exact ⟨d,⟨[],p,e⟩,[],p,he.symm.trans e⟩
    | ask => simp [e,Tree.Short] at h
  | succ n ih =>
    cases e : x.pc p with
    | done d => exact ⟨d,⟨[],p,e⟩,[],p,he.symm.trans e⟩
    | ask c f =>
      have ey := he.symm.trans e
      rw [e] at h hl
      have hn : ¬ c.Here i := by
        rintro ⟨a,rfl⟩
        obtain ⟨k,hk,_⟩ := hl
        rw [Call.cost_here] at hk
        omega
      obtain ⟨m,r,_⟩ := hm.eval p hn
      have m' : Away i (x.move p).mem (y.move p).mem := by
        rw [Config.moved e,Config.moved ey]; exact m
      have s : (x.move p).pc p = (y.move p).pc p := by
        rw [Config.moved e,Config.moved ey]
        simp only [update_self,r]
      obtain ⟨d,dx,dy⟩ := ih m' s
        (by rw [Config.moved e]; simp only [update_self]; exact h.tail _)
        (by rw [Config.moved e]; simp only [update_self]; exact hl.tail _)
      exact ⟨d, dx.of_next, dy.of_next⟩

end TruthMines.Results.TwoShot

namespace TruthMines.Core.Distributed.SharedMemory.Tree

open Function
open scoped Classical

variable {P : Type} {K : Kit} {i : K.Id}

noncomputable def after (i : K.Id) (v : Option (K.obj i).Reply) :
    Tree P K Bool → Tree P K Bool
  | .done d => .done d
  | .ask c f =>
    if h : c.Here i then
      match v with
      | none => .done false
      | some r => f (cast (congrArg Call.Result h.choose_spec).symm r)
    else .done false

@[simp] theorem after_use (a : (K.obj i).Op)
    (f : (Call.use (P := P) i a).Result → Tree P K Bool) (v : (K.obj i).Reply) :
    (ask (.use i a) f).after i (some v) = f v := by
  rw [after,dite_eq_left (Call.use_here _)]
  rfl

theorem after_limit {t : Tree P K Bool} (h : t.Limit i 1) (g : t.Gate i)
    (v : Option (K.obj i).Reply) : (t.after i v).Limit i 0 := by
  cases t with
  | done => exact trivial
  | ask c f =>
    obtain ⟨a,rfl⟩ := (show c.Here i from g)
    obtain ⟨l,hl,hf⟩ := h
    rw [Call.cost_here] at hl
    cases v with
    | none => rw [after,dite_eq_left (Call.use_here _)]; exact trivial
    | some v => rw [after_use]; exact (hf v).mono (by omega)

end TruthMines.Core.Distributed.SharedMemory.Tree

namespace TruthMines.Results.TwoShot.Tree
export Core.Distributed.SharedMemory.Tree (after after_use after_limit)
end TruthMines.Results.TwoShot.Tree
