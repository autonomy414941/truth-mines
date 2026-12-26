module

public import TruthMines.Results.ReadNext.Post
public import TruthMines.Results.ReadNext.Omission

/-!
# Safety of the three-operation protocol
-/

@[expose] public noncomputable section

namespace TruthMines.Results.ReadNext

open scoped Classical
open Finset Function

open Interference

variable {P A D : Type} {E : A → A → Prop} {g d : ℕ} [DecidableEq P]
  [DecidableEq (Place (Fin g) A P)]
  {F : Assignment P g d} {C : Ring E d}
  {x : Snapshot P A D g d} {y : Bell P g d} {i : P}

abbrev run (D : Type) (C : Ring E d) (F : Assignment P g d) :=
  (algorithm D C F).expand.machine

omit [DecidableEq P] in
theorem initial (C : Ring E d) (F : Assignment P g d) (u : P → D) :
    Valid C F ((run D C F).init u) (fun _ => none) :=
  ⟨fun _ => ⟨rfl,rfl⟩,fun _ => rfl,fun _ h => (h rfl).elim,fun _ => .inl fun _ _ => rfl⟩

theorem step (hd : 2 ≤ d) (h : Valid C F x y) (i : P) :
    ∃ z, Valid C F ((run D C F).step i x) z := by
  have inv := h.local_ok i
  cases e : x.pc i with
  | publish v =>
    rw [e] at inv
    obtain ⟨val,empty⟩ := inv
    subst v
    refine ⟨y,?_⟩
    rw [Protocol.step,e]
    exact published h empty
  | ring a v =>
    rw [e] at inv
    obtain ⟨eq,sent,fresh⟩ := inv
    subst i
    refine ⟨sound F y a,?_⟩
    rw [Protocol.step,e]
    have same : (if (x.mem (address P C (after a))).isSome then F (after a) else F a) =
        choice F y a := by
      rw [h.flag,choice]
      cases y (after a) <;> simp
    change Valid C F (replace x (F a) (update x.mem (address P C a) (some none))
      (if (x.mem (address P C (after a))).isSome then .fetch (F (after a)) v
       else .fetch (F a) v)) _
    rw [← apply_ite (fun j => Phase.fetch j v),same]
    exact signaled hd h a v fresh sent
  | fetch j v =>
    rw [e] at inv
    obtain ⟨sel,pub⟩ := inv
    refine ⟨y,?_⟩
    rw [Protocol.step,e]
    change Valid C F (replace x i x.mem (.result ((x.mem (.inr j)).join.getD v))) y
    rw [show x.mem (.inr j) = _ from pub]
    exact h.replace ⟨j,sel,pub,rfl⟩
  | result v =>
    rw [Protocol.stopped _ (d := v) (by change ((algorithm D C F).expand.op i _).encode = _; rw [e]; rfl)]
    exact ⟨y,h⟩

theorem reachable (hd : 2 ≤ d) (hr : (run D C F).Reach x) :
    ∃ y, Valid C F x y := by
  obtain ⟨u,path⟩ := hr
  generalize he : (run D C F).init u = z at path
  have init : ∃ y, Valid C F z y := ⟨_,he ▸ initial C F u⟩
  clear he
  induction path with
  | refl => exact init
  | cons i _ ih =>
    obtain ⟨y,hy⟩ := init
    exact ih (step hd hy i)

omit [DecidableEq P] in
theorem selected (h : Valid C F x y) {v : D} (hd : (run D C F).Returns x v) :
    ∃ i j, Selected F y i j ∧ Sent x.input x.mem j ∧ x.input j = v := by
  obtain ⟨i,hi⟩ := hd
  refine ⟨i,?_⟩
  have inv := h.local_ok i
  cases e : x.pc i <;> rw [e] at inv hi
  all_goals simp only [run,Program.machine,Flags.expand,algorithm,Instruction.expand,
    Op.encode,Action.done.injEq] at hi
  all_goals first | contradiction | (subst v; exact inv)

theorem safe [Fintype P] (D : Type) (C : Ring E d) (F : Assignment P g d)
    (hd : 2 ≤ d) {k : ℕ} (size : Fintype.card P - g ≤ k) :
    (run D C F).Safe k := by
  intro x hr O ho
  obtain ⟨y,h⟩ := reachable hd hr
  constructor
  · apply le_trans (count hd h.first x.input O ?_) size
    intro v hv
    obtain ⟨i,j,hij,_,e⟩ := selected h (ho v hv)
    exact ⟨i,j,hij,e⟩
  intro v hv
  obtain ⟨_,j,_,_,e⟩ := selected h (ho v hv)
  exact ⟨j,e⟩

end TruthMines.Results.ReadNext
