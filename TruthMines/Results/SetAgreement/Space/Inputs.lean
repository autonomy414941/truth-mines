module

public import TruthMines.Results.SetAgreement.Space.Erasure

/-!
# Execution domains carried by input boxes

All processes invoke before any instruction. A box allows each
process an independent finite set of proposals. Its domain contains
exactly the configurations reached on those assignments. Passing
to a smaller box only restricts this domain.
-/

@[expose] public section

namespace TruthMines.Results.SetAgreement.Space

open TruthMines.Core.Distributed.ExecutionCells TruthMines.Core.Distributed.ExecutionCells.Space

open Finset Function

variable {P A V S D : Type} [Fintype P] [Fintype A] [DecidableEq P]
  [DecidableEq A] [DecidableEq S] [DecidableEq D]
  {M : Protocol P A V S D} {B C : Box P D} {x : Disk P A V S} {k : ℕ}

structure Regular (M : Protocol P A V S D) : Prop where
  fresh : Fresh M
  injective : ∀ i, Injective (M.start i)
  free : M.ObstructionFree

def arena (M : Protocol P A V S D) (B : Box P D) : Scene P A V S where
  team := univ
  slots := univ
  probe := ∅
  extra := univ
  floor := 0
  cap _ := 1
  back := ⟨M.initial,fun _ => ∅,fun _ => none⟩
  ok m f := ∃ (d : P → D) (w : List P), (∀ i, d i ∈ B i) ∧ M.run (M.init d) w = ⟨m,f⟩

def Has (M : Protocol P A V S D) (x : Disk P A V S) (d : D) : Prop :=
  ∃ i s, x.box i = {s} ∧ M.next s = .decided d

def Terminal (M : Protocol P A V S D) (x : Disk P A V S) : Prop := ∃ d, Has M x d

def InputCell (M : Protocol P A V S D) (B : Box P D) (x : Disk P A V S) : Prop :=
  (arena M B).Fit M x

def OutputCell (M : Protocol P A V S D) (B : Box P D) (x : Disk P A V S) : Prop :=
  InputCell M B x ∧ Terminal M x

omit [DecidableEq S] [DecidableEq D] in
theorem terminal_iff : (arena M B).Dead M x ↔ Terminal M x := by
  constructor
  · rintro ⟨i,_,s,hs,⟨d,hd⟩ | ⟨a,_,hn⟩⟩
    · exact ⟨d,i,s,hs,hd⟩
    exact (hn (.inl (mem_univ _))).elim
  rintro ⟨d,i,s,hs,hd⟩
  exact ⟨i,mem_univ _,s,hs,.inl ⟨d,hd⟩⟩

omit [DecidableEq D] [Fintype A] in
theorem Has.cut {d : D} {a : Disk.Place P S} (h : Has M x d) (ha : a ∈ x.cuts univ) :
    Has M (x.cut a) d := by
  obtain ⟨i,s,hs,hd⟩ := h
  exact ⟨i,s,Disk.fixed_away ha hs,hd⟩

omit [DecidableEq D] [Fintype A] in
theorem Terminal.cut {a : Disk.Place P S} (h : Terminal M x) (ha : a ∈ x.cuts univ) :
    Terminal M (x.cut a) := h.imp fun _ he => he.cut ha

omit [DecidableEq S] [DecidableEq D] [Fintype P] [Fintype A] in
theorem path_of_solo {c : State P A V S} {i : P} (h : M.Solo c i) :
    Path M c.mem (c.pc i) := by
  obtain ⟨n,d,hn⟩ := h
  induction n generalizing c with
  | zero => exact .done hn
  | succ n ih =>
    rw [List.replicate_succ,Protocol.run] at hn
    have hu := ih hn
    cases he : M.next (c.pc i) with
    | decided y => exact .done he
    | inspect r => exact .read he (by simpa [Protocol.tick,he] using hu)
    | write a v t => exact .post he (by simpa [Protocol.tick,he] using hu)

omit [DecidableEq S] [DecidableEq D] in
theorem Regular.good (h : Regular M) (B : Box P D) : (arena M B).Good M := by
  refine ⟨h.fresh,empty_subset _,by simp [arena],Subset.rfl,fun _ => zero_lt_one,
    fun j hj => (hj (mem_univ j)).elim,?_,?_,?_⟩
  · rintro m f ⟨d,w,hd,hw⟩ j _ r hr
    exact ⟨d,w ++ [j],hd,by rw [Protocol.run_append,hw]; simp [Protocol.run,Protocol.tick,hr]⟩
  · rintro m f ⟨d,w,hd,hw⟩ j _ a v t hr
    exact ⟨d,w ++ [j],hd,by rw [Protocol.run_append,hw]; simp [Protocol.run,Protocol.tick,hr]⟩
  rintro m f ⟨d,w,_,hw⟩ j _
  exact path_of_solo (h.free ⟨m,f⟩ ⟨d,w,hw⟩ j)

omit [DecidableEq D] in
theorem InputCell.cut {a : Disk.Place P S} (h : InputCell M B x) (g : Regular M)
    (ha : a ∈ x.cuts univ) : InputCell M B (x.cut a) :=
  Scene.Fit.cut h (g.good B) ha

omit [DecidableEq D] in
theorem InputCell.mono (h : InputCell M B x) (e : ∀ i, B i ⊆ C i) :
    InputCell M C x := by
  refine ⟨h.outside,h.full,h.valid,h.distinct,?_⟩
  intro f hf
  obtain ⟨d,w,hd,hw⟩ := h.joint f hf
  exact ⟨d,w,fun i => e i (hd i),hw⟩

omit [DecidableEq D] in
theorem InputCell.square (h : InputCell M B x) :
    bind (Disk.bd univ x) (Disk.bd univ) = 0 := Scene.Fit.square h

omit [DecidableEq D] in
theorem Regular.move (g : Regular M) (hk : k + Fintype.card A ≤ Fintype.card P)
    (hn : k < Fintype.card P) (B : Box P D) : (arena M B).Vanish M k := by
  have h := g.good B
  rcases (univ : Finset A).eq_empty_or_nonempty with he | hc
  · exact Scene.empty_bank h he (by simpa only [arena,card_univ] using hn)
  exact Scene.acyclic (Marked.erasure M) h rfl hc (by simpa only [arena,card_univ] using hk)

omit [DecidableEq D] in
theorem InputCell.safe [Nonempty S] (h : InputCell M B x) (g : M.Safe k) (O : Finset D)
    (hd : ∀ d ∈ O, Has M x d) : O.card ≤ k ∧ ∀ d ∈ O, ∃ i, d ∈ B i := by
  obtain ⟨f,hf⟩ := Scene.Fit.choice h
  obtain ⟨d,w,hw,he⟩ := h.joint f hf
  obtain ⟨Q,hq,hs⟩ := g d w
  have hu (v) (hv : v ∈ O) : v ∈ Q ∧ ∃ i, d i = v := by
    obtain ⟨i,s,hi,hv⟩ := hd v hv
    apply hs v
    rw [he]
    exact ⟨i,by change M.next (f i) = _; rw [(Scene.Fit.fixed h (mem_univ i) hi _).mp
      (hf i (mem_univ _)),hv]⟩
  refine ⟨le_trans (card_le_card fun v hv => (hu v hv).1) hq,?_⟩
  intro v hv
  obtain ⟨i,hi⟩ := (hu v hv).2
  exact ⟨i,hi ▸ hw i⟩

end TruthMines.Results.SetAgreement.Space
