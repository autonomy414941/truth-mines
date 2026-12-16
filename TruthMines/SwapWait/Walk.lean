module

public import TruthMines.SwapWait.Sparse

/-!
# Progress on all terms of the transported chain
-/

@[expose] public section

namespace TruthMines.SwapWait

open Finset Function
open SetAgreement (Box Chain unitTerm boundary)
open SetAgreement.Space (Ch On pt bind twice cancel cancel_left cancel_right
  pt_bind add_bind zero_bind sum_bind sum_eval bind_bind)

variable {X Y Z : Type}

variable {P A S D W : Type} [Fintype P] [DecidableEq P] [DecidableEq A]
  {k : ℕ}

variable {M : Protocol P A S D W} {i j : P} {U T : View P A S D W}
  {F : Frame X (History P A S D W)} {x : X}

def Pass (M : Protocol P A S D W) (i : P) (U T : View P A S D W) : Prop :=
  ∀ y ∈ T, ∃ x ∈ U, y = M.step i x ∨ (¬ Go M i U ∧ y = x)

omit [Fintype P] in
theorem pass {z : Layer X} (h : F.Reached (Go M i) x z) :
    Pass M i (F.view x) ((extend F M i).view z) := by
  cases h with
  | low no => exact fun y hy => ⟨y,hy,.inr ⟨no,rfl⟩⟩
  | high => rintro _ ⟨a,ha,rfl⟩; exact ⟨a,ha,.inl rfl⟩
  | bridge no y _ sub =>
    rintro a (ha|⟨b,hb,rfl⟩)
    · exact ⟨a,sub ha,.inr ⟨no,rfl⟩⟩
    exact ⟨b,sub hb,.inl rfl⟩

omit [Fintype P] in
theorem Pass.done (h : Pass M i U T) (d : Done M U) : Done M T := by
  obtain ⟨v,hv⟩ := d
  refine ⟨v,fun y hy => ?_⟩
  obtain ⟨x,hx,rfl|⟨_,rfl⟩⟩ := h y hy
  · obtain ⟨j,hj⟩ := hv _ hx
    refine ⟨j,?_⟩
    by_cases e : j = i
    · subst j; simp [Protocol.step,hj]
    rw [M.other i j x e,hj]
  exact hv _ hx

omit [Fintype P] in
theorem Pass.away (h : Pass M i U T) (ne : j ≠ i) (g : Go M j U) : Go M j T := by
  obtain ⟨⟨s,hs⟩,live⟩ := g
  have move (y) (hy : y ∈ T) : ∃ x ∈ U, y.pc j = x.pc j := by
    obtain ⟨x,hx,rfl|⟨_,rfl⟩⟩ := h y hy
    · exact ⟨x,hx,M.other _ _ _ ne⟩
    exact ⟨_,hx,rfl⟩
  constructor
  · refine ⟨s,fun y hy => ?_⟩
    obtain ⟨x,hx,e⟩ := move y hy
    exact e.trans (hs _ hx)
  intro y hy
  obtain ⟨x,hx,e⟩ := move y hy
  rw [e]; exact live _ hx

def Late (U : View P A S D W) (t : ℕ) := ∀ y ∈ U, t ≤ y.time

omit [Fintype P] in
theorem Pass.late {t : ℕ} (h : Pass M i U T) (g : Late U t) : Late T t := by
  intro y hy
  obtain ⟨x,hx,rfl|⟨_,rfl⟩⟩ := h y hy
  · exact (g _ hx).trans (M.time i x)
  exact g _ hx

omit [Fintype P] in
theorem Pass.gain {t : ℕ} (h : Pass M i U T) (g : Late U t) (run : Go M i U) :
    Late T (t+1) := by
  intro y hy
  obtain ⟨x,hx,rfl|⟨no,_⟩⟩ := h y hy
  · rw [run.tick hx]; exact Nat.succ_le_succ (g _ hx)
  exact (no run).elim

omit [DecidableEq P] [DecidableEq A] in
theorem available (s : Sparse U (2*k)) (size : 2*k < Fintype.card P) :
    Done M U ∨ ∃ i, Go M i U := by
  obtain ⟨I,J,b,f,_⟩ := s
  obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card
    (show I.card < (univ : Finset P).card by rw [card_univ]; omega)
  by_cases live : ∀ x ∈ U, ∀ d, M.op i (x.pc i) ≠ .done d
  · exact .inr ⟨i,f i hi,live⟩
  push Not at live
  obtain ⟨x,hx,d,e⟩ := live
  obtain ⟨z,hz⟩ := f i hi
  refine .inl ⟨d,fun y hy => ⟨i,?_⟩⟩
  rw [hz y hy,← hz x hx,e]

end TruthMines.SwapWait
