module

public import TruthMines.Core.Complexity.SubexponentialSAT.ArrayRelabel
public import TruthMines.Core.Complexity.SubexponentialSAT.ExpressionProgram
public import TruthMines.Core.Complexity.SubexponentialSAT.MixedMachine

/-! The finite scratch bank of each expression program is allocated
separately from the ordinary replay control registers. A local
execution lifts to the mixed machine with every disjoint register
and array unchanged. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.BoundedLanguage.Expression

open FiniteStackTM2.Structured RegisterBinary MixedMachine

variable {S A U V : Type}

def leftEmbed (S T : Type) : S ↪ S⊕T := ⟨Sum.inl,Sum.inl_injective⟩
def rightEmbed (S T : Type) : T ↪ S⊕T := ⟨Sum.inr,Sum.inr_injective⟩

abbrev Bank (p : Stmt S A) := S⊕Fin p.slots

def embeddedCmd (p : Stmt S A) : Cmd (Bank p⊕U) (A⊕V) :=
  ((p.compile (leftEmbed S _) (rightEmbed S _) (fun i s h => by change Sum.inr i = Sum.inl s at h; exact Sum.inr_ne_inl h)).relabel
    (leftEmbed (Bank p) U)).relabelArray (leftEmbed A V)

def embeddedProgram (p : Stmt S A) : MixedMachine.Program (Bank p⊕U) (A⊕V) :=
  .arithmetic (embeddedCmd p)

def bankView (p : Stmt S A) (P : Registers (Bank p⊕U) (A⊕V)) : Registers (Bank p) A :=
  viewState (leftEmbed (Bank p) U) (arrayView (leftEmbed A V) P)

def embeddedView (p : Stmt S A) (P : Registers (Bank p⊕U) (A⊕V)) : Registers S A :=
  viewState (leftEmbed S _) (bankView p P)

@[simp] theorem embeddedView_scalar (p : Stmt S A) (P : Registers (Bank p⊕U) (A⊕V)) (s : S) :
    (embeddedView p P).scalar s=P.scalar (.inl (.inl s)) := rfl

@[simp] theorem embeddedView_array (p : Stmt S A) (P : Registers (Bank p⊕U) (A⊕V)) (a : A) :
    (embeddedView p P).array a=P.array (.inl a) := rfl

variable [DecidableEq S] [DecidableEq A] [DecidableEq U] [DecidableEq V]

theorem run_embedded (p : Stmt S A) {B t : ℕ} (P : Registers (Bank p⊕U) (A⊕V))
    (hP : Bounded B P) {N : Registers S A} (h : Run B p (embeddedView p P) N t) :
    ∃ Q,MixedMachine.Run B (embeddedProgram p) P Q (stepCost B*t) ∧ Bounded B Q ∧
      embeddedView p Q=N ∧ (∀ u,Q.scalar (.inr u)=P.scalar (.inr u)) ∧
      (∀ v,Q.array (.inr v)=P.array (.inr v)) := by
  let P₀ := arrayView (leftEmbed A V) P
  let M := bankView p P
  have hP₀ := arrayView_bounded (leftEmbed A V) hP
  have hM : Bounded B M := viewState_bounded (leftEmbed (Bank p) U) hP₀
  obtain ⟨L,hL,hLb,hLv⟩ := h.compile_correct (leftEmbed S _) (rightEmbed S _) (fun i s h => by change Sum.inr i = Sum.inl s at h; exact Sum.inr_ne_inl h)
    M hM rfl
  have hExtra (r : Bank p⊕U) (_ : ∀ s,(leftEmbed (Bank p) U) s ≠ r) : P₀.scalar r≤B := hP.scalar r
  obtain ⟨Q₀,hQ₀,hQ₀v,hQ₀f⟩ := hL.relabel_correct (leftEmbed (Bank p) U) P₀ rfl hExtra
  have hQ₀b : Bounded B Q₀ := relabel_bounded _ L Q₀ B hQ₀v hLb (relabel_extra_bound hQ₀f hExtra)
  have hAB : ExtraArraysBound (leftEmbed A V) B P := fun d _ => ⟨hP.length d,hP.cell d⟩
  obtain ⟨Q,hQ,hQv,hQf⟩ := hQ₀.relabelArray_correct (leftEmbed A V) P rfl hAB
  refine ⟨Q,MixedMachine.Run.arithmetic hQ,relabelArray_bounded _ Q₀ Q B hQv hQ₀b (hQf.bound hAB),?_,?_,?_⟩
  · unfold embeddedView bankView
    rw [hQv,hQ₀v,hLv]
  · intro u
    have hv : Q.scalar (.inr u)=Q₀.scalar (.inr u) := congrFun (congrArg Registers.scalar hQv) _
    exact hv.trans (hQ₀f (.inr u) (fun s h => by change Sum.inl s = Sum.inr _ at h; exact Sum.inl_ne_inr h))
  · intro v
    exact hQf (.inr v) (fun s h => by change Sum.inl s = Sum.inr _ at h; exact Sum.inl_ne_inr h)

end TruthMines.Core.Complexity.SubexponentialSAT.BoundedLanguage.Expression
