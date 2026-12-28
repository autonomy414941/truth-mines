module

public import TruthMines.Core.Complexity.SubexponentialSAT.BoundedLanguage
public import TruthMines.Core.Complexity.FiniteStackTM2.Structured.BinaryRegisterLength

/-! Connect the actual parser and sparsification replay (register
language) with bounded arithmetic and grouped counting code. The
common finite scratch registers are empty at every component boundary.
All costs are the verified symbol-step upper bounds. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.MixedMachine

open FiniteStackTM2.Structured RegisterBinary
open BoundedLanguage

variable {S A : Type}

def liftCommand : RegCmd S A→RegCmd (S⊕Fin 5) A
  | .skip => .skip
  | .inc r => .inc (.inl r)
  | .dec r => .dec (.inl r)
  | .clear r => .clear (.inl r)
  | .copy src dst h => .copy (.inl src) (.inl dst) (fun he => h (Sum.inl.inj he))
  | .add src dst => .add (.inl src) (.inl dst)
  | .sub src dst => .sub (.inl src) (.inl dst)
  | .get a i r h => .get a (.inl i) (.inl r) (fun he => h (Sum.inl.inj he))
  | .put a i r h => .put a (.inl i) (.inl r) (fun he => h (Sum.inl.inj he))
  | .cons a r => .cons a (.inl r)
  | .tail a => .tail a
  | .clearArray a => .clearArray a
  | .seq u v => .seq (liftCommand u) (liftCommand v)
  | .ifNonzero r u v => .ifNonzero (.inl r) (liftCommand u) (liftCommand v)
  | .whileNonzero r u => .whileNonzero (.inl r) (liftCommand u)

variable [DecidableEq S] [DecidableEq A]

theorem liftCommand_exec {p : RegCmd S A} {M N : Registers S A} {t : ℕ}
    (h : RegExec p M N t) : RegExec (liftCommand p) (liftState M) (liftState N) t := by
  induction h with
  | skip M => exact RegExec.skip _
  | inc M r => simpa [liftCommand,liftState_setScalar] using RegExec.inc (liftState M) (.inl r)
  | dec M r => simpa [liftCommand,liftState_setScalar] using RegExec.dec (liftState M) (.inl r)
  | clear M r => simpa [liftCommand,liftState_setScalar] using RegExec.clear (liftState M) (.inl r)
  | copy M src dst hne =>
    simpa [liftCommand,liftState_setScalar] using
      RegExec.copy (liftState M) (.inl src) (.inl dst) (fun he => hne (Sum.inl.inj he))
  | add M src dst => simpa [liftCommand,liftState_setScalar] using RegExec.add (liftState M) (.inl src) (.inl dst)
  | sub M src dst => simpa [liftCommand,liftState_setScalar] using RegExec.sub (liftState M) (.inl src) (.inl dst)
  | get M a idx dst hne pre post v ha hi =>
    simpa [liftCommand,liftState_setScalar] using
      RegExec.get (liftState M) a (.inl idx) (.inl dst) (fun he => hne (Sum.inl.inj he)) pre post v ha hi
  | put M a idx src hne pre post old ha hi =>
    simpa [liftCommand,liftState_setArray] using
      RegExec.put (liftState M) a (.inl idx) (.inl src) (fun he => hne (Sum.inl.inj he)) pre post old ha hi
  | cons M a src => simpa [liftCommand,liftState_setArray] using RegExec.cons (liftState M) a (.inl src)
  | tail M a v vs h => simpa [liftCommand,liftState_setArray] using RegExec.tail (liftState M) a v vs h
  | clearArray M a => simpa [liftCommand,liftState_setArray] using RegExec.clearArray (liftState M) a
  | seq hu hv ihu ihv => exact RegExec.seq ihu ihv
  | ifTrue hr hu ihu => exact RegExec.ifTrue hr ihu
  | ifFalse hr hv ihv => exact RegExec.ifFalse hr ihv
  | whileFalse hr => exact RegExec.whileFalse hr
  | whileTrue hr hu hv ihu ihv => exact RegExec.whileTrue hr ihu ihv

inductive Program (S A : Type)
  | register (p : RegCmd S A)
  | arithmetic (p : BoundedLanguage.Cmd S A)
  | seq (p q : Program S A)
  | ifNonzero (r : S) (p q : Program S A)
  | whileNonzero (r : S) (p : Program S A)

def Program.compile : Program S A→RegCmd (S⊕Fin 5) A
  | .register p => liftCommand p
  | .arithmetic p => p.compile
  | .seq u v => .seq u.compile v.compile
  | .ifNonzero r u v => .ifNonzero (.inl r) u.compile v.compile
  | .whileNonzero r u => .whileNonzero (.inl r) u.compile

/-- A terminating mixed execution indexed by actual symbol-step cost.
The magnitude bound is analytical and not a runtime oracle. -/
inductive Run (B : ℕ) : Program S A→Registers S A→Registers S A→ℕ→Prop
  | register {p M N t} (h : RegExec p M N t) : Run B (.register p) M N t
  | arithmetic {p M N t} (h : BoundedLanguage.Exec B p M N t) :
      Run B (.arithmetic p) M N (stepCost B*t)
  | seq {u v M N O t w} (hu : Run B u M N t) (hv : Run B v N O w) : Run B (.seq u v) M O (t+w)
  | ifTrue {r u v M N t} (hr : 0 < M.scalar r) (hu : Run B u M N t) :
      Run B (.ifNonzero r u v) M N (1+t)
  | ifFalse {r u v M N t} (hr : M.scalar r=0) (hv : Run B v M N t) :
      Run B (.ifNonzero r u v) M N (1+t)
  | whileFalse {r u M} (hr : M.scalar r=0) : Run B (.whileNonzero r u) M M 1
  | whileTrue {r u M N O t w} (hr : 0 < M.scalar r) (hu : Run B u M N t)
      (hv : Run B (.whileNonzero r u) N O w) : Run B (.whileNonzero r u) M O (1+t+w)

theorem Run.compile_correct {B : ℕ} {p : Program S A} {M N : Registers S A} {t : ℕ}
    (h : Run B p M N t) : ∃ u≤t,RegExec p.compile (liftState M) (liftState N) u := by
  induction h with
  | register h => exact ⟨_,le_rfl,liftCommand_exec h⟩
  | arithmetic h => exact h.compile_correct
  | seq h₁ h₂ ih₁ ih₂ =>
    obtain ⟨u,hu,he⟩ := ih₁
    obtain ⟨v,hv,hf⟩ := ih₂
    exact ⟨u+v,by omega,RegExec.seq he hf⟩
  | ifTrue hr h ih =>
    obtain ⟨u,hu,he⟩ := ih
    exact ⟨1+u,by omega,RegExec.ifTrue hr he⟩
  | ifFalse hr h ih =>
    obtain ⟨u,hu,he⟩ := ih
    exact ⟨1+u,by omega,RegExec.ifFalse hr he⟩
  | whileFalse hr => exact ⟨1,le_rfl,RegExec.whileFalse hr⟩
  | whileTrue hr h₁ h₂ ih₁ ih₂ =>
    obtain ⟨u,hu,he⟩ := ih₁
    obtain ⟨v,hv,hf⟩ := ih₂
    exact ⟨1+u+v,by omega,RegExec.whileTrue hr he hf⟩

omit [DecidableEq S] in
theorem binaryInput_lift (input : A) (xs : List Bool) :
    liftState (binaryInput (S:=S) input xs)=binaryInput (S:=S⊕Fin 5) input xs := by
  unfold liftState binaryInput
  congr 1
  funext r
  cases r <;> rfl

theorem binaryInputWithLength_lift (input : A) (len : S) (xs : List Bool) :
    liftState (binaryInputWithLength input len xs)=binaryInputWithLength input (.inl len) xs := by
  rw [binaryInputWithLength,liftState_setScalar,binaryInput_lift]
  rfl

variable [Fintype S] [Fintype A]

theorem Run.binary_outputs {B : ℕ} {p : Program S A} {input output : A}
    {xs ys : List Bool} {N : Registers S A} {t : ℕ}
    (h : Run B p (binaryInput input xs) N t) (hy : N.array output=ys.map Bool.toNat) :
    ∃ n≤9*xs.length+7*ys.length+6+t+
      (2*(liftState N).dataSize+1)*Fintype.card (RegisterStack (S⊕Fin 5) A),
      Nonempty (Turing.TM2OutputsInTime (binaryRegisterMachine p.compile input output) xs (some ys) n) := by
  obtain ⟨u,hu,he⟩ := h.compile_correct
  rw [binaryInput_lift] at he
  obtain ⟨n,hn,hout⟩ := BinaryRegister_outputs he (by simpa using hy)
  exact ⟨n,by omega,hout⟩

theorem Run.binaryLength_outputs {B : ℕ} {p : Program S A} {input output : A} {len : S}
    {xs ys : List Bool} {N : Registers S A} {t : ℕ}
    (h : Run B p (binaryInputWithLength input len xs) N t) (hy : N.array output=ys.map Bool.toNat) :
    ∃ n≤17*xs.length+7*ys.length+9+t+
      (2*(liftState N).dataSize+1)*Fintype.card (RegisterStack (S⊕Fin 5) A),
      Nonempty (Turing.TM2OutputsInTime (binaryLengthRegisterMachine p.compile input output (.inl len)) xs (some ys) n) := by
  obtain ⟨u,hu,he⟩ := h.compile_correct
  rw [binaryInputWithLength_lift] at he
  obtain ⟨n,hn,hout⟩ := binaryLengthRegister_outputs he (by simpa using hy)
  exact ⟨n,by omega,hout⟩

end TruthMines.Core.Complexity.SubexponentialSAT.MixedMachine
