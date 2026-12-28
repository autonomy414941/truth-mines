module

public import TruthMines.Core.Complexity.SubexponentialSAT.ReplayBank
public import TruthMines.Core.Complexity.SubexponentialSAT.RawPackScan
public import TruthMines.Core.Complexity.SubexponentialSAT.DensePass
public import TruthMines.Core.Complexity.SubexponentialSAT.RegisterFamilyInitLoop

/-! Explicit disjoint finite register banks for parsing, dense naming,
family initialization, and the independent sparse/leaf decision bank. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.FrontMachine

open FiniteStackTM2.Structured BoundedLanguage.Expression LeafRegisters ReplayMachine

inductive ExtraReg
  | control (i : Fin 16)
  | pack (i : Fin 4)
  | reverse (i : Fin 3)
  | parser (i : Fin 13)
  | dense (i : Fin 11)
  | compare (i : Fin 8)
  | fill (i : Fin 3)
  | initialize (i : Fin 22)
  deriving DecidableEq,Fintype

abbrev S (p : Stmt Scalar Buffer) := ScalarBank p ExtraReg
abbrev A := ArrayBank (Fin 9)

def extraEmbed (p : Stmt Scalar Buffer) : ExtraReg ↪ S p :=
  (rightEmbed (Fin 2) ExtraReg).trans ((rightEmbed (Fin 5) _).trans
    ((rightEmbed RegisterReplay.Reg _).trans (rightEmbed (Bank p) _)))

def control (p : Stmt Scalar Buffer) (i : Fin 16) : S p := extraEmbed p (.control i)
def packRoles (p : Stmt Scalar Buffer) : RegisterTokens.Roles (S p) :=
  (⟨ExtraReg.pack,fun _ _ h => ExtraReg.pack.inj h⟩ : Fin 4 ↪ ExtraReg).trans (extraEmbed p)
def reverseRoles (p : Stmt Scalar Buffer) : RegisterArrayOps.Roles (S p) :=
  (⟨ExtraReg.reverse,fun _ _ h => ExtraReg.reverse.inj h⟩ : Fin 3 ↪ ExtraReg).trans (extraEmbed p)
def parserRoles (p : Stmt Scalar Buffer) : RegisterParser.Roles (S p) :=
  (⟨ExtraReg.parser,fun _ _ h => ExtraReg.parser.inj h⟩ : Fin 13 ↪ ExtraReg).trans (extraEmbed p)
def denseRoles (p : Stmt Scalar Buffer) : RegisterDense.Roles (S p) :=
  (⟨ExtraReg.dense,fun _ _ h => ExtraReg.dense.inj h⟩ : Fin 11 ↪ ExtraReg).trans (extraEmbed p)
def compareRoles (p : Stmt Scalar Buffer) : RegisterDense.CompareRoles (S p) :=
  (⟨ExtraReg.compare,fun _ _ h => ExtraReg.compare.inj h⟩ : Fin 8 ↪ ExtraReg).trans (extraEmbed p)
def fillRoles (p : Stmt Scalar Buffer) : RegisterArrayOps.Roles (S p) :=
  (⟨ExtraReg.fill,fun _ _ h => ExtraReg.fill.inj h⟩ : Fin 3 ↪ ExtraReg).trans (extraEmbed p)
def initRoles (p : Stmt Scalar Buffer) : RegisterFamilyInit.Roles (S p) :=
  (⟨ExtraReg.initialize,fun _ _ h => ExtraReg.initialize.inj h⟩ : Fin 22 ↪ ExtraReg).trans (extraEmbed p)

@[simp] theorem control_apply (p : Stmt Scalar Buffer) (i : Fin 16) :
    control p i = .inr (.inr (.inr (.inr (.control i)))) := rfl
@[simp] theorem packRoles_apply (p : Stmt Scalar Buffer) (i : Fin 4) :
    packRoles p i = .inr (.inr (.inr (.inr (.pack i)))) := rfl
@[simp] theorem reverseRoles_apply (p : Stmt Scalar Buffer) (i : Fin 3) :
    reverseRoles p i = .inr (.inr (.inr (.inr (.reverse i)))) := rfl
@[simp] theorem parserRoles_apply (p : Stmt Scalar Buffer) (i : Fin 13) :
    parserRoles p i = .inr (.inr (.inr (.inr (.parser i)))) := rfl
@[simp] theorem denseRoles_apply (p : Stmt Scalar Buffer) (i : Fin 11) :
    denseRoles p i = .inr (.inr (.inr (.inr (.dense i)))) := rfl
@[simp] theorem compareRoles_apply (p : Stmt Scalar Buffer) (i : Fin 8) :
    compareRoles p i = .inr (.inr (.inr (.inr (.compare i)))) := rfl
@[simp] theorem fillRoles_apply (p : Stmt Scalar Buffer) (i : Fin 3) :
    fillRoles p i = .inr (.inr (.inr (.inr (.fill i)))) := rfl
@[simp] theorem initRoles_apply (p : Stmt Scalar Buffer) (i : Fin 22) :
    initRoles p i = .inr (.inr (.inr (.inr (.initialize i)))) := rfl

def frontArray (i : Fin 9) : A := .inr (.inr i)
def input : A := frontArray 0
def reversed : A := frontArray 1
def denseArray : A := frontArray 7
def output : A := frontArray 8

def parserArrays : RegisterParser.Arrays A :=
  ⟨fun i => frontArray ⟨i.val+2,by omega⟩,by
    intro i j h
    apply Fin.ext
    have hh := congrArg Fin.val (Sum.inr.inj (Sum.inr.inj h))
    change i.val+2=j.val+2 at hh
    omega⟩

def denseArrays : RegisterDense.Arrays A :=
  ⟨fun i => if i.val<3 then parserArrays ⟨i.val,by omega⟩ else denseArray,by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [parserArrays,frontArray,denseArray]⟩

def familyArrays : RegisterFamilyInit.Arrays A :=
  ⟨fun i => if i=0 then denseArray else if i=1 then parserArrays 3 else if i=2 then parserArrays 4 else scratch,by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [denseArray,parserArrays,frontArray,scratch]⟩

@[simp] theorem denseArrays_zero : denseArrays 0=parserArrays 0 := rfl
@[simp] theorem denseArrays_one : denseArrays 1=parserArrays 1 := rfl
@[simp] theorem denseArrays_two : denseArrays 2=parserArrays 2 := rfl
@[simp] theorem denseArrays_three : denseArrays 3=denseArray := rfl
@[simp] theorem familyArrays_zero : familyArrays 0=denseArray := rfl
@[simp] theorem familyArrays_one : familyArrays 1=parserArrays 3 := rfl
@[simp] theorem familyArrays_two : familyArrays 2=parserArrays 4 := rfl
@[simp] theorem familyArrays_three : familyArrays 3=scratch := rfl

theorem parser_ne_input (i : Fin 5) : input≠parserArrays i := by simp [input,frontArray,parserArrays]
theorem parser_ne_reversed (i : Fin 5) : reversed≠parserArrays i := by simp [reversed,frontArray,parserArrays]
theorem dense_ne_parser (i : Fin 5) : denseArray≠parserArrays i := by
  intro h
  have he := congrArg Fin.val (Sum.inr.inj (Sum.inr.inj h))
  change 7=i.val+2 at he
  omega

def inputLength (p : Stmt Scalar Buffer) : S p := control p 0
def tripleCount (p : Stmt Scalar Buffer) : S p := control p 1
def remainder (p : Stmt Scalar Buffer) : S p := control p 2
def three (p : Stmt Scalar Buffer) : S p := control p 3

end TruthMines.Core.Complexity.SubexponentialSAT.FrontMachine
