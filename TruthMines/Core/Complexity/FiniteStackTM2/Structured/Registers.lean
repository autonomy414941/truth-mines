module

public import TruthMines.Core.Complexity.FiniteStackTM2.Structured.ArrayWrite
public import Mathlib.Tactic.FinCases

/-! Typed mathematical registers, represented by the actual finite
stack machine's unary scalar stacks and delimiter-separated arrays.
Each primitive below has a verified compiled execution; the numeric
bound is on the machine's symbol steps. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.FiniteStackTM2.Structured

open Function

variable {S A : Type} [DecidableEq S] [DecidableEq A]

/-- Logical registers, with independent scalar and array index sets. -/
structure Registers (S A : Type) where
  scalar : S → ℕ
  array : A → List ℕ

abbrev RegisterStack (S A : Type) := (S ⊕ A) ⊕ Fin 3

def scalarReg (r : S) : RegisterStack S A := .inl (.inl r)
def arrayReg (r : A) : RegisterStack S A := .inl (.inr r)
def tempReg (r : Fin 3) : RegisterStack S A := .inr r

def Registers.setScalar (M : Registers S A) (r : S) (v : ℕ) : Registers S A :=
  ⟨update M.scalar r v, M.array⟩

def Registers.setArray (M : Registers S A) (r : A) (v : List ℕ) : Registers S A :=
  ⟨M.scalar, update M.array r v⟩

/-- All three temporary stacks are empty at each logical instruction
boundary. -/
def Registers.encoded (M : Registers S A) : RegisterStack S A → List Bool
  | .inl (.inl r) => List.replicate (M.scalar r) true
  | .inl (.inr r) => encodeCells (M.array r)
  | .inr _ => []

omit [DecidableEq S] [DecidableEq A] in
@[simp] theorem Registers.encoded_scalar (M : Registers S A) (r : S) :
    M.encoded (scalarReg r) = List.replicate (M.scalar r) true := rfl

omit [DecidableEq S] [DecidableEq A] in
@[simp] theorem Registers.encoded_array (M : Registers S A) (r : A) :
    M.encoded (arrayReg r) = encodeCells (M.array r) := rfl

omit [DecidableEq S] [DecidableEq A] in
@[simp] theorem Registers.encoded_temp (M : Registers S A) (r : Fin 3) :
    M.encoded (tempReg r) = [] := rfl

theorem Registers.encoded_setScalar (M : Registers S A) (r : S) (v : ℕ) :
    (M.setScalar r v).encoded = update M.encoded (scalarReg r) (List.replicate v true) := by
  funext k
  rcases k with (i|i)|i
  · by_cases h : i = r
    · subst i; simp [Registers.setScalar, scalarReg, Registers.encoded]
    · simp [Registers.encoded, Registers.setScalar, scalarReg, h]
  · simp [Registers.encoded, Registers.setScalar, scalarReg]
  · simp [Registers.encoded, scalarReg]

theorem Registers.encoded_setArray (M : Registers S A) (r : A) (v : List ℕ) :
    (M.setArray r v).encoded = update M.encoded (arrayReg r) (encodeCells v) := by
  funext k
  rcases k with (i|i)|i
  · simp [Registers.encoded, Registers.setArray, arrayReg]
  · by_cases h : i = r
    · subst i; simp [Registers.setArray, arrayReg, Registers.encoded]
    · simp [Registers.encoded, Registers.setArray, arrayReg, h]
  · simp [Registers.encoded, arrayReg]

/-- The six distinct access roles, with the three scratch stacks
reserved by the representation. -/
def accessRoles (a : A) (idx dst : S) (hne : idx ≠ dst) : Fin 6 ↪ RegisterStack S A where
  toFun i := if i = 0 then arrayReg a else if i = 1 then scalarReg idx else
    if i = 2 then scalarReg dst else if i = 3 then tempReg 0 else
    if i = 4 then tempReg 1 else tempReg 2
  inj' := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      simp_all [arrayReg, scalarReg, tempReg, Ne.symm hne]

omit [DecidableEq S] [DecidableEq A] in
@[simp] theorem accessRoles_zero (a : A) (i d : S) (h : i ≠ d) :
    accessRoles a i d h 0 = arrayReg a := rfl
omit [DecidableEq S] [DecidableEq A] in
@[simp] theorem accessRoles_one (a : A) (i d : S) (h : i ≠ d) :
    accessRoles a i d h 1 = scalarReg i := rfl
omit [DecidableEq S] [DecidableEq A] in
@[simp] theorem accessRoles_two (a : A) (i d : S) (h : i ≠ d) :
    accessRoles a i d h 2 = scalarReg d := rfl
omit [DecidableEq S] [DecidableEq A] in
@[simp] theorem accessRoles_three (a : A) (i d : S) (h : i ≠ d) :
    accessRoles a i d h 3 = tempReg 0 := rfl
omit [DecidableEq S] [DecidableEq A] in
@[simp] theorem accessRoles_four (a : A) (i d : S) (h : i ≠ d) :
    accessRoles a i d h 4 = tempReg 1 := rfl
omit [DecidableEq S] [DecidableEq A] in
@[simp] theorem accessRoles_five (a : A) (i d : S) (h : i ≠ d) :
    accessRoles a i d h 5 = tempReg 2 := rfl

theorem registerInc_exec (M : Registers S A) (r : S) :
    Exec (.push (scalarReg r) true) M.encoded
      (M.setScalar r (M.scalar r + 1)).encoded 1 := by
  rw [M.encoded_setScalar]
  simpa [List.replicate_succ] using Exec.push (scalarReg r) true M.encoded

theorem registerDec_exec (M : Registers S A) (r : S) :
    Exec (.pop (scalarReg r)) M.encoded (M.setScalar r (M.scalar r - 1)).encoded 1 := by
  rw [M.encoded_setScalar]
  simpa using Exec.pop (scalarReg r) M.encoded

theorem registerClear_exec (M : Registers S A) (r : S) :
    Exec (clear (scalarReg r)) M.encoded (M.setScalar r 0).encoded (2*M.scalar r+1) := by
  rw [M.encoded_setScalar]
  simpa using clear_exec (scalarReg r) M.encoded

/-- Copy one scalar into another, overwriting it. -/
def copyRegister (src dst : S) : Cmd (RegisterStack S A) Bool :=
  .seq (clear (scalarReg dst)) (copyStack (scalarReg src) (scalarReg dst) (tempReg 0))

theorem registerCopy_exec (M : Registers S A) (src dst : S) (h : src ≠ dst) :
    Exec (copyRegister (A := A) src dst) M.encoded (M.setScalar dst (M.scalar src)).encoded
      ((2*M.scalar dst+1)+(5*M.scalar src+2)) := by
  let N := M.setScalar dst 0
  have h₁ := registerClear_exec M dst
  have h₂ := copyStack_exec (scalarReg src) (scalarReg dst) (tempReg 0)
    (by simpa [scalarReg] using h) (by simp [scalarReg,tempReg]) (by simp [scalarReg,tempReg])
    N.encoded (by simp)
  have hsrc : N.encoded (scalarReg src) = List.replicate (M.scalar src) true := by
    simp [N, Registers.setScalar, h]
  have hdst : N.encoded (scalarReg dst) = [] := by simp [N, Registers.setScalar]
  rw [hsrc, hdst, List.length_replicate, List.append_nil] at h₂
  have he : update N.encoded (scalarReg dst) (List.replicate (M.scalar src) true) =
      (M.setScalar dst (M.scalar src)).encoded := by
    unfold N
    rw [Registers.encoded_setScalar, Registers.encoded_setScalar, update_idem]
  rw [he] at h₂
  exact Exec.seq h₁ h₂

/-- Bounded unary addition, preserving every register except dst. -/
def addRegister (src dst : S) : Cmd (RegisterStack S A) Bool :=
  addUnary (scalarReg src) (scalarReg dst) (tempReg 0) (tempReg 1)

theorem registerAdd_exec (M : Registers S A) (src dst : S) :
    Exec (addRegister (A := A) src dst) M.encoded
      (M.setScalar dst (M.scalar src + M.scalar dst)).encoded (7*M.scalar src+3) := by
  rw [M.encoded_setScalar]
  exact addUnary_exec (scalarReg src) (scalarReg dst) (tempReg 0) (tempReg 1)
    (by simp [scalarReg,tempReg]) (by simp [scalarReg,tempReg]) (by simp [tempReg])
    (by simp [scalarReg,tempReg]) true (M.scalar src) (M.scalar dst) M.encoded
    (by simp) (by simp) (by simp) (by simp)

/-- Bounded unary saturating subtraction, preserving every register except dst. -/
def subRegister (src dst : S) : Cmd (RegisterStack S A) Bool :=
  subUnary (scalarReg src) (scalarReg dst) (tempReg 0) (tempReg 1)

theorem registerSub_exec (M : Registers S A) (src dst : S) :
    Exec (subRegister (A := A) src dst) M.encoded
      (M.setScalar dst (M.scalar dst - M.scalar src)).encoded (8*M.scalar src+3) := by
  rw [M.encoded_setScalar]
  exact subUnary_exec (scalarReg src) (scalarReg dst) (tempReg 0) (tempReg 1)
    (by simp [scalarReg,tempReg]) (by simp [scalarReg,tempReg]) (by simp [tempReg])
    (by simp [scalarReg,tempReg]) true (M.scalar src) (M.scalar dst) M.encoded
    (by simp) (by simp) (by simp) (by simp)

/-- Read a cell into the destination scalar, overwriting it. -/
def getRegister (a : A) (idx dst : S) (hne : idx ≠ dst) : Cmd (RegisterStack S A) Bool :=
  .seq (clear (scalarReg dst)) (readCellAt (accessRoles a idx dst hne))

theorem registerGet_exec (M : Registers S A) (a : A) (idx dst : S) (hne : idx ≠ dst)
    (pre post : List ℕ) (v : ℕ)
    (hA : M.array a = pre ++ v :: post) (hI : M.scalar idx = pre.length) :
    ∃ n ≤ (2*M.scalar dst+1) + (9*(encodeCells (M.array a)).length+10*M.scalar idx+10),
      Exec (getRegister a idx dst hne) M.encoded (M.setScalar dst v).encoded n := by
  let N := M.setScalar dst 0
  have h₁ := registerClear_exec M dst
  obtain ⟨n, hn, h₂⟩ := readCellAt_exec (accessRoles a idx dst hne) pre post v N.encoded
    (by simp [N, Registers.setScalar, hA]) (by simp [N, Registers.setScalar, hne, hI])
    (by simp) (by simp) (by simp)
  have he : update N.encoded (accessRoles a idx dst hne 2)
      (List.replicate v true ++ N.encoded (accessRoles a idx dst hne 2)) =
      (M.setScalar dst v).encoded := by
    rw [accessRoles_two, Registers.encoded_scalar]
    have hz : N.scalar dst = 0 := by simp [N, Registers.setScalar]
    rw [hz, List.replicate_zero, List.append_nil]
    unfold N
    rw [Registers.encoded_setScalar, Registers.encoded_setScalar, update_idem]
  rw [he] at h₂
  refine ⟨_, ?_, Exec.seq h₁ h₂⟩
  rw [hA,hI]
  omega

/-- Write the value scalar into a selected cell of the array. -/
def putRegister (a : A) (idx value : S) (hne : idx ≠ value) : Cmd (RegisterStack S A) Bool :=
  writeCellAt (accessRoles a idx value hne)

theorem registerPut_exec (M : Registers S A) (a : A) (idx value : S) (hne : idx ≠ value)
    (pre post : List ℕ) (old : ℕ)
    (hA : M.array a = pre ++ old :: post) (hI : M.scalar idx = pre.length) :
    ∃ n ≤ 6*(encodeCells (M.array a)).length+10*M.scalar idx+6*M.scalar value+10,
      Exec (putRegister a idx value hne) M.encoded
        (M.setArray a (pre ++ M.scalar value :: post)).encoded n := by
  obtain ⟨n, hn, h⟩ := writeCellAt_exec (accessRoles a idx value hne) pre post old (M.scalar value)
    M.encoded (by simp [hA]) (by simp [hI]) (by simp) (by simp) (by simp) (by simp)
  refine ⟨n, ?_, ?_⟩
  · simpa [hA,hI] using hn
  · rw [M.encoded_setArray]
    simpa [putRegister] using h

/-- Prepend one cell to an array, retaining the source scalar. -/
def consRegister (a : A) (value : S) : Cmd (RegisterStack S A) Bool :=
  .seq (.push (arrayReg a) false) (copyStack (scalarReg value) (arrayReg a) (tempReg 0))

theorem registerCons_exec (M : Registers S A) (a : A) (value : S) :
    Exec (consRegister a value) M.encoded (M.setArray a (M.scalar value :: M.array a)).encoded
      (1+(5*M.scalar value+2)) := by
  let E := update M.encoded (arrayReg a) (false :: encodeCells (M.array a))
  have h₁ : Exec (.push (arrayReg a) false) M.encoded E 1 := Exec.push _ _ _
  have h₂ := copyStack_exec (scalarReg value) (arrayReg a) (tempReg 0)
    (by simp [scalarReg,arrayReg]) (by simp [scalarReg,tempReg]) (by simp [arrayReg,tempReg])
    E (by simp [E,arrayReg,tempReg,Registers.encoded])
  have hv : E (scalarReg value) = List.replicate (M.scalar value) true := by
    simp [E,scalarReg,arrayReg,Registers.encoded]
  have ha : E (arrayReg a) = false :: encodeCells (M.array a) := by simp [E]
  rw [hv, ha, List.length_replicate] at h₂
  have he : update E (arrayReg a) (List.replicate (M.scalar value) true ++ false :: encodeCells (M.array a)) =
      (M.setArray a (M.scalar value :: M.array a)).encoded := by
    rw [M.encoded_setArray]
    simp [E, encodeCells]
  rw [he] at h₂
  exact Exec.seq h₁ h₂

theorem registerTail_exec (M : Registers S A) (a : A) (v : ℕ) (vs : List ℕ)
    (ha : M.array a = v::vs) :
    Exec (dropCell (arrayReg a)) M.encoded (M.setArray a vs).encoded (2*v+2) := by
  rw [M.encoded_setArray]
  exact dropCell_exec (arrayReg a) v (encodeCells vs) M.encoded (by simp [ha, encodeCells])

theorem registerClearArray_exec (M : Registers S A) (a : A) :
    Exec (clear (arrayReg a)) M.encoded (M.setArray a []).encoded
      (2*(encodeCells (M.array a)).length+1) := by
  rw [M.encoded_setArray]
  simpa [encodeCells] using clear_exec (arrayReg a) M.encoded

end TruthMines.Core.Complexity.FiniteStackTM2.Structured

