module

public import TruthMines.Core.Complexity.FiniteStackTM2.Structured.Registers

/-! A register programming language with finite arrays and bounded
unary arithmetic. Its resource semantics is an upper bound on actual
finite-stack Turing-machine steps, proved by syntax-directed lowering
and the individual compiled read/write/arithmetic guarantees. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.FiniteStackTM2.Structured

open Turing

variable {S A : Type} [DecidableEq S] [DecidableEq A]

/-- Conventional finite-register imperative language; no primitive
can inspect an unbounded word at unit cost. -/
inductive RegCmd (S A : Type)
  | skip
  | inc (r : S)
  | dec (r : S)
  | clear (r : S)
  | copy (src dst : S) (hne : src ≠ dst)
  | add (src dst : S)
  | sub (src dst : S)
  | get (a : A) (idx dst : S) (hne : idx ≠ dst)
  | put (a : A) (idx value : S) (hne : idx ≠ value)
  | cons (a : A) (value : S)
  | tail (a : A)
  | clearArray (a : A)
  | seq (p q : RegCmd S A)
  | ifNonzero (r : S) (p q : RegCmd S A)
  | whileNonzero (r : S) (p : RegCmd S A)

/-- Compile each instruction to single-symbol structured commands. -/
def RegCmd.lower : RegCmd S A → Cmd (RegisterStack S A) Bool
  | .skip => .skip
  | .inc r => .push (scalarReg r) true
  | .dec r => .pop (scalarReg r)
  | .clear r => Structured.clear (scalarReg r)
  | .copy src dst _ => copyRegister src dst
  | .add src dst => addRegister src dst
  | .sub src dst => subRegister src dst
  | .get a idx dst hne => getRegister a idx dst hne
  | .put a idx value hne => putRegister a idx value hne
  | .cons a value => consRegister a value
  | .tail a => dropCell (arrayReg a)
  | .clearArray a => Structured.clear (arrayReg a)
  | .seq p q => .seq p.lower q.lower
  | .ifNonzero r p q => .branch (scalarReg r) Option.isSome p.lower q.lower
  | .whileNonzero r p => .loop (scalarReg r) Option.isSome p.lower

/-- Terminating high-level operational semantics. The index carries
the proven symbol-step upper bound of each instruction and actual
loop/branch composition. Array reads and writes require an in-range
index, and tail requires a nonempty array. -/
inductive RegExec : RegCmd S A → Registers S A → Registers S A → ℕ → Prop
  | skip (M : Registers S A) : RegExec .skip M M 1
  | inc (M : Registers S A) (r : S) :
      RegExec (.inc r) M (M.setScalar r (M.scalar r+1)) 1
  | dec (M : Registers S A) (r : S) :
      RegExec (.dec r) M (M.setScalar r (M.scalar r-1)) 1
  | clear (M : Registers S A) (r : S) :
      RegExec (.clear r) M (M.setScalar r 0) (2*M.scalar r+1)
  | copy (M : Registers S A) (src dst : S) (hne : src ≠ dst) :
      RegExec (.copy src dst hne) M (M.setScalar dst (M.scalar src))
        ((2*M.scalar dst+1)+(5*M.scalar src+2))
  | add (M : Registers S A) (src dst : S) :
      RegExec (.add src dst) M (M.setScalar dst (M.scalar src+M.scalar dst)) (7*M.scalar src+3)
  | sub (M : Registers S A) (src dst : S) :
      RegExec (.sub src dst) M (M.setScalar dst (M.scalar dst-M.scalar src)) (8*M.scalar src+3)
  | get (M : Registers S A) (a : A) (idx dst : S) (hne : idx ≠ dst)
      (pre post : List ℕ) (v : ℕ)
      (hA : M.array a = pre ++ v::post) (hI : M.scalar idx = pre.length) :
      RegExec (.get a idx dst hne) M (M.setScalar dst v)
        ((2*M.scalar dst+1)+(9*(encodeCells (M.array a)).length+10*M.scalar idx+10))
  | put (M : Registers S A) (a : A) (idx value : S) (hne : idx ≠ value)
      (pre post : List ℕ) (old : ℕ)
      (hA : M.array a = pre ++ old::post) (hI : M.scalar idx = pre.length) :
      RegExec (.put a idx value hne) M (M.setArray a (pre ++ M.scalar value::post))
        (6*(encodeCells (M.array a)).length+10*M.scalar idx+6*M.scalar value+10)
  | cons (M : Registers S A) (a : A) (value : S) :
      RegExec (.cons a value) M (M.setArray a (M.scalar value::M.array a)) (1+(5*M.scalar value+2))
  | tail (M : Registers S A) (a : A) (v : ℕ) (vs : List ℕ) (ha : M.array a = v::vs) :
      RegExec (.tail a) M (M.setArray a vs) (2*v+2)
  | clearArray (M : Registers S A) (a : A) :
      RegExec (.clearArray a) M (M.setArray a []) (2*(encodeCells (M.array a)).length+1)
  | seq {p q : RegCmd S A} {M N P : Registers S A} {n m : ℕ} :
      RegExec p M N n → RegExec q N P m → RegExec (.seq p q) M P (n+m)
  | ifTrue {r : S} {p q : RegCmd S A} {M N : Registers S A} {n : ℕ} :
      0 < M.scalar r → RegExec p M N n → RegExec (.ifNonzero r p q) M N (1+n)
  | ifFalse {r : S} {p q : RegCmd S A} {M N : Registers S A} {n : ℕ} :
      M.scalar r = 0 → RegExec q M N n → RegExec (.ifNonzero r p q) M N (1+n)
  | whileFalse {r : S} {p : RegCmd S A} {M : Registers S A} :
      M.scalar r = 0 → RegExec (.whileNonzero r p) M M 1
  | whileTrue {r : S} {p : RegCmd S A} {M N P : Registers S A} {n m : ℕ} :
      0 < M.scalar r → RegExec p M N n → RegExec (.whileNonzero r p) N P m →
      RegExec (.whileNonzero r p) M P (1+n+m)

omit [DecidableEq S] [DecidableEq A] in
private theorem encoded_nonzero (M : Registers S A) (r : S) (h : 0 < M.scalar r) :
    (M.encoded (scalarReg r)).head?.isSome = true := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h)
  simp [hn, List.replicate_succ]

omit [DecidableEq S] [DecidableEq A] in
private theorem encoded_zero (M : Registers S A) (r : S) (h : M.scalar r = 0) :
    (M.encoded (scalarReg r)).head?.isSome = false := by simp [h]

/-- Every terminating high-level execution lowers to a genuine
finite-control machine execution with no more steps than its bound. -/
theorem RegExec.compile {p : RegCmd S A} {M N : Registers S A} {t : ℕ}
    (h : RegExec p M N t) : ∃ n ≤ t, Exec p.lower M.encoded N.encoded n := by
  induction h with
  | skip M => exact ⟨1, le_rfl, Exec.skip _⟩
  | inc M r => exact ⟨1, le_rfl, registerInc_exec M r⟩
  | dec M r => exact ⟨1, le_rfl, registerDec_exec M r⟩
  | clear M r => exact ⟨_, le_rfl, registerClear_exec M r⟩
  | copy M src dst hne => exact ⟨_, le_rfl, registerCopy_exec M src dst hne⟩
  | add M src dst => exact ⟨_, le_rfl, registerAdd_exec M src dst⟩
  | sub M src dst => exact ⟨_, le_rfl, registerSub_exec M src dst⟩
  | get M a idx dst hne pre post v hA hI => exact registerGet_exec M a idx dst hne pre post v hA hI
  | put M a idx value hne pre post old hA hI => exact registerPut_exec M a idx value hne pre post old hA hI
  | cons M a value => exact ⟨_, le_rfl, registerCons_exec M a value⟩
  | tail M a v vs ha => exact ⟨_, le_rfl, registerTail_exec M a v vs ha⟩
  | clearArray M a => exact ⟨_, le_rfl, registerClearArray_exec M a⟩
  | seq hp hq ihp ihq =>
      obtain ⟨n, hn, ep⟩ := ihp
      obtain ⟨m, hm, eq⟩ := ihq
      exact ⟨n+m, Nat.add_le_add hn hm, Exec.seq ep eq⟩
  | @ifTrue r p q M N n hn hp ih =>
      obtain ⟨n', ht, e⟩ := ih
      exact ⟨1+n', by omega, Exec.branchTrue (encoded_nonzero M r hn) e⟩
  | @ifFalse r p q M N n hz hq ih =>
      obtain ⟨n', ht, e⟩ := ih
      exact ⟨1+n', by omega, Exec.branchFalse (encoded_zero M r hz) e⟩
  | @whileFalse r p M hz =>
      exact ⟨1, le_rfl, Exec.loopFalse (encoded_zero M r hz)⟩
  | @whileTrue r p M N P n m hn hp hloop ihp ihloop =>
      obtain ⟨n', ht, ep⟩ := ihp
      obtain ⟨m', ht', eloop⟩ := ihloop
      exact ⟨1+n'+m', by omega, Exec.loopTrue (encoded_nonzero M r hn) ep eloop⟩

variable [Fintype S] [Fintype A]

/-- End-to-end actual Mathlib machine semantics once a high-level
program's initial and final logical register encodings are fixed. -/
theorem RegExec.outputs {p : RegCmd S A} {M N : Registers S A} {t : ℕ}
    (h : RegExec p M N t) (input output : RegisterStack S A) (xs ys : List Bool)
    (hinit : M.encoded = fun k => if k = input then xs else [])
    (hfinal : N.encoded = fun k => if k = output then ys else []) :
    ∃ n ≤ t+1, Nonempty (TM2OutputsInTime (p.lower.machine input output) xs (some ys) n) := by
  obtain ⟨n, hn, he⟩ := h.compile
  rw [hinit, hfinal] at he
  exact ⟨n+1, by omega, he.outputsInTime⟩

end TruthMines.Core.Complexity.FiniteStackTM2.Structured

