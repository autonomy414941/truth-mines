module

public import TruthMines.Core.Complexity.FiniteStackTM2.Structured.RegisterFrames
public import TruthMines.Core.Complexity.FiniteStackTM2.Structured.RegisterArrayOps

/-! Administrative register initialization for the actual SAT
program. These finite assignments are expanded to real copies and
increments; input-dependent values are always read from registers. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.RegisterSetup

open FiniteStackTM2.Structured

variable {S A : Type} [DecidableEq S] [DecidableEq A]

inductive Source (S : Type)
  | constant (n : ℕ)
  | scalar (r : S)

def Source.value (M : Registers S A) : Source S → ℕ
  | .constant n => n
  | .scalar r => M.scalar r

def write (dst : S) : Source S → RegCmd S A
  | .constant n => setConstant dst n
  | .scalar src => if h : src=dst then .skip else .copy src dst h

def writes : List (S × Source S) → RegCmd S A
  | [] => .skip
  | (dst,src)::ps => .seq (write dst src) (writes ps)

def applyWrites (M : Registers S A) : List (S × Source S) → Registers S A
  | [] => M
  | (dst,src)::ps => applyWrites (M.setScalar dst (src.value M)) ps

def Source.bounded (B : ℕ) : Source S → Prop
  | .constant n => n≤B
  | .scalar _ => True

omit [DecidableEq S] [DecidableEq A] in
theorem Source.value_le {B : ℕ} {M : Registers S A} (h : ∀ x, M.scalar x≤B)
    (src : Source S) (hs : src.bounded B) : src.value M≤B := by
  cases src
  · exact hs
  · exact h _

theorem write_exec (M : Registers S A) (B : ℕ) (dst : S) (src : Source S)
    (h : ∀ x, M.scalar x≤B) (hs : src.bounded B) :
    ∃ t≤10*(B+3), RegExec (write dst src) M (M.setScalar dst (src.value M)) t := by
  cases src with
  | constant n =>
    have hd := h dst
    exact ⟨_,by change n≤B at hs; omega,setConstant_exec M dst n⟩
  | scalar src =>
    by_cases he : src=dst
    · subst src
      refine ⟨1,by omega,?_⟩
      simpa [write,Source.value] using RegExec.skip M
    · have hd := h dst
      have hsrc := h src
      exact ⟨(2*M.scalar dst+1)+(5*M.scalar src+2),by omega,by simpa [write,he,Source.value] using RegExec.copy M src dst he⟩

theorem writes_exec (ps : List (S × Source S)) (M : Registers S A) (B : ℕ)
    (h : ∀ x, M.scalar x≤B) (hs : ∀ p∈ps,p.2.bounded B) :
    ∃ t≤10*(B+3)*(ps.length+1), RegExec (writes ps) M (applyWrites M ps) t ∧
      ∀ x, (applyWrites M ps).scalar x≤B := by
  induction ps generalizing M with
  | nil => exact ⟨1,by simp; omega,RegExec.skip M,h⟩
  | cons p ps ih =>
    rcases p with ⟨dst,src⟩
    have hsv := hs _ List.mem_cons_self
    obtain ⟨t,ht,h₁⟩ := write_exec M B dst src h hsv
    let N := M.setScalar dst (src.value M)
    have hN (x : S) : N.scalar x≤B := by
      by_cases he : x=dst
      · subst x; simpa [N] using Source.value_le h src hsv
      · rw [Registers.scalar_set_ne _ he]; exact h x
    obtain ⟨u,hu,h₂,hP⟩ := ih N hN (fun p hp => hs p (List.mem_cons_of_mem _ hp))
    refine ⟨t+u,?_,RegExec.seq h₁ h₂,hP⟩
    simp only [List.length_cons]
    rw [Nat.mul_succ]
    omega

omit [DecidableEq A] in
theorem write_writesArray (dst : S) (src : Source S) (a : A) :
    ¬(write dst src : RegCmd S A).writesArray a := by
  have h (n : ℕ) : ¬(incMany dst n : RegCmd S A).writesArray a := by
    induction n with
    | zero => simp [incMany,RegCmd.writesArray]
    | succ n ih => simp [incMany,RegCmd.writesArray,ih]
  cases src with
  | constant n => simp [write,setConstant,RegCmd.writesArray,h n]
  | scalar r => by_cases he : r=dst <;> simp [write,he,RegCmd.writesArray]

omit [DecidableEq A] in
theorem write_writesScalar (dst x : S) (src : Source S) (hne : dst≠x) :
    ¬(write dst src : RegCmd S A).writesScalar x := by
  have h (n : ℕ) : ¬(incMany dst n : RegCmd S A).writesScalar x := by
    induction n with
    | zero => simp [incMany,RegCmd.writesScalar]
    | succ n ih => simp [incMany,RegCmd.writesScalar,hne,ih]
  cases src with
  | constant n => simp [write,setConstant,RegCmd.writesScalar,hne,h n]
  | scalar r => by_cases he : r=dst <;> simp [write,he,RegCmd.writesScalar,hne]

omit [DecidableEq A] in
theorem writes_writesScalar (ps : List (S × Source S)) (x : S) (h : ∀ p∈ps,p.1≠x) :
    ¬(writes ps : RegCmd S A).writesScalar x := by
  induction ps with
  | nil => simp [writes,RegCmd.writesScalar]
  | cons p ps ih =>
    rcases p with ⟨d,s⟩
    simp [writes,RegCmd.writesScalar,write_writesScalar d x s (h _ List.mem_cons_self),
      ih (fun p hp => h p (List.mem_cons_of_mem _ hp))]

omit [DecidableEq A] in
theorem writes_writesArray (ps : List (S × Source S)) (a : A) :
    ¬(writes ps : RegCmd S A).writesArray a := by
  induction ps with
  | nil => simp [writes,RegCmd.writesArray]
  | cons p ps ih =>
    rcases p with ⟨d,s⟩
    simp [writes,RegCmd.writesArray,write_writesArray,ih]

omit [DecidableEq A] in
theorem applyWrites_array (M : Registers S A) (ps : List (S × Source S)) :
    (applyWrites M ps).array=M.array := by
  induction ps generalizing M with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨dst,src⟩
    exact ih _

end TruthMines.Core.Complexity.SubexponentialSAT.RegisterSetup
