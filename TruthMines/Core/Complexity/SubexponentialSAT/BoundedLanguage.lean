module

public import TruthMines.Core.Complexity.SubexponentialSAT.RegisterBinaryAssign

/-! A small bounded arithmetic language for the remaining finite
counting algorithm. Its loops are actual commands, not unbounded
unit-cost operations: each arithmetic/array instruction is expanded
into the verified register language. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.BoundedLanguage

open FiniteStackTM2.Structured RegisterBinary

variable {S A : Type} [DecidableEq S] [DecidableEq A]

/-- Polynomial-size bounded natural registers and delimiter arrays. -/
structure Bounded (B : ℕ) (M : Registers S A) : Prop where
  scalar : ∀ x, M.scalar x≤B
  length : ∀ a, (M.array a).length≤B
  cell : ∀ a n, n∈M.array a → n≤B

omit [DecidableEq A] in
theorem Bounded.setScalar {B : ℕ} {M : Registers S A} (h : Bounded B M) (x : S) (v : ℕ) (hv : v≤B) :
    Bounded B (M.setScalar x v) := by
  constructor
  · intro q
    by_cases he : q=x
    · subst q; simpa using hv
    · rw [Registers.scalar_set_ne _ he]; exact h.scalar q
  · exact h.length
  · exact h.cell

omit [DecidableEq S] in
theorem Bounded.setArray {B : ℕ} {M : Registers S A} (h : Bounded B M) (a : A) (xs : List ℕ)
    (hl : xs.length≤B) (hv : ∀ n∈xs,n≤B) : Bounded B (M.setArray a xs) := by
  constructor
  · exact h.scalar
  · intro b
    by_cases he : b=a
    · subst b; simpa using hl
    · rw [Registers.array_set_ne _ he]; exact h.length b
  · intro b
    by_cases he : b=a
    · subst b; simpa using hv
    · rw [Registers.array_set_ne _ he]; exact h.cell b

omit [DecidableEq S] [DecidableEq A] in
theorem Bounded.encoded_length {B : ℕ} {M : Registers S A} (h : Bounded B M) (a : A) :
    (encodeCells (M.array a)).length≤(B+1)*B :=
  (encodeCells_length_le_of_all_le _ B (h.cell a)).trans (Nat.mul_le_mul_left _ (h.length a))

inductive Cmd (S A : Type)
  | skip
  | assign (op : Op) (dst x y : S)
  | const (dst : S) (n : ℕ)
  | copy (src dst : S) (hne : src≠dst)
  | get (a : A) (idx dst : S) (hne : idx≠dst)
  | put (a : A) (idx src : S) (hne : idx≠src)
  | cons (a : A) (src : S)
  | tail (a : A)
  | clearArray (a : A)
  | seq (p q : Cmd S A)
  | ifNonzero (r : S) (p q : Cmd S A)
  | whileNonzero (r : S) (p : Cmd S A)

def Cmd.compile : Cmd S A → RegCmd (S ⊕ Fin 5) A
  | .skip => .skip
  | .assign op dst x y => RegisterBinary.assign op dst x y
  | .const dst n => setConstant (.inl dst) n
  | .copy src dst h => .copy (.inl src) (.inl dst) (fun he => h (Sum.inl.inj he))
  | .get a idx dst h => .get a (.inl idx) (.inl dst) (fun he => h (Sum.inl.inj he))
  | .put a idx src h => .put a (.inl idx) (.inl src) (fun he => h (Sum.inl.inj he))
  | .cons a src => .cons a (.inl src)
  | .tail a => .tail a
  | .clearArray a => .clearArray a
  | .seq p q => .seq p.compile q.compile
  | .ifNonzero r p q => .ifNonzero (.inl r) p.compile q.compile
  | .whileNonzero r p => .whileNonzero (.inl r) p.compile

/-- Exact high-level executions with one common magnitude/length
bound on each primitive's input state. The number is the actual
number of high-level steps, including all loop tests. -/
inductive Exec (B : ℕ) : Cmd S A → Registers S A → Registers S A → ℕ → Prop
  | skip (M) : Exec B .skip M M 1
  | assign (M) (op dst x y) (h : Bounded B M) :
      Exec B (.assign op dst x y) M (M.setScalar dst (op.eval (M.scalar x) (M.scalar y))) 1
  | const (M) (dst n) (h : Bounded B M) (hn : n≤B) :
      Exec B (.const dst n) M (M.setScalar dst n) 1
  | copy (M) (src dst) (hne : src≠dst) (h : Bounded B M) :
      Exec B (.copy src dst hne) M (M.setScalar dst (M.scalar src)) 1
  | get (M) (a idx dst) (hne : idx≠dst) (h : Bounded B M)
      (hi : M.scalar idx<(M.array a).length) :
      Exec B (.get a idx dst hne) M (M.setScalar dst ((M.array a)[M.scalar idx]'hi)) 1
  | put (M) (a idx src) (hne : idx≠src) (h : Bounded B M)
      (hi : M.scalar idx<(M.array a).length) :
      Exec B (.put a idx src hne) M (M.setArray a ((M.array a).set (M.scalar idx) (M.scalar src))) 1
  | cons (M) (a src) (h : Bounded B M) :
      Exec B (.cons a src) M (M.setArray a (M.scalar src::M.array a)) 1
  | tail (M) (a) (v : ℕ) (vs : List ℕ) (h : Bounded B M) (he : M.array a=v::vs) :
      Exec B (.tail a) M (M.setArray a vs) 1
  | clearArray (M) (a) (h : Bounded B M) :
      Exec B (.clearArray a) M (M.setArray a []) 1
  | seq {p q M N O t u} (hp : Exec B p M N t) (hq : Exec B q N O u) :
      Exec B (.seq p q) M O (t+u)
  | ifTrue {r p q M N t} (h : 0<M.scalar r) (hp : Exec B p M N t) :
      Exec B (.ifNonzero r p q) M N (1+t)
  | ifFalse {r p q M N t} (h : M.scalar r=0) (hq : Exec B q M N t) :
      Exec B (.ifNonzero r p q) M N (1+t)
  | whileFalse {r p M} (h : M.scalar r=0) : Exec B (.whileNonzero r p) M M 1
  | whileTrue {r p M N O t u} (h : 0<M.scalar r) (hp : Exec B p M N t)
      (hw : Exec B (.whileNonzero r p) N O u) : Exec B (.whileNonzero r p) M O (1+t+u)

def stepCost (B : ℕ) : ℕ := assignCost B+50*(B+3)^2

theorem stepCost_pos (B : ℕ) : 0<stepCost B := by unfold stepCost; positivity

/-- Real lowering of every terminating bounded execution, with
polynomial symbol overhead per actual high-level step. -/
theorem Exec.compile_correct {B : ℕ} {p : Cmd S A} {M N : Registers S A} {t : ℕ}
    (h : Exec B p M N t) :
    ∃ u≤stepCost B*t, RegExec p.compile (liftState M) (liftState N) u := by
  have hc : 1≤stepCost B := stepCost_pos B
  induction h with
  | skip M => exact ⟨1,by simpa using hc,RegExec.skip _⟩
  | assign M op dst x y h =>
    obtain ⟨t,ht,he⟩ := assign_exec M op dst x y B h.scalar
    exact ⟨t,by unfold stepCost; simp only [Nat.mul_one]; omega,he⟩
  | const M dst n h hn =>
    have hd := h.scalar dst
    refine ⟨2*M.scalar dst+1+(n+1),?_,?_⟩
    · unfold stepCost; simp only [Nat.mul_one]; nlinarith
    · simpa [Cmd.compile,liftState_setScalar] using setConstant_exec (liftState M) (.inl dst) n
  | copy M src dst hne h =>
    have hs := h.scalar src
    have hd := h.scalar dst
    refine ⟨(2*M.scalar dst+1)+(5*M.scalar src+2),?_,?_⟩
    · unfold stepCost; simp only [Nat.mul_one]; nlinarith
    · simpa [Cmd.compile,liftState_setScalar] using
        RegExec.copy (liftState M) (.inl src) (.inl dst) (fun he => hne (Sum.inl.inj he))
  | get M a idx dst hne h hi =>
    have hd := h.scalar dst
    have hx := h.scalar idx
    have hl := h.encoded_length a
    refine ⟨(2*M.scalar dst+1)+(9*(encodeCells (M.array a)).length+10*M.scalar idx+10),?_,?_⟩
    · unfold stepCost; simp only [Nat.mul_one]; nlinarith
    · apply RegCmd.evalStraight_correct
      simp [Cmd.compile,RegCmd.evalStraight,liftState_setScalar,hi]
  | put M a idx src hne h hi =>
    have hs := h.scalar src
    have hx := h.scalar idx
    have hl := h.encoded_length a
    refine ⟨6*(encodeCells (M.array a)).length+10*M.scalar idx+6*M.scalar src+10,?_,?_⟩
    · unfold stepCost; simp only [Nat.mul_one]; nlinarith
    · apply RegCmd.evalStraight_correct
      simp [Cmd.compile,RegCmd.evalStraight,liftState_setArray,hi]
  | cons M a src h =>
    have hs := h.scalar src
    refine ⟨1+(5*M.scalar src+2),?_,?_⟩
    · unfold stepCost; simp only [Nat.mul_one]; nlinarith
    · simpa [Cmd.compile,liftState_setArray] using RegExec.cons (liftState M) a (.inl src)
  | tail M a v vs h he =>
    have hv := h.cell a v (by rw [he]; exact List.mem_cons_self)
    refine ⟨2*v+2,?_,?_⟩
    · unfold stepCost; simp only [Nat.mul_one]; nlinarith
    · simpa [Cmd.compile,liftState_setArray] using RegExec.tail (liftState M) a v vs he
  | clearArray M a h =>
    have hl := h.encoded_length a
    refine ⟨2*(encodeCells (M.array a)).length+1,?_,?_⟩
    · unfold stepCost; simp only [Nat.mul_one]; nlinarith
    · simpa [Cmd.compile,liftState_setArray] using RegExec.clearArray (liftState M) a
  | seq hp hq ihp ihq =>
    obtain ⟨s,hs,hp'⟩ := ihp
    obtain ⟨v,hv,hq'⟩ := ihq
    exact ⟨s+v,by rw [Nat.mul_add]; omega,RegExec.seq hp' hq'⟩
  | ifTrue hr hp ih =>
    obtain ⟨s,hs,hp'⟩ := ih
    exact ⟨1+s,by rw [Nat.mul_add,Nat.mul_one]; omega,RegExec.ifTrue hr hp'⟩
  | ifFalse hr hq ih =>
    obtain ⟨s,hs,hq'⟩ := ih
    exact ⟨1+s,by rw [Nat.mul_add,Nat.mul_one]; omega,RegExec.ifFalse hr hq'⟩
  | whileFalse hr =>
    exact ⟨1,by simpa using hc,RegExec.whileFalse hr⟩
  | whileTrue hr hp hw ihp ihw =>
    obtain ⟨s,hs,hp'⟩ := ihp
    obtain ⟨v,hv,hw'⟩ := ihw
    exact ⟨1+s+v,by rw [Nat.mul_add,Nat.mul_add,Nat.mul_one]; omega,RegExec.whileTrue hr hp' hw'⟩

end TruthMines.Core.Complexity.SubexponentialSAT.BoundedLanguage
