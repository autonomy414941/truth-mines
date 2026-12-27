module

public import TruthMines.Core.Complexity.FiniteStackTM2.Simulation
public import Mathlib.Data.Fintype.Sum

/-! A structured finite-control stack language and its direct lowering
to Mathlib's stack Turing machine. A compiled primitive performs one
bounded symbol operation, never an arbitrary transformation of an
unbounded stack. The loop semantics carries the actual machine-step
count. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.FiniteStackTM2.Structured

open Turing Function

variable {K Γ : Type}

/-- Uniform stack alphabet, a finite collection of stacks, structured
control flow and single-symbol operations. -/
inductive Cmd (K Γ : Type)
  | skip
  | push (k : K) (a : Γ)
  | pop (k : K)
  | move (src dst : K)
  | copyTop (src dst : K)
  | seq (p q : Cmd K Γ)
  | branch (k : K) (test : Option Γ → Bool) (yes no : Cmd K Γ)
  | loop (k : K) (test : Option Γ → Bool) (body : Cmd K Γ)

/-- Finite local labels of a compiled command. Sequence, branch and
loop continuations are encoded by the syntax-directed disjoint sums. -/
def Cmd.Label : Cmd K Γ → Type
  | .skip | .push _ _ | .pop _ | .move _ _ | .copyTop _ _ => Unit
  | .seq p q => p.Label ⊕ q.Label
  | .branch _ _ p q => Unit ⊕ (p.Label ⊕ q.Label)
  | .loop _ _ p => Unit ⊕ p.Label

noncomputable instance Cmd.labelFintype (p : Cmd K Γ) : Fintype p.Label := by
  induction p with
  | skip | push | pop | move | copyTop => exact inferInstanceAs (Fintype Unit)
  | seq p q hp hq =>
      letI := hp
      letI := hq
      exact inferInstanceAs (Fintype (p.Label ⊕ q.Label))
  | branch k t p q hp hq =>
      letI := hp
      letI := hq
      exact inferInstanceAs (Fintype (Unit ⊕ (p.Label ⊕ q.Label)))
  | loop k t p hp =>
      letI := hp
      exact inferInstanceAs (Fintype (Unit ⊕ p.Label))

def Cmd.entry : (p : Cmd K Γ) → p.Label
  | .skip | .push _ _ | .pop _ | .move _ _ | .copyTop _ _ => ()
  | .seq p _ => Sum.inl p.entry
  | .branch _ _ _ _ | .loop _ _ _ => Sum.inl ()

variable [DecidableEq K] [Inhabited Γ]

/-- The mathematical single-symbol transfer of the top of a stack.
It is well-defined even when the source and destination coincide. -/
def takeTop (S : K → List Γ) (src dst : K) (remove : Bool) : K → List Γ :=
  let S' := if remove then update S src (S src).tail else S
  match (S src).head? with
  | none => S'
  | some a => update S' dst (a :: S' dst)

/-- Syntax-directed continuation compiler. Its state has one scratch
symbol; any test is a function on the finite alphabet alone. -/
def Cmd.code {Λ : Type} :
    (p : Cmd K Γ) → (p.Label → Λ) → Λ → p.Label →
      TM2.Stmt (fun _ : K => Γ) Λ (Option Γ)
  | .skip, _, ret, _ => .goto fun _ => ret
  | .push k a, _, ret, _ => .push k (fun _ => a) (.goto fun _ => ret)
  | .pop k, _, ret, _ => .pop k (fun _ o => o) (.goto fun _ => ret)
  | .move src dst, _, ret, _ =>
      .pop src (fun _ o => o)
        (.branch Option.isSome (.push dst (fun o => o.getD default) (.goto fun _ => ret))
          (.goto fun _ => ret))
  | .copyTop src dst, _, ret, _ =>
      .peek src (fun _ o => o)
        (.branch Option.isSome (.push dst (fun o => o.getD default) (.goto fun _ => ret))
          (.goto fun _ => ret))
  | .seq p q, emb, _ret, Sum.inl l =>
      p.code (fun i => emb (Sum.inl i)) (emb (Sum.inr q.entry)) l
  | .seq _p q, emb, ret, Sum.inr l =>
      q.code (fun i => emb (Sum.inr i)) ret l
  | .branch k test p q, emb, _, Sum.inl () =>
      .peek k (fun _ o => o) (.goto fun o =>
        if test o then emb (Sum.inr (Sum.inl p.entry)) else emb (Sum.inr (Sum.inr q.entry)))
  | .branch _ _ p _, emb, ret, Sum.inr (Sum.inl l) =>
      p.code (fun i => emb (Sum.inr (Sum.inl i))) ret l
  | .branch _ _ _ q, emb, ret, Sum.inr (Sum.inr l) =>
      q.code (fun i => emb (Sum.inr (Sum.inr i))) ret l
  | .loop k test p, emb, ret, Sum.inl () =>
      .peek k (fun _ o => o) (.goto fun o => if test o then emb (Sum.inr p.entry) else ret)
  | .loop _ _ p, emb, _, Sum.inr l =>
      p.code (fun i => emb (Sum.inr i)) (emb (Sum.inl ())) l

/-- Operational execution relation, counting one finite-control
instruction per stack symbol operation and per condition test. -/
inductive Exec : Cmd K Γ → (K → List Γ) → (K → List Γ) → ℕ → Prop
  | skip (S : K → List Γ) : Exec .skip S S 1
  | push (k : K) (a : Γ) (S : K → List Γ) :
      Exec (.push k a) S (update S k (a :: S k)) 1
  | pop (k : K) (S : K → List Γ) :
      Exec (.pop k) S (update S k (S k).tail) 1
  | move (src dst : K) (S : K → List Γ) :
      Exec (.move src dst) S (takeTop S src dst true) 1
  | copyTop (src dst : K) (S : K → List Γ) :
      Exec (.copyTop src dst) S (takeTop S src dst false) 1
  | seq {p q : Cmd K Γ} {S T U : K → List Γ} {n m : ℕ} :
      Exec p S T n → Exec q T U m → Exec (.seq p q) S U (n + m)
  | branchTrue {k : K} {test : Option Γ → Bool} {p q : Cmd K Γ}
      {S U : K → List Γ} {n : ℕ} :
      test (S k).head? = true → Exec p S U n → Exec (.branch k test p q) S U (1 + n)
  | branchFalse {k : K} {test : Option Γ → Bool} {p q : Cmd K Γ}
      {S U : K → List Γ} {n : ℕ} :
      test (S k).head? = false → Exec q S U n → Exec (.branch k test p q) S U (1 + n)
  | loopFalse {k : K} {test : Option Γ → Bool} {p : Cmd K Γ}
      {S : K → List Γ} :
      test (S k).head? = false → Exec (.loop k test p) S S 1
  | loopTrue {k : K} {test : Option Γ → Bool} {p : Cmd K Γ}
      {S T U : K → List Γ} {n m : ℕ} :
      test (S k).head? = true → Exec p S T n →
        Exec (.loop k test p) T U m → Exec (.loop k test p) S U (1 + n + m)

/-- Actual iteration of the existing TM2 step function. -/
abbrev run {Λ : Type} (M : Λ → TM2.Stmt (fun _ : K => Γ) Λ (Option Γ)) (n : ℕ)
    (c : TM2.Cfg (fun _ : K => Γ) Λ (Option Γ)) :=
  (fun o : Option (TM2.Cfg (fun _ : K => Γ) Λ (Option Γ)) => o.bind (TM2.step M))^[n] (some c)

omit [Inhabited Γ] in
theorem run_add {Λ : Type} {M : Λ → TM2.Stmt (fun _ : K => Γ) Λ (Option Γ)}
    {a b c : TM2.Cfg (fun _ : K => Γ) Λ (Option Γ)} {n m : ℕ}
    (h₁ : run M n a = some b) (h₂ : run M m b = some c) :
    run M (n + m) a = some c := by
  unfold run at *
  rw [Nat.add_comm, Function.iterate_add_apply, h₁, h₂]

/-- Continuation correctness for every execution, independent of the
surrounding larger finite program. -/
theorem Exec.compile {p : Cmd K Γ} {S T : K → List Γ} {n : ℕ}
    (h : Exec p S T n) {Λ : Type}
    (M : Λ → TM2.Stmt (fun _ : K => Γ) Λ (Option Γ))
    (emb : p.Label → Λ) (ret : Λ)
    (hc : ∀ l, M (emb l) = p.code emb ret l) (v : Option Γ) :
    ∃ v', run M n ⟨some (emb p.entry), v, S⟩ = some ⟨some ret, v', T⟩ := by
  induction h generalizing ret v with
  | skip S => exact ⟨v, by simp [Cmd.entry, run]; rw [hc ()]; rfl⟩
  | push k a S => exact ⟨v, by simp [Cmd.entry, run]; rw [hc ()]; rfl⟩
  | pop k S => exact ⟨(S k).head?, by simp [Cmd.entry, run]; rw [hc ()]; rfl⟩
  | move src dst S =>
      refine ⟨(S src).head?, ?_⟩
      cases hh : (S src).head? <;> simp [Cmd.entry, run, hh, takeTop] <;> rw [hc ()] <;> simp [Cmd.code, hh]
  | copyTop src dst S =>
      refine ⟨(S src).head?, ?_⟩
      cases hh : (S src).head? <;> simp [Cmd.entry, run, hh, takeTop] <;> rw [hc ()] <;> simp [Cmd.code, hh]
  | @seq p q S T U n m hp hq ihp ihq =>
      obtain ⟨v₁, h₁⟩ := ihp (fun i => emb (Sum.inl i)) (emb (Sum.inr q.entry))
        (fun l => hc (Sum.inl l)) v
      obtain ⟨v₂, h₂⟩ := ihq (fun i => emb (Sum.inr i)) ret (fun l => hc (Sum.inr l)) v₁
      exact ⟨v₂, run_add h₁ h₂⟩
  | @branchTrue k test p q S U n ht hbody ih =>
      obtain ⟨v', hbody'⟩ := ih (fun i => emb (Sum.inr (Sum.inl i))) ret
        (fun l => hc (Sum.inr (Sum.inl l))) (S k).head?
      refine ⟨v', run_add (m := _) ?_ hbody'⟩
      simp [run, Cmd.entry]; rw [hc (Sum.inl ())]; simp [Cmd.code, ht]
  | @branchFalse k test p q S U n ht hbody ih =>
      obtain ⟨v', hbody'⟩ := ih (fun i => emb (Sum.inr (Sum.inr i))) ret
        (fun l => hc (Sum.inr (Sum.inr l))) (S k).head?
      refine ⟨v', run_add (m := _) ?_ hbody'⟩
      simp [run, Cmd.entry]; rw [hc (Sum.inl ())]; simp [Cmd.code, ht]
  | @loopFalse k test p S ht =>
      exact ⟨(S k).head?, by simp [run, Cmd.entry]; rw [hc (Sum.inl ())]; simp [Cmd.code, ht]⟩
  | @loopTrue k test p S T U n m ht hbody hloop ihbody ihloop =>
      obtain ⟨v', hbody'⟩ := ihbody (fun i => emb (Sum.inr i)) (emb (Sum.inl ()))
        (fun l => hc (Sum.inr l)) (S k).head?
      obtain ⟨v'', hloop'⟩ := ihloop emb ret hc v'
      refine ⟨v'', run_add (run_add ?_ hbody') hloop'⟩
      simp [run, Cmd.entry]; rw [hc (Sum.inl ())]; simp [Cmd.code, ht]


variable [Fintype K] [Fintype Γ]

/-- Compile a complete command to a genuine finite-stack TM2. Every
internal stack has the fixed finite alphabet Γ, and the label type
is finite by the syntax of the command. -/
noncomputable def Cmd.machine (p : Cmd K Γ) (input output : K) : FinTM2 where
  K := K
  k₀ := input
  k₁ := output
  Γ := fun _ => Γ
  Λ := p.Label ⊕ Unit
  main := Sum.inl p.entry
  σ := Option Γ
  initialState := none
  m := fun l => match l with
    | Sum.inl l => p.code Sum.inl (Sum.inr ()) l
    | Sum.inr _ => .load (fun _ => none) .halt

/-- The continuation compiler gives an end-to-end Mathlib machine
execution, adding only one final halting instruction. -/
theorem Exec.outputsInTime {p : Cmd K Γ} {input output : K}
    {xs ys : List Γ} {n : ℕ}
    (h : Exec p (fun k => if k = input then xs else [])
      (fun k => if k = output then ys else []) n) :
    Nonempty (TM2OutputsInTime (p.machine input output) xs (some ys) (n + 1)) := by
  let tm := p.machine input output
  let M : (p.Label ⊕ Unit) → TM2.Stmt (fun _ : K => Γ) (p.Label ⊕ Unit) (Option Γ) := tm.m
  have hc (l : p.Label) :
      M (Sum.inl l) = p.code Sum.inl (Sum.inr ()) l := rfl
  obtain ⟨v, hv⟩ := h.compile M Sum.inl (Sum.inr ()) hc none
  have hhalt : run M 1
      ⟨some (Sum.inr ()), v, fun k : K => if k = output then ys else []⟩ =
      some (haltList tm ys) := by
    simp only [run, Function.iterate_one, Option.bind_some]
    simp [M, tm, Cmd.machine, TM2.step, TM2.stepAux, haltList]
    congr 2
  have hr := run_add hv hhalt
  exact ⟨⟨⟨n + 1, hr⟩, le_rfl⟩⟩

end TruthMines.Core.Complexity.FiniteStackTM2.Structured

