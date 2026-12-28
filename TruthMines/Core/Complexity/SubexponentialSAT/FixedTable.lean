module

public import TruthMines.Core.Complexity.SubexponentialSAT.BoundedLoops

/-! Compile fixed natural tables as literal delimiter arrays. Their
sizes and entries are fixed with the mathematical parameters; no
table depending on the input formula is hidden in the program. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.BoundedLanguage

open FiniteStackTM2.Structured

variable {S A : Type} [DecidableEq S] [DecidableEq A]

def prependFixed (a : A) (tmp : S) : List ℕ→Cmd S A
  | [] => .skip
  | x::xs => .seq (prependFixed a tmp xs) (.seq (.const tmp x) (.cons a tmp))

omit [DecidableEq S] [DecidableEq A] in
theorem prependFixed_writesScalar (a : A) (tmp x : S) (xs : List ℕ) (hne : tmp≠x) :
    ¬(prependFixed a tmp xs).writesScalar x := by
  induction xs with
  | nil => simp [prependFixed,Cmd.writesScalar]
  | cons x xs ih => simp [prependFixed,Cmd.writesScalar,ih,hne]

omit [DecidableEq S] [DecidableEq A] in
theorem prependFixed_writesArray (a b : A) (tmp : S) (xs : List ℕ) (hne : a≠b) :
    ¬(prependFixed a tmp xs).writesArray b := by
  induction xs with
  | nil => simp [prependFixed,Cmd.writesArray]
  | cons x xs ih => simp [prependFixed,Cmd.writesArray,ih,hne]

theorem prependFixed_exec (a : A) (tmp : S) (xs : List ℕ) (M : Registers S A) (B : ℕ)
    (hM : Bounded B M) (hLen : xs.length+(M.array a).length≤B) (hVal : ∀ x∈xs,x≤B) :
    ∃ N,Exec B (prependFixed a tmp xs) M N (2*xs.length+1) ∧ Bounded B N ∧
      N.array a=xs++M.array a := by
  induction xs generalizing M with
  | nil => exact ⟨M,by simpa [prependFixed] using Exec.skip M,hM,by simp⟩
  | cons x xs ih =>
    obtain ⟨P,hP,hPb,hPa⟩ := ih M hM (by simp at hLen; omega)
      (fun y hy => hVal y (List.mem_cons_of_mem _ hy))
    let Q := P.setScalar tmp x
    let N := Q.setArray a (x::(xs++M.array a))
    have hx : x≤B := hVal _ List.mem_cons_self
    have hQ := hPb.setScalar tmp x hx
    have h₁ := Exec.const P tmp x hPb hx
    have h₂ : Exec B (.cons a tmp) Q N 1 := by simpa [N,Q,hPa] using Exec.cons Q a tmp hQ
    have hN : Bounded B N := hQ.setArray a _ (by simp at hLen ⊢; omega) (by
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact hx
      rcases List.mem_append.mp hy with hy|hy
      · exact hVal _ (List.mem_cons_of_mem _ hy)
      · exact hM.cell _ _ hy)
    refine ⟨N,?_,hN,by simp [N]⟩
    have ht : 2*(x::xs).length+1=(2*xs.length+1)+(1+1) := by simp; omega
    rw [ht]
    exact Exec.seq hP (Exec.seq h₁ h₂)

def loadFixed (a : A) (tmp : S) (xs : List ℕ) : Cmd S A :=
  .seq (.clearArray a) (prependFixed a tmp xs)

theorem loadFixed_exec (a : A) (tmp : S) (xs : List ℕ) (M : Registers S A) (B : ℕ)
    (hM : Bounded B M) (hLen : xs.length≤B) (hVal : ∀ x∈xs,x≤B) :
    ∃ N,Exec B (loadFixed a tmp xs) M N (2*xs.length+2) ∧ Bounded B N ∧ N.array a=xs := by
  let P := M.setArray a []
  obtain ⟨N,hN,hNb,hNa⟩ := prependFixed_exec a tmp xs P B (hM.setArray a [] (by simp) (by simp))
    (by simpa [P]) hVal
  refine ⟨N,?_,hNb,by simpa [P] using hNa⟩
  have ht : 2*xs.length+2=1+(2*xs.length+1) := by omega
  rw [ht]
  exact Exec.seq (Exec.clearArray M a hM) hN

end TruthMines.Core.Complexity.SubexponentialSAT.BoundedLanguage
