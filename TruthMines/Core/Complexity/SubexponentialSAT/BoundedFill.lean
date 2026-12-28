module

public import TruthMines.Core.Complexity.SubexponentialSAT.BoundedLoops

/-! Allocate a variable-size bounded array inside the arithmetic
language. Each inserted cell has a genuine delimiter-stack encoding. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.BoundedLanguage

open FiniteStackTM2.Structured RegisterBinary

variable {S A : Type} [DecidableEq S] [DecidableEq A]

def fillArray (a : A) (rem src one : S) : Cmd S A :=
  .whileNonzero rem (.seq (.cons a src) (.assign .sub rem rem one))

omit [DecidableEq S] [DecidableEq A] in
theorem fillArray_writesScalar (a : A) (rem src one x : S) (hne : rem≠x) :
    ¬(fillArray a rem src one).writesScalar x := by simp [fillArray,Cmd.writesScalar,hne]

omit [DecidableEq S] [DecidableEq A] in
theorem fillArray_writesArray (a b : A) (rem src one : S) (hne : a≠b) :
    ¬(fillArray a rem src one).writesArray b := by simp [fillArray,Cmd.writesArray,hne]

theorem fillArray_exec (a : A) (rem src one : S) (hrs : rem≠src) (hro : rem≠one)
    (B n v : ℕ) (M : Registers S A) (hn : M.scalar rem=n) (hv : M.scalar src=v)
    (ho : M.scalar one=1) (hM : Bounded B M) (hl : n+(M.array a).length≤B) :
    ∃ N,Exec B (fillArray a rem src one) M N (3*n+1) ∧ Bounded B N ∧
      N.array a=List.replicate n v++M.array a ∧ N.scalar rem=0 := by
  induction n generalizing M with
  | zero => exact ⟨M,by simpa [fillArray] using Exec.whileFalse hn,hM,by simp,hn⟩
  | succ n ih =>
    let P := M.setArray a (v::M.array a)
    let Q := P.setScalar rem n
    have hP : Bounded B P := hM.setArray _ _ (by simp; omega) (by
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact hv ▸ hM.scalar src
      · exact hM.cell _ _ hx)
    have hQ : Bounded B Q := hP.setScalar _ _ (by omega)
    have h₁ : Exec B (.cons a src) M P 1 := by simpa [P,hv] using Exec.cons M a src hM
    have h₂ : Exec B (.assign .sub rem rem one) P Q 1 := by simpa [P,Q,Op.eval,hn,ho] using Exec.assign P .sub rem rem one hP
    obtain ⟨N,h₃,hN,hNa,hNr⟩ := ih Q (by simp [Q]) (by simp [Q,P,Registers.scalar_set_ne _ hrs.symm,hv])
      (by simp [Q,P,Registers.scalar_set_ne _ hro.symm,ho]) hQ (by simp [Q,P]; omega)
    refine ⟨N,?_,hN,?_,hNr⟩
    · have hh := Exec.whileTrue (show 0 < M.scalar rem by omega) (Exec.seq h₁ h₂) h₃
      simpa [fillArray,show 3*(n+1)+1=1+(1+1)+(3*n+1) by omega] using hh
    · rw [hNa]
      simp [Q,P,List.replicate_succ',List.append_assoc]

def allocate (a : A) (rem src one : S) : Cmd S A := .seq (.clearArray a) (fillArray a rem src one)

theorem allocate_exec (a : A) (rem src one : S) (hrs : rem≠src) (hro : rem≠one)
    (B n v : ℕ) (M : Registers S A) (hn : M.scalar rem=n) (hv : M.scalar src=v)
    (ho : M.scalar one=1) (hM : Bounded B M) :
    ∃ N,Exec B (allocate a rem src one) M N (3*n+2) ∧ Bounded B N ∧
      N.array a=List.replicate n v ∧ N.scalar rem=0 := by
  let P := M.setArray a []
  have hP : Bounded B P := hM.setArray a [] (by simp) (by simp)
  obtain ⟨N,hN,hNb,hNa,hNr⟩ := fillArray_exec a rem src one hrs hro B n v P hn hv ho hP
    (by simpa [P] using (show n≤B from hn ▸ hM.scalar rem))
  refine ⟨N,?_,hNb,by simpa [P] using hNa,hNr⟩
  simpa [allocate,show 3*n+2=1+(3*n+1) by omega] using Exec.seq (Exec.clearArray M a hM) hN

end TruthMines.Core.Complexity.SubexponentialSAT.BoundedLanguage
