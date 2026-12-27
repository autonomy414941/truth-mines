module

public import TruthMines.Core.Complexity.FiniteStackTM2.Structured.RegisterArithmetic

/-! Finite case dispatch on a bounded scalar, lowering to ordinary
conditionals and decrements. The list of branches is fixed program
text, not a dynamic operation. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.FiniteStackTM2.Structured

variable {S A : Type} [DecidableEq S] [DecidableEq A]

def dispatch (r : S) (fallback : RegCmd S A) : List (RegCmd S A) → RegCmd S A
  | [] => fallback
  | p::ps => .ifNonzero r (.seq (.dec r) (dispatch r fallback ps)) p

/-- The selected branch starts with the dispatch scalar reduced by
the tested cases. All other data are unchanged during dispatch. -/
theorem dispatch_exec (r : S) (fallback : RegCmd S A) (cases : List (RegCmd S A))
    (M N : Registers S A) (n t : ℕ) (hn : M.scalar r = n)
    (h : RegExec (cases[n]?.getD fallback) (M.setScalar r (n-cases.length)) N t) :
    ∃ u ≤ t+2*cases.length, RegExec (dispatch r fallback cases) M N u := by
  induction cases generalizing M n with
  | nil =>
    have he : M.setScalar r (n-([] : List (RegCmd S A)).length) = M := by
      rw [List.length_nil,Nat.sub_zero,← hn,Registers.setScalar_self]
    rw [he] at h
    exact ⟨t,by simp,h⟩
  | cons p ps ih =>
    cases n with
    | zero =>
      have he : M.setScalar r (0-(p::ps).length) = M := by
        rw [Nat.zero_sub,← hn,Registers.setScalar_self]
      rw [he] at h
      have h' : RegExec p M N t := h
      refine ⟨1+t,by simp; omega,RegExec.ifFalse hn h'⟩
    | succ n =>
      let P := M.setScalar r n
      have hP : P.scalar r = n := by simp [P]
      have h' : RegExec (ps[n]?.getD fallback) (P.setScalar r (n-ps.length)) N t := by
        simpa [P,List.length_cons,Nat.succ_sub_succ_eq_sub] using h
      obtain ⟨u,hu,hh⟩ := ih P n hP h'
      have hd : RegExec (.dec r) M P 1 := by simpa [P,hn] using RegExec.dec M r
      exact ⟨1+(1+u),by simp; omega,RegExec.ifTrue (by omega) (RegExec.seq hd hh)⟩

end TruthMines.Core.Complexity.FiniteStackTM2.Structured
