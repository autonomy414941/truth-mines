module

public import TruthMines.Core.Complexity.SubexponentialSAT.TruthMarker

/-! Complete scan of the rectangular incidence space. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.TruthMarker

open FiniteStackTM2.Structured BoundedLanguage.Expression RegisterBinary
open BoundedLanguage Sparsification

variable {S A : Type} [DecidableEq S] [DecidableEq A]

omit [DecidableEq A] in
private theorem set_ne (r : Roles S) (M : Registers S A) {i j : Fin 6} (h : i≠j) (v : ℕ) :
    (M.setScalar (r j) v).scalar (r i)=M.scalar (r i) := Registers.scalar_set_ne _ (ne r h) _
attribute [local simp] set_ne

def loop (r : Roles S) (bits assignment flags : A) : Stmt S A :=
  Expression.forRange (r 0) (r 1) (r 2) (step r bits assignment flags)

theorem loop_run {d k : ℕ} (hd : 0 < d) (r : Roles S) (bits assignment flags : A)
    (hfb : flags≠bits) (hfa : flags≠assignment) (G : ClauseFamily (Fin d×Bool))
    (x : Fin d→Bool) (M : Registers S A) (B : ℕ)
    (hI : M.scalar (r 0)=0) (hRem : M.scalar (r 1)=(clauseBase (2*d))^k*(2*d))
    (h : Data (k:=k) hd r bits assignment flags G x M B 0) :
    ∃ N t,t≤39*((clauseBase (2*d))^k*(2*d))+1 ∧ Run B (loop r bits assignment flags) M N t ∧
      Data (k:=k) hd r bits assignment flags G x N B ((clauseBase (2*d))^k*(2*d)) := by
  let E := (clauseBase (2*d))^k*(2*d)
  let I (j : ℕ) (N : Registers S A) := Data (k:=k) hd r bits assignment flags G x N B j
  have hEB : E≤B := by change (clauseBase (2*d))^k*(2*d)≤B; rw [← hRem]; exact h.bounded.scalar (r 1)
  have hbody : ∀ j < E,∀ M : Registers S A,M.scalar (r 0)=j→M.scalar (r 1)=E-j→M.scalar (r 2)=1→
      Bounded B M→I j M→
      ∃ N t,t≤30 ∧ Run B (step r bits assignment flags) M N t ∧
        N.scalar (r 0)=j ∧ N.scalar (r 1)=E-j ∧ N.scalar (r 2)=1 ∧
        I (j+1) ((N.setScalar (r 0) (j+1)).setScalar (r 1) (E-(j+1))) := by
    intro j hj M hj' hr _ _ hDat
    obtain ⟨N,t,ht,hN,hNi,hNr,hD⟩ := step_run hd r bits assignment flags hfb hfa G x M B j hj hj' hr hDat
    have hU := (hD.bounded.setScalar (r 0) (j+1) (by omega)).setScalar (r 1) (E-(j+1)) (by omega)
    exact ⟨N,t,ht,hN,hNi,hNr,hD.one,⟨hU,hD.bitData,hD.assignmentData,hD.flagData,
      by simp [hD.literals],by simp [hD.one],by simp [hD.two]⟩⟩
  obtain ⟨N,t,ht,hN,_,_,_,hD⟩ := Expression.forRange_run (r 0) (r 1) (r 2)
    (ne r (by decide)) (ne r (by decide)) (ne r (by decide)) (step r bits assignment flags)
    B E 30 hEB I hbody M 0 (by omega) hI (by simpa [E]) h.one h.bounded h
  exact ⟨N,t,by simpa [E] using ht,hN,hD⟩

end TruthMines.Core.Complexity.SubexponentialSAT.TruthMarker
