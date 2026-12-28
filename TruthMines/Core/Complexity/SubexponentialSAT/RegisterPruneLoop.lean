module

public import TruthMines.Core.Complexity.SubexponentialSAT.RegisterPrune

/-! Complete actual pruning by a polynomial-size bitset scan. The
source bitset is unchanged, and every output entry is overwritten
using the exact strict-subset test. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.RegisterPrune

open FiniteStackTM2.Structured Sparsification Finset

variable {S A : Type} [DecidableEq S] [DecidableEq A]

def scan (r : Roles S) (src dst : A) (k : ℕ) : RegCmd S A :=
  forRange (r 27) (r 28) (step r src dst k)

theorem scan_exec (r : Roles S) (src dst : A) (hne : src≠dst) (k B m : ℕ)
    (F : ClauseFamily (Fin m)) (hw : ∀ D∈F, D.card≤k) (M : Registers S A)
    (hF : FamilyBits k F (M.array src)) (hD : BitsPrefix k (prune F) 0 (M.array dst))
    (hB : (clauseBase m)^k≤B) (hmB : m+2≤B)
    (h : Data r M B m k) (hi : M.scalar (r 27)=0) (hr : M.scalar (r 28)=(clauseBase m)^k) :
    ∃ N t, t ≤ (stepCost B m k+3)*(clauseBase m)^k+1 ∧ RegExec (scan r src dst k) M N t ∧
      Data r N B m k ∧ FamilyBits k F (N.array src) ∧ FamilyBits k (prune F) (N.array dst) := by
  let U := (clauseBase m)^k
  let P := fun (i : ℕ) (V : Registers S A) =>
    Data r V B m k ∧ FamilyBits k F (V.array src) ∧ BitsPrefix k (prune F) i (V.array dst)
  have hbody : ∀ i<U, ∀ V : Registers S A, V.scalar (r 27)=i → V.scalar (r 28)=U-i → P i V →
      ∃ N t, t≤stepCost B m k ∧ RegExec (step r src dst k) V N t ∧
        P (i+1) ((N.setScalar (r 27) (i+1)).setScalar (r 28) (U-(i+1))) := by
    intro i hi' V hi hr hP
    obtain ⟨N,t,ht,hN,hND,hNF,hNP⟩ := step_exec r src dst hne k B m i F hw V hP.2.1 hP.2.2 hB hmB hP.1 hi hi'
    let W := (N.setScalar (r 27) (i+1)).setScalar (r 28) (U-(i+1))
    have hW (x : Fin 31) (h27 : x≠27) (h28 : x≠28) : W.scalar (r x)=N.scalar (r x) :=
      (Registers.scalar_set_ne _ (ne r h28) _).trans (Registers.scalar_set_ne _ (ne r h27) _)
    refine ⟨N,t,ht,hN,?_,hNF,hNP⟩
    constructor
    · intro x
      by_cases h27 : x=27
      · subst x
        rw [show W.scalar (r 27)=i+1 by simp [W,Registers.scalar_set_ne _ (ne r (by decide : (27:Fin 31)≠28))]]
        omega
      by_cases h28 : x=28
      · subst x; simp; omega
      rw [hW x h27 h28]; exact hND.bound x
    · exact (hW 18 (by decide) (by decide)).trans hND.literals
    · exact (hW 10 (by decide) (by decide)).trans hND.base
    · exact (hW 23 (by decide) (by decide)).trans hND.targetCard
    · exact (hW 26 (by decide) (by decide)).trans hND.capacity
  have h27 : ¬(step r src dst k : RegCmd S A).writesScalar (r 27) :=
    step_writesScalar r src dst k _ (fun j hj _ _ _ => ne r (fun he => by have hv := congrArg Fin.val he; omega))
      (ne r (by decide)) (ne r (by decide))
  have h28 : ¬(step r src dst k : RegCmd S A).writesScalar (r 28) :=
    step_writesScalar r src dst k _ (fun j hj _ _ _ => ne r (fun he => by have hv := congrArg Fin.val he; omega))
      (ne r (by decide)) (ne r (by decide))
  obtain ⟨N,t,ht,hN,_,_,hP⟩ := forRange_exec (r 27) (r 28) (ne r (by decide))
    (step r src dst k) U _ P h27 h28 hbody M 0 (by omega) hi (by simpa) ⟨h,hF,hD⟩
  exact ⟨N,t,by simpa using ht,hN,hP.1,hP.2.1,hP.2.2.complete⟩

end TruthMines.Core.Complexity.SubexponentialSAT.RegisterPrune
