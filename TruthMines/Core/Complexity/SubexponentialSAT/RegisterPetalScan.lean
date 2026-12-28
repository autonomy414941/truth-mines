module

public import TruthMines.Core.Complexity.SubexponentialSAT.RegisterPetalStep

/-! Full actual source-family scan for the petal branch. The
destination initially contains the original family and ends with
all of the selected petals added, with duplicate clauses removed. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.RegisterPetalAddition

open FiniteStackTM2.Structured Sparsification Finset

variable {S A : Type} [DecidableEq S] [DecidableEq A]

def scan (r : Roles S) (src dst : A) (k : ℕ) : RegCmd S A :=
  forRange (r 19) (r 43) (step r src dst k)

theorem scan_exec (r : Roles S) (src dst : A) (hne : src≠dst) (k B m j z : ℕ)
    (F : ClauseFamily (Fin m)) (hw : ∀ c∈F, c.card≤k) (M : Registers S A)
    (hF : FamilyBits k F (M.array src)) (hD : FamilyBits k F (M.array dst))
    (hB : (clauseBase m)^k≤B) (hmB : m+2≤B) (h : Data r M B m k j z)
    (hi : M.scalar (r 19)=0) (hr : M.scalar (r 43)=(clauseBase m)^k) :
    ∃ N t, t≤(stepCost B m k+3)*(clauseBase m)^k+1 ∧ RegExec (scan r src dst k) M N t ∧
      Data r N B m k j z ∧ FamilyBits k F (N.array src) ∧
      FamilyBits k (addedPrefix k F j z ((clauseBase m)^k)) (N.array dst) := by
  let U := (clauseBase m)^k
  let P := fun (i : ℕ) (V : Registers S A) => Data r V B m k j z ∧
    FamilyBits k F (V.array src) ∧ FamilyBits k (addedPrefix k F j z i) (V.array dst)
  have hbody : ∀ i<U, ∀ V : Registers S A, V.scalar (r 19)=i → V.scalar (r 43)=U-i → P i V →
      ∃ N t, t≤stepCost B m k ∧ RegExec (step r src dst k) V N t ∧
        P (i+1) ((N.setScalar (r 19) (i+1)).setScalar (r 43) (U-(i+1))) := by
    intro i hi' V hi hr hP
    obtain ⟨N,t,ht,hN,hND,hNF,hNG⟩ :=
      step_exec r src dst hne k B m j z i F hw V hP.2.1 hP.2.2 hB hmB hP.1 hi hi'
    let W := (N.setScalar (r 19) (i+1)).setScalar (r 43) (U-(i+1))
    have hW (x : Fin 48) (h19 : x≠19) (h43 : x≠43) : W.scalar (r x)=N.scalar (r x) :=
      (Registers.scalar_set_ne _ (ne r h43) _).trans (Registers.scalar_set_ne _ (ne r h19) _)
    refine ⟨N,t,ht,hN,?_,hNF,hNG⟩
    constructor
    · intro x
      by_cases h19 : x=19
      · subst x
        rw [show W.scalar (r 19)=i+1 by simp [W,Registers.scalar_set_ne _ (ne r (by decide : (19:Fin 48)≠43))]]
        omega
      by_cases h43 : x=43
      · subst x; simp; omega
      rw [hW x h19 h43]; exact hND.bound x
    · exact (hW 18 (by decide) (by decide)).trans hND.compareLiterals
    · exact (hW 10 (by decide) (by decide)).trans hND.compareBase
    · exact (hW 41 (by decide) (by decide)).trans hND.addLiterals
    · exact (hW 31 (by decide) (by decide)).trans hND.addBase
    · exact (hW 9 (by decide) (by decide)).trans hND.heart
    · exact (hW 44 (by decide) (by decide)).trans hND.clauseSize
    · exact (hW 46 (by decide) (by decide)).trans hND.scratch
    · exact (hW 47 (by decide) (by decide)).trans hND.capacity
  have h19 : ¬ (step r src dst k : RegCmd S A).writesScalar (r 19) :=
    step_writesScalar r src dst k _ (fun i hi _ _ => ne r (fun he => by have hv := congrArg Fin.val he; omega))
      (fun i hi hi' _ => ne r (fun he => by have hv := congrArg Fin.val he; omega))
      (ne r (by decide)) (ne r (by decide)) (ne r (by decide)) (ne r (by decide))
  have h43 : ¬ (step r src dst k : RegCmd S A).writesScalar (r 43) :=
    step_writesScalar r src dst k _ (fun i hi _ _ => ne r (fun he => by have hv := congrArg Fin.val he; omega))
      (fun i hi hi' _ => ne r (fun he => by have hv := congrArg Fin.val he; omega))
      (ne r (by decide)) (ne r (by decide)) (ne r (by decide)) (ne r (by decide))
  obtain ⟨N,t,ht,hN,_,_,hP⟩ := forRange_exec (r 19) (r 43) (ne r (by decide))
    (step r src dst k) U _ P h19 h43 hbody M 0 (by omega) hi (by simpa)
    ⟨h,hF,by simpa using hD⟩
  exact ⟨N,t,by simpa using ht,hN,hP.1,hP.2.1,hP.2.2⟩

end TruthMines.Core.Complexity.SubexponentialSAT.RegisterPetalAddition
