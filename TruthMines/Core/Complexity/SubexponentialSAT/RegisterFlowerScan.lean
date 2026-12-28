module

public import TruthMines.Core.Complexity.SubexponentialSAT.RegisterFlower

/-! Complete scan of every polynomial-size heart code for one
clause-size/petal-size pair, returning the least qualifying code. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.RegisterFlower

open FiniteStackTM2.Structured Sparsification Finset

variable {S A : Type} [DecidableEq S] [DecidableEq A]

def selectedPrefix {m : ℕ} (k : ℕ) (F : ClauseFamily (Fin m)) (threshold j p n found best : ℕ) : Prop :=
  (found=0 ∧ ∀ z<n, ¬validCode k F threshold j p z) ∨
  (found=1 ∧ best<n ∧ validCode k F threshold j p best ∧ ∀ z<best, ¬validCode k F threshold j p z)

theorem selectedPrefix_zero {m : ℕ} (k : ℕ) (F : ClauseFamily (Fin m)) (threshold j p best : ℕ) :
    selectedPrefix k F threshold j p 0 0 best := Or.inl ⟨rfl,fun z hz => by omega⟩

theorem selectedPrefix_step {m : ℕ} (k : ℕ) (F : ClauseFamily (Fin m)) (threshold j p n f b : ℕ)
    (h : selectedPrefix k F threshold j p n f b) :
    selectedPrefix k F threshold j p (n+1)
      (if f=0 ∧ validCode k F threshold j p n then 1 else f)
      (if f=0 ∧ validCode k F threshold j p n then n else b) := by
  rcases h with ⟨hf,hno⟩|⟨hf,hb,hvalid,hmin⟩
  · subst f
    by_cases hv : validCode k F threshold j p n
    · exact Or.inr ⟨by simp [hv],by simp [hv],by simp [hv],by simpa [hv] using hno⟩
    · refine Or.inl ⟨by simp [hv],?_⟩
      intro z hz
      by_cases he : z=n
      · simpa [he] using hv
      · exact hno z (by omega)
  · refine Or.inr ⟨by simp [hf],by simp [hf]; omega,by simpa [hf] using hvalid,by simpa [hf] using hmin⟩

def scanCodes (r : Roles S) (a : A) (k : ℕ) : RegCmd S A :=
  forRange (r 27) (r 28) (step r a k)

theorem scanCodes_exec (r : Roles S) (a : A) (k B m threshold j p : ℕ)
    (F : ClauseFamily (Fin m)) (hw : ∀ D∈F, D.card≤k) (M : Registers S A)
    (hF : FamilyBits k F (M.array a)) (hB : (clauseBase m)^k≤B) (hmB : m+2≤B)
    (h : Data r M B m k threshold j p)
    (hi : M.scalar (r 27)=0) (hr : M.scalar (r 28)=(clauseBase m)^k) (hf : M.scalar (r 34)=0) :
    ∃ N t, t ≤ (stepCost B m k+3)*(clauseBase m)^k+1 ∧ RegExec (scanCodes r a k) M N t ∧
      Data r N B m k threshold j p ∧ FamilyBits k F (N.array a) ∧
      selectedPrefix k F threshold j p ((clauseBase m)^k) (N.scalar (r 34)) (N.scalar (r 35)) := by
  let U := (clauseBase m)^k
  let P := fun (i : ℕ) (V : Registers S A) => Data r V B m k threshold j p ∧ FamilyBits k F (V.array a) ∧
    selectedPrefix k F threshold j p i (V.scalar (r 34)) (V.scalar (r 35))
  have hbody : ∀ i<U, ∀ V : Registers S A, V.scalar (r 27)=i → V.scalar (r 28)=U-i → P i V →
      ∃ N t, t ≤ stepCost B m k ∧ RegExec (step r a k) V N t ∧
        P (i+1) ((N.setScalar (r 27) (i+1)).setScalar (r 28) (U-(i+1))) := by
    intro i hi' V hi hr hP
    obtain ⟨N,t,ht,hN,hND,hfound,hbest⟩ := step_exec r a k B m threshold j p i F hw V hP.2.1 hB hmB hP.1 hi
    have hNF : FamilyBits k F (N.array a) :=
      (hN.array_preserved a (step_writesArray r a k a)).symm ▸ hP.2.1
    let W := (N.setScalar (r 27) (i+1)).setScalar (r 28) (U-(i+1))
    have hW (x : Fin 37) (h27 : x≠27) (h28 : x≠28) : W.scalar (r x)=N.scalar (r x) :=
      (Registers.scalar_set_ne _ (ne r h28) _).trans (Registers.scalar_set_ne _ (ne r h27) _)
    refine ⟨N,t,ht,hN,?_,hNF,?_⟩
    · constructor
      · intro x
        by_cases h27 : x=27
        · subst x
          rw [show W.scalar (r 27)=i+1 by simp [W,Registers.scalar_set_ne _ (ne r (by decide : (27:Fin 37)≠28))]]
          omega
        by_cases h28 : x=28
        · subst x; simp; omega
        rw [hW x h27 h28]; exact hND.bound x
      · exact (hW 18 (by decide) (by decide)).trans hND.literals
      · exact (hW 10 (by decide) (by decide)).trans hND.base
      · exact (hW 23 (by decide) (by decide)).trans hND.clauseSize
      · exact (hW 26 (by decide) (by decide)).trans hND.capacity
      · exact (hW 29 (by decide) (by decide)).trans hND.expected
      · exact (hW 30 (by decide) (by decide)).trans hND.thresh
      · exact (hW 33 (by decide) (by decide)).trans hND.scratch
      · exact (hW 34 (by decide) (by decide)).trans_le hND.found
      · exact (hW 36 (by decide) (by decide)).trans hND.petalSize
    · change selectedPrefix k F threshold j p (i+1) (W.scalar (r 34)) (W.scalar (r 35))
      rw [hW 34 (by decide) (by decide),hW 35 (by decide) (by decide),hfound,hbest]
      exact selectedPrefix_step k F threshold j p i _ _ hP.2.2
  have h27 : ¬(step r a k : RegCmd S A).writesScalar (r 27) :=
    step_writesScalar r a k _ (fun i hi _ _ _ => ne r (fun he => by have hv := congrArg Fin.val he; omega))
      (ne r (by decide)) (ne r (by decide)) (ne r (by decide)) (ne r (by decide)) (ne r (by decide))
  have h28 : ¬(step r a k : RegCmd S A).writesScalar (r 28) :=
    step_writesScalar r a k _ (fun i hi _ _ _ => ne r (fun he => by have hv := congrArg Fin.val he; omega))
      (ne r (by decide)) (ne r (by decide)) (ne r (by decide)) (ne r (by decide)) (ne r (by decide))
  obtain ⟨N,t,ht,hN,_,_,hP⟩ := forRange_exec (r 27) (r 28) (ne r (by decide))
    (step r a k) U _ P h27 h28 hbody M 0 (by omega) hi (by simpa)
    ⟨h,hF,by rw [hf]; exact selectedPrefix_zero k F threshold j p _⟩
  exact ⟨N,t,by simpa using ht,hN,hP.1,hP.2.1,hP.2.2⟩

end TruthMines.Core.Complexity.SubexponentialSAT.RegisterFlower
