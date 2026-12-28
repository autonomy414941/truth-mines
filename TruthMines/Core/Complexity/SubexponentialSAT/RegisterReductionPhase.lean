module

public import TruthMines.Core.Complexity.SubexponentialSAT.RegisterReductionData

/-! The actual phase calls in the complete reduction register state.
The global bounds and all immutable parameters survive each phase. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.RegisterReduction

open FiniteStackTM2.Structured Sparsification Finset

variable {S A : Type} [DecidableEq S] [DecidableEq A]

theorem copyFamily_exec (r : Roles S) (src dst : A) (hne : src≠dst) (k B m : ℕ)
    (F : ClauseFamily (Fin m)) (M : Registers S A) (hF : FamilyBits k F (M.array src))
    (hD : BitsPrefix k F 0 (M.array dst)) (hB : (clauseBase m)^k≤B) (hmB : m+2≤B)
    (h : Data r M B m k) :
    ∃ N t, t≤20*(B+3)+(60*(B+3)+3)*(clauseBase m)^k+1 ∧
      RegExec (RegisterFamilyCopy.copy (copyRoles r) src dst) M N t ∧
      Data r N B m k ∧ FamilyBits k F (N.array src) ∧ FamilyBits k F (N.array dst) := by
  obtain ⟨N,t,ht,hN,hb,hNF,hND⟩ := RegisterFamilyCopy.copy_exec (copyRoles r) src dst hne
    k B F M hF hD hB (by omega) (fun i => h.bound (.copy i)) (h.fixed (.copy 3) _ rfl)
  have hd := h.afterPhase copyEmb hN
    (fun x hx => RegisterFamilyCopy.copy_writesScalar _ src dst x (hx 0) (hx 1) (hx 2)) hb
    (by
      intro i v hv
      change fixedValue m k (.copy i)=some v at hv
      fin_cases i <;> simp [fixedValue] at hv
      subst v
      exact (hN.scalar_preserved _ (RegisterFamilyCopy.copy_writesScalar _ src dst _
        (ne r (by decide)) (ne r (by decide)) (ne r (by decide)))).trans (h.fixed (.copy 3) _ rfl))
  exact ⟨N,t,ht,hN,hd,hNF,hND⟩

theorem pruneFamily_exec (r : Roles S) (src dst : A) (hne : src≠dst) (k B m : ℕ)
    (F : ClauseFamily (Fin m)) (hw : ∀ D∈F, D.card≤k) (M : Registers S A)
    (hF : FamilyBits k F (M.array src)) (hD : BitsPrefix k (prune F) 0 (M.array dst))
    (hB : (clauseBase m)^k≤B) (hmB : m+2≤B) (h : Data r M B m k) :
    ∃ N t, t≤RegisterPrune.queryCost B m k ∧ RegExec (RegisterPrune.query (pruneRoles r) src dst k) M N t ∧
      Data r N B m k ∧ FamilyBits k F (N.array src) ∧ FamilyBits k (prune F) (N.array dst) := by
  obtain ⟨N,t,ht,hN,hD',hNF,hND⟩ := RegisterPrune.query_exec (pruneRoles r) src dst hne k B m F hw M hF hD hB hmB h.prune
  have hd := h.afterPhase pruneEmb hN
    (fun x hx => RegisterPrune.query_writesScalar _ src dst k x hx) hD'.bound
    (by
      intro i v hv
      change fixedValue m k (.prune i)=some v at hv
      fin_cases i <;> simp [fixedValue] at hv
      all_goals subst v
      · exact hD'.base
      · exact hD'.literals
      · exact hD'.targetCard
      · exact hD'.capacity)
  exact ⟨N,t,ht,hN,hd,hNF,hND⟩

theorem addPetals_exec (r : Roles S) (src dst : A) (hne : src≠dst) (k B m j z : ℕ)
    (F : ClauseFamily (Fin m)) (hw : ∀ D∈F, D.card≤k) (M : Registers S A)
    (hF : FamilyBits k F (M.array src)) (hD : FamilyBits k F (M.array dst))
    (hB : (clauseBase m)^k≤B) (hmB : m+2≤B) (h : Data r M B m k)
    (hj : M.scalar (r (.petals 44))=j) (hz : M.scalar (r (.petals 9))=z) :
    ∃ N t, t≤RegisterPetalAddition.queryCost B m k ∧
      RegExec (RegisterPetalAddition.query (petalRoles r) src dst k) M N t ∧ Data r N B m k ∧
      FamilyBits k F (N.array src) ∧ FamilyBits k (addedPrefix k F j z ((clauseBase m)^k)) (N.array dst) := by
  obtain ⟨N,t,ht,hN,hD',hNF,hND⟩ := RegisterPetalAddition.query_exec (petalRoles r) src dst hne k B m j z F hw M
    hF hD hB hmB (h.petals hj hz)
  have hd := h.afterPhase petalEmb hN
    (fun x hx => RegisterPetalAddition.query_writesScalar _ src dst k x hx) hD'.bound
    (by
      intro i v hv
      change fixedValue m k (.petals i)=some v at hv
      fin_cases i <;> simp [fixedValue] at hv
      all_goals subst v
      · exact hD'.compareBase
      · exact hD'.compareLiterals
      · exact hD'.addBase
      · exact hD'.addLiterals
      · exact hD'.scratch
      · exact hD'.capacity)
  exact ⟨N,t,ht,hN,hd,hNF,hND⟩

theorem addHeart_exec (r : Roles S) (dst : A) (k B m z : ℕ)
    (F : ClauseFamily (Fin m)) (M : Registers S A)
    (hF : FamilyBits k F (M.array dst)) (hB : (clauseBase m)^k≤B) (hmB : m+2≤B)
    (h : Data r M B m k) (hz : M.scalar (r (.heart 9))=z) (hzero : M.scalar (r (.heart 12))=0) :
    ∃ N t, t≤RegisterAddDifference.addCost B m k ∧ RegExec (RegisterAddDifference.add (heartRoles r) dst k) M N t ∧
      Data r N B m k ∧ FamilyBits k (insert (decodeClause m k z) F) (N.array dst) := by
  obtain ⟨N,t,ht,hN,hb,hNF⟩ := RegisterAddDifference.add_exec (heartRoles r) dst k B m z 0 F M hF hB hmB
    (fun i => h.bound (.heart i)) (h.fixed (.heart 20) _ rfl) (h.fixed (.heart 10) _ rfl) hz hzero
  have hd := h.afterPhase heartEmb hN
    (fun x hx => RegisterAddDifference.add_writesScalar _ dst k x (fun i _ _ _ _ => hx i) (hx 21)) hb
    (by
      intro i v hv
      change fixedValue m k (.heart i)=some v at hv
      fin_cases i <;> simp [fixedValue] at hv
      all_goals subst v
      · exact (hN.scalar_preserved _ (RegisterAddDifference.add_writesScalar _ dst k _
          (fun j hj _ h10 _ => ne r (fun he => h10 (Reg.heart.inj he))) (ne r (by decide)))).trans
          (h.fixed (.heart 10) _ rfl)
      · exact (hN.scalar_preserved _ (RegisterAddDifference.add_writesScalar _ dst k _
          (fun j hj _ _ _ => ne r (fun he => by have hv := congrArg Fin.val (Reg.heart.inj he); change j.val=20 at hv; omega))
          (ne r (by decide)))).trans (h.fixed (.heart 20) _ rfl))
  exact ⟨N,t,ht,hN,hd,by simpa using hNF⟩

end TruthMines.Core.Complexity.SubexponentialSAT.RegisterReduction
