module

public import TruthMines.Core.Complexity.SubexponentialSAT.RegisterFamilyCount

/-! Whole-family counting: exact flower cardinality and strict-subset
counts on the canonical support, with no double-counting of clauses. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.RegisterFamilyCount

open FiniteStackTM2.Structured Sparsification Finset

variable {S A : Type} [DecidableEq S] [DecidableEq A]

def prefixCount {m : ℕ} (k : ℕ) (F : ClauseFamily (Fin m)) (side : Bool) (c j n : ℕ) : ℕ :=
  ((range n).filter (eligible k F side c j)).card

@[simp] theorem prefixCount_zero {m : ℕ} (k : ℕ) (F : ClauseFamily (Fin m)) (side : Bool) (c j : ℕ) :
    prefixCount k F side c j 0=0 := by simp [prefixCount]

theorem prefixCount_succ {m : ℕ} (k : ℕ) (F : ClauseFamily (Fin m)) (side : Bool) (c j n : ℕ) :
    prefixCount k F side c j (n+1)=prefixCount k F side c j n+(if eligible k F side c j n then 1 else 0) := by
  unfold prefixCount
  rw [range_add_one,filter_insert]
  split
  · rw [card_insert_of_notMem (fun h => notMem_range_self (mem_filter.mp h).1)]
  · simp

theorem prefixCount_le {m : ℕ} (k : ℕ) (F : ClauseFamily (Fin m)) (side : Bool) (c j n : ℕ) :
    prefixCount k F side c j n≤n := (card_filter_le _ _).trans_eq (card_range n)

def eligibleClauses {m : ℕ} (k : ℕ) (F : ClauseFamily (Fin m)) (side : Bool) (c j : ℕ) :
    ClauseFamily (Fin m) := F.filter fun D => if side then
      D.card=j ∧ decodeClause m k c ⊆ D else D ⊂ decodeClause m k c

theorem prefixCount_full {m : ℕ} (k : ℕ) (F : ClauseFamily (Fin m)) (side : Bool) (c j : ℕ)
    (hw : ∀ D∈F, D.card≤k) :
    prefixCount k F side c j ((clauseBase m)^k)=(eligibleClauses k F side c j).card := by
  have he : ((range ((clauseBase m)^k)).filter (eligible k F side c j)) =
      familyCodes k (eligibleClauses k F side c j) := by
    ext i
    simp only [mem_filter,mem_range,eligible,familyCodes,mem_image,eligibleClauses]
    constructor
    · rintro ⟨hi,⟨D,hD,rfl⟩,hp⟩
      refine ⟨D,⟨hD,?_⟩,rfl⟩
      simpa [decodeClause_clauseCode (hw D hD)] using hp
    · rintro ⟨D,⟨hD,hp⟩,rfl⟩
      exact ⟨clauseCode_bound (hw D hD),⟨D,hD,rfl⟩,by simpa [decodeClause_clauseCode (hw D hD)] using hp⟩
  rw [prefixCount,he,familyCodes]
  exact (familyCode_card _ (fun D hD => hw D (mem_filter.mp hD).1)).1

@[simp] theorem eligibleClauses_flower {m : ℕ} (k : ℕ) (F : ClauseFamily (Fin m)) (c j : ℕ) :
    eligibleClauses k F true c j=flowerClauses F j (decodeClause m k c) := by
  simp [eligibleClauses,flowerClauses]

@[simp] theorem eligibleClauses_strict {m : ℕ} (k : ℕ) (F : ClauseFamily (Fin m)) (c j : ℕ) :
    eligibleClauses k F false c j=F.filter (· ⊂ decodeClause m k c) := by simp [eligibleClauses]

def scan (r : Roles S) (a : A) (side : Bool) (k : ℕ) : RegCmd S A :=
  forRange (r 19) (r 21) (step r a side k)

theorem scan_exec (r : Roles S) (a : A) (side : Bool) (k B m c j : ℕ)
    (F : ClauseFamily (Fin m)) (hw : ∀ D∈F, D.card≤k) (M : Registers S A)
    (hF : FamilyBits k F (M.array a)) (hB : (clauseBase m)^k≤B) (hmB : m+2≤B)
    (h : Data r M B m c j side) (hi : M.scalar (r 19)=0)
    (hr : M.scalar (r 21)=(clauseBase m)^k) (hc : M.scalar (r 22)=0) :
    ∃ N t, t ≤ (stepCost B m k+3)*(clauseBase m)^k+1 ∧ RegExec (scan r a side k) M N t ∧
      Data r N B m c j side ∧ FamilyBits k F (N.array a) ∧
      N.scalar (r 22)=(eligibleClauses k F side c j).card ∧
      N.scalar (r (fixedCard side))=(decodeClause m k c).card := by
  let U := (clauseBase m)^k
  let P := fun (i : ℕ) (V : Registers S A) =>
    Data r V B m c j side ∧ FamilyBits k F (V.array a) ∧
      V.scalar (r 22)=prefixCount k F side c j i ∧
      (0 < i → V.scalar (r (fixedCard side))=(decodeClause m k c).card)
  have hbody : ∀ i<U, ∀ V : Registers S A, V.scalar (r 19)=i → V.scalar (r 21)=U-i →
      P i V → ∃ N t, t ≤ stepCost B m k ∧ RegExec (step r a side k) V N t ∧
        P (i+1) ((N.setScalar (r 19) (i+1)).setScalar (r 21) (U-(i+1))) := by
    intro i hi' V hi hr hP
    obtain ⟨hD,hF,hc,_⟩ := hP
    have hcount : V.scalar (r 22)<B := by rw [hc]; have := prefixCount_le k F side c j i; omega
    obtain ⟨N,t,ht,hN,hDN,hcN,hcard⟩ := step_exec r a side k B m c j i F V hF hB hmB hD hi
      (by rw [hF.length]; exact hi') hcount
    have hFN : FamilyBits k F (N.array a) :=
      (hN.array_preserved a (step_writesArray r a side k a)).symm ▸ hF
    let W := (N.setScalar (r 19) (i+1)).setScalar (r 21) (U-(i+1))
    have hW (x : Fin 26) (h19 : x≠19) (h21 : x≠21) : W.scalar (r x)=N.scalar (r x) :=
      (Registers.scalar_set_ne _ (ne r h21) _).trans (Registers.scalar_set_ne _ (ne r h19) _)
    refine ⟨N,t,ht,hN,?_,hFN,?_,?_⟩
    · constructor
      · intro x
        by_cases h19 : x=19
        · subst x
          rw [show W.scalar (r 19)=i+1 by simp [W,Registers.scalar_set_ne _ (ne r (by decide : (19:Fin 26)≠21))]]
          omega
        by_cases h21 : x=21
        · subst x; simp; omega
        rw [hW x h19 h21]; exact hDN.bound x
      · exact (hW 18 (by decide) (by decide)).trans hDN.literals
      · exact (hW 10 (by decide) (by decide)).trans hDN.base
      · exact (hW (fixed side) (by cases side <;> decide) (by cases side <;> decide)).trans hDN.target
      · exact (hW 23 (by decide) (by decide)).trans hDN.card
      · exact (hW 25 (by decide) (by decide)).trans hDN.scratch
    · change W.scalar (r 22)=_
      rw [hW 22 (by decide) (by decide),hcN,hc,prefixCount_succ]
    · intro _
      change W.scalar (r (fixedCard side))=_
      exact (hW _ (by cases side <;> decide) (by cases side <;> decide)).trans hcard
  have h19 : ¬ (step r a side k : RegCmd S A).writesScalar (r 19) :=
    step_writesScalar r a side k _ (fun i hi _ _ => ne r (fun he => by have hv := congrArg Fin.val he; omega))
      (ne r (by decide)) (ne r (by decide)) (ne r (by decide)) (ne r (by decide))
  have h21 : ¬ (step r a side k : RegCmd S A).writesScalar (r 21) :=
    step_writesScalar r a side k _ (fun i hi _ _ => ne r (fun he => by have hv := congrArg Fin.val he; omega))
      (ne r (by decide)) (ne r (by decide)) (ne r (by decide)) (ne r (by decide))
  obtain ⟨N,t,ht,hN,_,_,hP⟩ := forRange_exec (r 19) (r 21) (ne r (by decide))
    (step r a side k) U _ P h19 h21 hbody M 0 (by omega) hi (by simpa) ⟨h,hF,by simpa using hc,by simp⟩
  exact ⟨N,t,by simpa using ht,hN,hP.1,hP.2.1,by simpa [U,prefixCount_full k F side c j hw] using hP.2.2.1,
    hP.2.2.2 (by unfold U clauseBase; positivity)⟩

end TruthMines.Core.Complexity.SubexponentialSAT.RegisterFamilyCount
