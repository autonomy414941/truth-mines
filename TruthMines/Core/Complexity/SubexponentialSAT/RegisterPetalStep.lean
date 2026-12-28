module

public import TruthMines.Core.Complexity.SubexponentialSAT.RegisterPetalAddition

/-! One actual scan step adding a petal exactly when the source clause
belongs to the selected flower. Nonmembers do not affect the copied
output family. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.RegisterPetalAddition

open FiniteStackTM2.Structured Sparsification Finset

variable {S A : Type} [DecidableEq S] [DecidableEq A]

omit [DecidableEq A] in
private theorem set_ne (r : Roles S) (M : Registers S A) {i j : Fin 48} (h : i≠j) (v : ℕ) :
    (M.setScalar (r j) v).scalar (r i)=M.scalar (r i) := Registers.scalar_set_ne _ (ne r h) _
attribute [local simp] set_ne

def finish (r : Roles S) (dst : A) (k : ℕ) : RegCmd S A :=
  .ifNonzero (r 20) (.ifNonzero (r 15) .skip (.ifNonzero (r 45) (addPetal r dst k) .skip)) .skip

def step (r : Roles S) (src dst : A) (k : ℕ) : RegCmd S A :=
  .seq (RegisterCompareAt.compareAt (compareRoles r) src true k)
    (.seq (markEQ (r 14) (r 44) (r 45) (r 46) (ne r (by decide)) (ne r (by decide))) (finish r dst k))

omit [DecidableEq S] [DecidableEq A] in
theorem step_writesScalar (r : Roles S) (src dst : A) (k : ℕ) (x : S)
    (hC : ∀ i : Fin 48, i.val<18 → i≠10 → i≠9 → r i≠x)
    (hA : ∀ i : Fin 48, 21 ≤ i.val → i.val<41 → i≠31 → r i≠x)
    (h20 : r 20≠x) (h42 : r 42≠x) (h45 : r 45≠x) (h46 : r 46≠x) :
    ¬ (step r src dst k : RegCmd S A).writesScalar x := by
  have hc := RegisterCompareAt.compareAt_writesScalar (compareRoles r) src true k x
    (fun i hi h10 h9 => hC ⟨i.val,by omega⟩ hi
      (fun he => h10 (Fin.ext (congrArg (Fin.val : Fin 48 → ℕ) he)))
      (fun he => h9 (Fin.ext (congrArg (Fin.val : Fin 48 → ℕ) he)))) h20
  have ha := addPetal_writesScalar r dst k x hA h42
  simp [step,finish,RegCmd.writesScalar,hc,ha,markEQ,markGE,h45,h46]

omit [DecidableEq S] [DecidableEq A] in
theorem step_writesArray (r : Roles S) (src dst : A) (k : ℕ) (a : A) (ha : dst≠a) :
    ¬ (step r src dst k : RegCmd S A).writesArray a := by
  simp [step,finish,RegCmd.writesArray,RegisterCompareAt.compareAt_writesArray,markEQ,markGE,addPetal_writesArray,ha]

structure Data (r : Roles S) (M : Registers S A) (B m k j z : ℕ) : Prop where
  bound : ∀ i, M.scalar (r i)≤B
  compareLiterals : M.scalar (r 18)=m
  compareBase : M.scalar (r 10)=clauseBase m
  addLiterals : M.scalar (r 41)=m
  addBase : M.scalar (r 31)=clauseBase m
  heart : M.scalar (r 9)=z
  clauseSize : M.scalar (r 44)=j
  scratch : M.scalar (r 46)=0
  capacity : M.scalar (r 47)=(clauseBase m)^k

def stepCost (B m k : ℕ) : ℕ := RegisterCompareAt.atCost B m k+RegisterAddDifference.addCost B m k+150*(B+3)

theorem step_exec (r : Roles S) (src dst : A) (hne : src≠dst) (k B m j z i : ℕ)
    (F : ClauseFamily (Fin m)) (hw : ∀ c∈F, c.card≤k) (M : Registers S A)
    (hF : FamilyBits k F (M.array src)) (hG : FamilyBits k (addedPrefix k F j z i) (M.array dst))
    (hB : (clauseBase m)^k≤B) (hmB : m+2≤B) (h : Data r M B m k j z)
    (hi : M.scalar (r 19)=i) (hidx : i<(clauseBase m)^k) :
    ∃ N t, t≤stepCost B m k ∧ RegExec (step r src dst k) M N t ∧
      Data r N B m k j z ∧ FamilyBits k F (N.array src) ∧ FamilyBits k (addedPrefix k F j z (i+1)) (N.array dst) := by
  obtain ⟨P,t,ht,h₁,hPb,ha,hactive,_,hcard,hsub⟩ :=
    RegisterCompareAt.compareAt_exec (compareRoles r) src true B m k F M hF hB hmB
      (fun j => h.bound ⟨j.val,by omega⟩) h.compareLiterals h.compareBase i z hi
      (by rw [hF.length]; exact hidx) h.heart
  have hPF (l : Fin 48) (hl : 21 ≤ l.val) : P.scalar (r l)=M.scalar (r l) :=
    h₁.scalar_preserved _ (RegisterCompareAt.compareAt_writesScalar _ src true k _ (fun a ha _ _ =>
      ne r (fun he => by have hv := congrArg Fin.val he; change a.val=l.val at hv; omega))
      (ne r (fun he => by have hv := congrArg Fin.val he; change 20=l.val at hv; omega)))
  have hP (l : Fin 48) : P.scalar (r l)≤B := by
    by_cases hl : l.val<21
    · exact hPb ⟨l.val,hl⟩
    · rw [hPF l (by omega)]; exact h.bound l
  have hP46 := (hPF 46 (by decide)).trans h.scratch
  have hP44 := (hPF 44 (by decide)).trans h.clauseSize
  have hP14 : P.scalar (r 14)=(decodeClause m k i).card := hcard
  have hP9 : P.scalar (r 9)=z :=
    (h₁.scalar_preserved _ (RegisterCompareAt.compareAt_writesScalar _ src true k _ (fun l hl _ hf =>
      ne r (fun he => hf (Fin.ext (congrArg (Fin.val : Fin 48 → ℕ) he)))) (ne r (by decide)))).trans h.heart
  have hP19 : P.scalar (r 19)=i :=
    (h₁.scalar_preserved _ (RegisterCompareAt.compareAt_writesScalar _ src true k _ (fun l hl _ _ =>
      ne r (fun he => by have hv := congrArg Fin.val he; change l.val=19 at hv; omega)) (ne r (by decide)))).trans hi
  obtain ⟨u,hu,h₂⟩ := markEQ_exec P (r 14) (r 44) (r 45) (r 46)
    (ne r (by decide)) (ne r (by decide)) (ne r (by decide)) (ne r (by decide)) (ne r (by decide)) hP46
  rw [hP14,hP44] at h₂
  let Q := P.setScalar (r 45) (if (decodeClause m k i).card=j then 1 else 0)
  have hQ (l : Fin 48) : Q.scalar (r l)≤B := by
    by_cases hl : l=45
    · subst l; simp [Q]; split <;> omega
    · simpa [Q,hl] using hP l
  have hQ20 : Q.scalar (r 20)=(if i∈familyCodes k F then 1 else 0) := by simpa [Q] using hactive
  have hQ15 : Q.scalar (r 15)=0 ↔ decodeClause m k z ⊆ decodeClause m k i := by simpa [Q] using hsub
  have hQ45 : Q.scalar (r 45)=(if (decodeClause m k i).card=j then 1 else 0) := by simp [Q]
  have htest : RegisterFamilyCount.eligible k F true z j i ↔
      0<Q.scalar (r 20) ∧ Q.scalar (r 15)=0 ∧ 0<Q.scalar (r 45) := by
    rw [hQ20,hQ15,hQ45]
    unfold RegisterFamilyCount.eligible
    by_cases hp : i∈familyCodes k F <;> by_cases hc : (decodeClause m k i).card=j <;> simp [hp,hc]
  have hGQ : FamilyBits k (addedPrefix k F j z i) (Q.array dst) := by simpa [Q,ha] using hG
  have hbranch : ∃ N v, v≤RegisterAddDifference.addCost B m k+20*(B+3)+3 ∧
      RegExec (finish r dst k) Q N v ∧ (∀ l, N.scalar (r l)≤B) ∧ FamilyBits k (addedPrefix k F j z (i+1)) (N.array dst) := by
    by_cases hp : RegisterFamilyCount.eligible k F true z j i
    · have hh := htest.mp hp
      obtain ⟨N,v,hv,h₃,hN,hNG⟩ := addPetal_exec r dst k B m i z (addedPrefix k F j z i) Q hGQ hB hmB hQ
        (by simp [Q,hPF 41 (by decide),h.addLiterals])
        (by simp [Q,hPF 31 (by decide),h.addBase])
        (by simp [Q,hP19]) (by simp [Q,hP9])
      refine ⟨N,3+v,by omega,?_,hN,?_⟩
      · simpa [finish,show 1+(1+(1+v))=3+v by omega] using RegExec.ifTrue (q := (.skip : RegCmd S A)) hh.1
          (RegExec.ifFalse (p := (.skip : RegCmd S A)) hh.2.1
            (RegExec.ifTrue (q := (.skip : RegCmd S A)) hh.2.2 h₃))
      · rw [addedPrefix_succ k F hw j z i,ite_eq_left hp]
        exact hNG
    · have hNG : FamilyBits k (addedPrefix k F j z (i+1)) (Q.array dst) := by
        rw [addedPrefix_succ k F hw j z i,ite_eq_right hp]
        exact hGQ
      by_cases ha : 0<Q.scalar (r 20)
      · by_cases hs : 0<Q.scalar (r 15)
        · exact ⟨Q,3,by omega,RegExec.ifTrue ha (RegExec.ifTrue hs (RegExec.skip Q)),hQ,hNG⟩
        · have hz : Q.scalar (r 15)=0 := by omega
          have hzero : Q.scalar (r 45)=0 := by
            by_contra! hn
            exact hp (htest.mpr ⟨ha,hz,by omega⟩)
          exact ⟨Q,4,by omega,RegExec.ifTrue ha (RegExec.ifFalse hz (RegExec.ifFalse hzero (RegExec.skip Q))),hQ,hNG⟩
      · exact ⟨Q,2,by omega,RegExec.ifFalse (by omega) (RegExec.skip Q),hQ,hNG⟩
  obtain ⟨N,v,hv,h₃,hN,hNG⟩ := hbranch
  have hh : RegExec (step r src dst k) M N (t+(u+v)) := RegExec.seq h₁ (RegExec.seq h₂ h₃)
  have hf (l : Fin 48) (hc : l.val≥18 ∨ l=10 ∨ l=9) (ha : l.val<21 ∨ 41 ≤ l.val ∨ l=31)
      (h20 : l≠20) (h42 : l≠42) (h45 : l≠45) (h46 : l≠46) :
      N.scalar (r l)=M.scalar (r l) :=
    hh.scalar_preserved _ (step_writesScalar r src dst k _
      (fun i hi h10 h9 => ne r (fun he => by subst i; rcases hc with hc|hc|hc; omega; exact h10 hc; exact h9 hc))
      (fun i hi hi' h31 => ne r (fun he => by subst i; rcases ha with ha|ha|ha; omega; omega; exact h31 ha))
      (ne r h20.symm) (ne r h42.symm) (ne r h45.symm) (ne r h46.symm))
  refine ⟨N,t+(u+v),?_,hh,?_,?_,hNG⟩
  · have hu' : u≤120*(B+3) := hu.trans (by have := hP 14; have := hP 44; have := hP 45; omega)
    unfold stepCost; omega
  · constructor
    · exact hN
    · exact (hf 18 (Or.inl (by decide)) (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide)).trans h.compareLiterals
    · exact (hf 10 (Or.inr (Or.inl rfl)) (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide)).trans h.compareBase
    · exact (hf 41 (Or.inl (by decide)) (Or.inr (Or.inl (by decide))) (by decide) (by decide) (by decide) (by decide)).trans h.addLiterals
    · exact (hf 31 (Or.inl (by decide)) (Or.inr (Or.inr rfl)) (by decide) (by decide) (by decide) (by decide)).trans h.addBase
    · exact (hf 9 (Or.inr (Or.inr rfl)) (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide)).trans h.heart
    · exact (hf 44 (Or.inl (by decide)) (Or.inr (Or.inl (by decide))) (by decide) (by decide) (by decide) (by decide)).trans h.clauseSize
    · -- Equality and insertion both restore or preserve the comparison scratch.
      have h47 : Q.scalar (r 46)=0 := by simp [Q,hP46]
      by_cases hp : RegisterFamilyCount.eligible k F true z j i
      · -- The finish command can modify only insertion registers.
        rw [h₃.scalar_preserved _ (by
          simp [finish,RegCmd.writesScalar]
          exact addPetal_writesScalar r dst k _ (fun l hl hl' _ =>
            ne r (fun he => by subst l; omega)) (ne r (by decide)))]
        exact h47
      · rw [h₃.scalar_preserved _ (by
          simp [finish,RegCmd.writesScalar]
          exact addPetal_writesScalar r dst k _ (fun l hl hl' _ =>
            ne r (fun he => by subst l; omega)) (ne r (by decide)))]
        exact h47
    · exact (hf 47 (Or.inl (by decide)) (Or.inr (Or.inl (by decide))) (by decide) (by decide) (by decide) (by decide)).trans h.capacity
  · rwa [hh.array_preserved src (step_writesArray r src dst k src hne.symm)]

end TruthMines.Core.Complexity.SubexponentialSAT.RegisterPetalAddition
