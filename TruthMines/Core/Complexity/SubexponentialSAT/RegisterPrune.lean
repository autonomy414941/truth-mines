module

public import TruthMines.Core.Complexity.SubexponentialSAT.PruneBits

/-! Actual pruning of one clause-code entry. The output bit is
computed using the full strict-subset count against the unchanged
source bitset. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.RegisterPrune

open FiniteStackTM2.Structured Sparsification Finset

variable {S A : Type} [DecidableEq S] [DecidableEq A]

/-- Count query roles 0,...,26; outer code and countdown; source bit;
output bit. -/
abbrev Roles (S : Type) := Fin 31 ↪ S

omit [DecidableEq S] in
theorem ne (r : Roles S) {i j : Fin 31} (h : i≠j) : r i≠r j := fun he => h (r.injective he)

omit [DecidableEq A] in
private theorem set_ne (r : Roles S) (M : Registers S A) {i j : Fin 31} (h : i≠j) (v : ℕ) :
    (M.setScalar (r j) v).scalar (r i)=M.scalar (r i) := Registers.scalar_set_ne _ (ne r h) _
attribute [local simp] set_ne

def countRoles (r : Roles S) : RegisterCountQuery.Roles S :=
  ⟨fun i => r ⟨i.val,by omega⟩,fun _ _ h => Fin.ext (congrArg (Fin.val : Fin 31 → ℕ) (r.injective h))⟩

omit [DecidableEq S] in
@[simp] theorem countRoles_apply (r : Roles S) (i : Fin 27) :
    countRoles r i=r ⟨i.val,by omega⟩ := rfl

def load (r : Roles S) (src : A) : RegCmd S A :=
  .seq (.get src (r 27) (r 29) (ne r (by decide))) (.copy (r 27) (r 12) (ne r (by decide)))

def finish (r : Roles S) (dst : A) : RegCmd S A :=
  .seq (.clear (r 30)) (.seq (.ifNonzero (r 29) (.ifNonzero (r 22) .skip (.inc (r 30))) .skip)
    (.put dst (r 27) (r 30) (ne r (by decide))))

def step (r : Roles S) (src dst : A) (k : ℕ) : RegCmd S A :=
  .seq (load r src) (.seq (RegisterCountQuery.count (countRoles r) src false k) (finish r dst))

omit [DecidableEq S] [DecidableEq A] in
theorem step_writesScalar (r : Roles S) (src dst : A) (k : ℕ) (x : S)
    (h : ∀ i : Fin 31, i.val<26 → i≠10 → i≠18 → i≠23 → r i≠x)
    (h29 : r 29≠x) (h30 : r 30≠x) :
    ¬ (step r src dst k : RegCmd S A).writesScalar x := by
  have hc := RegisterCountQuery.count_writesScalar (countRoles r) src false k x
    (fun i hi h10 h18 h23 _ => h ⟨i.val,by omega⟩ hi
      (fun he => h10 (Fin.ext (congrArg (Fin.val : Fin 31 → ℕ) he)))
      (fun he => h18 (Fin.ext (congrArg (Fin.val : Fin 31 → ℕ) he)))
      (fun he => h23 (Fin.ext (congrArg (Fin.val : Fin 31 → ℕ) he))))
  have h12 := h 12 (by decide) (by decide) (by decide) (by decide)
  simp [step,load,finish,RegCmd.writesScalar,hc,h12,h29,h30]

omit [DecidableEq S] [DecidableEq A] in
theorem step_writesArray (r : Roles S) (src dst : A) (k : ℕ) (a : A) (ha : dst≠a) :
    ¬ (step r src dst k : RegCmd S A).writesArray a := by
  simp [step,load,finish,RegCmd.writesArray,RegisterCountQuery.count_writesArray,ha]

structure Data (r : Roles S) (M : Registers S A) (B m k : ℕ) : Prop where
  bound : ∀ i, M.scalar (r i)≤B
  literals : M.scalar (r 18)=m
  base : M.scalar (r 10)=clauseBase m
  targetCard : M.scalar (r 23)=0
  capacity : M.scalar (r 26)=(clauseBase m)^k

def stepCost (B m k : ℕ) : ℕ := RegisterCountQuery.countCost B m k+100*(B+3)

theorem step_exec (r : Roles S) (src dst : A) (hne : src≠dst) (k B m i : ℕ)
    (F : ClauseFamily (Fin m)) (hw : ∀ D∈F, D.card≤k) (M : Registers S A)
    (hF : FamilyBits k F (M.array src)) (hD : BitsPrefix k (prune F) i (M.array dst))
    (hB : (clauseBase m)^k≤B) (hmB : m+2≤B)
    (h : Data r M B m k) (hi : M.scalar (r 27)=i) (hidx : i<(clauseBase m)^k) :
    ∃ N t, t ≤ stepCost B m k ∧ RegExec (step r src dst k) M N t ∧
      Data r N B m k ∧ FamilyBits k F (N.array src) ∧ BitsPrefix k (prune F) (i+1) (N.array dst) := by
  let bit := if i∈familyCodes k F then 1 else 0
  have hix : i<(M.array src).length := by rw [hF.length]; exact hidx
  have hbit : (M.array src)[i]'hix=bit := by
    simpa [List.getElem?_eq_getElem hix,bit] using hF.value i hix
  let P := (M.setScalar (r 29) bit).setScalar (r 12) i
  let t := ((2*M.scalar (r 29)+1)+(9*(encodeCells (M.array src)).length+10*i+10))+
    ((2*M.scalar (r 12)+1)+(5*i+2))
  have h₁ : RegExec (load r src) M P t := by
    apply RegCmd.evalStraight_correct
    simp [load,RegCmd.evalStraight,P,t,hi,hix,hbit]
  have hPb (l : Fin 31) : P.scalar (r l)≤B := by
    by_cases h12 : l=12
    · subst l; simp [P]; omega
    by_cases h29 : l=29
    · subst l; simp [P,bit]; split <;> omega
    simpa [P,h12,h29] using h.bound l
  obtain ⟨Q,u,hu,h₂,hQb,ha,hcount,_⟩ := RegisterCountQuery.count_exec (countRoles r) src false
    k B m i 0 F hw P hF hB hmB (fun j => hPb ⟨j.val,by omega⟩)
    (by change P.scalar (r 18)=m; simp [P,h.literals])
    (by change P.scalar (r 10)=clauseBase m; simp [P,h.base])
    (by change P.scalar (r 12)=i; simp [P])
    (by change P.scalar (r 23)=0; simp [P,h.targetCard])
    (by change P.scalar (r 26)=_; simp [P,h.capacity])
  have hQF (l : Fin 31) (hl : 26 ≤ l.val) : Q.scalar (r l)=P.scalar (r l) :=
    h₂.scalar_preserved _ (RegisterCountQuery.count_writesScalar _ src false k _ (fun j hj _ _ _ _ =>
      ne r (fun he => by have hv := congrArg Fin.val he; change j.val=l.val at hv; omega)))
  have hQ29 : Q.scalar (r 29)=bit := by rw [hQF 29 (by decide)]; simp [P]
  have hQ27 : Q.scalar (r 27)=i := by rw [hQF 27 (by decide)]; simp [P,hi]
  have hQ22 : Q.scalar (r 22)=(RegisterFamilyCount.eligibleClauses k F false i 0).card := hcount
  have hQb' (l : Fin 31) : Q.scalar (r l)≤B := by
    by_cases hl : l.val<27
    · exact hQb ⟨l.val,hl⟩
    · rw [hQF l (by omega)]; exact hPb l
  have hQdst : Q.array dst=M.array dst := ha dst
  let out := if i∈familyCodes k (prune F) then 1 else 0
  have htest : (i∈familyCodes k (prune F)) ↔ (0<Q.scalar (r 29) ∧ Q.scalar (r 22)=0) := by
    rw [code_prune_iff F hw i,hQ29,hQ22]
    dsimp [bit]
    by_cases hp : i∈familyCodes k F <;> simp [hp]
  let V := Q.setScalar (r 30) out
  let N := V.setArray dst ((Q.array dst).set i out)
  have hix' : i<(Q.array dst).length := by rw [hQdst,hD.length]; exact hidx
  let wt := 2*Q.scalar (r 30)+1
  let wt' := 6*(encodeCells (Q.array dst)).length+10*i+6*out+10
  have h₃ : ∃ v≤wt+wt'+3, RegExec (finish r dst) Q N v := by
    by_cases hp : 0<Q.scalar (r 29)
    · by_cases hc : 0<Q.scalar (r 22)
      · have hf : i∉familyCodes k (prune F) := fun h => (Nat.ne_of_gt hc) (htest.mp h).2
        refine ⟨wt+(3+wt'),by omega,?_⟩
        apply RegCmd.evalStraight_correct
        simp [finish,RegCmd.evalStraight,V,N,wt,wt',hp,hc,out,hf,hQ27,hix']
      · have hf : i∈familyCodes k (prune F) := htest.mpr ⟨hp,by omega⟩
        refine ⟨wt+(3+wt'),by omega,?_⟩
        apply RegCmd.evalStraight_correct
        simp [finish,RegCmd.evalStraight,V,N,wt,wt',hp,hc,out,hf,hQ27,hix',Registers.setScalar_idem]
    · have hf : i∉familyCodes k (prune F) := fun h => hp (htest.mp h).1
      refine ⟨wt+(2+wt'),by omega,?_⟩
      apply RegCmd.evalStraight_correct
      simp [finish,RegCmd.evalStraight,V,N,wt,wt',hp,out,hf,hQ27,hix']
  obtain ⟨v,hv,h₃⟩ := h₃
  have hh : RegExec (step r src dst k) M N (t+(u+v)) := RegExec.seq h₁ (RegExec.seq h₂ h₃)
  have hframe (j : Fin 31) (hj : 26 ≤ j.val ∨ j=10 ∨ j=18 ∨ j=23) (h29 : j≠29) (h30 : j≠30) :
      N.scalar (r j)=M.scalar (r j) :=
    hh.scalar_preserved _ (step_writesScalar r src dst k _ (fun l hl h10 h18 h23 =>
      ne r (fun he => by
        subst l
        rcases hj with hj|hj|hj|hj
        · omega
        · exact h10 hj
        · exact h18 hj
        · exact h23 hj))
      (ne r h29.symm) (ne r h30.symm))
  have hNdst : N.array dst=(M.array dst).set i out := by simp [N,hQdst]
  refine ⟨N,t+(u+v),?_,hh,?_,?_,?_⟩
  · have hs := hF.size
    have hds := hD.size
    have hb29 := h.bound 29; have hb12 := h.bound 12; have hQ30 := hQb' 30
    have hob : out≤1 := by dsimp [out]; split <;> omega
    have ht : t≤50*(B+3) := by dsimp [t]; omega
    have hv' : v≤50*(B+3) := by
      dsimp [wt,wt'] at hv
      rw [hQdst] at hv
      omega
    unfold stepCost; omega
  · constructor
    · intro j
      by_cases h30 : j=30
      · subst j; simp [N,V,out]; split <;> omega
      simpa [N,V,h30] using hQb' j
    · exact (hframe 18 (Or.inr (Or.inr (Or.inl rfl))) (by decide) (by decide)).trans h.literals
    · exact (hframe 10 (Or.inr (Or.inl rfl)) (by decide) (by decide)).trans h.base
    · exact (hframe 23 (Or.inr (Or.inr (Or.inr rfl))) (by decide) (by decide)).trans h.targetCard
    · exact (hframe 26 (Or.inl (by decide)) (by decide) (by decide)).trans h.capacity
  · rwa [hh.array_preserved src (step_writesArray r src dst k src hne.symm)]
  · rw [hNdst]
    exact hD.setNext (by rw [hD.length]; exact hidx)

end TruthMines.Core.Complexity.SubexponentialSAT.RegisterPrune
