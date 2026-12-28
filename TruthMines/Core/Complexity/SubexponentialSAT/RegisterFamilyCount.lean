module

public import TruthMines.Core.Complexity.SubexponentialSAT.RegisterCompareAt

/-! One exact bitset scan step for the two tests required by IPZ:
count clauses of a prescribed size containing a fixed heart, or
count proper subsets of a fixed clause. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.RegisterFamilyCount

open FiniteStackTM2.Structured Sparsification Finset

variable {S A : Type} [DecidableEq S] [DecidableEq A]

/-- Comparison roles 0,...,20; remaining count; eligible count;
target cardinality; comparison flag; equality scratch. -/
abbrev Roles (S : Type) := Fin 26 ↪ S

omit [DecidableEq S] in
theorem ne (r : Roles S) {i j : Fin 26} (h : i≠j) : r i≠r j := fun he => h (r.injective he)

omit [DecidableEq A] in
private theorem set_ne (r : Roles S) (M : Registers S A) {i j : Fin 26} (h : i≠j) (v : ℕ) :
    (M.setScalar (r j) v).scalar (r i)=M.scalar (r i) := Registers.scalar_set_ne _ (ne r h) _
attribute [local simp] set_ne

def atRoles (r : Roles S) : RegisterCompareAt.Roles S :=
  ⟨fun i => r ⟨i.val,by omega⟩,fun _ _ h => Fin.ext (congrArg (Fin.val : Fin 26 → ℕ) (r.injective h))⟩

def fixed (side : Bool) : Fin 26 := if side then 9 else 12
def fixedCard (side : Bool) : Fin 26 := if side then 13 else 14

omit [DecidableEq S] in
@[simp] theorem atRoles_apply (r : Roles S) (i : Fin 21) :
    atRoles r i=r ⟨i.val,by omega⟩ := rfl

/-- True means flower cardinality, false means strict subset. -/
def eligible {m : ℕ} (k : ℕ) (F : ClauseFamily (Fin m)) (side : Bool) (c j i : ℕ) : Prop :=
  i∈familyCodes k F ∧ if side then
    (decodeClause m k i).card=j ∧ decodeClause m k c ⊆ decodeClause m k i
  else decodeClause m k i ⊂ decodeClause m k c

instance {m : ℕ} (k : ℕ) (F : ClauseFamily (Fin m)) (side : Bool) (c j i : ℕ) :
    Decidable (eligible k F side c j i) := by unfold eligible; infer_instance

def cardTest (r : Roles S) (side : Bool) : RegCmd S A :=
  if side then markEQ (r 14) (r 23) (r 24) (r 25) (ne r (by decide)) (ne r (by decide))
  else markGE (r 13) (r 14) (r 24) (r 25) (ne r (by decide))

def updateCount (r : Roles S) (side : Bool) : RegCmd S A :=
  .ifNonzero (r 20) (.ifNonzero (r 15) .skip
    (if side then .ifNonzero (r 24) (.inc (r 22)) .skip
      else .ifNonzero (r 24) .skip (.inc (r 22)))) .skip

def step (r : Roles S) (a : A) (side : Bool) (k : ℕ) : RegCmd S A :=
  .seq (RegisterCompareAt.compareAt (atRoles r) a side k)
    (.seq (cardTest r side) (updateCount r side))

omit [DecidableEq S] [DecidableEq A] in
theorem step_writesScalar (r : Roles S) (a : A) (side : Bool) (k : ℕ) (x : S)
    (h : ∀ i : Fin 26, i.val<18 → i≠10 → i≠fixed side → r i≠x)
    (h20 : r 20≠x) (h22 : r 22≠x) (h24 : r 24≠x) (h25 : r 25≠x) :
    ¬ (step r a side k : RegCmd S A).writesScalar x := by
  have ha := RegisterCompareAt.compareAt_writesScalar (atRoles r) a side k x (fun i hi h10 hf =>
    h ⟨i.val,by omega⟩ hi (fun he => h10 (Fin.ext (congrArg (Fin.val : Fin 26 → ℕ) he)))
      (fun he => hf (Fin.ext (by cases side <;> exact congrArg (Fin.val : Fin 26 → ℕ) he)))) h20
  cases side <;> simp [step,cardTest,updateCount,RegCmd.writesScalar,ha,markEQ,markGE,h22,h24,h25]

omit [DecidableEq S] [DecidableEq A] in
theorem step_writesArray (r : Roles S) (a : A) (side : Bool) (k : ℕ) (x : A) :
    ¬ (step r a side k : RegCmd S A).writesArray x := by
  cases side <;> simp [step,cardTest,updateCount,RegCmd.writesArray,markEQ,markGE,
    RegisterCompareAt.compareAt_writesArray]

def stepCost (B m k : ℕ) : ℕ := RegisterCompareAt.atCost B m k+150*(B+3)

structure Data (r : Roles S) (M : Registers S A) (B m c j : ℕ) (side : Bool) : Prop where
  bound : ∀ i, M.scalar (r i)≤B
  literals : M.scalar (r 18)=m
  base : M.scalar (r 10)=clauseBase m
  target : M.scalar (r (fixed side))=c
  card : M.scalar (r 23)=j
  scratch : M.scalar (r 25)=0

private theorem at_frame (r : Roles S) (a : A) (side : Bool) (k : ℕ)
    {M N : Registers S A} {t : ℕ}
    (h : RegExec (RegisterCompareAt.compareAt (atRoles r) a side k) M N t)
    (i : Fin 26) (hi : 21 ≤ i.val) : N.scalar (r i)=M.scalar (r i) := by
  apply h.scalar_preserved
  apply RegisterCompareAt.compareAt_writesScalar
  · intro l hl _ _
    exact ne r (fun he => by have hv := congrArg Fin.val he; change l.val=i.val at hv; omega)
  · exact ne r (fun he => by have hv := congrArg Fin.val he; change 20=i.val at hv; omega)

/-- Exact eligibility increment for one indexed code, charging actual
bounded arithmetic, array access and membership scans. -/
theorem step_exec (r : Roles S) (a : A) (side : Bool) (k B m c j i : ℕ)
    (F : ClauseFamily (Fin m)) (M : Registers S A)
    (hF : FamilyBits k F (M.array a)) (hB : (clauseBase m)^k≤B) (hmB : m+2≤B)
    (h : Data r M B m c j side) (hi : M.scalar (r 19)=i) (hidx : i<(M.array a).length)
    (hcount : M.scalar (r 22)<B) :
    ∃ N t, t ≤ stepCost B m k ∧ RegExec (step r a side k) M N t ∧
      Data r N B m c j side ∧ N.scalar (r 22)=M.scalar (r 22)+(if eligible k F side c j i then 1 else 0) ∧
      N.scalar (r (fixedCard side))=(decodeClause m k c).card := by
  let z := if side then c else i
  let w := if side then i else c
  obtain ⟨P,n,hn,h₁,hPb,ha,hactive,hcard1,hcard2,hsub⟩ :=
    RegisterCompareAt.compareAt_exec (atRoles r) a side B m k F M hF hB hmB
      (fun i => h.bound ⟨i.val,by omega⟩) h.literals h.base i c hi hidx
      (by cases side <;> exact h.target)
  have hPF (l : Fin 26) (hl : 21 ≤ l.val) := at_frame r a side k h₁ l hl
  have hpB : ∀ l : Fin 26, P.scalar (r l)≤B := by
    intro l
    by_cases hl : l.val<21
    · exact hPb ⟨l.val,hl⟩
    · rw [hPF l (by omega)]; exact h.bound l
  have hp25 := (hPF 25 (by decide)).trans h.scratch
  have hp23 := (hPF 23 (by decide)).trans h.card
  have hp22 := hPF 22 (by decide)
  let flag := if side then (if P.scalar (r 14)=P.scalar (r 23) then 1 else 0)
    else (if P.scalar (r 14)≤P.scalar (r 13) then 1 else 0)
  let Q := P.setScalar (r 24) flag
  have hcExec : ∃ u≤120*(B+3), RegExec (cardTest r side) P Q u := by
    cases side
    · obtain ⟨u,hu,he⟩ := markGE_exec P (r 13) (r 14) (r 24) (r 25)
        (ne r (by decide)) (ne r (by decide)) (ne r (by decide)) hp25
      refine ⟨u,hu.trans ?_,by simpa [cardTest,Q,flag] using he⟩
      have := hpB 13; have := hpB 14; have := hpB 24; omega
    · obtain ⟨u,hu,he⟩ := markEQ_exec P (r 14) (r 23) (r 24) (r 25)
        (ne r (by decide)) (ne r (by decide)) (ne r (by decide)) (ne r (by decide)) (ne r (by decide)) hp25
      refine ⟨u,hu.trans ?_,by simpa [cardTest,Q,flag] using he⟩
      have := hpB 14; have := hpB 23; have := hpB 24; omega
  obtain ⟨u,hu,h₂⟩ := hcExec
  let ok := eligible k F side c j i
  have hQ20 : Q.scalar (r 20)=(if i∈familyCodes k F then 1 else 0) := by simpa [Q] using hactive
  have hQ15 : Q.scalar (r 15)=0 ↔ decodeClause m k z ⊆ decodeClause m k w := by
    simpa [Q,z,w] using hsub
  have hQ24 : Q.scalar (r 24)=flag := by simp [Q]
  have hQ22 : Q.scalar (r 22)=M.scalar (r 22) := by simp [Q,hp22]
  let N := if ok then Q.setScalar (r 22) (M.scalar (r 22)+1) else Q
  have htest : ok ↔ (0<Q.scalar (r 20) ∧ Q.scalar (r 15)=0 ∧
      (if side then 0<Q.scalar (r 24) else Q.scalar (r 24)=0)) := by
    have h14 : P.scalar (r 14)=(decodeClause m k w).card := hcard2
    have h13 : P.scalar (r 13)=(decodeClause m k z).card := hcard1
    rw [hQ20,hQ15,hQ24]
    dsimp [ok,eligible,flag]
    cases side
    · simp only [Bool.false_eq_true,ite_false,z,w] at h13 h14 ⊢
      rw [h13,h14]
      simp [Finset.ssubset_iff_subset_ne]
      by_cases ha : i∈familyCodes k F <;> simp [ha]
      intro hsub
      constructor
      · intro hne
        have hh := Finset.card_lt_card (show decodeClause m k i ⊂ decodeClause m k c from
          Finset.ssubset_iff_subset_ne.mpr ⟨hsub,hne⟩)
        exact hh
      · intro hlt he
        rw [he] at hlt
        omega
    · simp [z,w] at h13 h14 ⊢
      rw [h14,hp23]
      by_cases ha : i∈familyCodes k F <;> by_cases he : (decodeClause m k i).card=j <;> simp [ha,he]
  have h₃ : ∃ v≤4, RegExec (updateCount r side) Q N v := by
    by_cases ha : 0<Q.scalar (r 20)
    · by_cases hs : 0<Q.scalar (r 15)
      · have hn : ¬ok := fun h => (Nat.ne_of_gt hs) (htest.mp h).2.1
        refine ⟨3,by decide,?_⟩
        apply RegCmd.evalStraight_correct
        simp [updateCount,RegCmd.evalStraight,ha,hs,N,hn]
      · have hz : Q.scalar (r 15)=0 := by omega
        by_cases hf : 0<Q.scalar (r 24)
        · cases side
          · have hn : ¬ok := fun h => (Nat.ne_of_gt hf) (by simpa using (htest.mp h).2.2)
            refine ⟨4,by decide,?_⟩
            apply RegCmd.evalStraight_correct
            simp [updateCount,RegCmd.evalStraight,ha,hs,hf,N,hn]
          · have hh : ok := htest.mpr ⟨ha,hz,hf⟩
            refine ⟨4,by decide,?_⟩
            apply RegCmd.evalStraight_correct
            simp [updateCount,RegCmd.evalStraight,ha,hs,hf,N,hh,hQ22]
        · have hf0 : Q.scalar (r 24)=0 := by omega
          cases side
          · have hh : ok := htest.mpr ⟨ha,hz,hf0⟩
            refine ⟨4,by decide,?_⟩
            apply RegCmd.evalStraight_correct
            simp [updateCount,RegCmd.evalStraight,ha,hs,hf,N,hh,hQ22]
          · have hn : ¬ok := fun h => hf (by simpa using (htest.mp h).2.2)
            refine ⟨4,by decide,?_⟩
            apply RegCmd.evalStraight_correct
            simp [updateCount,RegCmd.evalStraight,ha,hs,hf,N,hn]
    · have hn : ¬ok := fun h => ha (htest.mp h).1
      refine ⟨2,by decide,?_⟩
      apply RegCmd.evalStraight_correct
      simp [updateCount,RegCmd.evalStraight,ha,N,hn]
  obtain ⟨v,hv,h₃⟩ := h₃
  have hh : RegExec (step r a side k) M N (n+(u+v)) := RegExec.seq h₁ (RegExec.seq h₂ h₃)
  have hf (l : Fin 26) (hl : 18 ≤ l.val ∨ l=10 ∨ l=fixed side)
      (h20 : l≠20) (h22 : l≠22) (h24 : l≠24) (h25 : l≠25) :
      N.scalar (r l)=M.scalar (r l) :=
    hh.scalar_preserved _ (step_writesScalar r a side k _ (fun i hi h10 hfixed =>
      ne r (fun he => by
        subst i
        rcases hl with hl|hl|hl
        · omega
        · exact h10 hl
        · exact hfixed hl))
        (ne r h20.symm) (ne r h22.symm) (ne r h24.symm) (ne r h25.symm))
  have hN22 : N.scalar (r 22)=M.scalar (r 22)+(if ok then 1 else 0) := by
    by_cases hp : ok <;> simp [N,hp,hQ22]
  have hNc : N.scalar (r (fixedCard side))=(decodeClause m k c).card := by
    cases side
    · change P.scalar (r 14)=(decodeClause m k c).card at hcard2
      by_cases hp : ok <;> simp [fixedCard,N,Q,hp,hcard2]
    · change P.scalar (r 13)=(decodeClause m k c).card at hcard1
      by_cases hp : ok <;> simp [fixedCard,N,Q,hp,hcard1]
  refine ⟨N,n+(u+v),?_,hh,?_,hN22,hNc⟩
  · unfold stepCost; omega
  · constructor
    · intro l
      by_cases h22 : l=22
      · subst l; rw [hN22]; split <;> omega
      by_cases h24 : l=24
      · subst l
        have hfB : flag≤B := by dsimp [flag]; cases side <;> simp <;> split <;> omega
        by_cases hp : ok <;> simpa [N,Q,hp] using hfB
      by_cases hp : ok <;> simpa [N,Q,hp,h22,h24] using hpB l
    · exact (hf 18 (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide)).trans h.literals
    · exact (hf 10 (Or.inr (Or.inl rfl)) (by decide) (by decide) (by decide) (by decide)).trans h.base
    · exact (hf (fixed side) (Or.inr (Or.inr rfl)) (by cases side <;> decide)
        (by cases side <;> decide) (by cases side <;> decide) (by cases side <;> decide)).trans h.target
    · exact (hf 23 (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide)).trans h.card
    · by_cases hp : ok <;> simp [N,Q,hp,hp25]

end TruthMines.Core.Complexity.SubexponentialSAT.RegisterFamilyCount
