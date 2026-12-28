module

public import TruthMines.Core.Complexity.SubexponentialSAT.RegisterCountQuery

/-! Exact polynomial search for a minimum-priority weak flower.
For a fixed clause-size/petal-size pair, every candidate code
is examined with the verified whole-family count. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.RegisterFlower

open FiniteStackTM2.Structured Sparsification Finset

variable {S A : Type} [DecidableEq S] [DecidableEq A]

/-- Count-query roles, candidate index and countdown, expected heart
size, threshold, equality and threshold flags, comparison scratch,
found flag, best code, petal size. -/
abbrev Roles (S : Type) := Fin 37 ↪ S

omit [DecidableEq S] in
theorem ne (r : Roles S) {i j : Fin 37} (h : i≠j) : r i≠r j := fun he => h (r.injective he)

omit [DecidableEq A] in
private theorem set_ne (r : Roles S) (M : Registers S A) {i j : Fin 37} (h : i≠j) (v : ℕ) :
    (M.setScalar (r j) v).scalar (r i)=M.scalar (r i) := Registers.scalar_set_ne _ (ne r h) _
attribute [local simp] set_ne

def countRoles (r : Roles S) : RegisterCountQuery.Roles S :=
  ⟨fun i => r ⟨i.val,by omega⟩,fun _ _ h => Fin.ext (congrArg (Fin.val : Fin 37 → ℕ) (r.injective h))⟩

omit [DecidableEq S] in
@[simp] theorem countRoles_apply (r : Roles S) (i : Fin 27) :
    countRoles r i=r ⟨i.val,by omega⟩ := rfl

def validCode {m : ℕ} (k : ℕ) (F : ClauseFamily (Fin m)) (threshold : ℕ) (j p z : ℕ) : Prop :=
  (decodeClause m k z).card=j-p ∧ threshold≤(flowerClauses F j (decodeClause m k z)).card

instance {m : ℕ} (k : ℕ) (F : ClauseFamily (Fin m)) (threshold j p z : ℕ) :
    Decidable (validCode k F threshold j p z) := by unfold validCode; infer_instance

def finish (r : Roles S) : RegCmd S A :=
  .ifNonzero (r 34) .skip
    (.ifNonzero (r 31) (.ifNonzero (r 32)
      (.seq (.copy (r 27) (r 35) (ne r (by decide))) (.inc (r 34))) .skip) .skip)

def step (r : Roles S) (a : A) (k : ℕ) : RegCmd S A :=
  .seq (.copy (r 27) (r 9) (ne r (by decide)))
    (.seq (RegisterCountQuery.count (countRoles r) a true k)
      (.seq (markEQ (r 13) (r 29) (r 31) (r 33) (ne r (by decide)) (ne r (by decide)))
        (.seq (markGE (r 22) (r 30) (r 32) (r 33) (ne r (by decide))) (finish r))))

omit [DecidableEq S] [DecidableEq A] in
theorem step_writesScalar (r : Roles S) (a : A) (k : ℕ) (x : S)
    (h : ∀ i : Fin 37, i.val<26 → i≠10 → i≠18 → i≠23 → r i≠x)
    (h31 : r 31≠x) (h32 : r 32≠x) (h33 : r 33≠x) (h34 : r 34≠x) (h35 : r 35≠x) :
    ¬ (step r a k : RegCmd S A).writesScalar x := by
  have hc := RegisterCountQuery.count_writesScalar (countRoles r) a true k x
    (fun i hi h10 h18 h23 _ => h ⟨i.val,by omega⟩ hi
      (fun he => h10 (Fin.ext (congrArg (Fin.val : Fin 37 → ℕ) he)))
      (fun he => h18 (Fin.ext (congrArg (Fin.val : Fin 37 → ℕ) he)))
      (fun he => h23 (Fin.ext (congrArg (Fin.val : Fin 37 → ℕ) he))))
  have h9 := h 9 (by decide) (by decide) (by decide) (by decide)
  simp [step,finish,RegCmd.writesScalar,hc,h9,h31,h32,h33,h34,h35,markEQ,markGE]

omit [DecidableEq S] [DecidableEq A] in
theorem step_writesArray (r : Roles S) (a : A) (k : ℕ) (x : A) :
    ¬ (step r a k : RegCmd S A).writesArray x := by
  simp [step,finish,RegCmd.writesArray,RegisterCountQuery.count_writesArray,markEQ,markGE]

structure Data (r : Roles S) (M : Registers S A) (B m k threshold j p : ℕ) : Prop where
  bound : ∀ i, M.scalar (r i)≤B
  literals : M.scalar (r 18)=m
  base : M.scalar (r 10)=clauseBase m
  clauseSize : M.scalar (r 23)=j
  capacity : M.scalar (r 26)=(clauseBase m)^k
  expected : M.scalar (r 29)=j-p
  thresh : M.scalar (r 30)=threshold
  scratch : M.scalar (r 33)=0
  found : M.scalar (r 34)≤1
  petalSize : M.scalar (r 36)=p

def stepCost (B m k : ℕ) : ℕ := RegisterCountQuery.countCost B m k+300*(B+3)

/-- Exact first-hit update for a candidate code. Every candidate,
including those with repeated/noncanonical digits, is interpreted
as its true finite set of literals. -/
theorem step_exec (r : Roles S) (a : A) (k B m threshold j p z : ℕ)
    (F : ClauseFamily (Fin m)) (hw : ∀ D∈F, D.card≤k) (M : Registers S A)
    (hF : FamilyBits k F (M.array a)) (hB : (clauseBase m)^k≤B) (hmB : m+2≤B)
    (h : Data r M B m k threshold j p) (hz : M.scalar (r 27)=z) :
    ∃ N t, t ≤ stepCost B m k ∧ RegExec (step r a k) M N t ∧ Data r N B m k threshold j p ∧
      N.scalar (r 34)=(if M.scalar (r 34)=0 ∧ validCode k F threshold j p z then 1 else M.scalar (r 34)) ∧
      N.scalar (r 35)=(if M.scalar (r 34)=0 ∧ validCode k F threshold j p z then z else M.scalar (r 35)) := by
  let P := M.setScalar (r 9) z
  have h₁ : RegExec (.copy (r 27) (r 9) (ne r (by decide))) M P
      ((2*M.scalar (r 9)+1)+(5*z+2)) := by simpa [P,hz] using RegExec.copy M (r 27) (r 9) (ne r (by decide))
  have hPb (i : Fin 37) : P.scalar (r i)≤B := by
    by_cases hi : i=9
    · subst i; simp [P]; exact hz ▸ h.bound 27
    · simpa [P,hi] using h.bound i
  obtain ⟨Q,n,hn,h₂,hQb,ha,hcnt,hcard⟩ := RegisterCountQuery.count_exec (countRoles r) a true k B m z j F hw P hF hB hmB
    (fun i => hPb ⟨i.val,by omega⟩)
    (by change P.scalar (r 18)=m; simp [P,h.literals])
    (by change P.scalar (r 10)=clauseBase m; simp [P,h.base])
    (by change P.scalar (r 9)=z; simp [P])
    (by change P.scalar (r 23)=j; simp [P,h.clauseSize])
    (by change P.scalar (r 26)=_; simp [P,h.capacity])
  have hQF (i : Fin 37) (hi : 26 ≤ i.val) :
      Q.scalar (r i)=P.scalar (r i) :=
    h₂.scalar_preserved _ (RegisterCountQuery.count_writesScalar _ a true k _ (fun l hl _ _ _ _ =>
      ne r (fun he => by have hv := congrArg Fin.val he; change l.val=i.val at hv; omega)))
  have hQb' (i : Fin 37) : Q.scalar (r i)≤B := by
    by_cases hi : i.val<27
    · exact hQb ⟨i.val,hi⟩
    · rw [hQF i (by omega)]; exact hPb i
  have hQ33 : Q.scalar (r 33)=0 := by rw [hQF 33 (by decide)]; simp [P,h.scratch]
  have hQ29 : Q.scalar (r 29)=j-p := by rw [hQF 29 (by decide)]; simp [P,h.expected]
  have hQ30 : Q.scalar (r 30)=threshold := by rw [hQF 30 (by decide)]; simp [P,h.thresh]
  have hQ13 : Q.scalar (r 13)=(decodeClause m k z).card := hcard
  have hQ22 : Q.scalar (r 22)=(flowerClauses F j (decodeClause m k z)).card := by simpa using hcnt
  let eq := (decodeClause m k z).card=j-p
  let ge := threshold≤(flowerClauses F j (decodeClause m k z)).card
  obtain ⟨u,hu,h₃⟩ := markEQ_exec Q (r 13) (r 29) (r 31) (r 33)
    (ne r (by decide)) (ne r (by decide)) (ne r (by decide)) (ne r (by decide)) (ne r (by decide)) hQ33
  rw [hQ13,hQ29] at h₃
  let V := Q.setScalar (r 31) (if eq then 1 else 0)
  have hV33 : V.scalar (r 33)=0 := by simp [V,hQ33]
  obtain ⟨v,hv,h₄⟩ := markGE_exec V (r 22) (r 30) (r 32) (r 33)
    (ne r (by decide)) (ne r (by decide)) (ne r (by decide)) hV33
  have hV22 : V.scalar (r 22)=(flowerClauses F j (decodeClause m k z)).card := by simp [V,hQ22]
  have hV30 : V.scalar (r 30)=threshold := by simp [V,hQ30]
  rw [hV22,hV30] at h₄
  let W := V.setScalar (r 32) (if ge then 1 else 0)
  have hW31 : W.scalar (r 31)=(if eq then 1 else 0) := by simp [W,V]
  have hW32 : W.scalar (r 32)=(if ge then 1 else 0) := by simp [W]
  have hW34 : W.scalar (r 34)=M.scalar (r 34) := by rw [show W.scalar (r 34)=Q.scalar (r 34) by simp [W,V],hQF 34 (by decide)]; simp [P]
  have hW35 : W.scalar (r 35)=M.scalar (r 35) := by rw [show W.scalar (r 35)=Q.scalar (r 35) by simp [W,V],hQF 35 (by decide)]; simp [P]
  have hW27 : W.scalar (r 27)=z := by rw [show W.scalar (r 27)=Q.scalar (r 27) by simp [W,V],hQF 27 (by decide)]; simp [P,hz]
  let ok := M.scalar (r 34)=0 ∧ validCode k F threshold j p z
  let N := if ok then (W.setScalar (r 35) z).setScalar (r 34) 1 else W
  have htest : ok ↔ W.scalar (r 34)=0 ∧ 0<W.scalar (r 31) ∧ 0<W.scalar (r 32) := by
    rw [hW34,hW31,hW32]
    change (M.scalar (r 34)=0 ∧ eq ∧ ge) ↔
      M.scalar (r 34)=0 ∧ 0<(if eq then 1 else 0) ∧ 0<(if ge then 1 else 0)
    by_cases he : eq <;> by_cases hg : ge <;> simp [he,hg]
  have h₅ : ∃ s≤20*(B+3), RegExec (finish r) W N s := by
    by_cases hf : 0<W.scalar (r 34)
    · have hn : ¬ok := fun h => (Nat.ne_of_gt hf) (htest.mp h).1
      refine ⟨2,by omega,?_⟩
      apply RegCmd.evalStraight_correct
      simp [finish,RegCmd.evalStraight,hf,N,hn]
    · by_cases he : 0<W.scalar (r 31)
      · by_cases hg : 0<W.scalar (r 32)
        · have hh : ok := htest.mpr ⟨by omega,he,hg⟩
          refine ⟨3+((2*M.scalar (r 35)+1)+(5*z+2))+1,?_,?_⟩
          · have hb35 := h.bound 35; have hb27 := h.bound 27; omega
          · apply RegCmd.evalStraight_correct
            simp [finish,RegCmd.evalStraight,he,hg,N,hh,hW34,hW35,hW27]
            have hzero : M.scalar (r 34)=0 := by omega
            simp [hzero]; omega
        · have hn : ¬ok := fun h => hg (htest.mp h).2.2
          refine ⟨4,by omega,?_⟩
          apply RegCmd.evalStraight_correct
          simp [finish,RegCmd.evalStraight,hf,he,hg,N,hn]
      · have hn : ¬ok := fun h => he (htest.mp h).2.1
        refine ⟨3,by omega,?_⟩
        apply RegCmd.evalStraight_correct
        simp [finish,RegCmd.evalStraight,hf,he,N,hn]
  obtain ⟨s,hs,h₅⟩ := h₅
  have hh : RegExec (step r a k) M N (((2*M.scalar (r 9)+1)+(5*z+2))+(n+(u+(v+s)))) :=
    RegExec.seq h₁ (RegExec.seq h₂ (RegExec.seq h₃ (RegExec.seq h₄ h₅)))
  have hf (l : Fin 37) (hl : 26 ≤ l.val ∨ l=10 ∨ l=18 ∨ l=23)
      (h31 : l≠31) (h32 : l≠32) (h33 : l≠33) (h34 : l≠34) (h35 : l≠35) :
      N.scalar (r l)=M.scalar (r l) :=
    hh.scalar_preserved _ (step_writesScalar r a k _ (fun i hi h10 h18 h23 => ne r (fun he => by
      subst i
      rcases hl with hl|hl|hl|hl
      · omega
      · exact h10 hl
      · exact h18 hl
      · exact h23 hl)) (ne r h31.symm) (ne r h32.symm) (ne r h33.symm) (ne r h34.symm) (ne r h35.symm))
  have hN34 : N.scalar (r 34)=(if ok then 1 else M.scalar (r 34)) := by
    by_cases hp : ok <;> simp [N,hp,hW34]
  have hN35 : N.scalar (r 35)=(if ok then z else M.scalar (r 35)) := by
    by_cases hp : ok <;> simp [N,hp,hW35]
  refine ⟨N,_,?_,hh,?_,hN34,hN35⟩
  · have hb9 := h.bound 9; have hb27 := h.bound 27
    have hu' : u≤120*(B+3) := hu.trans (by have := hQb' 13; have := hQb' 29; have := hQb' 31; omega)
    have hv' : v≤120*(B+3) := hv.trans (by
      have := hQb' 22; have := hQb' 30; have := hQb' 32
      simp [V]; omega)
    unfold stepCost
    omega
  · constructor
    · intro i
      by_cases h34 : i=34
      · subst i; rw [hN34]; have := h.found; split <;> omega
      by_cases h35 : i=35
      · subst i; rw [hN35]; have hb27 := h.bound 27; have := h.bound 35; split <;> omega
      by_cases h31 : i=31
      · subst i; by_cases hp : ok <;> simp [N,W,V,hp] <;> split <;> omega
      by_cases h32 : i=32
      · subst i; by_cases hp : ok <;> simp [N,W,hp] <;> split <;> omega
      by_cases hp : ok <;> simpa [N,W,V,hp,h31,h32,h34,h35] using hQb' i
    · exact (hf 18 (Or.inr (Or.inr (Or.inl rfl))) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.literals
    · exact (hf 10 (Or.inr (Or.inl rfl)) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.base
    · exact (hf 23 (Or.inr (Or.inr (Or.inr rfl))) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.clauseSize
    · exact (hf 26 (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.capacity
    · exact (hf 29 (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.expected
    · exact (hf 30 (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.thresh
    · by_cases hp : ok <;> simp [N,W,V,hp,hQ33]
    · rw [hN34]; split <;> [omega; exact h.found]
    · exact (hf 36 (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.petalSize

end TruthMines.Core.Complexity.SubexponentialSAT.RegisterFlower
