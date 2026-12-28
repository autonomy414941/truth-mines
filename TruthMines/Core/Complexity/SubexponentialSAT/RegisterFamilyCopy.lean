module

public import TruthMines.Core.Complexity.SubexponentialSAT.PruneBits

/-! Actual indexed copy of a canonical family bitset. The source
remains unchanged; the destination is overwritten in polynomial
time, allowing repeated replay without materializing leaves. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.RegisterFamilyCopy

open FiniteStackTM2.Structured Sparsification Finset

variable {S A : Type} [DecidableEq S] [DecidableEq A]

/-- Index, countdown, temporary cell, capacity. -/
abbrev Roles (S : Type) := Fin 4 ↪ S

omit [DecidableEq S] in
theorem ne (r : Roles S) {i j : Fin 4} (h : i≠j) : r i≠r j := fun he => h (r.injective he)

omit [DecidableEq A] in
private theorem set_ne (r : Roles S) (M : Registers S A) {i j : Fin 4} (h : i≠j) (v : ℕ) :
    (M.setScalar (r j) v).scalar (r i)=M.scalar (r i) := Registers.scalar_set_ne _ (ne r h) _
attribute [local simp] set_ne

def step (r : Roles S) (src dst : A) : RegCmd S A :=
  .seq (.get src (r 0) (r 2) (ne r (by decide))) (.put dst (r 0) (r 2) (ne r (by decide)))

def copyLoop (r : Roles S) (src dst : A) : RegCmd S A :=
  forRange (r 0) (r 1) (step r src dst)

def copy (r : Roles S) (src dst : A) : RegCmd S A :=
  .seq (.clear (r 0)) (.seq (.copy (r 3) (r 1) (ne r (by decide))) (copyLoop r src dst))

omit [DecidableEq S] [DecidableEq A] in
theorem copy_writesScalar (r : Roles S) (src dst : A) (x : S)
    (h0 : r 0≠x) (h1 : r 1≠x) (h2 : r 2≠x) :
    ¬ (copy r src dst : RegCmd S A).writesScalar x := by
  simp [copy,copyLoop,forRange,step,RegCmd.writesScalar,h0,h1,h2]

omit [DecidableEq S] [DecidableEq A] in
theorem copy_writesArray (r : Roles S) (src dst : A) (x : A) (hx : dst≠x) :
    ¬ (copy r src dst : RegCmd S A).writesArray x := by
  simp [copy,copyLoop,forRange,step,RegCmd.writesArray,hx]

theorem step_exec (r : Roles S) (src dst : A) (hne : src≠dst)
    {m : ℕ} (k B i : ℕ) (F : ClauseFamily (Fin m)) (M : Registers S A)
    (hF : FamilyBits k F (M.array src)) (hD : BitsPrefix k F i (M.array dst))
    (hB : (clauseBase m)^k≤B) (hb : 1 ≤ B) (hd : ∀ i, M.scalar (r i)≤B)
    (hi : M.scalar (r 0)=i) (hidx : i<(clauseBase m)^k) :
    ∃ N t, t≤60*(B+3) ∧ RegExec (step r src dst) M N t ∧ (∀ i, N.scalar (r i)≤B) ∧
      FamilyBits k F (N.array src) ∧ BitsPrefix k F (i+1) (N.array dst) := by
  let v := if i∈familyCodes k F then 1 else 0
  have his : i<(M.array src).length := by rw [hF.length]; exact hidx
  have hid : i<(M.array dst).length := by rw [hD.length]; exact hidx
  have hv : (M.array src)[i]'his=v := by simpa [List.getElem?_eq_getElem his,v] using hF.value i his
  let P := M.setScalar (r 2) v
  let N := P.setArray dst ((M.array dst).set i v)
  -- The expression below is the actual get cost plus the actual put cost.
  have ht : RegExec (step r src dst) M N
      ((2*M.scalar (r 2)+1)+(9*(encodeCells (M.array src)).length+10*i+10)+
      (6*(encodeCells (M.array dst)).length+10*i+6*v+10)) := by
    apply RegCmd.evalStraight_correct
    simp [step,RegCmd.evalStraight,P,N,hi,his,hid,hv]
  refine ⟨_,_,?_,ht,?_,?_,?_⟩
  · have hs := hF.size; have hd' := hD.size
    have h2 := hd 2
    have hvb : v≤1 := by dsimp [v]; split <;> omega
    omega
  · intro j
    by_cases hj : j=2
    · subst j; simp [N,P,v]; split <;> omega
    · simpa [N,P,hj] using hd j
  · simpa [N,P,Registers.array_set_ne _ hne] using hF
  · simpa [N,v] using hD.setNext hid

theorem copyLoop_exec (r : Roles S) (src dst : A) (hne : src≠dst)
    {m : ℕ} (k B : ℕ) (F : ClauseFamily (Fin m)) (M : Registers S A)
    (hF : FamilyBits k F (M.array src)) (hD : BitsPrefix k F 0 (M.array dst))
    (hB : (clauseBase m)^k≤B) (hb : 1 ≤ B) (hd : ∀ i, M.scalar (r i)≤B)
    (hi : M.scalar (r 0)=0) (hr : M.scalar (r 1)=(clauseBase m)^k) :
    ∃ N t, t≤(60*(B+3)+3)*(clauseBase m)^k+1 ∧ RegExec (copyLoop r src dst) M N t ∧
      (∀ i, N.scalar (r i)≤B) ∧ FamilyBits k F (N.array src) ∧ FamilyBits k F (N.array dst) := by
  let U := (clauseBase m)^k
  let P := fun (i : ℕ) (V : Registers S A) => (∀ j, V.scalar (r j)≤B) ∧
    FamilyBits k F (V.array src) ∧ BitsPrefix k F i (V.array dst)
  have hbody : ∀ i<U, ∀ V : Registers S A, V.scalar (r 0)=i → V.scalar (r 1)=U-i → P i V →
      ∃ N t, t≤60*(B+3) ∧ RegExec (step r src dst) V N t ∧
        P (i+1) ((N.setScalar (r 0) (i+1)).setScalar (r 1) (U-(i+1))) := by
    intro i hi V hi' hr' hP
    obtain ⟨N,t,ht,hN,hNB,hNF,hND⟩ := step_exec r src dst hne k B i F V hP.2.1 hP.2.2 hB hb hP.1 hi' hi
    let W := (N.setScalar (r 0) (i+1)).setScalar (r 1) (U-(i+1))
    refine ⟨N,t,ht,hN,?_,hNF,hND⟩
    intro j
    by_cases h0 : j=0
    · subst j; simp; omega
    by_cases h1 : j=1
    · subst j; simp; omega
    simpa [W,h0,h1] using hNB j
  obtain ⟨N,t,ht,hN,_,_,hP⟩ := forRange_exec (r 0) (r 1) (ne r (by decide)) (step r src dst) U _
    P (by simp [step,RegCmd.writesScalar,ne r (by decide : (2:Fin 4)≠0)])
    (by simp [step,RegCmd.writesScalar,ne r (by decide : (2:Fin 4)≠1)]) hbody M 0 (by omega) hi (by simpa) ⟨hd,hF,hD⟩
  exact ⟨N,t,by simpa using ht,hN,hP.1,hP.2.1,hP.2.2.complete⟩

theorem copy_exec (r : Roles S) (src dst : A) (hne : src≠dst)
    {m : ℕ} (k B : ℕ) (F : ClauseFamily (Fin m)) (M : Registers S A)
    (hF : FamilyBits k F (M.array src)) (hD : BitsPrefix k F 0 (M.array dst))
    (hB : (clauseBase m)^k≤B) (hb : 1 ≤ B) (hd : ∀ i, M.scalar (r i)≤B)
    (hc : M.scalar (r 3)=(clauseBase m)^k) :
    ∃ N t, t≤20*(B+3)+(60*(B+3)+3)*(clauseBase m)^k+1 ∧ RegExec (copy r src dst) M N t ∧
      (∀ i, N.scalar (r i)≤B) ∧ FamilyBits k F (N.array src) ∧ FamilyBits k F (N.array dst) := by
  let P := (M.setScalar (r 0) 0).setScalar (r 1) (M.scalar (r 3))
  let t := (2*M.scalar (r 0)+1)+((2*M.scalar (r 1)+1)+(5*M.scalar (r 3)+2))
  have h₁ : RegExec (.seq (.clear (r 0)) (.copy (r 3) (r 1) (ne r (by decide)))) M P t := by
    apply RegCmd.evalStraight_correct
    simp [RegCmd.evalStraight,P,t]
  have hP (i : Fin 4) : P.scalar (r i)≤B := by
    by_cases hi : i=0
    · subst i; simp [P]
    by_cases hi' : i=1
    · subst i; simpa [P] using hd 3
    simpa [P,hi,hi'] using hd i
  obtain ⟨N,u,hu,h₂,hN,hNF,hND⟩ := copyLoop_exec r src dst hne k B F P hF hD hB hb hP
    (by simp [P]) (by simp [P,hc])
  have hh : RegExec (copy r src dst) M N (t+u) := by
    -- Associate the two preparation instructions with the loop.
    have hclear := RegExec.clear M (r 0)
    have hcopy := RegExec.copy (M.setScalar (r 0) 0) (r 3) (r 1) (ne r (by decide))
    have hcopy' : RegExec (.copy (r 3) (r 1) (ne r (by decide))) (M.setScalar (r 0) 0) P
        ((2*M.scalar (r 1)+1)+(5*M.scalar (r 3)+2)) := by simpa [P] using hcopy
    simpa [copy,t,Nat.add_assoc] using RegExec.seq hclear (RegExec.seq hcopy' h₂)
  refine ⟨N,t+u,?_,hh,hN,hNF,hND⟩
  have h0 := hd 0; have h1 := hd 1; have h3 := hd 3
  dsimp [t]; omega

end TruthMines.Core.Complexity.SubexponentialSAT.RegisterFamilyCopy
