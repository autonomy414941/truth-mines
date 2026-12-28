module

public import TruthMines.Core.Complexity.SubexponentialSAT.RegisterDigitQuery
public import TruthMines.Core.Complexity.FiniteStackTM2.Structured.ForRange

/-! Exact simultaneous cardinality and inclusion scanning for
positional clause codes. The data representation is a finite
bounded bitset, and no powerset enumeration is needed. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.RegisterClauseStats

open FiniteStackTM2.Structured Finset

variable {S A : Type} [DecidableEq S] [DecidableEq A]

/-- Scratch 0,...,8; code one, base, digit index, code two;
cardinalities one/two, missing flag, saved membership, remaining count. -/
abbrev Roles (S : Type) := Fin 18 ↪ S

omit [DecidableEq S] in
theorem ne (r : Roles S) {i j : Fin 18} (h : i ≠ j) : r i ≠ r j := fun he => h (r.injective he)

omit [DecidableEq A] in
private theorem set_ne (r : Roles S) (M : Registers S A) {i j : Fin 18} (h : i ≠ j) (v : ℕ) :
    (M.setScalar (r j) v).scalar (r i) = M.scalar (r i) := Registers.scalar_set_ne _ (ne r h) _
attribute [local simp] set_ne

def first (r : Roles S) : RegisterDigitQuery.Roles S :=
  ⟨fun i => r ⟨i.val,by omega⟩,fun _ _ h => Fin.ext (congrArg (Fin.val : Fin 18 → ℕ) (r.injective h))⟩

def secondIndex (i : Fin 12) : Fin 18 :=
  ⟨if i.val=9 then 12 else i.val,by split <;> have := i.isLt <;> omega⟩

theorem secondIndex_injective : Function.Injective secondIndex := by
  intro i j h
  have he := congrArg Fin.val h
  dsimp [secondIndex] at he
  split at he <;> split at he <;> apply Fin.ext <;> omega

def second (r : Roles S) : RegisterDigitQuery.Roles S :=
  ⟨fun i => r (secondIndex i),r.injective.comp secondIndex_injective⟩

omit [DecidableEq S] in
@[simp] theorem first_apply (r : Roles S) (i : Fin 12) :
    first r i = r ⟨i.val,by omega⟩ := rfl

omit [DecidableEq S] in
@[simp] theorem second_apply (r : Roles S) (i : Fin 12) :
    second r i = r (secondIndex i) := rfl

@[simp] theorem secondIndex_of_lt (i : Fin 12) (hi : i.val < 9) :
    secondIndex i = ⟨i.val,by omega⟩ := by
  apply Fin.ext
  simp [secondIndex,show i.val ≠ 9 by omega]

def finishStep (r : Roles S) : RegCmd S A :=
  .seq (.ifNonzero (r 16) (.seq (.inc (r 13))
       (.ifNonzero (r 6) .skip (setConstant (r 15) 1))) .skip)
       (.ifNonzero (r 6) (.inc (r 14)) .skip)

def step (r : Roles S) (k : ℕ) : RegCmd S A :=
  .seq (RegisterDigitQuery.query (first r) k)
    (.seq (.copy (r 6) (r 16) (ne r (by decide)))
      (.seq (RegisterDigitQuery.query (second r) k) (finishStep r)))

omit [DecidableEq S] [DecidableEq A] in
theorem step_writesScalar (r : Roles S) (k : ℕ) (x : S)
    (h₁ : ∀ i : Fin 18, i.val < 9 → r i ≠ x)
    (h13 : r 13 ≠ x) (h14 : r 14 ≠ x) (h15 : r 15 ≠ x) (h16 : r 16 ≠ x) :
    ¬ (step r k : RegCmd S A).writesScalar x := by
  have hf := RegisterDigitQuery.query_writesScalar (A := A) (first r) k x
    (fun i hi => h₁ ⟨i.val,by omega⟩ hi)
  have hs := RegisterDigitQuery.query_writesScalar (A := A) (second r) k x (fun i hi => by
    rw [second_apply,secondIndex_of_lt i hi]
    exact h₁ ⟨i.val,by omega⟩ hi)
  simp [step,RegCmd.writesScalar,hf,hs,finishStep,setConstant,incMany,h13,h14,h15,h16]

omit [DecidableEq S] [DecidableEq A] in
theorem step_writesArray (r : Roles S) (k : ℕ) (a : A) :
    ¬ (step r k : RegCmd S A).writesArray a := by
  simp [step,RegCmd.writesArray,RegisterDigitQuery.query_writesArray,finishStep,setConstant,incMany]

/-- Arithmetic statistics on a prefix of the positive digits. -/
def prefixCount (b k z n : ℕ) : ℕ :=
  ((range n).filter (fun i => i+1 ∈ positionalDigits b k z)).card

def prefixMissing (b k z w n : ℕ) : Prop :=
  ∃ i<n, i+1 ∈ positionalDigits b k z ∧ i+1 ∉ positionalDigits b k w

instance (b k z w n : ℕ) : Decidable (prefixMissing b k z w n) :=
  decidable_of_iff (∃ i : Fin n, i.val+1 ∈ positionalDigits b k z ∧
    i.val+1 ∉ positionalDigits b k w) (by
    constructor
    · rintro ⟨i,h⟩; exact ⟨i.val,i.isLt,h⟩
    · rintro ⟨i,hi,h⟩; exact ⟨⟨i,hi⟩,h⟩)

@[simp] theorem prefixCount_zero (b k z : ℕ) : prefixCount b k z 0=0 := by simp [prefixCount]
@[simp] theorem prefixMissing_zero (b k z w : ℕ) : ¬prefixMissing b k z w 0 := by simp [prefixMissing]

theorem prefixCount_le (b k z n : ℕ) : prefixCount b k z n ≤ n := by
  unfold prefixCount
  exact (card_filter_le _ _).trans (le_of_eq (card_range n))

theorem prefixCount_succ (b k z n : ℕ) :
    prefixCount b k z (n+1)=prefixCount b k z n+
      (if n+1 ∈ positionalDigits b k z then 1 else 0) := by
  unfold prefixCount
  rw [range_add_one,filter_insert]
  split
  · rw [card_insert_of_notMem (fun h => notMem_range_self (mem_filter.mp h).1)]
  · simp

theorem prefixMissing_succ (b k z w n : ℕ) :
    prefixMissing b k z w (n+1) ↔ prefixMissing b k z w n ∨
      (n+1 ∈ positionalDigits b k z ∧ n+1 ∉ positionalDigits b k w) := by
  constructor
  · rintro ⟨i,hi,hp,hq⟩
    by_cases h : i=n
    · subst i; exact Or.inr ⟨hp,hq⟩
    · exact Or.inl ⟨i,by omega,hp,hq⟩
  · rintro (⟨i,hi,hp,hq⟩|⟨hp,hq⟩)
    · exact ⟨i,by omega,hp,hq⟩
    · exact ⟨n,by omega,hp,hq⟩

/-- Read all state information from the actual scalar registers. -/
structure Data (r : Roles S) (M : Registers S A) (B : ℕ) : Prop where
  bound : ∀ i, M.scalar (r i) ≤ B
  base_pos : 0 < M.scalar (r 10)
  missing : M.scalar (r 15) ≤ 1

private theorem queryFirst_frame (r : Roles S) (k : ℕ) {M N : Registers S A} {t : ℕ}
    (h : RegExec (RegisterDigitQuery.query (first r) k) M N t)
    (i : Fin 18) (hi : 9 ≤ i.val) : N.scalar (r i)=M.scalar (r i) := by
  apply h.scalar_preserved
  apply RegisterDigitQuery.query_writesScalar
  intro j hj
  exact ne r (fun he => by
    have hh := congrArg Fin.val he
    dsimp at hh
    omega)

private theorem querySecond_frame (r : Roles S) (k : ℕ) {M N : Registers S A} {t : ℕ}
    (h : RegExec (RegisterDigitQuery.query (second r) k) M N t)
    (i : Fin 18) (hi : 9 ≤ i.val) : N.scalar (r i)=M.scalar (r i) := by
  apply h.scalar_preserved
  apply RegisterDigitQuery.query_writesScalar
  intro j hj
  rw [second_apply,secondIndex_of_lt j hj]
  exact ne r (fun he => by
    have hh := congrArg Fin.val he
    dsimp at hh
    omega)

/-- A complete literal step: all numerical comparisons are actual
machine operations, and the two cardinality increments and the
one-sided set difference flag are exact. -/
theorem step_exec (r : Roles S) (k B : ℕ) (M : Registers S A) (h : Data r M B)
    (hcard1 : M.scalar (r 13) < B) (hcard2 : M.scalar (r 14) < B) :
    let p := M.scalar (r 11) ∈ positionalDigits (M.scalar (r 10)) k (M.scalar (r 9))
    let q := M.scalar (r 11) ∈ positionalDigits (M.scalar (r 10)) k (M.scalar (r 12))
    ∃ N t, t ≤ 700*(B+3)*(B+3)*(k+1) ∧ RegExec (step r k) M N t ∧
      Data r N B ∧ N.scalar (r 13)=M.scalar (r 13)+(if p then 1 else 0) ∧
      N.scalar (r 14)=M.scalar (r 14)+(if q then 1 else 0) ∧
      N.scalar (r 15)=(if p ∧ ¬q then 1 else M.scalar (r 15)) := by
  dsimp
  let p := M.scalar (r 11) ∈ positionalDigits (M.scalar (r 10)) k (M.scalar (r 9))
  let q := M.scalar (r 11) ∈ positionalDigits (M.scalar (r 10)) k (M.scalar (r 12))
  have hpB : 1 ≤ B := by have := h.bound 10; have := h.base_pos; omega
  obtain ⟨P,n,hn,h₁,hP,hfirst,_,_⟩ := RegisterDigitQuery.query_exec (first r) k B M
    (fun i => h.bound ⟨i.val,by omega⟩) h.base_pos
  have hP6 : P.scalar (r 6)=(if p then 1 else 0) := hfirst
  have hPframe (i : Fin 18) (hi : 9 ≤ i.val) := queryFirst_frame r k h₁ i hi
  let U := P.setScalar (r 16) (P.scalar (r 6))
  have h₂ := RegExec.copy P (r 6) (r 16) (ne r (by decide))
  have hUframe (i : Fin 18) (hi : 9 ≤ i.val) (h16 : i ≠ 16) :
      U.scalar (r i)=M.scalar (r i) := by rw [show U.scalar (r i)=P.scalar (r i) from set_ne r P h16 _,hPframe i hi]
  have hUb : ∀ i : Fin 18, U.scalar (r i) ≤ B := by
    intro i
    by_cases hi : i=16
    · subst i
      simp [U,hP6]
      split <;> omega
    · rw [show U.scalar (r i)=P.scalar (r i) from set_ne r P hi _]
      by_cases hj : i.val<9
      · exact hP ⟨i.val,by omega⟩
      · rw [hPframe i (by omega)]; exact h.bound i
  have hUb10 : U.scalar (r 10) = M.scalar (r 10) := hUframe 10 (by decide) (by decide)
  have hUb11 : U.scalar (r 11) = M.scalar (r 11) := hUframe 11 (by decide) (by decide)
  have hUb12 : U.scalar (r 12) = M.scalar (r 12) := hUframe 12 (by decide) (by decide)
  obtain ⟨V,m,hm,h₃,hV,hsecond,_,_⟩ := RegisterDigitQuery.query_exec (second r) k B U
    (fun i => hUb (secondIndex i)) (by change 0<U.scalar (r 10); rw [hUb10]; exact h.base_pos)
  have hV6 : V.scalar (r 6)=(if q then 1 else 0) := by
    change V.scalar (r 6)=(if U.scalar (r 11) ∈ positionalDigits (U.scalar (r 10)) k (U.scalar (r 12)) then 1 else 0) at hsecond
    simpa [q,hUb10,hUb11,hUb12] using hsecond
  have hVframe (i : Fin 18) (hi : 9 ≤ i.val) := querySecond_frame r k h₃ i hi
  have hV16 : V.scalar (r 16)=(if p then 1 else 0) := by rw [hVframe 16 (by decide)]; simp [U,hP6]
  have hV13 := (hVframe 13 (by decide)).trans (hUframe 13 (by decide) (by decide))
  have hV14 := (hVframe 14 (by decide)).trans (hUframe 14 (by decide) (by decide))
  have hV15 := (hVframe 15 (by decide)).trans (hUframe 15 (by decide) (by decide))
  have hV10 := (hVframe 10 (by decide)).trans hUb10
  have hVb : ∀ i : Fin 18, V.scalar (r i) ≤ B := by
    intro i
    by_cases hi : i.val<9
    · have hval := hV ⟨i.val,by omega⟩
      have he : secondIndex (⟨i.val,by omega⟩ : Fin 12) = i := by
        apply Fin.ext
        simp [secondIndex,show i.val ≠ 9 by omega]
      change V.scalar (r (secondIndex ⟨i.val,by omega⟩)) ≤ B at hval
      rwa [he] at hval
    · rw [hVframe i (by omega)]; exact hUb i
  let W₁ := if p then V.setScalar (r 13) (M.scalar (r 13)+1) else V
  let W₂ := if p ∧ ¬q then W₁.setScalar (r 15) 1 else W₁
  let N := if q then W₂.setScalar (r 14) (M.scalar (r 14)+1) else W₂
  have h₄ : ∃ v ≤ 10, RegExec (finishStep r) V N v := by
    by_cases hp : p <;> by_cases hq : q
    · refine ⟨6,by decide,?_⟩
      apply RegCmd.evalStraight_correct
      simp [finishStep,RegCmd.evalStraight,hp,hq,hV6,hV16,N,W₁,W₂,hV13,hV14]
    · let W := V.setScalar (r 13) (M.scalar (r 13)+1)
      have hW6 : W.scalar (r 6)=0 := by simp [W,hV6,hq]
      have hW15 : W.scalar (r 15)=M.scalar (r 15) := by simp [W,hV15]
      have ht := setConstant_exec W (r 15) 1
      rw [hW15] at ht
      have hins : RegExec (.inc (r 13)) V W 1 := by simpa [W,hV13] using RegExec.inc V (r 13)
      have hN : N=W.setScalar (r 15) 1 := by
        simp [N,W₁,W₂,hp,hq,W]
      have hh := RegExec.seq (RegExec.ifTrue (q := (.skip : RegCmd S A))
        (show 0<V.scalar (r 16) by simp [hV16,hp])
        (RegExec.seq hins (RegExec.ifFalse (p := (.skip : RegCmd S A)) hW6 ht)))
        (RegExec.ifFalse (p := (.inc (r 14)))
          (show (W.setScalar (r 15) 1).scalar (r 6)=0 by simp [hW6]) (RegExec.skip _))
      refine ⟨1+(1+(1+(2*M.scalar (r 15)+1+(1+1))))+(1+1),?_,?_⟩
      · have := h.missing
        omega
      · simpa [finishStep,hN] using hh
    · refine ⟨4,by decide,?_⟩
      apply RegCmd.evalStraight_correct
      simp [finishStep,RegCmd.evalStraight,hp,hq,hV6,hV16,N,W₁,W₂,hV14]
    · refine ⟨4,by decide,?_⟩
      apply RegCmd.evalStraight_correct
      simp [finishStep,RegCmd.evalStraight,hp,hq,hV6,hV16,N,W₁,W₂]
  obtain ⟨v,hv,h₄⟩ := h₄
  have hN13 : N.scalar (r 13)=M.scalar (r 13)+(if p then 1 else 0)  := by by_cases hp : p <;> by_cases hq : q <;> simp [N,W₁,W₂,hp,hq,hV13]
  have hN14 : N.scalar (r 14)=M.scalar (r 14)+(if q then 1 else 0)  := by by_cases hp : p <;> by_cases hq : q <;> simp [N,W₁,W₂,hp,hq,hV14]
  have hN15 : N.scalar (r 15)=(if p ∧ ¬q then 1 else M.scalar (r 15))  := by by_cases hp : p <;> by_cases hq : q <;> simp [N,W₁,W₂,hp,hq,hV15]
  refine ⟨N,_,?_,RegExec.seq h₁ (RegExec.seq h₂ (RegExec.seq h₃ h₄)),?_,hN13,hN14,hN15⟩
  · have hP16 := hPframe 16 (by decide)
    have hb16 := h.bound 16
    have h6 : P.scalar (r 6) ≤ 1 := by rw [hP6]; split <;> omega
    have ht : (2*P.scalar (r 16)+1)+(5*P.scalar (r 6)+2)+v ≤ 100*(B+3) := by omega
    have ht' := ht.trans ((Nat.le_mul_of_pos_right _ (by omega : 0<B+3)).trans
      (Nat.le_mul_of_pos_right _ (by omega : 0<k+1)))
    rw [show 700*(B+3)*(B+3)*(k+1)=300*(B+3)*(B+3)*(k+1)+
        300*(B+3)*(B+3)*(k+1)+100*(B+3)*(B+3)*(k+1) by ring]
    omega
  · constructor
    · intro i
      by_cases hi13 : i=13
      · subst i; rw [hN13]; split <;> omega
      by_cases hi14 : i=14
      · subst i; rw [hN14]; split <;> omega
      by_cases hi15 : i=15
      · subst i; rw [hN15]; have h' := h.bound 15; split <;> omega
      rw [show N.scalar (r i)=V.scalar (r i) by by_cases hp : p <;> by_cases hq : q <;> simp [N,W₁,W₂,hp,hq,hi13,hi14,hi15]]
      exact hVb i
    · by_cases hp : p <;> by_cases hq : q <;> simp [N,W₁,W₂,hp,hq,hV10,h.base_pos]
    · rw [hN15]; split <;> [omega;exact h.missing]

end TruthMines.Core.Complexity.SubexponentialSAT.RegisterClauseStats

