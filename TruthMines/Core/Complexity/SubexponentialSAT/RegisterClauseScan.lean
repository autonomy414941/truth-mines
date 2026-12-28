module

public import TruthMines.Core.Complexity.SubexponentialSAT.RegisterClauseStats

/-! The complete polynomial scan of the signed-literal universe. It
computes two clause cardinalities and a genuine inclusion test. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.RegisterClauseStats

open FiniteStackTM2.Structured Finset

variable {S A : Type} [DecidableEq S] [DecidableEq A]

theorem prefixCount_decode (m k z : ℕ) :
    prefixCount (clauseBase m) k z m=(decodeClause m k z).card := by
  let e : Fin m ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩
  have he : (decodeClause m k z).map e =
      (range m).filter (fun i => i+1 ∈ positionalDigits (clauseBase m) k z) := by
    ext i
    simp only [mem_map,decodeClause,mem_filter,mem_univ,true_and,mem_range]
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact ⟨j.isLt,hj⟩
    · rintro ⟨hi,hp⟩
      exact ⟨⟨i,hi⟩,hp,rfl⟩
  rw [prefixCount,← he,card_map]

theorem prefixMissing_decode (m k z w : ℕ) :
    prefixMissing (clauseBase m) k z w m ↔ ¬decodeClause m k z ⊆ decodeClause m k w := by
  constructor
  · rintro ⟨i,hi,hp,hq⟩ h
    have hh := h (x := (⟨i,hi⟩ : Fin m)) (by simpa [decodeClause] using hp)
    exact hq (by simpa [decodeClause] using hh)
  · intro h
    classical
    by_contra hm
    apply h
    intro i hi
    have hp : i.val+1 ∈ positionalDigits (clauseBase m) k z := by simpa [decodeClause] using hi
    have hq : i.val+1 ∈ positionalDigits (clauseBase m) k w := by
      by_contra hn
      exact hm ⟨i.val,i.isLt,hp,hn⟩
    simpa [decodeClause] using hq

def scan (r : Roles S) (k : ℕ) : RegCmd S A :=
  forRange (r 11) (r 17) (step r k)

/-- Invariant at the head of the actual loop, where i is the next
positive digit and the already inspected prefix is i-1. -/
structure ScanData (r : Roles S) (M : Registers S A) (B b k z w i : ℕ) : Prop where
  data : Data r M B
  idx_pos : (0 < i)
  base : M.scalar (r 10)=b
  code1 : M.scalar (r 9)=z
  code2 : M.scalar (r 12)=w
  count1 : M.scalar (r 13)=prefixCount b k z (i-1)
  count2 : M.scalar (r 14)=prefixCount b k w (i-1)
  missing : M.scalar (r 15)=(if prefixMissing b k z w (i-1) then 1 else 0)

private theorem frame_step (r : Roles S) (k : ℕ) {M N : Registers S A} {t : ℕ}
    (h : RegExec (step r k) M N t) (i : Fin 18) (hi : 9 ≤ i.val)
    (h13 : i ≠ 13) (h14 : i ≠ 14) (h15 : i ≠ 15) (h16 : i ≠ 16) :
    N.scalar (r i)=M.scalar (r i) := by
  apply h.scalar_preserved
  exact step_writesScalar r k _ (fun j hj => ne r (fun he => by
      have hh := congrArg Fin.val he; omega))
    (ne r h13.symm) (ne r h14.symm) (ne r h15.symm) (ne r h16.symm)

theorem scan_exec (r : Roles S) (k B m z w : ℕ) (hb : m+2 ≤ B)
    (M : Registers S A) (h : ScanData r M B (clauseBase m) k z w 1)
    (hi : M.scalar (r 11)=1) (hr : M.scalar (r 17)=m) :
    ∃ N t, t ≤ (700*(B+3)*(B+3)*(k+1)+3)*m+1 ∧ RegExec (scan r k) M N t ∧
      Data r N B ∧ N.scalar (r 9)=z ∧ N.scalar (r 10)=clauseBase m ∧
      N.scalar (r 12)=w ∧ N.scalar (r 13)=(decodeClause m k z).card ∧
      N.scalar (r 14)=(decodeClause m k w).card ∧
      (N.scalar (r 15)=0 ↔ decodeClause m k z ⊆ decodeClause m k w) := by
  let b := clauseBase m
  let P := fun (i : ℕ) (M : Registers S A) => ScanData r M B b k z w i
  have hstep : ∀ i < m+1, ∀ M : Registers S A,
      M.scalar (r 11)=i → M.scalar (r 17)=m+1-i → P i M →
      ∃ N t, t ≤ 700*(B+3)*(B+3)*(k+1) ∧ RegExec (step r k) M N t ∧
        P (i+1) ((N.setScalar (r 11) (i+1)).setScalar (r 17) (m+1-(i+1))) := by
    intro i hlt M hi' hr' hP
    have hc1 : M.scalar (r 13)<B := by
      rw [hP.count1]
      have := prefixCount_le b k z (i-1)
      omega
    have hc2 : M.scalar (r 14)<B := by
      rw [hP.count2]
      have := prefixCount_le b k w (i-1)
      omega
    obtain ⟨N,t,ht,hN,hdata,hcN1,hcN2,hmN⟩ := step_exec r k B M hP.data hc1 hc2
    have hbase := (frame_step r k hN 10 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hP.base
    have hz := (frame_step r k hN 9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hP.code1
    have hw := (frame_step r k hN 12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hP.code2
    have hieq : i-1+1=i := by have := hP.idx_pos; omega
    rw [hi',hP.base,hP.code1,hP.count1] at hcN1
    rw [hi',hP.base,hP.code2,hP.count2] at hcN2
    rw [hi',hP.base,hP.code1,hP.code2] at hmN
    let U := (N.setScalar (r 11) (i+1)).setScalar (r 17) (m+1-(i+1))
    have hU (j : Fin 18) (hj : j ≠ 11) (hj' : j ≠ 17) :
        U.scalar (r j)=N.scalar (r j) := by
      rw [show U.scalar (r j)=(N.setScalar (r 11) (i+1)).scalar (r j)
        from Registers.scalar_set_ne _ (ne r hj') _,
        Registers.scalar_set_ne _ (ne r hj)]
    refine ⟨N,t,ht,hN,?_⟩
    change ScanData r U B b k z w (i+1)
    constructor
    · constructor
      · intro j
        by_cases h11 : j=11
        · subst j
          rw [show U.scalar (r 11)=i+1 by
            simp [U,Registers.scalar_set_ne _ (ne r (by decide : (11:Fin 18) ≠ 17))]]
          omega
        by_cases h17 : j=17
        · subst j
          simp [U]; omega
        rw [hU j h11 h17]
        exact hdata.bound j
      · rw [hU 10 (by decide) (by decide)]
        exact hdata.base_pos
      · rw [hU 15 (by decide) (by decide)]
        exact hdata.missing
    · omega
    · exact (hU 10 (by decide) (by decide)).trans hbase
    · exact (hU 9 (by decide) (by decide)).trans hz
    · exact (hU 12 (by decide) (by decide)).trans hw
    · rw [hU 13 (by decide) (by decide),hcN1]
      have hh := prefixCount_succ b k z (i-1)
      rw [hieq] at hh
      simpa using hh.symm
    · rw [hU 14 (by decide) (by decide),hcN2]
      have hh := prefixCount_succ b k w (i-1)
      rw [hieq] at hh
      simpa using hh.symm
    · rw [hU 15 (by decide) (by decide),hmN,hP.missing]
      have hnew : prefixMissing b k z w i ↔ prefixMissing b k z w (i-1) ∨
          (i ∈ positionalDigits b k z ∧ i ∉ positionalDigits b k w) := by
        simpa only [hieq] using prefixMissing_succ b k z w (i-1)
      simp only [Nat.add_sub_cancel]
      by_cases hp : prefixMissing b k z w (i-1) <;>
        by_cases hq : i ∈ positionalDigits b k z ∧ i ∉ positionalDigits b k w <;>
        simp [hp,hq,hnew]
  have hiw : ¬(step r k : RegCmd S A).writesScalar (r 11) :=
    step_writesScalar r k _ (fun j hj => ne r (fun he => by have := congrArg Fin.val he; omega))
      (ne r (by decide)) (ne r (by decide)) (ne r (by decide)) (ne r (by decide))
  have hrw : ¬(step r k : RegCmd S A).writesScalar (r 17) :=
    step_writesScalar r k _ (fun j hj => ne r (fun he => by have := congrArg Fin.val he; omega))
      (ne r (by decide)) (ne r (by decide)) (ne r (by decide)) (ne r (by decide))
  obtain ⟨N,t,ht,hN,_,_,hP⟩ := forRange_exec (r 11) (r 17) (ne r (by decide))
    (step r k) (m+1) _ P hiw hrw hstep M 1 (by omega) hi (by simpa) h
  refine ⟨N,t,by simpa using ht,hN,hP.data,hP.code1,hP.base,hP.code2,?_,?_,?_⟩
  · simpa [b,prefixCount_decode] using hP.count1
  · simpa [b,prefixCount_decode] using hP.count2
  · rw [hP.missing]
    simp only [Nat.add_sub_cancel,b]
    by_cases hm : prefixMissing (clauseBase m) k z w m
    · simp [hm]
      exact (prefixMissing_decode m k z w).mp hm
    · simp [hm]
      exact not_not.mp (hm ∘ (prefixMissing_decode m k z w).mpr)

end TruthMines.Core.Complexity.SubexponentialSAT.RegisterClauseStats

