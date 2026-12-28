module

public import TruthMines.Core.Complexity.SubexponentialSAT.ExpressionForRange
public import Mathlib.Data.ZMod.Basic

/-! A uniform modular sum loop for a fixed bounded arithmetic expression.
The term may read any incidence/group/measurement arrays. The logical
state and frame equalities make the actual elementary lowering reusable
throughout the count, without postulating a polynomial-time evaluator. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.BoundedLanguage.Expression

open FiniteStackTM2.Structured RegisterBinary
open scoped BigOperators

variable {S A : Type} [DecidableEq S] [DecidableEq A]

def modSumBody (acc modulus : S) (term : Expr S A) : Stmt S A :=
  .set acc (.binary .mod (.binary .add (.reg acc) term) (.reg modulus))

def modSumLoop (idx rem one acc modulus : S) (term : Expr S A) : Stmt S A :=
  forRange idx rem one (modSumBody acc modulus term)

structure SumFrame (idx rem acc : S) (M N : Registers S A) : Prop where
  scalar : ∀ (r : S), r ≠ idx → r ≠ rem → r ≠ acc → N.scalar r=M.scalar r
  array : N.array=M.array

theorem modSumLoop_run (idx rem one acc modulus : S)
    (hir : idx≠rem) (hio : idx≠one) (hro : rem≠one)
    (hia : idx≠acc) (hra : rem≠acc) (hoa : one≠acc)
    (him : idx≠modulus) (hrm : rem≠modulus) (ham : acc≠modulus)
    (term : Expr S A) (B p n init : ℕ) (_hp : 0 < p) (hinit : init < p)
    (f : ℕ→ℕ) (M : Registers S A) (hM : Bounded B M)
    (hI : M.scalar idx=0) (hR : M.scalar rem=n) (ho : M.scalar one=1)
    (ha : M.scalar acc=init) (hm : M.scalar modulus=p)
    (hterm : ∀ i < n,∀ N : Registers S A, Bounded B N→SumFrame idx rem acc M N→
      N.scalar idx=i→N.scalar rem=n-i→N.scalar acc=(init+∑ j∈Finset.range i,f j)%p→
      term.Good B N ∧ term.eval N=f i ∧ N.scalar acc+f i≤B) :
    ∃ N t,t≤(term.slots+14)*n+1 ∧ Run B (modSumLoop idx rem one acc modulus term) M N t ∧
      Bounded B N ∧ SumFrame idx rem acc M N ∧
      N.scalar acc=(init+∑ j∈Finset.range n,f j)%p := by
  have hnB : n≤B := hR ▸ hM.scalar rem
  let I (i : ℕ) (N : Registers S A) :=
    SumFrame idx rem acc M N ∧ N.scalar acc=(init+∑ j∈Finset.range i,f j)%p
  have hbody : ∀ i < n,∀ N : Registers S A,N.scalar idx=i→N.scalar rem=n-i→N.scalar one=1→
      Bounded B N→I i N→
      ∃ Q t,t≤term.slots+5 ∧ Run B (modSumBody acc modulus term) N Q t ∧
        Q.scalar idx=i ∧ Q.scalar rem=n-i ∧ Q.scalar one=1 ∧
        I (i+1) ((Q.setScalar idx (i+1)).setScalar rem (n-(i+1))) := by
    intro i hi N hi' hr hno hb hD
    obtain ⟨hg,hv,hsum⟩ := hterm i hi N hb hD.1 hi' hr hD.2
    have hp' : N.scalar modulus=p := (hD.1.scalar modulus him.symm hrm.symm ham.symm).trans hm
    let Q := N.setScalar acc ((init+∑ j∈Finset.range (i+1),f j)%p)
    have he : ((N.scalar acc+term.eval N)%N.scalar modulus)=
        (init+∑ j∈Finset.range (i+1),f j)%p := by
      rw [hD.2,hv,hp',Finset.sum_range_succ,← Nat.add_assoc,Nat.mod_add_mod]
    have hGood : (Expr.binary .mod (.binary .add (.reg acc) term) (.reg modulus)).Good B N := by
      change (N.scalar acc≤B ∧ term.Good B N ∧ N.scalar acc+term.eval N≤B) ∧
        N.scalar modulus≤B ∧ (N.scalar acc+term.eval N)%N.scalar modulus≤B
      exact ⟨⟨hb.scalar _,hg,hv.symm ▸ hsum⟩,hb.scalar _,(Nat.mod_le _ _).trans (hv.symm ▸ hsum)⟩
    have hQ : Run B (modSumBody acc modulus term) N Q (term.slots+5) := by
      have hh := Run.set N acc (.binary .mod (.binary .add (.reg acc) term) (.reg modulus)) hGood
      simp only [Expr.eval,Op.eval,he,Expr.slots] at hh
      have ht : ((1+term.slots+1)+1+1)+1=term.slots+5 := by omega
      rw [ht] at hh
      exact hh
    refine ⟨Q,term.slots+5,le_rfl,hQ,?_,?_,?_,⟨⟨?_,?_⟩,?_⟩⟩
    · simp [Q,Registers.scalar_set_ne _ hia,hi']
    · simp [Q,Registers.scalar_set_ne _ hra,hr]
    · simp [Q,Registers.scalar_set_ne _ hoa,hno]
    · intro x hxi hxr hxa
      rw [Registers.scalar_set_ne _ hxr,Registers.scalar_set_ne _ hxi,Registers.scalar_set_ne _ hxa]
      exact hD.1.scalar x hxi hxr hxa
    · exact hD.1.array
    · rw [Registers.scalar_set_ne _ hra.symm,Registers.scalar_set_ne _ hia.symm,Registers.scalar_set_same]
  have hzero : M.scalar acc=(init+∑ j∈Finset.range 0,f j)%p := by simp [ha,Nat.mod_eq_of_lt hinit]
  obtain ⟨N,t,ht,hN,_,_,_,hD⟩ := forRange_run idx rem one hir hio hro (modSumBody acc modulus term)
    B n (term.slots+5) hnB I hbody M 0 (by omega) hI (by simpa) ho hM
    ⟨⟨fun _ _ _ _ => rfl,rfl⟩,hzero⟩
  exact ⟨N,t,by simpa [Nat.add_assoc] using ht,hN,hN.bounded hM,hD.1,hD.2⟩

end TruthMines.Core.Complexity.SubexponentialSAT.BoundedLanguage.Expression
