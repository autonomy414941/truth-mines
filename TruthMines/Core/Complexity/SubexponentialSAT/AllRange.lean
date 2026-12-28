module

public import TruthMines.Core.Complexity.SubexponentialSAT.ModularExpressionFold

/-! An exact conjunction scan over a finite ordinary index range.
The predicate expression may read arbitrary immutable tables; no
oracle for the universal quantifier is used. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.BoundedLanguage.Expression

open FiniteStackTM2.Structured RegisterBinary

variable {S A : Type} [DecidableEq S] [DecidableEq A]

def allBody (acc : S) (term : Expr S A) : Stmt S A :=
  .set acc (.binary .mul (.reg acc) term)
def allRange (idx rem one acc : S) (term : Expr S A) : Stmt S A :=
  forRange idx rem one (allBody acc term)

def allPrefix (f : ℕ→Bool) (n : ℕ) : Bool :=
  (List.range n).all f

theorem allPrefix_succ (f : ℕ→Bool) (n : ℕ) : allPrefix f (n+1)=(allPrefix f n && f n) := by
  simp [allPrefix,List.range_succ]

theorem allPrefix_true (f : ℕ→Bool) (n : ℕ) :
    allPrefix f n=true↔∀ i<n,f i=true := by simp [allPrefix,List.all_eq_true]

theorem allRange_run (idx rem one acc : S)
    (hir : idx≠rem) (hio : idx≠one) (hro : rem≠one)
    (hia : idx≠acc) (hra : rem≠acc) (hoa : one≠acc)
    (term : Expr S A) (B n : ℕ) (f : ℕ→Bool) (M : Registers S A) (hM : Bounded B M)
    (hI : M.scalar idx=0) (hR : M.scalar rem=n) (ho : M.scalar one=1)
    (ha : M.scalar acc=1)
    (hterm : ∀ i<n,∀ N : Registers S A,Bounded B N→SumFrame idx rem acc M N→
      N.scalar idx=i→N.scalar rem=n-i→N.scalar acc=(allPrefix f i).toNat→
      term.Good B N ∧ term.eval N=(f i).toNat) :
    ∃ N t,t≤(term.slots+12)*n+1 ∧ Run B (allRange idx rem one acc term) M N t ∧
      Bounded B N ∧ SumFrame idx rem acc M N ∧ N.scalar acc=(allPrefix f n).toNat := by
  have hnB : n≤B := hR ▸ hM.scalar rem
  have hB : 1≤B := ho ▸ hM.scalar one
  let I (i : ℕ) (N : Registers S A) := SumFrame idx rem acc M N ∧ N.scalar acc=(allPrefix f i).toNat
  have hbody : ∀ i<n,∀ N : Registers S A,N.scalar idx=i→N.scalar rem=n-i→N.scalar one=1→
      Bounded B N→I i N→
      ∃ Q t,t≤term.slots+3 ∧ Run B (allBody acc term) N Q t ∧
        Q.scalar idx=i ∧ Q.scalar rem=n-i ∧ Q.scalar one=1 ∧
        I (i+1) ((Q.setScalar idx (i+1)).setScalar rem (n-(i+1))) := by
    intro i hi N hi' hr hno hb hD
    obtain ⟨hg,hv⟩ := hterm i hi N hb hD.1 hi' hr hD.2
    let Q := N.setScalar acc (allPrefix f (i+1)).toNat
    have he : N.scalar acc*term.eval N=(allPrefix f (i+1)).toNat := by
      rw [hD.2,hv,allPrefix_succ]
      cases allPrefix f i <;> cases f i <;> decide
    have hGood : (Expr.binary .mul (.reg acc) term).Good B N :=
      ⟨hb.scalar _,hg,by
        change N.scalar acc*term.eval N≤B
        rw [he]
        cases allPrefix f (i+1) <;> simp [hB]⟩
    have hQ : Run B (allBody acc term) N Q (term.slots+3) := by
      have hh := Run.set N acc (.binary .mul (.reg acc) term) hGood
      simp only [Expr.eval,Op.eval,he,Expr.slots] at hh
      have ht : (1+term.slots+1)+1=term.slots+3 := by omega
      rw [ht] at hh
      exact hh
    refine ⟨Q,term.slots+3,le_rfl,hQ,?_,?_,?_,⟨⟨?_,?_⟩,?_⟩⟩
    · simp [Q,Registers.scalar_set_ne _ hia,hi']
    · simp [Q,Registers.scalar_set_ne _ hra,hr]
    · simp [Q,Registers.scalar_set_ne _ hoa,hno]
    · intro x hxi hxr hxa
      rw [Registers.scalar_set_ne _ hxr,Registers.scalar_set_ne _ hxi,Registers.scalar_set_ne _ hxa]
      exact hD.1.scalar x hxi hxr hxa
    · exact hD.1.array
    · rw [Registers.scalar_set_ne _ hra.symm,Registers.scalar_set_ne _ hia.symm,Registers.scalar_set_same]
  obtain ⟨N,t,ht,hN,_,_,_,hD⟩ := forRange_run idx rem one hir hio hro (allBody acc term)
    B n (term.slots+3) hnB I hbody M 0 (by omega) hI (by simpa) ho hM
    ⟨⟨fun _ _ _ _ => rfl,rfl⟩,by simp [ha,allPrefix]⟩
  exact ⟨N,t,by simpa [Nat.add_assoc] using ht,hN,hN.bounded hM,hD.1,hD.2⟩

end TruthMines.Core.Complexity.SubexponentialSAT.BoundedLanguage.Expression
