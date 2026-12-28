module

public import TruthMines.Core.Complexity.SubexponentialSAT.ExpressionArraySpec

/-! Fill a bounded vector by a fixed compound expression evaluated at
each index. The loop may use already-computed destination entries;
all other arrays and logical scalars are preserved. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.BoundedLanguage.Expression

open FiniteStackTM2.Structured

variable {S A : Type} [DecidableEq S] [DecidableEq A]

def fillBody (idx : S) (dst : A) (term : Expr S A) : Stmt S A :=
  .put dst (.reg idx) term

def fillRange (idx rem one : S) (dst : A) (term : Expr S A) : Stmt S A :=
  forRange idx rem one (fillBody idx dst term)

structure FillFrame (idx rem : S) (dst : A) (M N : Registers S A) : Prop where
  scalar : ∀ (r : S),r≠idx → r≠rem → N.scalar r=M.scalar r
  array : ∀ (a : A), a ≠ dst → N.array a=M.array a

structure FilledPrefix {n : ℕ} (f : Fin n→ℕ) (j : ℕ) (xs : List ℕ) : Prop where
  length : xs.length=n
  value : ∀ i : Fin n,i.val < j → xs[i.val]?.getD 0=f i

theorem FilledPrefix.extend {n : ℕ} {f : Fin n→ℕ} {j : ℕ} {xs : List ℕ}
    (h : FilledPrefix f j xs) (hj : j < n) :
    FilledPrefix f (j+1) (xs.set j (f ⟨j,hj⟩)) := by
  refine ⟨by simp [h.length],?_⟩
  intro i hi
  have hL : i.val < xs.length := by rw [h.length]; exact i.isLt
  have hL' : i.val < (xs.set j (f ⟨j,hj⟩)).length := by simpa using hL
  rw [List.getElem?_eq_getElem hL',Option.getD_some,List.getElem_set]
  by_cases he : i.val=j
  · have he' : i=⟨j,hj⟩ := Fin.ext he
    subst i
    simp
  · simp only [Ne.symm he,ite_false]
    simpa [List.getElem?_eq_getElem hL] using h.value i (by omega)

theorem fillRange_run {n : ℕ} (idx rem one : S) (dst : A) (hir : idx≠rem) (hio : idx≠one) (hro : rem≠one)
    (term : Expr S A) (B : ℕ) (f : Fin n→ℕ) (M : Registers S A)
    (hM : BoundedLanguage.Bounded B M) (hI : M.scalar idx=0) (hR : M.scalar rem=n)
    (hO : M.scalar one=1) (hL : (M.array dst).length=n)
    (hterm : ∀ i : Fin n,∀ N : Registers S A,
      BoundedLanguage.Bounded B N→FillFrame idx rem dst M N→N.scalar idx=i.val→
      N.scalar rem=n-i.val→FilledPrefix f i.val (N.array dst)→
        term.Good B N ∧ term.eval N=f i) :
    ∃ N t,t≤(term.slots+11)*n+1 ∧ Run B (fillRange idx rem one dst term) M N t ∧
      BoundedLanguage.Bounded B N ∧ FillFrame idx rem dst M N ∧ ArraySpec f (N.array dst) := by
  let I (j : ℕ) (N : Registers S A) := FillFrame idx rem dst M N ∧ FilledPrefix f j (N.array dst)
  have hnB : n≤B := hR ▸ hM.scalar rem
  have hbody : ∀ j < n,∀ N : Registers S A,N.scalar idx=j→N.scalar rem=n-j→N.scalar one=1→
      BoundedLanguage.Bounded B N→I j N→
      ∃ Q t,t≤term.slots+2 ∧ Run B (fillBody idx dst term) N Q t ∧ Q.scalar idx=j ∧
        Q.scalar rem=n-j ∧ Q.scalar one=1 ∧
        I (j+1) ((Q.setScalar idx (j+1)).setScalar rem (n-(j+1))) := by
    intro j hj N hi hr ho hb hDat
    let j' : Fin n := ⟨j,hj⟩
    obtain ⟨hg,hv⟩ := hterm j' N hb hDat.1 hi hr hDat.2
    let Q := N.setArray dst ((N.array dst).set j (f j'))
    have hgI : (Expr.reg idx : Expr S A).Good B N := hb.scalar _
    have hidx : (Expr.reg idx : Expr S A).eval N < (N.array dst).length := by
      change N.scalar idx < (N.array dst).length
      rw [hi,hDat.2.length]
      exact hj
    have hQ : Run B (fillBody idx dst term) N Q (term.slots+2) := by
      have hh := Run.put N dst (.reg idx) term hgI hg hidx
      simpa only [fillBody,Q,Expr.eval,Expr.slots,hv,hi,show 1+(term.slots+1)=term.slots+2 by omega] using hh
    refine ⟨Q,term.slots+2,le_rfl,hQ,hi,hr,ho,⟨⟨?_,?_⟩,?_⟩⟩
    · intro r hri hrr
      rw [Registers.scalar_set_ne _ hrr,Registers.scalar_set_ne _ hri]
      exact hDat.1.scalar r hri hrr
    · intro a ha
      change Q.array a=M.array a
      rw [Registers.array_set_ne _ ha]
      exact hDat.1.array a ha
    · simpa [Q] using hDat.2.extend hj
  obtain ⟨N,t,ht,hN,_,_,_,hD⟩ := forRange_run idx rem one hir hio hro (fillBody idx dst term)
    B n (term.slots+2) hnB I hbody M 0 (by omega) hI (by simpa) hO hM
    ⟨⟨fun _ _ _ => rfl,fun _ _ => rfl⟩,⟨hL,by intro i hi; omega⟩⟩
  exact ⟨N,t,by simpa [Nat.add_assoc] using ht,hN,hN.bounded hM,hD.1,
    ⟨hD.2.length,fun i => hD.2.value i i.isLt⟩⟩

end TruthMines.Core.Complexity.SubexponentialSAT.BoundedLanguage.Expression
