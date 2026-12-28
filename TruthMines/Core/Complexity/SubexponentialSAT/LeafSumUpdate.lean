module

public import TruthMines.Core.Complexity.SubexponentialSAT.LeafBaseData

/-! Modular polynomial addition into an accumulator, with ordinary
coefficient-wise bounded lookups and the already verified copy-back. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open FiniteStackTM2.Structured BoundedLanguage.Expression ModularPolynomial
open scoped Polynomial

def sumIndex : Scalar := 48
def sumRem : Scalar := 49
def sumSetup : List (Scalar×Expr Scalar Buffer) := [(sumIndex,.constant 0),(sumRem,.reg polyLength)]

def sumExpr (a b : Buffer) : Expr Scalar Buffer :=
  modAdd modulus (.lookup a (.reg sumIndex)) (.lookup b (.reg sumIndex))

def sumUpdate (acc arg tmp : Buffer) : Stmt Scalar Buffer :=
  .seq (setMany sumSetup) (.seq (fillRange sumIndex sumRem one tmp (sumExpr acc arg))
    (.seq (setMany sumSetup) (copyLoop sumIndex sumRem one tmp acc)))

def sumCost (acc arg : Buffer) (J : ℕ) : ℕ :=
  2*setManyCost sumSetup+((sumExpr acc arg).slots+11)*J+1+13*J+1

structure SumUpdateFrame (acc tmp : Buffer) (M N : Registers Scalar Buffer) : Prop where
  scalar : ∀ s,s≠sumIndex→s≠sumRem→N.scalar s=M.scalar s
  array : ∀ a,a≠acc→a≠tmp→N.array a=M.array a

theorem sumUpdate_run {p J B : ℕ} [Fact p.Prime] (acc arg tmp : Buffer) (P Q : Polynomial (ZMod p))
    (M : Registers Scalar Buffer) (hM : BoundedLanguage.Bounded B M) (hLen : M.scalar polyLength=J)
    (hOne : M.scalar one=1) (hP : M.scalar modulus=p) (hB : 2*p≤B)
    (hAcc : Coeffs J P (M.array acc)) (hArg : Coeffs J Q (M.array arg)) (hTmp : (M.array tmp).length=J)
    (hta : tmp≠acc) (htb : tmp≠arg) :
    ∃ N u,u≤sumCost acc arg J ∧ Run B (sumUpdate acc arg tmp) M N u ∧ BoundedLanguage.Bounded B N ∧
      SumUpdateFrame acc tmp M N ∧ Coeffs J (P+Q) (N.array acc) ∧ Coeffs J (P+Q) (N.array tmp) := by
  let prep (V : Registers Scalar Buffer) := (V.setScalar sumIndex 0).setScalar sumRem J
  have hSet (V : Registers Scalar Buffer) (hV : BoundedLanguage.Bounded B V) (hl : V.scalar polyLength=J) :
      Run B (setMany sumSetup) V (prep V) (setManyCost sumSetup) := by
    have hG : setManyGood B sumSetup V := by
      change 0≤B ∧ (V.setScalar sumIndex 0).scalar polyLength≤B ∧ True
      rw [Registers.scalar_set_ne _ (by decide : polyLength≠sumIndex)]
      exact ⟨Nat.zero_le _,hV.scalar _,trivial⟩
    simpa only [prep,sumSetup,setManyState,Expr.eval,Registers.scalar_set_ne _ (by decide : polyLength≠sumIndex),hl] using
      setMany_run sumSetup V B hG
  have hI (V : Registers Scalar Buffer) : (prep V).scalar sumIndex=0 := by
    simp [prep,Registers.scalar_set_ne _ (by decide : sumIndex≠sumRem)]
  have hR (V : Registers Scalar Buffer) : (prep V).scalar sumRem=J := by simp [prep]
  have hF (V : Registers Scalar Buffer) (s : Scalar) (hi : s≠sumIndex) (hr : s≠sumRem) :
      (prep V).scalar s=V.scalar s := by simp [prep,Registers.scalar_set_ne _ hi,Registers.scalar_set_ne _ hr]
  let V := prep M
  have hV := hSet M hM hLen
  have hVb := hV.bounded hM
  obtain ⟨W,t,ht,hW,hWb,hWF,hWC⟩ := fillRange_run sumIndex sumRem one tmp (by decide) (by decide) (by decide)
    (sumExpr acc arg) B (fun i : Fin J => ((P+Q).coeff i.val).val) V hVb (hI M) (hR M)
    ((hF M one (by decide) (by decide)).trans hOne) hTmp (by
      intro i Z hZ hf hIdx _ _
      have hPA : Coeffs J P (Z.array acc) := by rw [hf.array _ hta.symm]; exact hAcc
      have hQB : Coeffs J Q (Z.array arg) := by rw [hf.array _ htb.symm]; exact hArg
      obtain ⟨haG,haV⟩ := lookup_index Z B acc sumIndex hZ hPA.arraySpec i hIdx
      obtain ⟨hbG,hbV⟩ := lookup_index Z B arg sumIndex hZ hQB.arraySpec i hIdx
      have hMod := (hf.scalar modulus (by decide) (by decide)).trans ((hF M modulus (by decide) (by decide)).trans hP)
      simpa [sumExpr,Polynomial.coeff_add] using modAdd_correct modulus (.lookup acc (.reg sumIndex)) (.lookup arg (.reg sumIndex))
        (P.coeff i.val) (Q.coeff i.val) Z B hZ hMod hB haG hbG haV hbV)
  have hWLen := (hWF.scalar polyLength (by decide) (by decide)).trans ((hF M polyLength (by decide) (by decide)).trans hLen)
  have hWOne := (hWF.scalar one (by decide) (by decide)).trans ((hF M one (by decide) (by decide)).trans hOne)
  let U := prep W
  have hU := hSet W hWb hWLen
  have hUb := hU.bounded hWb
  have hUA : (U.array acc).length=J := by change (W.array acc).length=J; rw [hWF.array _ hta.symm]; exact hAcc.length
  obtain ⟨N,u,hu,hN,hNb,hNF,hNC⟩ := copyLoop_run sumIndex sumRem one tmp acc (P+Q) U B hUb (hI W) (hR W)
    ((hF W one (by decide) (by decide)).trans hWOne) (ArraySpec.coeffs hWC) hUA hta (by decide) (by decide) (by decide)
  refine ⟨N,setManyCost sumSetup+(t+(setManyCost sumSetup+u)),?_,Run.seq hV (Run.seq hW (Run.seq hU hN)),
    hNb,?_,hNC,?_⟩
  · unfold sumCost; omega
  · refine ⟨?_,?_⟩
    · intro s hi hr
      exact (hNF.scalar s hi hr).trans ((hF W s hi hr).trans ((hWF.scalar s hi hr).trans (hF M s hi hr)))
    · intro a haa hat
      rw [hNF.array a haa]
      exact hWF.array a hat
  · rw [hNF.array tmp hta]
    exact ArraySpec.coeffs hWC

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
