module

public import TruthMines.Core.Complexity.SubexponentialSAT.ExpressionRadixFramed
public import TruthMines.Core.Complexity.SubexponentialSAT.ExpressionSetup
public import TruthMines.Core.Complexity.SubexponentialSAT.BoundedFill

/-! Actual all-zero initialization of a bounded radix cursor, with
runtime length and weight budget. Its finite control does not depend
on the length of the enumerated word. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.RadixMachine

open FiniteStackTM2.Structured BoundedLanguage BoundedLanguage.Expression

variable {S A : Type} [DecidableEq S] [DecidableEq A]

omit [DecidableEq A] in
private theorem set_ne (r : Roles S) (M : Registers S A) {i j : Fin 9} (h : i≠j) (v : ℕ) :
    (M.setScalar (r j) v).scalar (r i)=M.scalar (r i) := Registers.scalar_set_ne _ (ne r h) _
attribute [local simp] set_ne

def initSetup (r : Roles S) (len cap : S) (q : ℕ) : List (S×Expr S A) :=
  [(r 1,.reg len),(r 3,.constant 0),(r 6,.constant 1),(r 2,.reg cap),(r 4,.constant 1),(r 5,.constant q)]

def init (r : Roles S) (a : A) (len cap : S) (q : ℕ) : Stmt S A :=
  .seq (setMany (initSetup r len cap q)) (.primitive (BoundedLanguage.allocate a (r 1) (r 3) (r 6)))

def initCost (r : Roles S) (len cap : S) (q D : ℕ) : ℕ :=
  setManyCost (initSetup (A:=A) r len cap q)+3*D+2

theorem init_run (r : Roles S) (a : A) (len cap : S) (B q D R : ℕ) (hq : 1<q) (hQB : q≤B)
    (hl : ∀ i : Fin 9,r i≠len) (hc : ∀ i : Fin 9,r i≠cap)
    (M : Registers S A) (hM : Bounded B M) (hLen : M.scalar len=D) (hCap : M.scalar cap=R) :
    ∃ N t,t ≤ initCost (A:=A) r len cap q D ∧ Run B (init r a len cap q) M N t ∧
      Ready r a len B q D R (List.replicate D 0) N ∧ SamePayload r a M N := by
  let V := (((((M.setScalar (r 1) D).setScalar (r 3) 0).setScalar (r 6) 1).setScalar (r 2) R).setScalar
    (r 4) 1).setScalar (r 5) q
  have hG : setManyGood B (initSetup (A:=A) r len cap q) M := by
    simp only [initSetup,setManyGood,Expr.Good,Expr.eval,
      Registers.scalar_set_ne _ (hc 1).symm,Registers.scalar_set_ne _ (hc 3).symm,Registers.scalar_set_ne _ (hc 6).symm]
    exact ⟨hM.scalar _,Nat.zero_le _,by omega,hM.scalar _,by omega,hQB,trivial⟩
  have hV : Run B (setMany (initSetup r len cap q)) M V (setManyCost (initSetup (A:=A) r len cap q)) := by
    simpa only [V,initSetup,setManyState,Expr.eval,Registers.scalar_set_ne _ (hc 1).symm,
      Registers.scalar_set_ne _ (hc 3).symm,Registers.scalar_set_ne _ (hc 6).symm,hLen,hCap] using
      setMany_run (initSetup r len cap q) M B hG
  have hVb := hV.bounded hM
  have hVR : V.scalar (r 1)=D := by simp [V]
  have hVZ : V.scalar (r 3)=0 := by simp [V]
  have hVO : V.scalar (r 6)=1 := by simp [V]
  have hVF (s : S) (hs : ∀ i : Fin 9,r i≠s) : V.scalar s=M.scalar s := by
    simp [V,Registers.scalar_set_ne _ (hs 1).symm,Registers.scalar_set_ne _ (hs 3).symm,
      Registers.scalar_set_ne _ (hs 6).symm,Registers.scalar_set_ne _ (hs 2).symm,Registers.scalar_set_ne _ (hs 4).symm,
      Registers.scalar_set_ne _ (hs 5).symm]
  obtain ⟨N,hN,hNb,hNA,hNR⟩ := BoundedLanguage.allocate_exec a (r 1) (r 3) (r 6) (ne r (by decide))
    (ne r (by decide)) B D 0 V hVR hVZ hVO hVb
  have hSc (s : S) (hn : r 1≠s) : N.scalar s=V.scalar s :=
    hN.scalar_preserved s (by simp [BoundedLanguage.allocate,Cmd.writesScalar,fillArray_writesScalar a _ _ _ _ hn])
  have hCapB : R≤B := hCap ▸ hM.scalar cap
  have hF : SamePayload r a M N :=
    ⟨fun s hs => (hSc s (hs 1)).trans (hVF s hs),fun z hz =>
      hN.array_preserved z (by simp [BoundedLanguage.allocate,Cmd.writesArray,hz,fillArray_writesArray a z _ _ _ hz])⟩
  refine ⟨N,setManyCost (initSetup (A:=A) r len cap q)+(3*D+2),by unfold initCost; omega,
    Run.seq hV (Run.primitive hN hNb),⟨⟨hNb,hNA,?_,?_,?_,?_,?_,?_⟩,by simp,
      (hF.1 len hl).trans hLen,by simp⟩,hF⟩
  · simpa [V] using hSc (r 2) (ne r (by decide))
  · simpa [V] using hSc (r 4) (ne r (by decide))
  · simpa [V] using hSc (r 5) (ne r (by decide))
  · simpa [V] using hSc (r 6) (ne r (by decide))
  · intro x hx
    have he := List.eq_of_mem_replicate hx
    omega
  · simpa using hCapB

end TruthMines.Core.Complexity.SubexponentialSAT.RadixMachine
