module

public import TruthMines.Core.Complexity.SubexponentialSAT.InterpComplete

/-! Allocate actual zero buffers of runtime polynomial length.
The lengths themselves are bounded and are not encoded in the
finite control. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open FiniteStackTM2.Structured BoundedLanguage.Expression ModularPolynomial
open scoped Polynomial

def allocRem : Scalar := 134
def allocZero : Scalar := 135

def zeroSetup (len : Expr Scalar Buffer) : List (Scalar×Expr Scalar Buffer) :=
  [(allocRem,len),(allocZero,.constant 0)]

def allocBuffer (a : Buffer) (len : Expr Scalar Buffer) : Stmt Scalar Buffer :=
  .seq (setMany (zeroSetup len)) (.primitive (BoundedLanguage.allocate a allocRem allocZero one))

def allocCost (len : Expr Scalar Buffer) (n : ℕ) : ℕ := setManyCost (zeroSetup len)+3*n+2

structure AllocFrame (a : Buffer) (M N : Registers Scalar Buffer) : Prop where
  scalar : ∀ s,s≠allocRem→s≠allocZero→N.scalar s=M.scalar s
  array : ∀ b,b≠a→N.array b=M.array b

theorem allocBuffer_run (a : Buffer) (len : Expr Scalar Buffer) (B n : ℕ) (M : Registers Scalar Buffer)
    (hM : BoundedLanguage.Bounded B M) (hG : len.Good B M) (hLen : len.eval M=n) (ho : M.scalar one=1) :
    ∃ N u,u≤allocCost len n ∧ Run B (allocBuffer a len) M N u ∧ BoundedLanguage.Bounded B N ∧
      AllocFrame a M N ∧ N.array a=List.replicate n 0 := by
  let V := (M.setScalar allocRem n).setScalar allocZero 0
  have hSetup : setManyGood B (zeroSetup len) M := ⟨hG,Nat.zero_le _,trivial⟩
  have hV : Run B (setMany (zeroSetup len)) M V (setManyCost (zeroSetup len)) := by
    simpa only [V,zeroSetup,setManyState,Expr.eval,hLen] using setMany_run (zeroSetup len) M B hSetup
  have hVb := hV.bounded hM
  have hVR : V.scalar allocRem=n := by simp [V,Registers.scalar_set_ne _ (by decide : allocRem≠allocZero)]
  have hVZ : V.scalar allocZero=0 := by simp [V]
  have hVF (s : Scalar) (h1 : s≠allocRem) (h2 : s≠allocZero) : V.scalar s=M.scalar s := by
    simp [V,Registers.scalar_set_ne _ h1,Registers.scalar_set_ne _ h2]
  obtain ⟨N,hN,hNb,hNA,_⟩ := BoundedLanguage.allocate_exec a allocRem allocZero one (by decide) (by decide) B n 0 V
    hVR hVZ ((hVF one (by decide) (by decide)).trans ho) hVb
  refine ⟨N,setManyCost (zeroSetup len)+(3*n+2),by unfold allocCost; omega,Run.seq hV (Run.primitive hN hNb),hNb,?_,hNA⟩
  refine ⟨?_,?_⟩
  · intro s h1 h2
    exact (hN.scalar_preserved s (by simp [BoundedLanguage.allocate,BoundedLanguage.Cmd.writesScalar,
      BoundedLanguage.fillArray_writesScalar a allocRem allocZero one s h1.symm])).trans (hVF s h1 h2)
  · intro b hb
    exact hN.array_preserved b (by simp [BoundedLanguage.allocate,BoundedLanguage.Cmd.writesArray,hb.symm,
      BoundedLanguage.fillArray_writesArray a b allocRem allocZero one hb.symm])

def allocList (len : Scalar) : List Buffer→Stmt Scalar Buffer
  | [] => .skip
  | a::as => .seq (allocBuffer a (.reg len)) (allocList len as)

def allocListCost (len : Scalar) (n l : ℕ) : ℕ := allocCost (.reg len) n*l+1

structure AllocListFrame (as : List Buffer) (M N : Registers Scalar Buffer) : Prop where
  scalar : ∀ s,s≠allocRem→s≠allocZero→N.scalar s=M.scalar s
  array : ∀ a,a∉as→N.array a=M.array a

theorem allocList_run (len : Scalar) (B n : ℕ) (as : List Buffer) (M : Registers Scalar Buffer)
    (hM : BoundedLanguage.Bounded B M) (hl : M.scalar len=n) (ho : M.scalar one=1)
    (hr : len≠allocRem) (hz : len≠allocZero) :
    ∃ N u,u≤allocListCost len n as.length ∧ Run B (allocList len as) M N u ∧ BoundedLanguage.Bounded B N ∧
      AllocListFrame as M N ∧ ∀ a∈as,N.array a=List.replicate n 0 := by
  induction as generalizing M with
  | nil => exact ⟨M,1,by simp [allocListCost],Run.skip M,hM,⟨fun _ _ _ => rfl,fun _ _ => rfl⟩,by simp⟩
  | cons a as ih =>
    obtain ⟨V,t,ht,hV,hVb,hVF,hVA⟩ := allocBuffer_run a (.reg len) B n M hM (hM.scalar _) hl ho
    obtain ⟨N,u,hu,hN,hNb,hNF,hNA⟩ := ih V hVb ((hVF.scalar len hr hz).trans hl)
      ((hVF.scalar one (by decide) (by decide)).trans ho)
    refine ⟨N,t+u,?_,Run.seq hV hN,hNb,⟨fun s h1 h2 => (hNF.scalar s h1 h2).trans (hVF.scalar s h1 h2),
      fun b hb => (hNF.array b (fun hm => hb (List.mem_cons_of_mem _ hm))).trans (hVF.array b (fun he => by subst b; exact hb (by simp)))⟩,?_⟩
    · unfold allocListCost at *
      simp only [List.length_cons,Nat.mul_succ]
      omega
    · intro b hb
      by_cases he : b∈as
      · exact hNA b he
      · have hb' : b=a := (List.mem_cons.mp hb).resolve_right he
        subst b
        exact (hNF.array a he).trans hVA

theorem readyBuffer_ofZeros {p n : ℕ} [Fact p.Prime] {M : Registers Scalar Buffer} {a : Buffer}
    (h : M.array a=List.replicate n 0) : ReadyBuffer p n M a := by
  have hc : Coeffs n (0 : Polynomial (ZMod p)) (M.array a) := by rw [h]; exact zeroCoeffs n
  exact ReadyBuffer.ofCoeffs hc

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
