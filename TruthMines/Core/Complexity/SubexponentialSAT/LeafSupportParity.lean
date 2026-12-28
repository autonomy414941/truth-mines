module

public import TruthMines.Core.Complexity.SubexponentialSAT.LeafSupportWord

/-! Count exactly the support digits equal to one modulo two,
using the native bounded arithmetic loop. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open Finset Sparsification FiniteStackTM2.Structured BoundedLanguage.Expression RegisterBinary
open scoped BigOperators Classical

def parityIndex : Scalar := 94
def parityRem : Scalar := 95
def parityAcc : Scalar := 96
def parityMod : Scalar := 97

def paritySetup : List (Scalar×Expr Scalar Buffer) :=
  [(parityIndex,.constant 0),(parityRem,.reg variableCount),(parityAcc,.constant 0),(parityMod,.constant 2)]

def parityExpr : Expr Scalar Buffer := .binary .eq (.lookup support (.reg parityIndex)) (.constant 1)

def parityCompute : Stmt Scalar Buffer :=
  .seq (setMany paritySetup) (modSumLoop parityIndex parityRem one parityAcc parityMod parityExpr)

def parityCost (d : ℕ) : ℕ := setManyCost paritySetup+(parityExpr.slots+14)*d+1

structure ParityFrame (M N : Registers Scalar Buffer) : Prop where
  scalar : ∀ s,s≠parityIndex→s≠parityRem→s≠parityAcc→s≠parityMod→N.scalar s=M.scalar s
  array : N.array=M.array

theorem parityCompute_run {d k Q g b R p J B : ℕ} {C : Context d k Q g b}
    (F : SupportSpec C R) (M : Registers Scalar Buffer) (h : BaseData C R p J B M)
    (hS : M.array support=supportPairWord F.H F.U) :
    ∃ N u,u≤parityCost d ∧ Run B parityCompute M N u ∧ BoundedLanguage.Bounded B N ∧ ParityFrame M N ∧
      N.scalar parityAcc=(F.H.card-F.U.card)%2 := by
  let V := (((M.setScalar parityIndex 0).setScalar parityRem d).setScalar parityAcc 0).setScalar parityMod 2
  have h2 : 2≤B := by have := h.boundMeasurement; omega
  have hG : setManyGood B paritySetup M := by
    change 0≤B ∧ (M.setScalar parityIndex 0).scalar variableCount≤B ∧ 0≤B ∧ 2≤B ∧ True
    rw [Registers.scalar_set_ne _ (by decide : variableCount≠parityIndex)]
    exact ⟨Nat.zero_le _,h.bounded.scalar _,Nat.zero_le _,h2,trivial⟩
  have hV : Run B (setMany paritySetup) M V (setManyCost paritySetup) := by
    simpa only [V,paritySetup,setManyState,Expr.eval,Registers.scalar_set_ne _ (by decide : variableCount≠parityIndex),h.variables'] using
      setMany_run paritySetup M B hG
  have hVb := hV.bounded h.bounded
  have hVF (s : Scalar) (h1 : s≠parityIndex) (h2 : s≠parityRem) (h3 : s≠parityAcc) (h4 : s≠parityMod) :
      V.scalar s=M.scalar s := by simp [V,Registers.scalar_set_ne _ h1,Registers.scalar_set_ne _ h2,
      Registers.scalar_set_ne _ h3,Registers.scalar_set_ne _ h4]
  have hVI : V.scalar parityIndex=0 := by simp [V,Registers.scalar_set_ne _ (by decide : parityIndex≠parityRem),
    Registers.scalar_set_ne _ (by decide : parityIndex≠parityAcc),Registers.scalar_set_ne _ (by decide : parityIndex≠parityMod)]
  have hVR : V.scalar parityRem=d := by simp [V,Registers.scalar_set_ne _ (by decide : parityRem≠parityAcc),
    Registers.scalar_set_ne _ (by decide : parityRem≠parityMod)]
  have hVA : V.scalar parityAcc=0 := by simp [V,Registers.scalar_set_ne _ (by decide : parityAcc≠parityMod)]
  have hVM : V.scalar parityMod=2 := by simp [V]
  let f (i : ℕ) := if (supportPairWord F.H F.U)[i]?.getD 0=1 then 1 else 0
  obtain ⟨N,u,hu,hN,hNb,hNF,hNA⟩ := modSumLoop_run parityIndex parityRem one parityAcc parityMod
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    parityExpr B 2 d 0 (by decide) (by decide) f V hVb hVI hVR ((hVF one (by decide) (by decide) (by decide) (by decide)).trans h.one') hVA hVM (by
      intro i hi W hW hf hI _ hA
      have hLen : (W.array support).length=d := by rw [hf.array]; change (M.array support).length=d; simp [hS]
      have hIdx : W.scalar parityIndex<(W.array support).length := by rw [hI,hLen]; exact hi
      have hLook : (Expr.lookup support (.reg parityIndex) : Expr Scalar Buffer).Good B W := by
        refine ⟨hW.scalar _,hIdx,?_⟩
        change (W.array support)[W.scalar parityIndex]?.getD 0≤B
        rw [List.getElem?_eq_getElem hIdx,Option.getD_some]
        exact hW.cell _ _ (List.getElem_mem _)
      have hF : parityExpr.eval W=f i := by
        change (if (W.array support)[W.scalar parityIndex]?.getD 0=1 then 1 else 0)=_
        rw [hf.array,hI]
        change (if (M.array support)[i]?.getD 0=1 then 1 else 0)=_
        rw [hS]
      refine ⟨eq_good (.lookup support (.reg parityIndex)) (.constant 1) W B hLook (by change 1≤B; omega) (by omega),hF,?_⟩
      have h1 : f i≤1 := by unfold f; split <;> omega
      rw [hA]
      have hm := Nat.mod_lt (0+∑ j∈range i,f j) (by decide : 0<2)
      omega)
  refine ⟨N,setManyCost paritySetup+u,by unfold parityCost; omega,Run.seq hV hN,hNb,
    ⟨fun s h1 h2 h3 h4 => (hNF.scalar s h1 h2 h3).trans (hVF s h1 h2 h3 h4),hNF.array⟩,?_⟩
  rw [hNA,zero_add]
  change (∑ i∈range d,if (supportPairWord F.H F.U)[i]?.getD 0=1 then 1 else 0)%2=_
  rw [supportOneCount F.H F.U F.sub]

theorem BaseFrame.ofParity {M N : Registers Scalar Buffer} (hf : ParityFrame M N) : BaseFrame M N := by
  refine ⟨?_,fun a _ => congrFun hf.array a⟩
  intro s hs
  apply hf.scalar
  all_goals
    simp only [baseScalars,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
