module

public import TruthMines.Core.Complexity.SubexponentialSAT.LeafBaseFrames

/-! Load the current variable-length binary word into the padded
group assignment array, without disturbing any enclosing cursor. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open FiniteStackTM2.Structured BoundedLanguage.Expression

def groupEnumLen : Scalar := 61
def groupDigits : Buffer := 28

def groupEnumRoles : RadixMachine.Roles Scalar := offsetEmb 64 (by decide)

def copyRoles : PrefixCopy.Roles Scalar :=
  ⟨![80,81,82,one],by decide⟩

def prefixSetup : List (Scalar×Expr Scalar Buffer) :=
  [(copyRoles 0,.constant 0),(copyRoles 1,.reg groupEnumLen)]

def prefixCompute : Stmt Scalar Buffer :=
  .seq (setMany prefixSetup) (.primitive (PrefixCopy.loop copyRoles groupDigits assignment))

def prefixCost (m : ℕ) : ℕ := setManyCost prefixSetup+5*m+1

structure PrefixFrame (M N : Registers Scalar Buffer) : Prop where
  scalar : ∀ s,s≠copyRoles 0→s≠copyRoles 1→s≠copyRoles 2→N.scalar s=M.scalar s
  array : ∀ a,a≠assignment→N.array a=M.array a

theorem prefixCompute_run (d m B : ℕ) (M : Registers Scalar Buffer) (xs : List ℕ)
    (hM : BoundedLanguage.Bounded B M) (hLen : M.scalar groupEnumLen=m) (hOne : M.scalar one=1)
    (hXs : M.array groupDigits=xs) (hL : xs.length=m) (hD : m≤d) (hA : (M.array assignment).length=d)
    (hSrc : radixValid 2 xs) (hDest : ∀ z∈M.array assignment,z≤1) :
    ∃ N u,u≤prefixCost m ∧ Run B prefixCompute M N u ∧ BoundedLanguage.Bounded B N ∧ PrefixFrame M N ∧
      (N.array assignment).length=d ∧ (∀ z∈N.array assignment,z≤1) ∧
      ∀ j<xs.length,(N.array assignment)[j]?.getD 0=xs[j]?.getD 0 := by
  let V := (M.setScalar (copyRoles 0) 0).setScalar (copyRoles 1) m
  have hSetup : setManyGood B prefixSetup M := by
    change 0≤B ∧ (M.setScalar (copyRoles 0) 0).scalar groupEnumLen≤B ∧ True
    rw [Registers.scalar_set_ne _ (by decide : groupEnumLen≠copyRoles 0)]
    exact ⟨Nat.zero_le _,hM.scalar _,trivial⟩
  have hV : Run B (setMany prefixSetup) M V (setManyCost prefixSetup) := by
    simpa only [V,prefixSetup,setManyState,Expr.eval,Registers.scalar_set_ne _ (by decide : groupEnumLen≠copyRoles 0),hLen] using
      setMany_run prefixSetup M B hSetup
  have hVb := hV.bounded hM
  have hVF (s : Scalar) (h1 : s≠copyRoles 0) (h2 : s≠copyRoles 1) : V.scalar s=M.scalar s := by
    simp [V,Registers.scalar_set_ne _ h1,Registers.scalar_set_ne _ h2]
  have hVI : V.scalar (copyRoles 0)=0 := by simp [V,Registers.scalar_set_ne _ (by decide : copyRoles 0≠copyRoles 1)]
  have hVR : V.scalar (copyRoles 1)=xs.length := by simp [V,hL]
  have hVO : V.scalar (copyRoles 3)=1 := (hVF _ (by decide) (by decide)).trans hOne
  obtain ⟨N,u,hu,hN,hND⟩ := PrefixCopy.loop_exec copyRoles groupDigits assignment (by decide) B d xs
    (by rw [hL]; exact hD) V hVI hVR ⟨hVb,hXs,hA,fun x hx => by have := hSrc x hx; omega,hDest,by omega,hVO⟩
  have hs (s : Scalar) (h1 : s≠copyRoles 0) (h2 : s≠copyRoles 1) (h3 : s≠copyRoles 2) :
      ¬(PrefixCopy.loop copyRoles groupDigits assignment).writesScalar s := by
    simp [PrefixCopy.loop,BoundedLanguage.forRange,BoundedLanguage.Cmd.writesScalar,
      PrefixCopy.step_writesScalar copyRoles groupDigits assignment s h3.symm,h1.symm,h2.symm]
  have ha (a : Buffer) (hne : a≠assignment) :
      ¬(PrefixCopy.loop copyRoles groupDigits assignment).writesArray a := by
    simp [PrefixCopy.loop,BoundedLanguage.forRange,BoundedLanguage.Cmd.writesArray,
      PrefixCopy.step_writesArray copyRoles groupDigits assignment a hne.symm]
  refine ⟨N,setManyCost prefixSetup+u,by unfold prefixCost; rw [hL] at hu; omega,Run.seq hV (Run.primitive hN hND.bounded),
    hND.bounded,⟨fun s h1 h2 h3 => (hN.scalar_preserved s (hs s h1 h2 h3)).trans (hVF s h1 h2),
      fun a h' => hN.array_preserved a (ha a h')⟩,hND.length,hND.destBound,?_⟩
  exact fun j hj => hND.values j hj hj

theorem BaseFrame.ofPrefix {M N : Registers Scalar Buffer} (hf : PrefixFrame M N) : BaseFrame M N := by
  refine ⟨?_,?_⟩
  · intro s hs
    apply hf.scalar
    all_goals
      simp only [baseScalars,List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · intro a ha
    exact hf.array a (baseArray_ne (by decide : assignment∉baseArrays) a ha)

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
