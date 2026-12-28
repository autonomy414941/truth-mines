module

public import TruthMines.Core.Complexity.SubexponentialSAT.LeafGroupEnumeration
public import TruthMines.Core.Complexity.SubexponentialSAT.ExpressionRadixInit

/-! Initialize and evaluate one complete group sum. The actual length
of the binary enumeration is read from the previously computed group
count table, not the total number of variables. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open Finset Sparsification FiniteStackTM2.Structured BoundedLanguage.Expression ModularPolynomial GroupLabel
open scoped Polynomial Classical

def groupCountTable : Buffer := 29
def groupZero : Scalar := 62
def groupWork : List Buffer := groupSum::assignmentScratch

structure GroupSumInput {d k Q g b R : ℕ} {C : Context d k Q g b} (F : GroupSpec C R)
    (p J B : ℕ) (M : Registers Scalar Buffer) : Prop where
  base : BaseData C R p J B M
  counts : ArraySpec (bucketPrefix (fun _ : Fin (Q*d) => true) (groupCode C.hd C.vs) (Q*d)) (M.array groupCountTable)
  support' : M.array support=supportPairWord F.H F.U
  measure' : ArraySpec (MeasurementTable.value R F.y) (M.array measurements)
  assignmentLength : (M.array assignment).length=d
  assignmentBits : ∀ z∈M.array assignment,z≤1
  work : ∀ a∈groupWork,ReadyBuffer p J M a

def groupSumSetup (g t a : ℕ) : List (Scalar×Expr Scalar Buffer) :=
  [(group,.constant a),(groupEnumLen,.lookup groupCountTable (.constant (t*g+a))),(groupZero,.constant 0)]

def groupSumCompute (Q g R t E a : ℕ) : Stmt Scalar Buffer :=
  .seq (setMany (groupSumSetup g t a)) (.seq (constantFill groupSum groupZero)
    (.seq (RadixMachine.init groupEnumRoles groupDigits groupEnumLen groupEnumLen 2) (groupEnum Q g R t E)))

def groupSumCost (Q g R t E K FC d b m J a : ℕ) : ℕ :=
  setManyCost (groupSumSetup g t a)+constantCost groupZero J+
    RadixMachine.initCost (A:=Buffer) groupEnumRoles groupEnumLen groupEnumLen 2 m+
    groupEnumCost Q g R t E K FC d b m J

theorem groupSumCompute_run {d k Q g b R p J B : ℕ} [Fact p.Prime] {C : Context d k Q g b}
    (F : GroupSpec C R) (M : Registers Scalar Buffer) (h : GroupSumInput F p J B M) :
    let K := (clauseBase (2*d))^k*(2*d)
    let FC := (clauseBase (2*d))^k
    let E := (exceptionalModes (Fin g) Q R).card
    let m := groupSize C F.t F.a
    ∃ N u,u≤groupSumCost Q g R F.t.val E K FC d b m J F.a.val ∧
      Run B (groupSumCompute Q g R F.t.val E F.a.val) M N u ∧
      GroupRunning F p J B (groupContribution F p) N ∧ GroupEnumFrame M N := by
  dsimp only
  let K := (clauseBase (2*d))^k*(2*d)
  let FC := (clauseBase (2*d))^k
  let E := (exceptionalModes (Fin g) Q R).card
  let m := groupSize C F.t F.a
  let z := addressedGroup F.t F.a
  have hZ : z.val=F.t.val*g+F.a.val := rfl
  have hLen := h.base.bounded.length groupCountTable
  rw [h.counts.length] at hLen
  have hmB : m≤B := (groupSize_le C F.t F.a).trans (h.base.variables' ▸ h.base.bounded.scalar variableCount)
  let V := ((M.setScalar group F.a.val).setScalar groupEnumLen m).setScalar groupZero 0
  have hZG : (Expr.constant (F.t.val*g+F.a.val) : Expr Scalar Buffer).Good B M := by
    change F.t.val*g+F.a.val≤B
    rw [←hZ]
    exact z.isLt.le.trans hLen
  have hLookup : (Expr.lookup groupCountTable (.constant (F.t.val*g+F.a.val)) : Expr Scalar Buffer).eval M=m := by
    change (M.array groupCountTable)[F.t.val*g+F.a.val]?.getD 0=m
    rw [←hZ,h.counts.value]
    rfl
  have hVG : setManyGood B (groupSumSetup g F.t.val F.a.val) M := by
    change F.a.val≤B ∧ (Expr.lookup groupCountTable (.constant (F.t.val*g+F.a.val)) : Expr Scalar Buffer).Good B (M.setScalar group F.a.val) ∧ 0≤B ∧ True
    refine ⟨F.a.isLt.le.trans h.base.boundG,⟨hZG,?_,?_⟩,Nat.zero_le _,trivial⟩
    · change F.t.val*g+F.a.val<(M.array groupCountTable).length
      rw [←hZ,h.counts.length]
      exact z.isLt
    · change (Expr.lookup groupCountTable (.constant (F.t.val*g+F.a.val)) : Expr Scalar Buffer).eval M≤B
      rw [hLookup]; exact hmB
  have hV : Run B (setMany (groupSumSetup g F.t.val F.a.val)) M V (setManyCost (groupSumSetup g F.t.val F.a.val)) := by
    have hL' : ((M.setScalar group F.a.val).array groupCountTable)[F.t.val*g+F.a.val]?.getD 0=m := hLookup
    simpa only [V,groupSumSetup,setManyState,Expr.eval,hL'] using setMany_run (groupSumSetup g F.t.val F.a.val) M B hVG
  have hVb := hV.bounded h.base.bounded
  have hVB := h.base.reframe hVb ((baseSet F.a.val (by decide : group∉baseScalars)).trans
    ((baseSet m (by decide : groupEnumLen∉baseScalars)).trans (baseSet 0 (by decide : groupZero∉baseScalars))))
  have hVF (s : Scalar) (h1 : s≠group) (h2 : s≠groupEnumLen) (h3 : s≠groupZero) : V.scalar s=M.scalar s := by
    simp [V,Registers.scalar_set_ne _ h1,Registers.scalar_set_ne _ h2,Registers.scalar_set_ne _ h3]
  have hVGr : V.scalar group=F.a.val := by simp [V,Registers.scalar_set_ne _ (by decide : group≠groupEnumLen),
    Registers.scalar_set_ne _ (by decide : group≠groupZero)]
  have hVL : V.scalar groupEnumLen=m := by simp [V,Registers.scalar_set_ne _ (by decide : groupEnumLen≠groupZero)]
  have hVZ : V.scalar groupZero=(0 : ZMod p).val := by simp [V]
  obtain ⟨W,u,hu,hW,hWb,hWF,hWS⟩ := constantFill_run groupSum groupZero (0 : ZMod p) V hVb hVB.length hVB.one' hVZ
    (h.work groupSum (by decide)).length (by decide) (by decide)
  have hWB := hVB.reframe hWb (BaseFrame.ofConstant hWF (by decide))
  have hWL := (hWF.scalar groupEnumLen (by decide) (by decide)).trans hVL
  obtain ⟨X,v,hv,hX,hXR,hXF⟩ := RadixMachine.init_run groupEnumRoles groupDigits groupEnumLen groupEnumLen B 2 m m
    (by decide) (by have := h.base.boundMeasurement; omega) (by decide) (by decide) W hWb hWL hWL
  have hWGr := (hWF.scalar group (by decide) (by decide)).trans hVGr
  have hXGr := (hXF.1 group (by decide)).trans hWGr
  have hWArr (a : Buffer) (ha : a≠groupSum) : W.array a=M.array a := hWF.array a ha
  have hXArr (a : Buffer) (ha : a≠groupSum) (hd : a≠groupDigits) : X.array a=M.array a :=
    (hXF.2 a hd.symm).trans (hWArr a ha)
  have hStart : GroupRunning F p J B 0 X := by
    refine ⟨hWB.reframe hXR.data.bounded (base_enum_frame hXF),hXGr,?_,?_,?_,?_,?_,?_⟩
    · rw [hXArr _ (by decide) (by decide)]; exact h.support'
    · rw [hXArr _ (by decide) (by decide)]; exact h.measure'
    · rw [hXArr _ (by decide) (by decide)]; exact h.assignmentLength
    · simpa [hXArr assignment (by decide) (by decide)] using h.assignmentBits
    · rw [hXF.2 groupSum (by decide)]
      simpa using hWS
    · intro a ha
      have hne : a≠groupSum ∧ a≠groupDigits := by
        simp only [assignmentScratch,groupScratch,scratchBuffers,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at ha
        rcases ha with ((rfl|rfl|rfl)|(rfl|rfl))|rfl <;> decide
      exact (h.work a (List.mem_cons_of_mem _ ha)).reframe (hXArr a hne.1 hne.2)
  obtain ⟨N,t,ht,hN,hND,hNF⟩ := groupEnum_run F X hStart hXR
  refine ⟨N,setManyCost (groupSumSetup g F.t.val F.a.val)+(u+(v+t)),?_,
    Run.seq hV (Run.seq hW (Run.seq hX hN)),hND,?_⟩
  · unfold groupSumCost
    dsimp only [m] at hv
    omega
  · refine ⟨?_,?_⟩
    · intro s hs
      have h1 : s≠group := fun he => (show ¬82<group.val from by decide) (he ▸ hs)
      have h2 : s≠groupEnumLen := fun he => (show ¬82<groupEnumLen.val from by decide) (he ▸ hs)
      have h3 : s≠groupZero := fun he => (show ¬82<groupZero.val from by decide) (he ▸ hs)
      have h4 : s≠constIndex := fun he => (show ¬82<constIndex.val from by decide) (he ▸ hs)
      have h5 : s≠constRem := fun he => (show ¬82<constRem.val from by decide) (he ▸ hs)
      rw [hNF.scalar s hs,hXF.1 s (enum_scalar_ne hs),hWF.scalar s h4 h5,hVF s h1 h2 h3]
    · intro a ha hb
      have hn : a≠groupSum := fun he => hb (he.symm ▸ (by decide : groupSum∈assignmentWritten))
      rw [hNF.array a ha hb,hXArr a hn ha]

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
