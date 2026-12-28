module

public import TruthMines.Core.Complexity.SubexponentialSAT.LeafMeasurementEnumeration

/-! Evaluate the complete grouped polynomial for one support pair,
including physical initialization of the measurement radix cursor
using its runtime copy count. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open Finset Sparsification FiniteStackTM2.Structured BoundedLanguage.Expression RegisterBinary ModularPolynomial GroupLabel
open scoped Polynomial Classical

def supportWork : List Buffer := measurementSum::measurementWork

structure SupportInput {d k Q g b R : ℕ} {C : Context d k Q g b} (F : SupportSpec C R)
    (p J B : ℕ) (M : Registers Scalar Buffer) : Prop where
  base : BaseData C R p J B M
  counts : ArraySpec (bucketPrefix (fun _ : Fin (Q*d) => true) (groupCode C.hd C.vs) (Q*d)) (M.array groupCountTable)
  support' : M.array support=supportPairWord F.H F.U
  assignmentLength : (M.array assignment).length=d
  assignmentBits : ∀ z∈M.array assignment,z≤1
  work : ∀ a∈supportWork,ReadyBuffer p J M a
  boundCopies : g*b≤B
  boundModes : (exceptionalModes (Fin g) Q R).card≤B
  boundWord : measureWordSize g Q b R≤B

def measurementLenExpr (g E : ℕ) : Expr Scalar Buffer :=
  .binary .mul (.binary .mul (.constant g) (.reg copies)) (.constant E)

def measurementEnumSetup (g E : ℕ) : List (Scalar×Expr Scalar Buffer) :=
  [(measurementEnumLen,measurementLenExpr g E),(measurementZero,.constant 0)]

def supportEvaluate (Q g R t E : ℕ) : Stmt Scalar Buffer :=
  .seq (setMany (measurementEnumSetup g E)) (.seq (constantFill measurementSum measurementZero)
    (.seq (RadixMachine.init measurementEnumRoles measurements measurementEnumLen measurementEnumLen (measureRadix g Q))
      (measurementEnum Q g R t E)))

noncomputable def supportEvaluateCost {d k Q g b R : ℕ} {C : Context d k Q g b} (F : SupportSpec C R) (J : ℕ) : ℕ :=
  setManyCost (measurementEnumSetup g (exceptionalModes (Fin g) Q R).card)+constantCost measurementZero J+
    RadixMachine.initCost (A:=Buffer) measurementEnumRoles measurementEnumLen measurementEnumLen (measureRadix g Q) (measureWordSize g Q b R)+
    measurementEnumCost F J

theorem supportEvaluate_run {d k Q g b R p J B : ℕ} [Fact p.Prime] {C : Context d k Q g b}
    (F : SupportSpec C R) (M : Registers Scalar Buffer) (h : SupportInput F p J B M) :
    ∃ N u,u≤supportEvaluateCost F J ∧ Run B (supportEvaluate Q g R F.t.val (exceptionalModes (Fin g) Q R).card) M N u ∧
      SupportRunning F p J B (ringGroupedSum (S:=ZMod p) (familyIncidences C.G) C.L R F.t F.H F.U) N ∧ MeasurementEnumFrame M N := by
  let E := (exceptionalModes (Fin g) Q R).card
  let m := measureWordSize g Q b R
  let q := measureRadix g Q
  let V := (M.setScalar measurementEnumLen m).setScalar measurementZero 0
  have hVal : (measurementLenExpr g E).eval M=m := by simp [measurementLenExpr,Expr.eval,Op.eval,h.base.copies',m,E,measureWordSize]
  have hGood : (measurementLenExpr g E).Good B M := by
    refine ⟨⟨h.base.boundG,h.base.bounded.scalar copies,?_⟩,h.boundModes,?_⟩
    · simpa [Expr.eval,Op.eval,h.base.copies'] using h.boundCopies
    · change (measurementLenExpr g E).eval M≤B
      rw [hVal]; exact h.boundWord
  have hSetup : setManyGood B (measurementEnumSetup g E) M := ⟨hGood,Nat.zero_le _,trivial⟩
  have hV : Run B (setMany (measurementEnumSetup g E)) M V (setManyCost (measurementEnumSetup g E)) := by
    simpa only [V,measurementEnumSetup,setManyState,hVal,Expr.eval] using setMany_run (measurementEnumSetup g E) M B hSetup
  have hVb := hV.bounded h.base.bounded
  have hVB := h.base.reframe hVb ((baseSet m (by decide : measurementEnumLen∉baseScalars)).trans (baseSet 0 (by decide : measurementZero∉baseScalars)))
  have hVL : V.scalar measurementEnumLen=m := by simp [V,Registers.scalar_set_ne _ (by decide : measurementEnumLen≠measurementZero)]
  have hVZ : V.scalar measurementZero=(0 : ZMod p).val := by simp [V]
  have hVF (s : Scalar) (h1 : s≠measurementEnumLen) (h2 : s≠measurementZero) : V.scalar s=M.scalar s := by
    simp [V,Registers.scalar_set_ne _ h1,Registers.scalar_set_ne _ h2]
  obtain ⟨W,u,hu,hW,hWb,hWF,hWS⟩ := constantFill_run measurementSum measurementZero (0 : ZMod p) V hVb hVB.length hVB.one' hVZ
    (h.work measurementSum (by decide)).length (by decide) (by decide)
  have hWB := hVB.reframe hWb (BaseFrame.ofConstant hWF (by decide))
  have hWL := (hWF.scalar measurementEnumLen (by decide) (by decide)).trans hVL
  have hq : 1<q := by
    have hD : 0<(g*g)^Q := by have := C.hg; positivity
    dsimp [q,measureRadix]; omega
  have hqB : q≤B := by have := h.base.boundMeasurement; dsimp [q,measureRadix]; omega
  obtain ⟨X,v,hv,hX,hXR,hXF⟩ := RadixMachine.init_run measurementEnumRoles measurements measurementEnumLen measurementEnumLen B q m m
    hq hqB (by decide) (by decide) W hWb hWL hWL
  have hXArr (a : Buffer) (ha : a≠measurementSum) (hb : a≠measurements) : X.array a=M.array a :=
    (hXF.2 a hb.symm).trans (hWF.array a ha)
  have hStart : SupportRunning F p J B 0 X := by
    refine ⟨hWB.reframe hXR.data.bounded (base_measurement_frame hXF),?_,?_,?_,?_,?_,?_⟩
    · simpa [hXArr groupCountTable (by decide) (by decide)] using h.counts
    · exact (hXArr support (by decide) (by decide)).trans h.support'
    · simpa [hXArr assignment (by decide) (by decide)] using h.assignmentLength
    · simpa [hXArr assignment (by decide) (by decide)] using h.assignmentBits
    · rw [hXF.2 measurementSum (by decide)]
      simpa using hWS
    · intro a ha
      have hn : a≠measurementSum ∧ a≠measurements := by
        simp only [measurementWork,groupWork,assignmentScratch,groupScratch,scratchBuffers,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at ha
        rcases ha with rfl|rfl|((rfl|rfl|rfl)|(rfl|rfl))|rfl <;> decide
      exact (h.work a (List.mem_cons_of_mem _ ha)).reframe (hXArr a hn.1 hn.2)
  obtain ⟨N,t,ht,hN,hND,hNF⟩ := measurementEnum_run F X hStart hXR
  refine ⟨N,setManyCost (measurementEnumSetup g E)+(u+(v+t)),?_,Run.seq hV (Run.seq hW (Run.seq hX hN)),hND,?_⟩
  · unfold supportEvaluateCost
    dsimp only [m,q] at hv
    dsimp only [E]
    omega
  · refine ⟨?_,?_⟩
    · intro s hs
      have h1 : s≠measurementEnumLen := fun he => (show ¬93<measurementEnumLen.val from by decide) (he ▸ hs)
      have h2 : s≠measurementZero := fun he => (show ¬93<measurementZero.val from by decide) (he ▸ hs)
      have h3 : s≠constIndex := fun he => (show ¬93<constIndex.val from by decide) (he ▸ hs)
      have h4 : s≠constRem := fun he => (show ¬93<constRem.val from by decide) (he ▸ hs)
      rw [hNF.scalar s hs,hXF.1 s (measurement_enum_ne hs),hWF.scalar s h3 h4,hVF s h1 h2]
    · intro a ha hb
      have h1 : a≠measurementSum := fun he => hb (he.symm ▸ (by decide : measurementSum∈measurementWritten))
      rw [hNF.array a ha hb,hXArr a h1 ha]

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
