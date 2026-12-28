module

public import TruthMines.Core.Complexity.SubexponentialSAT.LeafAssignmentWord

/-! Explicit frame composition for the actual leaf accumulators. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open FiniteStackTM2.Structured BoundedLanguage.Expression

theorem BaseFrame.trans {M N P : Registers Scalar Buffer} (h : BaseFrame M N) (h' : BaseFrame N P) : BaseFrame M P :=
  ⟨fun s hs => (h'.scalar s hs).trans (h.scalar s hs),fun a ha => (h'.array a ha).trans (h.array a ha)⟩

theorem baseArray_ne {a : Buffer} (h : a∉baseArrays) : ∀ z∈baseArrays,z≠a := by
  intro z hz he
  subst z
  exact h hz

theorem BaseFrame.ofConstant {M N : Registers Scalar Buffer} {dst : Buffer}
    (hf : FillFrame constIndex constRem dst M N) (hd : dst∉baseArrays) : BaseFrame M N := by
  refine ⟨?_,fun a ha => hf.array a (baseArray_ne hd a ha)⟩
  intro s hs
  apply hf.scalar
  all_goals
    simp only [baseScalars,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem BaseFrame.ofSum {M N : Registers Scalar Buffer} {acc tmp : Buffer}
    (hf : SumUpdateFrame acc tmp M N) (ha : acc∉baseArrays) (ht : tmp∉baseArrays) : BaseFrame M N := by
  refine ⟨?_,fun a h => hf.array a (baseArray_ne ha a h) (baseArray_ne ht a h)⟩
  intro s hs
  apply hf.scalar
  all_goals
    simp only [baseScalars,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem BaseFrame.ofFlags {M N : Registers Scalar Buffer} (hf : FlagFrame M N) : BaseFrame M N := by
  refine ⟨?_,fun a _ => congrFun hf.array a⟩
  intro s hs
  apply hf.scalar
  simp only [baseScalars,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem BaseFrame.ofGroup {d k Q g b R p J B : ℕ} {C : Context d k Q g b} {G : GroupContext C R}
    {M N : Registers Scalar Buffer} (hf : GroupLoopFrame M N) (hM : InputData C G p J B M)
    (hN : InputData C G p J B N) : BaseFrame M N := by
  refine ⟨?_,?_⟩
  · intro s hs
    simp only [baseScalars,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact hN.variables'.trans hM.variables'.symm
    · exact hN.literals.trans hM.literals.symm
    · exact hN.factors.trans hM.factors.symm
    · exact hN.span.trans hM.span.symm
    · exact hN.copies'.trans hM.copies'.symm
    · exact hN.prime.trans hM.prime.symm
    · exact hN.length.trans hM.length.symm
    · exact hN.one'.trans hM.one'.symm
    · exact hN.scale'.trans hM.scale'.symm
  · intro a ha
    apply hf.array
    all_goals
      simp only [baseArrays,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem baseSet {M : Registers Scalar Buffer} {s : Scalar} (v : ℕ) (hs : s∉baseScalars) :
    BaseFrame M (M.setScalar s v) := by
  refine ⟨?_,fun _ _ => rfl⟩
  intro a ha
  have hn : a≠s := by intro he; subst a; exact hs ha
  exact Registers.scalar_set_ne _ hn _

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
