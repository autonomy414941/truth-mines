module

public import TruthMines.Core.Complexity.SubexponentialSAT.RegisterDense

/-! Frame laws for the actual dense-name pass, allowing the
parser's polarity and clause-number arrays to remain untouched. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.RegisterDense

open FiniteStackTM2.Structured

variable {S A : Type} [DecidableEq S] [DecidableEq A]

omit [DecidableEq S] [DecidableEq A] in
theorem denseLoop_writesScalar (r : Roles S) (c : CompareRoles S) (a : Arrays A)
    (h : DisjointRoles r c) (x : S) (hr : ∀ i : Fin 11,r i≠x) (hc : ∀ i,c i≠x) :
    ¬(denseLoop r c a h).writesScalar x := by
  have hs := RegisterSlice.compareSpans_not_writesScalar c (a 0) (a 0) (r 7) (r 9) (r 8) (r 10) x
    (h.symm_at 7) (h.symm_at 9) (h.symm_at 8) (h.symm_at 10) hc
  simp [denseLoop,denseStep,prepareSearch,searchLoop,searchStep,commitLabel,compareNames,RegCmd.writesScalar,hs,
    hr 0,hr 1,hr 2,hr 3,hr 4,hr 5,hr 6,hr 7,hr 8,hr 9,hr 10]

omit [DecidableEq S] [DecidableEq A] in
theorem denseLoop_writesArray (r : Roles S) (c : CompareRoles S) (a : Arrays A)
    (h : DisjointRoles r c) (x : A) (ha : a 3≠x) : ¬(denseLoop r c a h).writesArray x := by
  have hs := RegisterSlice.compareSpans_not_writesArray c (a 0) (a 0) (r 7) (r 9) (r 8) (r 10)
    (h.symm_at 7) (h.symm_at 9) (h.symm_at 8) (h.symm_at 10) x
  simp [denseLoop,denseStep,prepareSearch,searchLoop,searchStep,commitLabel,compareNames,RegCmd.writesArray,hs,ha]

end TruthMines.Core.Complexity.SubexponentialSAT.RegisterDense
