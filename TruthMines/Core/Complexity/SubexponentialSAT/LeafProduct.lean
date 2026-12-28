module

public import TruthMines.Core.Complexity.SubexponentialSAT.LeafLiteral

/-! Fixed-register multiplication updates and their read-only
frame. The unit and modulus registers are inputs, not scratch. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open FiniteStackTM2.Structured BoundedLanguage.Expression ModularPolynomial

theorem product_readonly (acc fac tmp : Buffer) (s : Scalar)
    (h0 : mulRoles 0≠s) (h1 : mulRoles 1≠s) (h2 : mulRoles 2≠s)
    (h5 : mulRoles 5≠s) (h6 : mulRoles 6≠s) (h7 : mulRoles 7≠s)
    (h8 : mulRoles 8≠s) (h9 : mulRoles 9≠s) (h10 : mulRoles 10≠s) (h11 : mulRoles 11≠s) :
    ¬(ProductUpdate.update productRoles acc fac tmp).writesScalar s := by
  have hM := Convolution.mulStep_writesScalar mulRoles acc fac tmp s h1 h2 h5 h6 h7 h8 h9 h10
  have hL : ¬(Convolution.mulLoop mulRoles acc fac tmp).writesScalar s := by
    simp [Convolution.mulLoop,BoundedLanguage.forRange,BoundedLanguage.Cmd.writesScalar,hM,h0,h11]
  simp [ProductUpdate.update,ProductUpdate.setup,productRoles,Stmt.writesScalar,setMany,
    copyLoop,fillRange,BoundedLanguage.Expression.forRange,rangeBody,fillBody,h0,h11,hL]

theorem product_preserves_source {B t : ℕ} {M N : Registers Scalar Buffer}
    {acc fac tmp : Buffer} (h : Run B (ProductUpdate.update productRoles acc fac tmp) M N t)
    (hacc : ∀ a∈sourceArrays,a≠acc) (htmp : ∀ a∈sourceArrays,a≠tmp)
    (hf : ProductUpdate.Frame productRoles acc tmp M N) : StaticFrame M N := by
  refine ⟨?_,fun a ha => hf.array a (hacc a ha) (htmp a ha)⟩
  intro s hs
  apply h.scalar_preserved s
  apply product_readonly <;>
    (simp only [sourceScalars,List.mem_cons,List.not_mem_nil,or_false] at hs
     rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)

theorem sourceArray_ne {z : Buffer} (hz : 15<z.val) : ∀ a∈sourceArrays,a≠z := by
  intro a ha
  simp only [sourceArrays,ShiftPolynomialMachine.Roles.readArrays,LocalFormMachine.staticArrays,
    shiftRoles,shiftCoeffRoles,localRoles,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at ha
  have h : a.val≤15 := by
    rcases ha with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)|(rfl|rfl|rfl|rfl|rfl|rfl) <;> decide
  intro he
  rw [he] at h
  omega

theorem reference_bitmap {d k Q g b R p J B : ℕ} {C : Context d k Q g b} {G : GroupContext C R}
    {M : Registers Scalar Buffer} (h : InputData C G p J B M) :
    ArraySpec (fun j => (rectActive (k:=k) C.G j).toNat) (M.array bitmap) := by
  simpa [LiteralPolynomialMachine.referenceState,LiteralPolynomialMachine.prepared,literalRoles,
    shiftRoles,shiftCoeffRoles,localRoles] using h.reference.active

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
