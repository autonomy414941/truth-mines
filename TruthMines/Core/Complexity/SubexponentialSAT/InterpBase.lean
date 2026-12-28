module

public import TruthMines.Core.Complexity.SubexponentialSAT.InterpLinear

/-! Interpolation state independent of the stopped leaf cursors.
The original Hasse table is read-only. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open FiniteStackTM2.Structured BoundedLanguage.Expression ModularPolynomial
open scoped Polynomial

structure InterpBase (p J B : ℕ) (M : Registers Scalar Buffer) : Prop where
  bounded : BoundedLanguage.Bounded B M
  prime : M.scalar modulus=p
  length : M.scalar polyLength=J
  one' : M.scalar one=1
  boundSquare : (p+1)^2≤B
  boundTwice : 2*p≤B

structure InterpFrame (M N : Registers Scalar Buffer) : Prop where
  prime : N.scalar modulus=M.scalar modulus
  length : N.scalar polyLength=M.scalar polyLength
  one' : N.scalar one=M.scalar one

theorem InterpBase.reframe {p J B : ℕ} {M N : Registers Scalar Buffer} (h : InterpBase p J B M)
    (hN : BoundedLanguage.Bounded B N) (hf : InterpFrame M N) : InterpBase p J B N :=
  ⟨hN,hf.prime.trans h.prime,hf.length.trans h.length,hf.one'.trans h.one',h.boundSquare,h.boundTwice⟩

theorem InterpFrame.ofProduct {B u : ℕ} {M N : Registers Scalar Buffer} {acc arg tmp : Buffer}
    (h : Run B (ProductUpdate.update productRoles acc arg tmp) M N u) (hf : ProductUpdate.Frame productRoles acc tmp M N) :
    InterpFrame M N := by
  refine ⟨?_,hf.scalar polyLength (by decide),?_⟩
  · apply h.scalar_preserved
    apply product_readonly <;> decide
  · apply h.scalar_preserved
    apply product_readonly <;> decide

theorem InterpFrame.ofFill {M N : Registers Scalar Buffer} {dst : Buffer}
    (hf : FillFrame constIndex constRem dst M N) : InterpFrame M N :=
  ⟨hf.scalar modulus (by decide) (by decide),hf.scalar polyLength (by decide) (by decide),hf.scalar one (by decide) (by decide)⟩

theorem InterpFrame.set {M : Registers Scalar Buffer} {s : Scalar} (v : ℕ)
    (hp : modulus≠s) (hl : polyLength≠s) (ho : one≠s) : InterpFrame M (M.setScalar s v) :=
  ⟨Registers.scalar_set_ne _ hp _,Registers.scalar_set_ne _ hl _,Registers.scalar_set_ne _ ho _⟩

theorem InterpFrame.trans {M N P : Registers Scalar Buffer} (h : InterpFrame M N) (h' : InterpFrame N P) : InterpFrame M P :=
  ⟨h'.prime.trans h.prime,h'.length.trans h.length,h'.one'.trans h.one'⟩

structure DivisorState (p J B : ℕ) [Fact p.Prime] (P : Polynomial (ZMod p)) (z : ZMod p)
    (M : Registers Scalar Buffer) : Prop where
  base : InterpBase p J B M
  acc : Coeffs J P (M.array interpDivisor)
  outside : M.scalar interpOutside=z.val
  scratch : ReadyBuffer p J M interpScratch
  linear : ReadyBuffer p J M interpLinear

theorem DivisorState.afterScalars {p J B : ℕ} [Fact p.Prime] {P : Polynomial (ZMod p)} {z : ZMod p}
    {M N : Registers Scalar Buffer} (h : DivisorState p J B P z M) (hN : BoundedLanguage.Bounded B N)
    (hf : InterpFrame M N) (ha : N.array=M.array) (hz : N.scalar interpOutside=M.scalar interpOutside) :
    DivisorState p J B P z N :=
  ⟨h.base.reframe hN hf,by simpa [ha] using h.acc,hz.trans h.outside,h.scratch.reframe (congrFun ha _),h.linear.reframe (congrFun ha _)⟩

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
