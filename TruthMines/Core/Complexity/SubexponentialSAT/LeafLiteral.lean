module

public import TruthMines.Core.Complexity.SubexponentialSAT.LeafInput

/-! Run the completely compiled literal-polynomial evaluator at an
occupied physical slot of the current clause. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open Finset Sparsification FiniteStackTM2.Structured BoundedLanguage.Expression RegisterBinary LabelExpression ModularPolynomial
open scoped Polynomial Classical

theorem literal_preserves_sources {M N : Registers Scalar Buffer}
    (h : LiteralPolynomialMachine.Frame literalRoles M N) : StaticFrame M N := by
  refine ⟨?_,?_⟩
  · intro s hs
    apply h.scalar
    simp only [sourceScalars,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · intro a ha
    have h1 : a≠shifted := shift_arrays a ha
    have h2 : a≠literal := by
      simp only [sourceArrays,ShiftPolynomialMachine.Roles.readArrays,LocalFormMachine.staticArrays,
        shiftRoles,shiftCoeffRoles,localRoles,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)|(rfl|rfl|rfl|rfl|rfl|rfl) <;> decide
    exact h.array a h1 h2

theorem literal_run {d k Q g b R p J B : ℕ} [Fact p.Prime] (C : Context d k Q g b) (G : GroupContext C R)
    (M : Registers Scalar Buffer) (h : InputData C G p J B M)
    (w : Fin ((clauseBase (2*d))^k*(2*d))) (ha : rectActive (k:=k) C.G w=true)
    (hSlot : M.scalar slot=w.val)
    (hShiftLen : (M.array shifted).length=J) (hShiftRes : ∀ x∈M.array shifted,x<p)
    (hDstLen : (M.array literal).length=J) :
    ∃ N u,u≤setManyCost (TargetLoad.setup localRoles slot G.t.val)+
      setManyCost (LiteralPolynomialMachine.shiftSetup literalRoles)+
      (ShiftCoefficientMachine.coeffCost shiftCoeffRoles ((g*g)^Q) (exceptionalModes (Fin g) Q R).card g R G.t.val
        ((clauseBase (2*d))^k*(2*d))+12)*J+1+setManyCost (LiteralPolynomialMachine.affineSetup literalRoles)+
      ((Affine.expr affineRoles shifted).slots+11)*J+1 ∧
      Run B (LiteralPolynomialMachine.compute literalRoles ((g*g)^Q) (exceptionalModes (Fin g) Q R).card g R G.t.val) M N u ∧
      InputData C G p J B N ∧ LiteralPolynomialMachine.Frame literalRoles M N ∧
      Coeffs J (G.shift p (rectIncidence C.hd C.G C.hw w ha)) (N.array shifted) ∧
      Coeffs J (Affine.polynomial ((familyIncidences C.G).positive (rectIncidence C.hd C.G C.hw w ha))
        ((localScale (α:=Fin g) (Q:=Q) R : ℕ) : ZMod p) (G.shift p (rectIncidence C.hd C.G C.hw w ha))) (N.array literal) := by
  let i := rectIncidence C.hd C.G C.hw w ha
  let w0 := (incidenceSlot (k:=k) C.hd C.G C.hw C.ref).val
  have hi : (incidenceSlot (k:=k) C.hd C.G C.hw i).val=w := rectIncidence_slot C.hd C.G C.hw w ha
  have hDat := LiteralPolynomialMachine.retarget C.hd C.hg literalRoles C.G C.hw C.vs C.es C.counts G.t G.a G.x G.suffix
    C.ref i R M M B w0 h.reference h.bounded h.boundD (h.copies' ▸ h.bounded.scalar _) h.boundG
    literal_inputs target_controls (by decide) (fun _ _ => rfl) (fun _ _ => rfl)
  have hAddr : LabelExpression.Data C.hd (TargetLoad.targetAddress localRoles slot) varColors factorColors
      C.vs C.es M B (incidenceSlot (k:=k) C.hd C.G C.hw i).val :=
    ⟨h.bounded,h.reference.addresses.vTable,h.reference.addresses.eTable,hSlot.trans (congrArg Fin.val hi).symm,
      h.literals,h.variables',h.factors⟩
  obtain ⟨N,u,hu,hN,hNb,hF,hShift,hLit⟩ := LiteralPolynomialMachine.compute_run C.hd C.hg literalRoles C.G C.hw C.vs C.es C.counts
    G.t G.a G.x G.suffix i R J M B w0 hDat hAddr shift_controls shift_static shift_degreeRem shift_arrays target_controls
    literal_fixed affine_controls h.span h.copies' h.one' h.length h.one' h.prime h.scale'
    G.H G.U G.sub G.y h.support' h.taylorMagnitudes' h.taylorSigns' h.exceptionMagnitudes' h.exceptionSigns' h.measurements'
    h.boundQ h.boundP (by have := h.boundSquare; nlinarith) h.boundD h.boundG h.boundTable h.boundR
    hShiftLen hShiftRes hDstLen (by decide)
  exact ⟨N,u,hu,hN,h.reframe hNb (literal_preserves_sources hF),hF,hShift,hLit⟩

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
