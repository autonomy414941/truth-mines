module

public import TruthMines.Core.Complexity.ArithmeticCircuit.SignedDigitAddition.CircuitTarget
public import Mathlib.Data.Int.Interval
public import TruthMines.Core.Complexity.ArithmeticCircuit.Accumulation

/-!
# Actual first-stage circuits for a supplied position

Multiply pairs of input indicators. Exactly one of the products is 1
for the supplied digit pair. The same product wires feed the existing
weighted-combination circuits for both the interim digit and its
outgoing transfer. Coefficients describe only this fixed numerical
rule on the two supplied operands.
-/

@[expose] public section
set_option autoImplicit false
open scoped BigOperators
namespace TruthMines.Core.Complexity.DivisionFree.SignedDigitAddition
open TruthMines.Core.Probability.ProbabilisticPolynomials (bit)

variable {n : ℕ} {a b : ℤ}

abbrev Pairs (a b : ℤ) := Digit a b × Digit a b

/-- The number of independent supplied digit pairs in one input position. -/
noncomputable abbrev pairCount (a b : ℤ) : ℕ := Fintype.card (Pairs a b)

/-- One actual multiplication tests the two one-hot coordinates. -/
def productWire (i : Fin n) (p : Pairs a b) :
    MultiCircuit ℤ (Inputs n a b) Unit :=
  ⟨1,.snoc .nil .mul (.inl (i,false,p.1)) (.inl (i,true,p.2)),fun _ => .inr (.inr 0)⟩

/-- All pair tests, shared by both numerical coordinates. -/
noncomputable def products (i : Fin n) : MultiCircuit ℤ (Inputs n a b) (Pairs a b) :=
  (MultiCircuit.piConst (O:=Unit) (productWire i)).reindexOut (fun p => (p,()))

private theorem products_size (i : Fin n) : (products (a:=a) (b:=b) i).size=pairCount a b := by
  unfold products pairCount
  rw [MultiCircuit.size_reindexOut, MultiCircuit.size_piConst]
  simp [productWire]

private theorem products_eval (i : Fin n) (p : Pairs a b) (x y : Fin n → Digit a b) :
    MvPolynomial.eval (inputValues x y) ((products i).eval p) =
      if p=(x i,y i) then 1 else 0 := by
  rw [products,MultiCircuit.eval_reindexOut,MultiCircuit.eval_piConst]
  change MvPolynomial.eval (inputValues x y)
    (evalWire (.snoc .nil .mul (.inl (i,false,p.1)) (.inl (i,true,p.2)))
      (.inr (.inr (Fin.last 0))))=_
  rw [evalWire_last]
  simp only [GateOp.applyPoly,evalWire_inl,map_mul,MvPolynomial.eval_X,inputValues,Bool.false_eq_true,
    ite_false,ite_true,bit]
  have ep : p=(x i,y i) ↔ x i=p.1 ∧ y i=p.2 :=
    ⟨fun h => ⟨(congrArg Prod.fst h).symm,(congrArg Prod.snd h).symm⟩,
      fun h => Prod.ext h.1.symm h.2.symm⟩
  simp only [ep]
  by_cases ex : x i=p.1 <;> by_cases ey : y i=p.2 <;> simp [ex,ey]

/-- First-stage output indexed by false for interim and true for transfer. -/
def firstValue (r a b : ℤ) (side : Bool) (p : ℤ) : ℤ :=
  if side then canonical r a b p else p-r*canonical r a b p

/-- The selected integer value, fixed by the numerical addition rule. -/
def coefficient (r : ℤ) (side : Bool) (p : Pairs a b) : ℤ :=
  firstValue r a b side (p.1.val+p.2.val)

/-- One coordinate uses the existing weighted input combiner. -/
noncomputable def readCoordinate (r : ℤ) (side : Bool) : ArithmeticCircuit ℤ (Pairs a b) :=
  linearFormCircuit (coefficient r side)

private theorem readCoordinate_size (r : ℤ) (side : Bool) :
    (readCoordinate (a:=a) (b:=b) r side).size=2*pairCount a b := by
  simp [readCoordinate]

private theorem readCoordinate_eval (r : ℤ) (side : Bool) (p : Pairs a b) :
    MvPolynomial.eval (fun q => if q=p then (1:ℤ) else 0)
      (readCoordinate r side).eval = coefficient r side p := by
  unfold readCoordinate
  rw [eval_linearFormCircuit]
  simp [mul_ite]

/-- Both coordinates with the same supplied pair weights. -/
noncomputable def coordinates (r : ℤ) :
    MultiCircuit ℤ (Pairs a b) Bool :=
  ((readCoordinate r false).toMulti.pair (readCoordinate r true).toMulti).reindexOut
    (fun z => if z then .inr () else .inl ())

/-- The products are physically shared; the two coordinate sums read
the same product-gate indices in the existing splice. -/
noncomputable def lane (r : ℤ) (i : Fin n) : MultiCircuit ℤ (Inputs n a b) Bool :=
  (products i).splice (coordinates r)

theorem lane_size (r : ℤ) (i : Fin n) : (lane (a:=a) (b:=b) r i).size=5*pairCount a b := by
  simp [lane,coordinates,products_size,readCoordinate_size]
  omega

theorem lane_eval (r : ℤ) (i : Fin n) (z : Bool) (x y : Fin n → Digit a b) :
    MvPolynomial.eval (inputValues x y) ((lane r i).eval z) =
      firstValue r a b z ((x i).val+(y i).val) := by
  rw [lane,MultiCircuit.eval_splice]
  change MvPolynomial.eval₂Hom (RingHom.id ℤ) (inputValues x y)
    (MvPolynomial.bind₁ (products i).eval ((coordinates r).eval z))=_
  rw [MvPolynomial.eval₂Hom_bind₁]
  have h : (fun p => MvPolynomial.eval₂Hom (RingHom.id ℤ) (inputValues x y) ((products i).eval p)) =
      fun p => if p=(x i,y i) then (1:ℤ) else 0 := by
    funext p; exact products_eval i p x y
  rw [h]
  change MvPolynomial.eval _ ((coordinates r).eval z) = _
  cases z <;>
    simpa [coordinates,coefficient] using readCoordinate_eval r _ (x i,y i)

end TruthMines.Core.Complexity.DivisionFree.SignedDigitAddition
