module

public import TruthMines.Core.Complexity.ArithmeticCircuit.FieldExpression.Templates
public import TruthMines.Core.Complexity.ArithmeticCircuit.FieldExpression.Budget
public import TruthMines.Core.Complexity.ArithmeticCircuit.FieldExpression.Decomposition

/-!
# Four-entry stencil: exact work, literal folding and unequal input clocks

The expression presented to the verified gate compiler is precisely the same
polymorphic entry construction whose matrix identity was proved in `Projective`.
These finite, input-size-independent calculations inspect only the shape of
the contexts, never the value of a supplied atom.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Complexity.DivisionFree.Brent.FieldExpression

/-- How many non-hole atoms must be inspected to determine a sparse matrix:
zero, a single known elementary frame, or at least two. -/
inductive Shape
  | identity
  | elementary (o : PathOp)
  | general
  deriving DecidableEq

def Shape.representative : Shape → ℕ
  | .identity => 1 | .elementary _ => 2 | .general => 3

def Shape.tags : Shape → Matrix (Fin 2) (Fin 2) Kind
  | .identity => fun i j => if i=j then .one else .zero
  | .elementary o => elementaryMatrix .zero o (.general, .one)
  | .general => fun _ _ => .general

/-- Layout for the four early coefficients and the two late coordinates. -/
def six {α : Type*} (a b c d f g : α) : ℕ → α
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => f | _ => g

def entryExpr (o : PathOp) : Expr :=
  entryOver .add .mul o (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)

noncomputable def entryPoly (K : Type*) [CommRing K] (o : PathOp) : MvPolynomial ℕ K :=
  entryOver (·+·) (·*·) o (.X 0) (.X 1) (.X 2) (.X 3) (.X 4) (.X 5)

/-- Each possible local stencil is genuinely in the library's certified
addition/multiplication fragment on the six supplied wires. -/
theorem supported_entry (K : Type*) [CommRing K] (o : PathOp) :
    ∃ n, Expression K (entryExpr o) n (entryPoly K o) := by
  let a := Expression.atom (K := K) 0
  let b := Expression.atom (K := K) 1
  let c := Expression.atom (K := K) 2
  let d := Expression.atom (K := K) 3
  let f := Expression.atom (K := K) 4
  let g := Expression.atom (K := K) 5
  cases o with
  | plus => exact ⟨8, (((a.mul c).add (b.mul d)).mul g).add ((a.mul d).mul f)⟩
  | times => exact ⟨6, ((a.mul c).mul f).add ((b.mul d).mul g)⟩
  | holeDivSide => exact ⟨6, ((a.mul c).mul g).add ((b.mul d).mul f)⟩
  | sideDivHole => exact ⟨6, ((a.mul d).mul f).add ((b.mul c).mul g)⟩

theorem bind_entry {K V : Type*} [CommRing K] (o : PathOp) (v : ℕ → MvPolynomial V K) :
    MvPolynomial.bind₁ v (entryPoly K o) =
      entryOver (·+·) (·*·) o (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) := by
  cases o <;> simp [entryPoly, entryOver]

/-- Raw arrival times of the four context entries are bounded by `u`,
of the two sibling coordinates by `v`. -/
theorem deadline_entry (o : PathOp) (a b c d f g u v : ℕ)
    (ha : a ≤ u) (hb : b ≤ u) (hc : c ≤ u) (hd : d ≤ u) (hf : f ≤ v) (hg : g ≤ v) :
    deadline (six a b c d f g) (entryExpr o) ≤ max (u+4) (v+2) := by
  cases o <;> simp [deadline, entryExpr, entryOver, six] <;> omega

def entryCost (o : PathOp) (A I : Shape) (atom : Bool) (i j : Fin 2) :=
  (statistics (six (A.tags i 0) (A.tags i 1) (I.tags 0 j) (I.tags 1 j)
    .general (if atom then .one else .general)) (entryExpr o)).work

def fourCost (o : PathOp) (A I : Shape) (atom : Bool) :=
  entryCost o A I atom 0 0 + entryCost o A I atom 0 1 +
    entryCost o A I atom 1 0 + entryCost o A I atom 1 1

theorem entryCost_le_sum (o : PathOp) (A I : Shape) (atom : Bool) (i j : Fin 2) :
    entryCost o A I atom i j ≤ fourCost o A I atom := by
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
  have hj : j = 0 ∨ j = 1 := by fin_cases j <;> decide
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> unfold fourCost <;> omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 650000 in
/-- Kernel computation on six static matrix shapes and four binary positions.
Every term being counted is the standard stencil accepted by `realize_template`.
No computation over field inputs is used. -/
theorem fourCost_bound (o : PathOp) (A I : Shape) (atom : Bool) :
    fourCost o A I atom ≤ joiningWork A.representative I.representative := by
  cases A with
  | identity =>
    cases I with
    | identity => cases o <;> cases atom <;> decide
    | elementary i => cases o <;> cases atom <;> cases i <;> decide
    | general => cases o <;> cases atom <;> decide
  | elementary a =>
    cases I with
    | identity => cases o <;> cases atom <;> cases a <;> decide
    | elementary i => cases o <;> cases atom <;> cases a <;> cases i <;> decide
    | general => cases o <;> cases atom <;> cases a <;> decide
  | general =>
    cases I with
    | identity => cases o <;> cases atom <;> decide
    | elementary i => cases o <;> cases atom <;> cases i <;> decide
    | general => cases o <;> cases atom <;> decide

end TruthMines.Core.Complexity.DivisionFree.Brent.FieldExpression
