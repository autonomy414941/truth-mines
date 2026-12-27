module

public import TruthMines.Core.Complexity.SubexponentialSAT.ResidueArithmetic
public import TruthMines.Core.Complexity.SubexponentialSAT.TriangularInterpolation

/-! Exact modular decision arithmetic with the infinite formal-series
expression eliminated in favor of a finite triangular division. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT

open scoped BigOperators Polynomial
open Finset Polynomial

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

/-- Direct evaluation of the finite triangular interpolation piece:
no Taylor shift of the resulting polynomial is needed. -/
noncomputable def finiteNodeValue (x : ι → K) (J : ℕ) (i : ι) (d : Fin J → K) : K :=
  let P := Polynomial.taylor (x i) (otherNodes x J i)
  let b := triangularSolve P.coeff (fun n => if h : n < J then d ⟨n,h⟩ else 0) J
  (∏ k ∈ univ.erase i, (-x k)^J) *
    ∑ j : Fin J, b.getD j.val 0 * (-x i)^j.val

theorem finiteNodeValue_eq (x : ι → K) (J : ℕ) (i : ι) (d : Fin J → K) :
    finiteNodeValue x J i d = (finiteNodePiece x J i d).eval 0 := by
  unfold finiteNodeValue finiteNodePiece
  rw [Polynomial.eval_mul, Polynomial.taylor_eval, zero_add]
  simp [otherNodes, jetPolynomial, Polynomial.eval_prod, Polynomial.eval_finsetSum]

/-- Finite arithmetic value of the Hasse interpolation at the origin. -/
noncomputable def finiteHasseValue (x : ι → K) (J : ℕ) (d : ι → Fin J → K) : K :=
  ∑ i, finiteNodeValue x J i (d i)

theorem finiteHasseValue_eq (x : ι → K) (hx : Function.Injective x)
    (J : ℕ) (hJ : 0 < J) (d : ι → Fin J → K) :
    finiteHasseValue x J d = (hasseInterpolate x J d).eval 0 := by
  unfold finiteHasseValue hasseInterpolate
  simp [Polynomial.eval_finsetSum, finiteNodeValue_eq, finiteNodePiece_eq x hx hJ]

variable {V E I α : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype α] [LinearOrder α]
variable {Q B : ℕ}
variable (F : ClauseIncidenceSystem V E I)
variable (L : IncidenceLayout F.variableOf F.clauseOf Q B α)

noncomputable def finiteResidueCount (p R J : ℕ) [Fact p.Prime] : ZMod p :=
  finiteHasseValue (modularNode p Q) J (fun t j =>
    ringSeparatedJet (S := ZMod p) F L R t j.val)

theorem finiteResidueCount_eq {p : ℕ} [Fact p.Prime] (hp : Q ≤ p) (R J : ℕ)
    (hJ : 0 < J) (hdeg : Fintype.card I * (2 * R) < Q * J) :
    finiteResidueCount F L p R J =
      (localScale (α := α) (Q := Q) R : ZMod p)^Fintype.card I *
        (countAssignments F : ZMod p) := by
  unfold finiteResidueCount
  rw [finiteHasseValue_eq _ (modularNode_injective hp) _ hJ]
  exact residueCount_eq F L hp R J hJ hdeg

end TruthMines.Core.Complexity.SubexponentialSAT

