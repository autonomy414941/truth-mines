module

public import TruthMines.Results.JacobianDegreeColumn.Total
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure


set_option autoImplicit false

@[expose] public section

open TruthMines.Core.Algebra.PlanarJacobian

namespace TruthMines.JacobianDegreeColumn

open MvPolynomial JacobianConjecture

/-- The gcd of the total degrees in ratio m : (3m−1), for even m ≥ 2, is at least 35.
There are no Newton support or coordinate hypotheses. -/
theorem exclude_even_column {K : Type*} [Field K] [CharZero K]
    {P Q : MvPolynomial (Fin 2) K} {m n g : ℕ} (hg : 0 < g) (hu : g ≤ 34)
    (hm : 2 ≤ m) (he : Even m) (hn : n + 1 = 3 * m)
    (hp : P.totalDegree = g * m) (hq : Q.totalDegree = g * n) :
    ¬ IsPlanarKellerPair P Q := by
  rintro ⟨c,hj⟩
  let f := algebraMap K (AlgebraicClosure K)
  have deg (U : MvPolynomial (Fin 2) K) : (map f U).totalDegree = U.totalDegree := by
    rw [totalDegree,totalDegree,support_map_of_injective U f.injective]
  apply exclude_closed (P := map f P) (Q := map f Q) hg hu hm he hn
    ((deg P).trans hp) ((deg Q).trans hq)
  refine ⟨Units.mk0 (f c) ((map_ne_zero_iff f f.injective).mpr c.ne_zero),?_⟩
  change jacobianBracket _ _ = C (f c)
  have ht := congrArg (map f) hj
  simpa only [jacobianBracket,pderiv_map,map_sub,map_mul,map_C] using ht

end TruthMines.JacobianDegreeColumn
