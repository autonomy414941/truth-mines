module

public import TruthMines.Results.JacobianConsecutive.Input
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure


/-!
# Small prime divisors for consecutive reduced degrees of plane Keller pairs
-/

set_option autoImplicit false

@[expose] public section

open TruthMines.Core.Algebra.PlanarJacobian

namespace TruthMines.JacobianConsecutive

open MvPolynomial JacobianConjecture

variable {K : Type*} [Field K] [CharZero K] {P Q : MvPolynomial (Fin 2) K}

/-- In the consecutive case with the smaller multiplier larger than the gap,
that multiplier must have a prime divisor at most half the gap. -/
theorem exclude_consecutive {g m : ℕ} (hg : 0 < g) (hlt : g < m)
    (hp : P.totalDegree = g*m) (hq : Q.totalDegree = g*(m+1))
    (h : IsPlanarKellerPair P Q) :
    ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ 2*p ≤ g := by
  let f := algebraMap K (AlgebraicClosure K)
  have deg (F : MvPolynomial (Fin 2) K) : (map f F).totalDegree = F.totalDegree := by
    rw [totalDegree,totalDegree,support_map_of_injective F f.injective]
  apply over_closed hg hlt ((deg P).trans hp) ((deg Q).trans hq)
  obtain ⟨c,hj⟩ := h
  refine ⟨Units.mk0 (f c) ((map_ne_zero_iff f f.injective).mpr c.ne_zero),?_⟩
  change jacobianBracket _ _ = C (f c)
  have ht := congrArg (map f) hj
  simpa only [jacobianBracket,pderiv_map,map_sub,map_mul,map_C] using ht

end TruthMines.JacobianConsecutive
