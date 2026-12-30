module

public import TruthMines.Results.JacobianElliptic.Multiplier

/-!
# The total weight excludes a linear fibration
-/

set_option autoImplicit false

@[expose] public section

open TruthMines.Core.Algebra.PlanarJacobian

namespace TruthMines.JacobianElliptic

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive
open JacobianDoubleGap (Sharp sharp_exact sharp_one)
open JacobianIntermediate

noncomputable section

variable {K : Type*} [Field K]

variable {P Q F G E H : MvPolynomial (Fin 2) K}
variable {a b x y t u v : Plane K}
variable {A B U V : Polynomial K} {c : K}

theorem total_estimate (hp : P≠0) :
    Estimate P (liftWeight totalWeight) ((P.totalDegree:ℤ)-2) := by
  apply Estimate.lift _ (fun c _ => by
    change ((MvPolynomial.C c : MvPolynomial (Fin 2) K).totalDegree:ℤ) = 0
    rw [MvPolynomial.totalDegree_C,Nat.cast_zero])
  intro F hf hn
  change ((jacobianBracket P F).totalDegree:ℤ) ≤ (F.totalDegree:ℤ)+_
  have h := (total_sharp hp).lim.bracket (total_sharp hf).lim
  rw [← ofPoly_jacobianBracket] at h
  by_contra! e
  exact (total_sharp hn).top (h.face_zero (by omega))

theorem Flow.nonlinear [CharZero K] [IsAlgClosed K]
    (f : Flow P (baseAt P A) (baseAt P B) x y t)
    (h : IsPlanarKellerPair P Q) (hm : MinimalPair A B)
    (hd : 4*(baseAt P A)^3+27*(baseAt P B)^2≠0) : 1<P.totalDegree := by
  obtain ⟨T,ht,rfl⟩ := f.polynomial h hm hd
  have hp : P≠0 := by simpa using fiber_ne h 0
  have ⟨ha,hb⟩ := f.coefficients (total_estimate hp)
  have hw : 0≤(liftWeight totalWeight).val (inc T) := by
    rw [lift_inc _ ht]
    exact Int.natCast_nonneg _
  have pos (U : Polynomial K) (hu : baseAt P U≠0) :
      0≤(liftWeight totalWeight).val (baseAt P U) := by
    change 0≤(liftWeight totalWeight).val (inc (Polynomial.aeval P U))
    change inc (Polynomial.aeval P U)≠0 at hu
    rw [lift_inc _ ((map_ne_zero_iff inc inc_inj).mp hu)]
    exact Int.natCast_nonneg _
  by_cases he : baseAt P A=0
  · have hn : baseAt P B≠0 := fun h' => hd (by rw [he,h'];ring)
    have := (pos B hn).trans (hb hn)
    omega
  have := (pos A he).trans (ha he)
  omega

end
end TruthMines.JacobianElliptic
