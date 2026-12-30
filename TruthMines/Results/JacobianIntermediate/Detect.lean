module

public import TruthMines.Results.JacobianIntermediate.Lens

/-!
# Detection of an arbitrary factor by a chart over the base
-/

set_option autoImplicit false

@[expose] public section

open TruthMines.Core.Algebra.PlanarJacobian

namespace TruthMines.JacobianIntermediate

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive JacobianDoubleGap

noncomputable section

variable {K : Type*} [Field K]

variable {P Q H F G E Z W T U V : MvPolynomial (Fin 2) K}
variable {m n d k : ℕ} {A B : Polynomial K} {z c : K}

variable [CharZero K] [IsAlgClosed K]

/-- The choice of factor precedes the choice of chart. -/
theorem detect (h : IsPlanarKellerPair P Q) (hu : ¬IsUnit E) (he : E ∣ P-MvPolynomial.C c) :
    ∃ (L : Lens P Q) (i : ℤ), Sharp L.r L.s i (L.f E) ∧
      0 < (face L.r L.s i (L.f E)).natDegree := by
  let _ : Infinite K := Infinite.of_injective (fun i : ℕ => (i:K)) Nat.cast_injective
  have hp := fiber_degree h c
  have hn : E≠0 := ne_zero_of_dvd_ne_zero (fiber_ne h c) he
  have hd : 0 < E.totalDegree := by
    by_contra! h₀
    have eq := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h₀)
    have ha : E.coeff 0≠0 := fun hx => hn (eq.trans (by rw [hx,map_zero]))
    apply hu
    rw [eq]
    exact (isUnit_iff_ne_zero.mpr ha).map MvPolynomial.C
  obtain ⟨bp,fp⟩ := total_top hp rfl
  obtain ⟨be,fe⟩ := total_top hd rfl
  have ht : ∃ t : K, (face 1 1 (P-MvPolynomial.C c).totalDegree (ofPoly (P-MvPolynomial.C c)) *
      face 1 1 E.totalDegree (ofPoly E)).eval t ≠ 0 := by
    by_contra! hh
    exact mul_ne_zero fp fe (Polynomial.funext fun z => by rw [hh,Polynomial.eval_zero])
  obtain ⟨t,ht⟩ := ht
  rw [Polynomial.eval_mul] at ht
  obtain ⟨G,hg⟩ := he
  apply from_seen h t c
  exact component_seen hp (orient_top bp (left_ne_zero_of_mul ht)) (beginChart_reg t Q)
    (show beginChart t (P-MvPolynomial.C c)=beginChart t E*beginChart t G by rw [hg,map_mul])
    (beginChart_reg t G) (positive_not_unit (orient_top be (right_ne_zero_of_mul ht)) hd)
    (orient_pair (fiber_pair h c) (reg_iff.mpr (isPolynomialSupport_ofPoly _))
      (reg_iff.mpr (isPolynomialSupport_ofPoly _)) t)

theorem has_lens (h : IsPlanarKellerPair P Q) : Nonempty (Lens P Q) := by
  have hu : ¬ IsUnit (P-MvPolynomial.C 0) := fun h' =>
    (fiber_degree h 0).ne' (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp h').2
  obtain ⟨L,_⟩ := detect h hu (dvd_refl _)
  exact ⟨L⟩

end
end TruthMines.JacobianIntermediate
