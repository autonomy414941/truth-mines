module

public import TruthMines.OddTrace.Generic
public import TruthMines.OddTrace.Action
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# A generic field point detecting the transfer

The rational functions in the rotation and base coordinates are
independent. Passing to their algebraic closure supplies every branch
and preserves the two-dimensional basis of differentials.
-/

@[expose] public section


namespace TruthMines.OddTrace


noncomputable section

namespace Twist

open KaehlerDifferential Characters

abbrev L := FractionRing PlaneRing
abbrev K := AlgebraicClosure L

theorem etale : Algebra.FormallyEtale PlaneRing K := by
  have : Algebra.FormallyEtale PlaneRing L :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors PlaneRing)
  have : Algebra.FormallyEtale L K := Algebra.FormallyEtale.of_isSeparable L K
  exact Algebra.FormallyEtale.comp PlaneRing L K

theorem injective : Function.Injective (algebraMap PlaneRing K) := by
  rw [IsScalarTower.algebraMap_eq PlaneRing L K]
  exact (algebraMap L K).injective.comp (IsFractionRing.injective PlaneRing L)

theorem cover_exists (G : PlaneRing) :
    ∃ a : Cover (algebraMap PlaneRing K G), a.z = var K 0 := by
  let z : K := var K 0
  have hz : z ≠ 0 := by
    intro e
    exact MvPolynomial.X_ne_zero (0 : Fin 2) (injective (e.trans (map_zero _).symm))
  have hu : (z^5)^2 ≠ 1 := by
    intro e
    have h : ((MvPolynomial.X 0 : PlaneRing)^5)^2 = 1 := by
      apply injective
      rw [map_pow,map_pow,map_one]
      exact e
    have he := congrArg (MvPolynomial.constantCoeff : PlaneRing →+* ℚ) h
    norm_num at he
  let g := algebraMap PlaneRing K G
  have hv : (z^5)^2 + g*z^5 + 1 ≠ 0 := by
    intro e
    have h : (MvPolynomial.X 0 ^ 5)^2 + G*MvPolynomial.X 0^5 + 1 = (0 : PlaneRing) := by
      apply injective
      rw [map_add,map_add,map_one,map_mul,map_pow,map_pow,map_zero]
      exact e
    have he := congrArg (MvPolynomial.constantCoeff : PlaneRing →+* ℚ) h
    norm_num at he
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq ((z^5)^2 + g*z^5 + 1) two_pos
  have hn : w ≠ 0 := fun e => hv (by rw [← hw,e];norm_num)
  exact ⟨⟨z,w,hz,hu,hn,hw⟩,rfl⟩

theorem generic_form_ne {σ : K} (hs : σ^2 = 1) (G : PlaneRing) :
    ∃ x : Surface (algebraMap PlaneRing K G) σ, twoForm (var K 1) x ≠ 0 := by
  let _ := etale
  obtain ⟨a,ha⟩ := cover_exists G
  refine ⟨project hs a,?_⟩
  rw [projection_form]
  apply smul_ne_zero
  · have hz : a.z - σ ≠ 0 := by
      rw [sub_eq_add_neg]
      exact plus_ne a.unramified (by rw [neg_sq,hs])
    exact div_ne_zero (mul_ne_zero a.nz hz) a.nonzero
  · rw [ha]
    exact wedge_ne K

theorem nonzero_transfer (G : PlaneRing) :
    let g := algebraMap PlaneRing K G
    let hs : (1 : K)^2 = 1 := one_pow 2
    let ht : (-1 : K)^2 = 1 := by norm_num
    ∃ (ζ : K) (h : IsPrimitiveRoot ζ 5) (x : Surface g 1),
      twoForm (var K 1) x ≠ 0 ∧
      evaluation g (-1) (var K 1) (link h g hs ht 1 (pt x)) ≠ 0 ∧
      evaluation g (-1) (var K 1) (link h g hs ht 1 (pt x)) =
        beta ζ • twoForm (var K 1) x ∧ -(beta ζ ^ 2) = 3 + alpha ζ ∧
      (2*alpha ζ + 1)^2 = 5 := by
  intro g hs ht
  obtain ⟨ζ,h⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K 5
  obtain ⟨x,hx⟩ := generic_form_ne hs G
  refine ⟨ζ,h,x,hx,?_,?_,beta_sq h,real_quadratic h⟩
  · rw [opposite_form h hs ht (by simp)]
    exact smul_ne_zero (beta_ne h) hx
  · exact opposite_form h hs ht (by simp) _ _

end Twist

end

end TruthMines.OddTrace
