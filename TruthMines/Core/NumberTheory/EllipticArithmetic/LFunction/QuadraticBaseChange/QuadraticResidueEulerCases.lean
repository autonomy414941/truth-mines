module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.QuadraticBaseChange.QuadraticLocalEulerBridge

/-! # Actual residue-field splitting and inert Euler factors -/

@[expose] public noncomputable section
set_option autoImplicit false
namespace TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction

open NumberField
open WeierstrassCurve Polynomial
open TruthMines.Core.NumberTheory.EllipticArithmetic
open TruthMines.Core.NumberTheory.EllipticArithmetic.QuadraticTwist
open scoped Classical

section FiniteFields
variable {k l : Type} [Field k] [Fintype k] [Field l] [Finite l]
  [Algebra k l] [FiniteDimensional k l]

/-- In residue degree one, the good factor of the true base change is unchanged. -/
theorem goodFiniteFieldEuler_baseChange_degree_one (d : Module.finrank k l = 1)
    (W : WeierstrassCurve k) :
    goodFiniteFieldEuler (W.baseChange l) = goodFiniteFieldEuler W := by
  let e : k ≃ₐ[k] l := AlgEquiv.ofBijective (Algebra.ofId k l)
    (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp d)
  exact goodFiniteFieldEuler_map_equiv e.toRingEquiv W

/-- In the inert case, the existence and sign of the nontrivial conjugation
are consequences of the actual degree and nonsquare radicand, not inputs. -/
theorem goodFiniteFieldEuler_quadratic_of_root
    [IsGalois k l] (hchar : ringChar k ≠ 2)
    (d : Module.finrank k l = 2)
    (A B e : k) [(shortWeierstrassCurve A B).IsElliptic]
    (he : e ≠ 0) (heNS : ¬ IsSquare e)
    (s : l) (hs : s^2 = algebraMap k l e) :
    (goodFiniteFieldEuler ((shortWeierstrassCurve A B).baseChange l)).comp (X^2) =
      goodFiniteFieldEuler (shortWeierstrassCurve A B) *
      goodFiniteFieldEuler (shortWeierstrassCurve (e^2*A) (e^3*B)) := by
  letI : (shortWeierstrassCurve (e^2*A) (e^3*B)).IsElliptic :=
    short_twist_elliptic A B e he
  have hs0 : s ≠ 0 := by
    intro h
    apply he
    apply (FaithfulSMul.algebraMap_injective k l)
    simpa [h] using hs.symm
  have hcard : Nat.card (l ≃ₐ[k] l) = 2 := (IsGalois.card_aut_eq_finrank k l).trans d
  obtain ⟨g,hg,hu⟩ := (Nat.card_eq_two_iff' (1 : l ≃ₐ[k] l)).mp hcard
  have hgroot : (g s)^2 = s^2 := by rw [← map_pow,hs,g.commutes]
  have hgneg : g s = -s := by
    have h : (g s-s)*(g s+s)=0 := by linear_combination hgroot
    rcases mul_eq_zero.mp h with h | h
    · exfalso
      have hfix : ∀ τ : l ≃ₐ[k] l, τ s = s := by
        intro τ
        by_cases ht : τ=1
        · rw [ht]; rfl
        · rw [hu τ ht]
          exact sub_eq_zero.mp h
      obtain ⟨r,hr⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed s).mpr hfix
      apply heNS
      refine ⟨r,(FaithfulSMul.algebraMap_injective k l) ?_⟩
      rw [map_mul,← pow_two,hr,hs]
    · exact eq_neg_of_add_eq_zero_left h
  exact goodFiniteFieldEuler_quadratic hchar d g hg A B e he heNS s hs0 hgneg hs

end FiniteFields
end TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction
