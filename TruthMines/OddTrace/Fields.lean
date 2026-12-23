module

public import TruthMines.OddTrace.Point
public import TruthMines.OddTrace.Dominance
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Constant field, parameter line and generic abscissa

Work over the algebraic closure of the rationals inside the field
used for differential forms. The field of the parameter line
contains all the rotations and the two coordinates stay independent
after extending constants.
-/

@[expose] public section


namespace TruthMines.OddTrace


noncomputable section

namespace Twist

namespace Branch

open IntermediateField

abbrev Constants := algebraicClosure ℚ K

abbrev Line := Constants⟮var K 1⟯

theorem coordinates : AlgebraicIndependent Constants (var K) := by
  have h : AlgebraicIndependent ℚ (var K) := by
    rw [algebraicIndependent_iff_injective_aeval]
    have he : MvPolynomial.aeval (R := ℚ) (var K) =
        IsScalarTower.toAlgHom ℚ PlaneRing K := by
      ext i
      rw [MvPolynomial.aeval_X]
      rfl
    rw [he]
    exact injective
  exact h.algebraicClosure

theorem horizontal : Transcendental Constants (var K 1) :=
  coordinates.transcendental 1

theorem vertical : Transcendental Line (var K 0) := by
  rw [Line,IntermediateField.transcendental_adjoin_iff]
  have h := coordinates.transcendental_adjoin
    (i := (0 : Fin 2)) (s := {(1 : Fin 2)}) (by decide)
  rwa [Set.image_singleton] at h

theorem generic_root : ∃ ζ : Constants, IsPrimitiveRoot ζ 5 := by
  obtain ⟨z,h⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K 5
  have ha : IsIntegral ℚ z := IsIntegral.of_pow (by decide : 0 < 5)
    (by rw [h.pow_eq_one]; exact isIntegral_one)
  let t : Constants := ⟨z,ha⟩
  refine ⟨t,?_⟩
  have he : IsPrimitiveRoot (algebraMap Constants K t) 5 := h
  constructor
  · apply (algebraMap Constants K).injective
    rw [map_pow,map_one]
    exact he.pow_eq_one
  · intro i hi
    apply he.dvd_of_pow_eq_one
    rw [← map_pow,hi,map_one]

variable {k L : Type*} [Field k] [Field L] [Algebra k L] [CharZero k]
  [CharZero L] [IsAlgClosed L] {x : L}

omit [CharZero k] [CharZero L] [IsAlgClosed L] in
theorem avoid (hx : Transcendental k x) (a : k) : x ≠ algebraMap k L a := by
  intro e
  rw [e] at hx
  exact hx (isAlgebraic_algebraMap a)

omit [CharZero L] [IsAlgClosed L] in
theorem regular (hx : Transcendental k x) : dickson x ^ 2 ≠ 4 := by
  have hd := (transcendental_dickson x).mpr hx
  intro he
  have hi : IsIntegral k (dickson x) :=
    IsIntegral.of_pow (by decide : 0 < 2) (by
      rw [he,← map_ofNat (algebraMap k L) 4]
      exact isIntegral_algebraMap)
  exact hd hi.isAlgebraic

omit [CharZero L] in
theorem choose_point (g σ : k) (hx : Transcendental k x) :
    ∃ a : Surface (algebraMap k L g) (algebraMap k L σ), a.x = x := by
  have ha : x + 2*algebraMap k L σ ≠ 0 := by
    intro e
    apply avoid hx (-(2*σ))
    rw [map_neg,map_mul,map_ofNat]
    exact eq_neg_of_add_eq_zero_left e
  have hb : dickson x + algebraMap k L g ≠ 0 := by
    intro e
    apply avoid ((transcendental_dickson x).mpr hx) (-g)
    rw [map_neg]
    exact eq_neg_of_add_eq_zero_left e
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq
    ((x+2*algebraMap k L σ)*(dickson x + algebraMap k L g)) (by decide : 0 < 2)
  have hn : y ≠ 0 := by
    intro he
    apply mul_ne_zero ha hb
    rw [← hy,he]
    norm_num
  exact ⟨⟨x,y,regular hx,hn,hy⟩,rfl⟩

end Branch

end Twist

end

end TruthMines.OddTrace
