module

public import TruthMines.OddTrace.FormMaps
public import TruthMines.OddTrace.Ambient
public import TruthMines.OddTrace.Coordinate

/-!
# Nonvanishing on the generic graph

A nonconstant polynomial in the parameter avoids both exceptional
values at the generic point. We realize the two surfaces in the
same algebraic closure, with nonzero pullback of the rational
double-plane form.
-/

@[expose] public section


namespace TruthMines.OddTrace


noncomputable section

namespace Twist

namespace Relative

open Polynomial IntermediateField Branch Cover Transfer Graph

variable {k : Type*} [Field k] [CharZero k]

abbrev param (k : Type*) [Field k] := AdjoinSimple.gen k (xy k 1)

abbrev At (P : k[X]) (j : k) := Point P j (param k) (Ambient k)

variable {P : k[X]} {j l ζ : k}

omit [CharZero k] in
theorem parameter_regular (hp : P.natDegree ≠ 0) : (aeval (param k) P)^2 ≠ 4 := by
  have ht : Transcendental k (param k) := by
    rw [← transcendental_algebraMap_iff (algebraMap (Base k) (Ambient k)).injective]
    exact horizontal k
  have he := ht.aeval P hp (mem_nonZeroDivisors_iff_ne_zero.mpr
    (leadingCoeff_ne_zero.mpr (fun h => hp (by rw [h,natDegree_zero]))))
  intro h
  have hi : IsIntegral k (aeval (param k) P) :=
    IsIntegral.of_pow (by decide : 0 < 2) (by
      rw [h,← map_ofNat (algebraMap k (Base k)) 4]
      exact isIntegral_algebraMap)
  exact he hi.isAlgebraic

theorem generic_incidence (P : k[X]) (hj : j^2 = 1) (hl : l^2 = 1)
    (hζ : IsPrimitiveRoot ζ 5) :
    ∃ (a : At P j) (b : At P l), a.x = xy k 0 ∧
      Incident ((algebraMap k (Ambient k) ζ)^(2:ℤ)) a b := by
  have hζ' := hζ.map_of_injective (algebraMap k (Ambient k)).injective
  obtain ⟨a,ha⟩ := choose_point (aeval (param k) P) (algebraMap k (Base k) j) (vertical k)
  have hs : (algebraMap (Base k) (Ambient k) (algebraMap k (Base k) j))^2 = 1 :=
    mapped_square (mapped_square hj)
  have ht : (algebraMap (Base k) (Ambient k) (algebraMap k (Base k) l))^2 = 1 :=
    mapped_square (mapped_square hl)
  obtain ⟨z,rfl⟩ := project_surjective hs a
  exact ⟨project hs z,project ht (turn (fifth_power hζ' 2) z),ha,
    incident_turn hs ht (fifth_power hζ' 2) (distinct hζ' (by decide : ¬ (5:ℤ) ∣ 2*2)) z⟩

theorem volume_ne {F L : Type*} [Field F] [Field L] [Algebra F L]
    [CharZero F] [CharZero L] {v σ : F}
    (a : Surface (algebraMap F L v) (algebraMap F L σ)) (s : F)
    (h : wedge a.x (algebraMap F L s) ≠ 0) : volume a s ≠ 0 := by
  have hn : twoForm (algebraMap F L s) a ≠ 0 := smul_ne_zero (inv_ne_zero a.nz) h
  intro he
  apply hn
  exact (pull_volume a s).symm.trans ((congrArg
    (pullAlong (algebraMap (sheet F a) L)) he).trans (map_zero _))

theorem form_nonzero (a : At P j) (hx : a.x = xy k 0) :
    volume a (param k) ≠ 0 := by
  apply volume_ne a (param k)
  rw [hx]
  intro e
  exact relative_ne k ((congrArg (exterior k) e).trans (map_zero _))

end Relative

end Twist

end

end TruthMines.OddTrace
