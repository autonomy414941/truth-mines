module

public import TruthMines.OddRadon.Parabolic

/-!
# Integral parabolic comparison at a nodal collision

A transverse loop class gives an isomorphism onto the parabolic
submodule of group cohomology, including with torsion coefficients.
-/

@[expose] public section

namespace TruthMines.OddRadon

noncomputable section

namespace Collision

open groupCohomology

variable (P : Type) [AddCommGroup P]

def parabolic : Submodule ℤ (H1 (coeff P)) where
  carrier := {x | ∃ f : Cycle P, Local f ∧ H1π (coeff P) f = x}
  zero_mem' := by
    refine ⟨0, ?_, map_zero _⟩
    exact (local_iff _).mpr (fun _ => rfl)
  add_mem' := by
    rintro a b ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    refine ⟨f+g, ?_, map_add _ _ _⟩
    rw [local_iff] at *
    intro i
    change (coord f (FreeGroup.of i)).2 + (coord g (FreeGroup.of i)).2 = 0
    rw [hf, hg, add_zero]
  smul_mem' := by
    rintro n a ⟨f, hf, rfl⟩
    refine ⟨n • f, ?_, ?_⟩
    · rw [local_iff] at *
      intro i
      change n • (coord f (FreeGroup.of i)).2 = 0
      rw [hf, smul_zero]
    · exact (H1π (coeff P)).hom.map_smul n f

theorem range_eq :
    LinearMap.range (column (P := P) false) = parabolic P := by
  ext x
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨upper false e, local_upper false e, rfl⟩
  · rintro ⟨f,h,rfl⟩
    exact ⟨jump f,(image_jump h).symm⟩

def inclusionClass : P →+ parabolic P where
  toFun e := ⟨column false e, ⟨upper false e, local_upper false e, rfl⟩⟩
  map_zero' := Subtype.ext (map_zero (column (P := P) false))
  map_add' x y := Subtype.ext (map_add (column false) x y)

def comparison : P ≃+ parabolic P :=
  AddEquiv.ofBijective (inclusionClass P) (by
    constructor
    · intro x y h
      exact column_injective false (congrArg Subtype.val h)
    · rintro ⟨x, f, hf, hx⟩
      exact ⟨jump f, Subtype.ext ((image_jump hf).symm.trans hx)⟩)

theorem comparison_apply (e : P) :
    (comparison P e).1 = H1π (coeff P) (upper false e) := rfl

theorem comparison_other (e : P) :
    (comparison P e).1 = -H1π (coeff P) (upper true e) := by
  change column false e = -column true e
  rw [opposite, neg_neg]

theorem parabolic_nonzero {e : P} (he : e ≠ 0) :
    H1π (coeff P) (upper false e) ≠ 0 := fun h =>
  he ((comparison P).injective <| Subtype.ext <| by
    rw [map_zero, comparison_apply]
    exact h)

end Collision

end

end TruthMines.OddRadon
