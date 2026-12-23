import CasselsArchBrauerCanonicalEvaluationScratch

set_option autoImplicit false
noncomputable section

namespace CasselsArchBrauerInvariantComparisonScratch

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Place.Infinity
open CasselsArchRelativeBrauerInvariantScratch CasselsArchBrauerCanonicalEvaluationScratch
open CasselsRelativeLocalCharacterScratch CasselsRationalCircleTorsionScratch

section Range

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable [Algebra K L] [IsGalois K L]
variable {v : NumberField.InfinitePlace K} {w : NumberField.InfinitePlace L}
variable (h : (Place.inf w).comap (algebraMap K L) = Place.inf v)
local notation "F" => Place.Completion (Place.inf v)
local notation "E" => Place.Completion (Place.inf w)

theorem archRelativeInvariant_value
    (x : letI := Place.mapAlgebra (algebraMap K L) h; Multiplicative (relativeH2 F E)) :
    archRelativeInvariant h x = 1 ∨
      archRelativeInvariant h x = Multiplicative.ofAdd (rationalClass (1/2 : ℚ)) := by
  let := Place.mapAlgebra (algebraMap K L) h
  let := Place.mapAlgebra_finite (algebraMap K L) h
  let := Place.mapAlgebra_isGalois h
  let := archCompletion_isCyclic h
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := Gal(E/F))
  obtain ⟨a,rfl⟩ := relativeClassMul_surjective F E g hg x
  rw [archRelativeInvariant_on_scalar]
  by_cases hw : w.IsComplex
  · by_cases ha : sign v a = 1
    · left
      simp only [archValueOnScalar,if_pos hw,MonoidHom.comp_apply,ha,map_one]
    · right
      rw [archValueOnScalar,if_pos hw,MonoidHom.comp_apply]
      change (if sign v a = 1 then 1 else Multiplicative.ofAdd (rationalClass (1/2 : ℚ))) = _
      rw [if_neg ha]
  · left
    change archValueOnScalar v w a = 1
    simp [archValueOnScalar,hw]

end Range

section Compare

variable {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable [Field M] [NumberField M] [Algebra K L] [IsGalois K L] [Algebra K M] [IsGalois K M]
variable {v : NumberField.InfinitePlace K} {w : NumberField.InfinitePlace L}
variable {u : NumberField.InfinitePlace M}
variable (h : (Place.inf w).comap (algebraMap K L) = Place.inf v)
variable (k : (Place.inf u).comap (algebraMap K M) = Place.inf v)

private abbrev B := Place.Completion (Place.inf v)
private abbrev E₁ := Place.Completion (Place.inf w)
private abbrev E₂ := Place.Completion (Place.inf u)

/-- At infinity, agreement on vanishing suffices to agree on the
normalized invariant, since the only possible nonzero value is 1/2.
In particular injective inflations preserve the invariant. -/
theorem archRelativeInvariant_eq_of_same_vanishing
    (x : letI := Place.mapAlgebra (algebraMap K L) h; Multiplicative (relativeH2 (B (v := v)) (E₁ (w := w))))
    (y : letI := Place.mapAlgebra (algebraMap K M) k; Multiplicative (relativeH2 (B (v := v)) (E₂ (u := u))))
    (he : x = 1 ↔ y = 1) :
    archRelativeInvariant h x = archRelativeInvariant k y := by
  by_cases hx : x = 1
  · rw [hx,he.mp hx,map_one,map_one]
  have hy : y ≠ 1 := fun z => hx (he.mpr z)
  have hnx : archRelativeInvariant h x ≠ 1 := fun H =>
    hx (archRelativeInvariant_injective h (H.trans (map_one _).symm))
  have hny : archRelativeInvariant k y ≠ 1 := fun H =>
    hy (archRelativeInvariant_injective k (H.trans (map_one _).symm))
  exact ((archRelativeInvariant_value h x).resolve_left hnx).trans
    ((archRelativeInvariant_value k y).resolve_left hny).symm

end Compare

#print axioms archRelativeInvariant_eq_of_same_vanishing

end CasselsArchBrauerInvariantComparisonScratch
