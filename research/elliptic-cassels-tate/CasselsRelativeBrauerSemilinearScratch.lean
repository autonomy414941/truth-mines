import CasselsRelativeH2FieldTransportScratch
import TruthMines.Core.NumberTheory.Arith.Local.Place

set_option autoImplicit false
noncomputable section

namespace CasselsRelativeBrauerSemilinearScratch

open CategoryTheory Rep groupCohomology
open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Arith TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Core.NumberTheory.Transcendence
open CasselsRelativeLocalCharacterScratch

section Semilinear

variable {K L K' L' : Type} [Field K] [Field L] [Field K'] [Field L']
variable [Algebra K L] [Algebra K' L']
variable (e : K ≃+* K') (E : L ≃+* L')
variable (he : ∀ x, E (algebraMap K L x) = algebraMap K' L' (e x))

/-- Conjugation transports the actual automorphisms across isomorphisms
of the base and coefficient fields. -/
def semilinearAutEquiv : Gal(L/K) ≃* Gal(L'/K') where
  toFun g :=
    { __ := (E.symm.trans g.toRingEquiv).trans E
      commutes' x := by
        obtain ⟨y,rfl⟩ := e.surjective x
        change E (g (E.symm (algebraMap K' L' (e y)))) = _
        rw [← he,RingEquiv.symm_apply_apply,g.commutes,he] }
  invFun g :=
    { __ := (E.trans g.toRingEquiv).trans E.symm
      commutes' x := by
        change E.symm (g (E (algebraMap K L x))) = _
        rw [he,g.commutes,← he,RingEquiv.symm_apply_apply] }
  left_inv g := AlgEquiv.ext (fun x => by
    change E.symm (E (g (E.symm (E x)))) = _
    rw [RingEquiv.symm_apply_apply,RingEquiv.symm_apply_apply])
  right_inv g := AlgEquiv.ext (fun x => by
    change E (E.symm (g (E (E.symm x)))) = _
    rw [RingEquiv.apply_symm_apply,RingEquiv.apply_symm_apply])
  map_mul' g k := AlgEquiv.ext (fun x => by
    change E (g (k (E.symm x))) = E (g (E.symm (E (k (E.symm x)))))
    rw [RingEquiv.symm_apply_apply])

/-- The matching coefficient map is actual transport of field units,
with the same ordinary cochain functor as the algebra-linear case. -/
def relativeH2SemilinearIso :
    relativeH2 K L ≅ relativeH2 K' L' :=
  let i := (Units.mapEquiv E.toMulEquiv).toAdditive.toIntLinearEquiv
  groupCohomology.mapIso (semilinearAutEquiv e E he) i (by
    intro g
    apply LinearMap.ext
    intro x
    apply congrArg Additive.ofMul
    apply Units.ext
    let y : L := (show Additive Lˣ from x).toMul.val
    change E (g y) = E (g (E.symm (E y)))
    rw [RingEquiv.symm_apply_apply]) 2

include he in
theorem isGalois_of_semilinear [IsGalois K L] : IsGalois K' L' := by
  letI : Algebra K K' := e.toRingHom.toAlgebra
  letI : Algebra K L' := ((algebraMap K' L').comp e.toRingHom).toAlgebra
  letI : IsScalarTower K K' L' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let E₀ : L ≃ₐ[K] L' := { E with commutes' := he }
  letI : IsGalois K L' := IsGalois.of_algEquiv E₀
  exact IsGalois.tower_top_of_isGalois K K' L'

end Semilinear

section Places

variable {K C : IntermediateField ℚ ℂ} [NumberField K] [NumberField C]
variable {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p) (h : K ≤ C)

local notation "F" => localField K ι
local notation "E" => localField C ι
local notation "v" => finPlace K ι
local notation "w" => finPlace C ι

abbrev completionsOver : (Place.fin w).comap (inc h) = Place.fin v :=
  FinPlace.over (comap_finPlace ι h)

/-- The existing completion isomorphisms to the pointed p-adic
model commute with the actual map of completions. -/
theorem completionEquiv_commutes (x : (Place.fin v).Completion) :
    completionEquiv C ι (Place.map (inc h) (completionsOver ι h) x) =
      IntermediateField.inclusion (localField_monotone ι h) (completionEquiv K ι x) := by
  refine (Place.fin v).denseRange_algebraMap.induction_on x ?_ ?_
  · apply isClosed_eq
    · exact (isometry_completionEquiv C ι).continuous.comp
        (Place.map_isometry (inc h) (completionsOver ι h)).continuous
    · exact continuous_subtype_val.subtype_mk _ |>.comp (isometry_completionEquiv K ι).continuous
  · intro z
    rw [Place.map_algebraMap]
    exact (completionEquiv_apply C ι (inc h z)).trans
      ((congrArg (IntermediateField.inclusion (localField_monotone ι h)) (completionEquiv_apply K ι z)).symm)

/-- The two genuine relative H² realizations at a finite place:
on its actual completion or in the pointed p-adic closure. -/
def pointedRelativeH2Iso :
    letI := Place.mapAlgebra (inc h) (completionsOver ι h)
    letI := inclusionAlgebra (localField_monotone ι h)
    relativeH2 (Place.fin v).Completion (Place.fin w).Completion ≅ relativeH2 F E :=
  letI := Place.mapAlgebra (inc h) (completionsOver ι h)
  letI := inclusionAlgebra (localField_monotone ι h)
  relativeH2SemilinearIso (completionEquiv K ι).toRingEquiv (completionEquiv C ι).toRingEquiv
    (completionEquiv_commutes ι h)

end Places

#print axioms completionEquiv_commutes
#print axioms pointedRelativeH2Iso

end CasselsRelativeBrauerSemilinearScratch
