/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.CentralSimple.CrossedProductInflation
public import TruthMines.Core.Algebra.CentralSimple.GaloisCrossedRepresentative
public import TruthMines.Core.Algebra.BrauerGroup.FieldCentralizerMatrix

/-!
# Restriction of crossed products to an intermediate field

For any intermediate field E of a finite Galois extension L/K,
the actual centralizer of the embedded E is precisely the crossed
product with the native restricted factor set. The theorem uses
the existing homogeneous implementing basis construction, and
does not assume E/K is normal.
-/

@[expose] public noncomputable section

open CategoryTheory Rep groupCohomology Module
open TruthMines.Core.Algebra.BrauerGroup
open TruthMines.Core.Algebra.CentralSimple

namespace TruthMines.Core.Algebra.CentralSimple.CrossedProduct

universe u
variable {K E L : Type u} [Field K] [Field E] [Field L]
  [Algebra K E] [Algebra K L] [Algebra E L] [IsScalarTower K E L]

/-- The native coefficient map for the actual subgroup inclusion. -/
def factorRepRestrictionCoefficient :
    res (AlgEquiv.restrictScalarsHom K : Gal(L/E) →* Gal(L/K)) (factorRep K L) ⟶ factorRep E L :=
  Rep.ofHom ⟨LinearMap.id,fun _g => LinearMap.ext fun _a => rfl⟩

/-- Ordinary restriction of the actual native factor set. -/
def restrictFactorSet (z : FactorSet K L) : FactorSet E L :=
  mapCocycles₂ (AlgEquiv.restrictScalarsHom K) factorRepRestrictionCoefficient z

@[simp] theorem restrictFactorSet_factor (z : FactorSet K L) (g h : Gal(L/E)) :
    factor (restrictFactorSet (E := E) z) g h =
      factor z (g.restrictScalars K) (h.restrictScalars K) := rfl

/-- Actual group cohomology restriction with the native unit representation. -/
abbrev factorRepH2Restriction : H2 (factorRep K L) ⟶ H2 (factorRep E L) :=
  groupCohomology.map (AlgEquiv.restrictScalarsHom K) factorRepRestrictionCoefficient 2

theorem factorRepH2Restriction_π (z : FactorSet K L) :
    factorRepH2Restriction (E := E) (H2π (factorRep K L) z) =
      H2π (factorRep E L) (restrictFactorSet z) :=
  H2π_comp_map_apply _ _ z

variable [FiniteDimensional K L] [FiniteDimensional K E] [FiniteDimensional E L]
  [IsGalois K L] [IsGalois E L]
local instance crossedRestrictionFintype1 : Fintype Gal(L/K) := Fintype.ofFinite _
local instance crossedRestrictionDecidableEq1 : DecidableEq Gal(L/K) := Classical.decEq _
local instance crossedRestrictionFintype2 : Fintype Gal(L/E) := Fintype.ofFinite _
local instance crossedRestrictionDecidableEq2 : DecidableEq Gal(L/E) := Classical.decEq _
variable (z : FactorSet K L)

/-- The actual intermediate-field embedding in the crossed product. -/
def crossedIntermediateEmbedding : E →ₐ[K] algebra z :=
  (fieldEmbedding z).comp (IsScalarTower.toAlgHom K E L)

local notation "C" => fieldCentralizer (crossedIntermediateEmbedding (E := E) z)

/-- The full Galois field is contained in the intermediate-field centralizer. -/
def crossedCentralizerField : L →ₐ[E] C := {
  toRingHom := ((fieldEmbedding z).codRestrict C (fun x => by
    apply (Subalgebra.mem_centralizer_iff K).mpr
    rintro _ ⟨e,rfl⟩
    exact (Commute.all (algebraMap E L e) x).map (fieldEmbedding z))).toRingHom
  commutes' e := Subtype.ext rfl }

omit [FiniteDimensional K E] [FiniteDimensional E L] [IsGalois K L] [IsGalois E L] in
@[simp] theorem crossedCentralizerField_val (x : L) :
    (crossedCentralizerField (E := E) z x : algebra z) = fieldEmbedding z x := rfl

omit [FiniteDimensional K E] [FiniteDimensional E L] [IsGalois K L] [IsGalois E L] in
theorem restrictedBasisUnit_mem (g : Gal(L/E)) :
    (basisUnit z (g.restrictScalars K) : algebra z) ∈ C := by
  apply (Subalgebra.mem_centralizer_iff K).mpr
  rintro _ ⟨e,rfl⟩
  change fieldEmbedding z (algebraMap E L e)*_ = _*fieldEmbedding z (algebraMap E L e)
  rw [basisUnit_val,fieldEmbedding_mul_mono,mono_mul_fieldEmbedding,one_mul,mul_one]
  change mono z (g.restrictScalars K) (algebraMap E L e) =
    mono z (g.restrictScalars K) (g (algebraMap E L e))
  rw [g.commutes]

omit [FiniteDimensional K E] [FiniteDimensional E L] [IsGalois K L] [IsGalois E L] in
theorem restrictedBasisUnit_inv_mem (g : Gal(L/E)) :
    ((basisUnit z (g.restrictScalars K))⁻¹ : (algebra z)ˣ).val ∈ C := by
  apply (Subalgebra.mem_centralizer_iff K).mpr
  intro x hx
  let u := basisUnit z (g.restrictScalars K)
  have h := (Subalgebra.mem_centralizer_iff K).mp (restrictedBasisUnit_mem (E := E) z g) x hx
  change x * (u⁻¹ : (algebra z)ˣ).val = (u⁻¹ : (algebra z)ˣ).val * x
  change x * (u:algebra z) = (u:algebra z) * x at h
  calc
    x * (u⁻¹ : (algebra z)ˣ).val =
        (u⁻¹ : (algebra z)ˣ).val * ((u:algebra z)*x) * (u⁻¹ : (algebra z)ˣ).val := by
      rw [← mul_assoc (u⁻¹ : (algebra z)ˣ).val (u:algebra z),Units.inv_mul,one_mul]
    _ = (u⁻¹ : (algebra z)ˣ).val * (x*(u:algebra z)) * (u⁻¹ : (algebra z)ˣ).val := by rw [← h]
    _ = _ := by rw [mul_assoc (u⁻¹ : (algebra z)ˣ).val (x*(u:algebra z)),
      mul_assoc x (u:algebra z),Units.mul_inv,mul_one]

/-- The actual homogeneous units for automorphisms fixing E, now in
the true native centralizer. -/
def crossedCentralizerUnit (g : Gal(L/E)) : Cˣ where
  val := ⟨_,restrictedBasisUnit_mem z g⟩
  inv := ⟨_,restrictedBasisUnit_inv_mem z g⟩
  val_inv := Subtype.ext (Units.mul_inv _)
  inv_val := Subtype.ext (Units.inv_mul _)

omit [FiniteDimensional K E] [FiniteDimensional E L] [IsGalois K L] [IsGalois E L] in
@[simp] theorem crossedCentralizerUnit_val (g : Gal(L/E)) :
    ((crossedCentralizerUnit (E := E) z g : C) : algebra z) =
      (basisUnit z (g.restrictScalars K) : algebra z) := rfl

omit [FiniteDimensional K E] [FiniteDimensional E L] [IsGalois K L] [IsGalois E L] in
theorem crossedCentralizerUnit_twists (g : Gal(L/E)) (a : L) :
    (crossedCentralizerUnit z g : C)*crossedCentralizerField z a =
      crossedCentralizerField z (g a)*(crossedCentralizerUnit z g : C) := by
  apply Subtype.ext
  change (basisUnit z (g.restrictScalars K) : algebra z)*fieldEmbedding z a =
    fieldEmbedding z (g a)*(basisUnit z (g.restrictScalars K) : algebra z)
  rw [basisUnit_val,mono_mul_fieldEmbedding,fieldEmbedding_mul_mono,one_mul,mul_one]
  rfl

omit [FiniteDimensional K E] [FiniteDimensional E L] [IsGalois K L] [IsGalois E L] in
theorem crossedCentralizerUnit_mul (g h : Gal(L/E)) :
    (crossedCentralizerUnit z g : C)*(crossedCentralizerUnit z h : C) =
      crossedCentralizerField z (factor (restrictFactorSet (E := E) z) g h)*
        (crossedCentralizerUnit z (g*h) : C) := by
  apply Subtype.ext
  change (basisUnit z (g.restrictScalars K) : algebra z)*(basisUnit z (h.restrictScalars K) : algebra z) =
    fieldEmbedding z (factor z (g.restrictScalars K) (h.restrictScalars K))*
      (basisUnit z ((g*h).restrictScalars K) : algebra z)
  rw [basisUnit_mul]
  rfl

theorem crossedCentralizer_finrank :
    Module.finrank E C = Module.finrank E L ^ 2 := by
  let : IsSimpleRing (algebra z) := (centralSimple z).2.1
  let : Algebra.IsCentral K (algebra z) := (centralSimple z).1
  let : Module.Free E C := Module.Free.of_divisionRing E C
  have h := fieldCentralizer_finrank_over_base (crossedIntermediateEmbedding (E := E) z)
  rw [finrank_algebra,← Module.finrank_mul_finrank K E C,← Module.finrank_mul_finrank K E L] at h
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos
    (Module.finrank_pos (R := K) (M := E)) (Module.finrank_pos (R := K) (M := E)))
  calc
    _ = Module.finrank K E * (Module.finrank K E * Module.finrank E C) := by ring
    _ = _ := by rw [h]; ring

/-- The centralizer of the actual intermediate field is the actual
crossed product with the restricted native cohomology factor set. -/
theorem exists_restrictedCrossedCentralizerEquiv :
    ∃ e : algebra (restrictFactorSet (E := E) z) ≃ₐ[E] C,
      ∀ a : L, e (fieldEmbedding (restrictFactorSet z) a) =
        crossedCentralizerField z a := by
  let : IsSimpleRing (algebra z) := (centralSimple z).2.1
  let : Algebra.IsCentral K (algebra z) := (centralSimple z).1
  let : FiniteDimensional E C := fieldCentralizerFinite (crossedIntermediateEmbedding (E := E) z)
  exact exists_crossedProduct_equiv_of_factorSet (K := E) (L := L) (A := C)
    (crossedCentralizerField z) (crossedCentralizerUnit z) (restrictFactorSet z)
    (crossedCentralizerUnit_twists z) (crossedCentralizerUnit_mul z) (crossedCentralizer_finrank (E := E) z)

end TruthMines.Core.Algebra.CentralSimple.CrossedProduct
