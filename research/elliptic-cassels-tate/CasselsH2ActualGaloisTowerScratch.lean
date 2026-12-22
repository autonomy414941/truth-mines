import CasselsH2FiniteFieldTowersScratch
import CasselsNativeCyclicBaseChangeScratch

open CategoryTheory Rep groupCohomology
open CasselsH2NativeInflationKernelScratch CasselsH2FiniteFieldTowersScratch
open CasselsH2MixedGaugeScratch CasselsNativeCyclicBaseChangeScratch
open CasselsRelativeLocalCharacterScratch

noncomputable section
set_option autoImplicit false

namespace CasselsH2ActualGaloisTowerScratch

attribute [local instance] CasselsH2FiniteFieldTowersScratch.finiteUnitAction

variable (K C W : Type) [Field K] [Field C] [Field W]
variable [Algebra K C] [Algebra C W] [Algebra K W] [IsScalarTower K C W]

/-- The ordinary cohomological restriction from the base to a field in
the finite tower. The unit coefficient itself stays in the top field. -/
abbrev towerRestriction :
    relativeH2 K W ⟶ relativeH2 C W :=
  let r : Gal(W/C) →* Gal(W/K) := AlgEquiv.restrictScalarsHom K
  groupCohomology.map r (coefficientUnitMap r (RingHom.id W) (fun _ _ => rfl)) 2

variable [Normal K C]

/-- Ordinary finite-stage inflation through the quotient on Galois
groups, including the actual unit coefficients of the middle field. -/
abbrev towerInflation :
    relativeH2 K C ⟶ relativeH2 K W :=
  let q : Gal(W/K) →* Gal(C/K) := AlgEquiv.restrictNormalHom C
  groupCohomology.map q
    (coefficientUnitMap q (algebraMap C W) (fun s => s.restrictNormal_commutes C)) 2

abbrev towerQuotient : Gal(W/K) →* Gal(C/K) := AlgEquiv.restrictNormalHom C

abbrev towerKernel := (towerQuotient K C W).ker

private theorem towerKernel_fixes (n : towerKernel K C W) (a : C) :
    n.val (algebraMap C W a) = algebraMap C W a := by
  have hn : towerQuotient K C W n.val = 1 := n.prop
  exact ((n.val.restrictNormal_commutes C a).symm).trans
    (congrArg (fun s : Gal(C/K) => algebraMap C W (s a)) hn)

private def upperIntoKernel : Gal(W/C) →* towerKernel K C W :=
  (AlgEquiv.restrictScalarsHom K : Gal(W/C) →* Gal(W/K)).codRestrict
    _ (fun s => by
      change towerQuotient K C W (s.restrictScalars K) = 1
      ext a
      apply (algebraMap C W).injective
      exact ((s.restrictScalars K).restrictNormal_commutes C a).trans (s.commutes a))

/-- The subgroup is the actual Galois group of the upper extension, not
just a group with the same order. -/
def towerKernelEquiv : Gal(W/C) ≃* towerKernel K C W :=
  MulEquiv.ofBijective (upperIntoKernel K C W) ⟨fun _ _ h =>
    AlgEquiv.restrictScalarsHom_injective K (congrArg Subtype.val h), fun n => by
    let s : Gal(W/C) := AlgEquiv.ofRingEquiv (f := n.val.toRingEquiv)
      (towerKernel_fixes K C W n)
    exact ⟨s,Subtype.ext (AlgEquiv.ext fun _ => rfl)⟩⟩

private theorem towerKernelEquiv_val (s : Gal(W/C)) :
    (towerKernelEquiv K C W s).val = s.restrictScalars K := rfl

variable [Normal K W] [IsGalois C W] [FiniteDimensional C W]

/-- The fixed part of the top field's unit representation is exactly
the unit group of the intermediate field. -/
def towerFixedUnitMap : Additive Cˣ →+ fixedA (A := Additive Wˣ) (towerKernel K C W) where
  toFun a := ⟨Additive.ofMul (Units.map (algebraMap C W).toMonoidHom a.toMul),by
    intro n
    apply congrArg Additive.ofMul
    apply Units.ext
    exact towerKernel_fixes K C W n a.toMul.val⟩
  map_zero' := Subtype.ext (congrArg Additive.ofMul (map_one _))
  map_add' a b := Subtype.ext (congrArg Additive.ofMul
    ((Units.map (algebraMap C W).toMonoidHom).map_mul a.toMul b.toMul))

omit [Normal K W] [IsGalois C W] [FiniteDimensional C W] in
private theorem towerFixedUnitMap_injective :
    Function.Injective (towerFixedUnitMap K C W) := by
  intro a b hab
  have h := congrArg (fun x : fixedA (A := Additive Wˣ) (towerKernel K C W) => x.val.toMul) hab
  exact congrArg Additive.ofMul (Units.map_injective (algebraMap C W).injective h)

omit [Normal K W] in
private theorem towerFixedUnitMap_surjective :
    Function.Surjective (towerFixedUnitMap K C W) := by
  intro u
  have hu : ∀ s : Gal(W/C), s u.val.toMul.val = u.val.toMul.val := fun s => by
    have hs := congrArg (fun x : Additive Wˣ => x.toMul.val) (u.prop (towerKernelEquiv K C W s))
    exact hs
  obtain ⟨a,ha⟩ := (IsGalois.mem_range_algebraMap_iff_fixed u.val.toMul.val).2 hu
  let x : Cˣ := Units.mk0 a (fun h => u.val.toMul.ne_zero (by rw [← ha,h,map_zero]))
  exact ⟨Additive.ofMul x,Subtype.ext (congrArg Additive.ofMul (Units.ext ha))⟩

abbrev towerFixedUnitEquiv :
    Additive Cˣ ≃+ fixedA (A := Additive Wˣ) (towerKernel K C W) :=
  AddEquiv.ofBijective (towerFixedUnitMap K C W)
    ⟨towerFixedUnitMap_injective K C W,towerFixedUnitMap_surjective K C W⟩

abbrev towerQuotientEquiv : Gal(W/K) ⧸ towerKernel K C W ≃* Gal(C/K) :=
  QuotientGroup.quotientKerEquivOfSurjective (towerQuotient K C W)
    (AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := C) (E := W))

private theorem towerFixedUnitEquiv_equivariant
    (q : Gal(W/K) ⧸ towerKernel K C W) (a : Additive Cˣ) :
    towerFixedUnitEquiv K C W ((Rep.ofAlgebraAutOnUnits K C).ρ (towerQuotientEquiv K C W q) a) =
      (quotientFixedRep (A := Additive Wˣ) (towerKernel K C W)).ρ q (towerFixedUnitEquiv K C W a) := by
  obtain ⟨s,rfl⟩ := QuotientGroup.mk'_surjective (towerKernel K C W) q
  apply Subtype.ext
  apply congrArg Additive.ofMul
  apply Units.ext
  change algebraMap C W ((s.restrictNormal C) a.toMul.val) = s (algebraMap C W a.toMul.val)
  exact s.restrictNormal_commutes C a.toMul.val

def towerLowerH2Iso :
    relativeH2 K C ≅ H2 (quotientFixedRep (A := Additive Wˣ) (towerKernel K C W)) :=
  groupCohomology.mapIso (towerQuotientEquiv K C W).symm
    (towerFixedUnitEquiv K C W).toIntLinearEquiv (by
      intro s
      apply LinearMap.ext
      intro a
      have h := towerFixedUnitEquiv_equivariant K C W ((towerQuotientEquiv K C W).symm s) a
      rwa [MulEquiv.apply_symm_apply] at h) 2

def towerUpperH2Iso :
    H2 (subgroupRep (A := Additive Wˣ) (towerKernel K C W)) ≅ relativeH2 C W :=
  groupCohomology.mapIso (towerKernelEquiv K C W).symm
    (LinearEquiv.refl ℤ (Additive Wˣ)) (by
      intro n
      apply LinearMap.ext
      intro a
      apply congrArg Additive.ofMul
      apply Units.ext
      have h := congrArg Subtype.val ((towerKernelEquiv K C W).apply_symm_apply n)
      exact (congrArg (fun s : Gal(W/K) => s a.toMul.val) h).symm) 2

/-- Compare the two presentations of the identical top field-unit action. -/
def towerWholeH2Iso :
    H2 (wholeRep (G := Gal(W/K)) (A := Additive Wˣ)) ≅ relativeH2 K W :=
  groupCohomology.mapIso (MulEquiv.refl Gal(W/K))
    (LinearEquiv.refl ℤ (Additive Wˣ)) (fun _ => rfl) 2

theorem towerInflation_eq_native :
    towerInflation K C W = (towerLowerH2Iso K C W).hom ≫
      nativeInflation (A := Additive Wˣ) (towerKernel K C W) ≫ (towerWholeH2Iso K W).hom := by
  change groupCohomology.map _ _ 2 =
    groupCohomology.map _ _ 2 ≫ groupCohomology.map _ _ 2 ≫ groupCohomology.map _ _ 2
  rw [← groupCohomology.map_comp,← groupCohomology.map_comp]
  apply groupCohomology.map_congr
  · ext s x
    rfl
  · apply LinearMap.ext
    intro a
    rfl

omit [Normal K W] [IsGalois C W] [FiniteDimensional C W] in
theorem towerRestriction_eq_native :
    towerRestriction K C W = (towerWholeH2Iso K W).inv ≫
      nativeRestriction (A := Additive Wˣ) (towerKernel K C W) ≫ (towerUpperH2Iso K C W).hom := by
  change groupCohomology.map _ _ 2 =
    groupCohomology.map _ _ 2 ≫ groupCohomology.map _ _ 2 ≫ groupCohomology.map _ _ 2
  rw [← groupCohomology.map_comp,← groupCohomology.map_comp]
  apply groupCohomology.map_congr
  · ext s x
    rfl
  · apply LinearMap.ext
    intro a
    rfl

variable [FiniteDimensional K W]

/-- Hilbert 90 gives the actual exact sequence of the relative H² groups
of three fields in a finite Galois tower. -/
theorem actual_tower_H2_inflation_restriction :
    Function.Injective (towerInflation K C W) ∧
      Function.Exact (towerInflation K C W) (towerRestriction K C W) := by
  let N := towerKernel K C W
  let x := (towerLowerH2Iso K C W).toLinearEquiv
  let y := (towerWholeH2Iso K W).toLinearEquiv
  let z := (towerUpperH2Iso K C W).toLinearEquiv
  let a := nativeInflation (A := Additive Wˣ) N
  let b := nativeRestriction (A := Additive Wˣ) N
  have h := finite_field_units_H2_inflation_restriction N
  have hI (u : relativeH2 K C) : towerInflation K C W u = y (a (x u)) := by
    rw [towerInflation_eq_native]
    rfl
  have hR (u : relativeH2 K W) : towerRestriction K C W u = z (b (y.symm u)) := by
    rw [towerRestriction_eq_native]
    rfl
  refine ⟨fun u v huv => x.injective (h.1 (y.injective ((hI u).symm.trans (huv.trans (hI v))))),?_⟩
  intro u
  rw [hR,← map_zero z]
  constructor
  · intro hu
    obtain ⟨w,hw⟩ := (h.2 (y.symm u)).1 (z.injective hu)
    refine ⟨x.symm w,(hI _).trans ?_⟩
    rw [x.apply_symm_apply,hw,y.apply_symm_apply]
  · rintro ⟨w,hw⟩
    apply congrArg z
    apply (h.2 (y.symm u)).2
    refine ⟨x w,?_⟩
    have he : y (a (x w)) = u := (hI w).symm.trans hw
    rw [← he,y.symm_apply_apply]

section Square

variable (U : Type) [Field U] [Algebra K U] [Algebra U W] [IsScalarTower K U W] [Normal K U]

omit [Normal K C] [Normal K W] [IsGalois C W] [FiniteDimensional C W] [FiniteDimensional K W] in
/-- The true restriction square in a compositum, stated on native H².
The group homomorphism is identified by its action on the included field. -/
theorem inflation_restriction_square (f : Gal(W/C) →* Gal(U/K))
    (h : ∀ s a, (algebraMap U W) (f s a) = s ((algebraMap U W) a)) :
    towerInflation K U W ≫ towerRestriction K C W =
      groupCohomology.map f (coefficientUnitMap f (algebraMap U W) h) 2 := by
  change groupCohomology.map _ _ 2 ≫ groupCohomology.map _ _ 2 =
    groupCohomology.map _ _ 2
  rw [← groupCohomology.map_comp]
  apply groupCohomology.map_congr
  · ext s a
    apply (algebraMap U W).injective
    exact ((s.restrictScalars K).restrictNormal_commutes U a).trans (h s a).symm
  · apply LinearMap.ext
    intro a
    rfl

end Square

#print axioms actual_tower_H2_inflation_restriction
#print axioms inflation_restriction_square

end CasselsH2ActualGaloisTowerScratch
