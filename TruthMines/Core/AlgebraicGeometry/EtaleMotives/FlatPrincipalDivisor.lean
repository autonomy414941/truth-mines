/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.PrincipalDivisor
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FlatOrderOfVanishing
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.DominantFunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.AlgebraicGeometry.OrderOfVanishing
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.Order.SuccPred.ENat

/-! # Coefficients of flat pullback of a principal divisor -/

@[expose] public noncomputable section
open CategoryTheory _root_.AlgebraicGeometry TopologicalSpace Order IsLocalRing Module
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u
variable {V X : Scheme.{u}} [IsIntegral V] [IsIntegral X]
variable (j : V ⟶ X) [_root_.AlgebraicGeometry.Flat j]

/-- A flat morphism of nonempty integral schemes is automatically dominant;
the target generic point lifts because flat maps are generalizing. -/
theorem dominant_of_flat_integral : IsDominant j := by
  obtain ⟨v⟩ : Nonempty V := inferInstance
  have hw := _root_.AlgebraicGeometry.Flat.generalizingMap j ((genericPoint_spec X).specializes (Set.mem_univ (j v)))
  obtain ⟨w,_,hw⟩ := hw
  constructor
  intro x
  have hs := (genericPoint_spec X).specializes (Set.mem_univ x)
  exact closure_mono (Set.singleton_subset_iff.mpr (show genericPoint X ∈ Set.range j from ⟨w,hw⟩))
    hs.mem_closure

theorem generic_image_flat : j (genericPoint V) = genericPoint X := by
  have : IsDominant j := dominant_of_flat_integral j
  exact map_generic_of_dominant j

/-- At a divisor lying over a divisor the pullback multiplicity is the
actual length of the closed fibre of the local map. -/
def localDivisorMultiplicity (v : V) : ℕ :=
  let A := X.presheaf.stalk (j v)
  let B := V.presheaf.stalk v
  (length B (B ⧸ (maximalIdeal A).map (j.stalkMap v).hom)).toNat

variable [IsLocallyNoetherian V] [IsLocallyNoetherian X]

/-- Codimension-one order formula on integral schemes of any dimension,
including singular codimension-one stalks. Both the field map and the
multiplicity are the canonical ones of the morphism. -/
theorem ord_pullback_at_divisor (v : V) (hv : coheight v = 1) (hx : coheight (j v) = 1)
    (a : X.functionField) (ha : a ≠ 0) :
    V.ord (functionFieldMapOfGeneric j (generic_image_flat j) a) v =
      localDivisorMultiplicity j v * X.ord a (j v) := by
  let A := X.presheaf.stalk (j v)
  let B := V.presheaf.stalk v
  let φ := (j.stalkMap v).hom
  let ψ := (functionFieldMapOfGeneric j (generic_image_flat j)).hom
  let := φ.toAlgebra
  let : IsLocalHom (algebraMap A B) := j.toLRSHom.prop v
  let : Module.Flat A B := _root_.AlgebraicGeometry.Flat.stalkMap j v
  let : Ring.KrullDimLE 1 A := krullDimLE_of_coheight_le hx.le
  let : Ring.KrullDimLE 1 B := krullDimLE_of_coheight_le hv.le
  let := ψ.toAlgebra
  let := ((algebraMap B V.functionField).comp φ).toAlgebra
  have : IsScalarTower A B V.functionField := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower A X.functionField V.functionField := by
    apply IsScalarTower.of_algebraMap_eq
    intro z
    exact (functionFieldMapOfGeneric_algebraMap j (generic_image_flat j) v z).symm
  have hm : maximalIdeal A ≠ ⊥ := by
    intro e
    have hfield : IsField A := (IsLocalRing.isField_iff_maximalIdeal_eq).mpr e
    have hd := ringKrullDim_stalk_eq_coheight (j v)
    rw [hx] at hd
    exact zero_ne_one ((ringKrullDim_eq_zero_of_isField hfield).symm.trans hd)
  have hfin := closedFiber_length_lt_top A B hm
  have he : ((localDivisorMultiplicity j v : ℕ) : ℕ∞) =
      length B (B ⧸ (maximalIdeal A).map (algebraMap A B)) := ENat.natCast_toNat hfin.ne
  have hm' := ordFrac_flat A B X.functionField V.functionField a ha (localDivisorMultiplicity j v) he
  apply (V.ord_eq_iff hv ((map_ne_zero ψ).mpr ha)).mpr
  have hxord : Ring.ordFrac A a = WithZero.exp (X.ord a (j v)) := (X.ord_eq_iff hx ha).mp rfl
  change Ring.ordFrac B (ψ a) = WithZero.exp _
  calc
    _ = (Ring.ordFrac A a) ^ localDivisorMultiplicity j v := hm'
    _ = _ := by rw [hxord, ← WithZero.exp_nsmul]; simp


omit [IsIntegral V] [IsIntegral X] [IsLocallyNoetherian V] [IsLocallyNoetherian X] in
/-- Flat morphisms lift strict chains of generalizations, hence cannot
increase codimension on passing from a point to its image. -/
theorem image_coheight_le_of_flat (v : V) : coheight (j v) ≤ coheight v := by
  apply coheight_le_iff'.mpr
  intro p hp
  induction p using RelSeries.inductionOn generalizing v with
  | singleton x => simp
  | cons p x hx ih =>
    simp only [RelSeries.head_cons] at hp
    have h : j v < p.head := hp ▸ hx
    obtain ⟨v',hv',he⟩ := _root_.AlgebraicGeometry.Flat.generalizingMap j (Scheme.le_iff_specializes.mp h.le)
    have hlt : v < v' := by
      apply lt_of_le_not_ge (Scheme.le_iff_specializes.mpr hv')
      intro hr
      exact h.not_ge (he ▸ Scheme.le_iff_specializes.mpr ((Scheme.le_iff_specializes.mp hr).map j.continuous))
    grw [RelSeries.cons_length,Nat.cast_add,Nat.cast_one,ih v' he.symm]
    exact coheight_add_one_le hlt

omit [IsLocallyNoetherian X] in
private theorem unit_at_generic (z : X) (hz : z = genericPoint X) (a : X.functionField)
    (ha : a ≠ 0) : ∃ b : (X.presheaf.stalk z)ˣ,
      algebraMap (X.presheaf.stalk z) X.functionField b = a := by
  subst z
  refine ⟨Units.mk0 a ha,?_⟩
  change X.presheaf.stalkSpecializes _ a = a
  simp

omit [_root_.AlgebraicGeometry.Flat j] [IsLocallyNoetherian X] in
/-- A horizontal point has zero order for any nonzero rational function
pulled back by a generically dominant morphism, even without flatness. -/
theorem ord_pullback_horizontal (h : j (genericPoint V) = genericPoint X)
    (v : V) (hz : j v = genericPoint X) (a : X.functionField) (ha : a ≠ 0) :
    V.ord (functionFieldMapOfGeneric j h a) v = 0 := by
  by_cases hv : coheight v = 1
  · obtain ⟨b,rfl⟩ := unit_at_generic _ hz a ha
    rw [functionFieldMapOfGeneric_algebraMap]
    have hu : IsUnit ((j.stalkMap v).hom b) := b.isUnit.map _
    have hne : algebraMap (V.presheaf.stalk v) V.functionField ((j.stalkMap v).hom b) ≠ 0 :=
      (hu.map _).ne_zero
    apply (V.ord_eq_iff hv hne).mpr
    have : Ring.KrullDimLE 1 (V.presheaf.stalk v) := krullDimLE_of_coheight_le hv.le
    exact Ring.ordFrac_of_isUnit hu
  · exact V.ord_eq_zero_of_coheight_neq_one hv _


omit [IsLocallyNoetherian X] in
theorem ord_pullback_over_generic (v : V) (hz : j v = genericPoint X)
    (a : X.functionField) (ha : a ≠ 0) :
    V.ord (functionFieldMapOfGeneric j (generic_image_flat j) a) v = 0 :=
  ord_pullback_horizontal j (generic_image_flat j) v hz a ha

/-- Every coefficient of the genuine principal cycle of a flat pullback is
the closed-fibre length times the coefficient below it in codimension one;
a horizontal prime has coefficient zero. This includes all singular
codimension-one local domains and every nonzero rational function. -/
theorem principalCycle_flat_pullback [NoetherianSpace V] [NoetherianSpace X] (a : X.functionField) (ha : a ≠ 0) (v : V) :
    principalCycle (functionFieldMapOfGeneric j (generic_image_flat j) a) v =
      if coheight v = 1 then (localDivisorMultiplicity j v : ℤ) * principalCycle a (j v) else 0 := by
  classical
  split_ifs with hv
  · by_cases hx : coheight (j v) = 1
    · exact ord_pullback_at_divisor j v hv hx a ha
    · have hc := image_coheight_le_of_flat j v
      rw [hv] at hc
      have hz := Order.lt_one_iff.mp (lt_of_le_of_ne hc hx)
      have hle := (genericPoint_spec X).specializes (Set.mem_univ (j v))
      have hr := (coheight_eq_zero.mp hz) (Scheme.le_iff_specializes.mpr hle)
      have hη : j v = genericPoint X := ((Scheme.le_iff_specializes.mp hr).antisymm hle).eq
      rw [principalCycle_apply, principalCycle_apply, ord_pullback_over_generic j v hη a ha,
        X.ord_eq_zero_of_coheight_neq_one hx, mul_zero]
  · exact V.ord_eq_zero_of_coheight_neq_one hv _

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
