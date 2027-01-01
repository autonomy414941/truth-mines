/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FieldChowNormalization
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.OrderOfVanishing.Noetherian

/-! # The Chow group of zero cycles on a discrete valuation ring
The divisor of a uniformizer is the closed point with coefficient one.
Thus CH₀ vanishes although the group of zero cycles does not.
-/

@[expose] public noncomputable section
open Classical CategoryTheory _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme Order
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u
variable (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

private abbrev D := Spec (CommRingCat.of R)
private abbrev m : D R := IsLocalRing.closedPoint R
private abbrev g : D R := (⊥ : PrimeSpectrum R)

private theorem dvr_cases (x : D R) : x = m R ∨ x = g R := by
  let p : PrimeSpectrum R := x
  by_cases h : p.asIdeal = ⊥
  · exact Or.inr (PrimeSpectrum.ext h)
  left
  have hu := ((IsDiscreteValuationRing.iff_pid_with_one_nonzero_prime R).mp inferInstance).2
  exact PrimeSpectrum.ext (hu.unique ⟨h,p.isPrime⟩ ⟨IsDiscreteValuationRing.not_a_field R,inferInstance⟩)

private theorem dvr_lt : m R < g R := by
  apply (specOrderIsoPrimeSpectrum (CommRingCat.of R)).lt_iff_lt.mp
  change (⊥ : PrimeSpectrum R) < IsLocalRing.closedPoint R
  apply lt_of_le_of_ne bot_le
  intro e
  exact IsDiscreteValuationRing.not_a_field R (congrArg PrimeSpectrum.asIdeal e.symm)

private theorem dvr_generic : genericPoint (D R) = g R := by
  rcases dvr_cases R (genericPoint (D R)) with e | e
  · exact False.elim ((dvr_lt R).not_ge (e ▸ (genericPoint_spec (D R)).specializes (Set.mem_univ (g R))))
  · exact e

/-- The standard DVR grading: closed point zero, generic point one. -/
def dvrDimension : CycleDimensionFunction (Spec (CommRingCat.of R)) where
  dim := by classical exact fun x => if x = IsLocalRing.closedPoint R then 0 else 1
  strictMono := by
    classical
    intro x y h
    rcases dvr_cases R x with rfl | rfl <;> rcases dvr_cases R y with rfl | rfl
    · exact False.elim (lt_irrefl _ h)
    · simp [show g R ≠ m R from (dvr_lt R).ne']
    · exact False.elim ((dvr_lt R).not_gt h)
    · exact False.elim (lt_irrefl _ h)
  step := by
    classical
    intro x y h
    rcases dvr_cases R x with rfl | rfl <;> rcases dvr_cases R y with rfl | rfl
    · exact False.elim (h.ne rfl)
    · simp [show g R ≠ m R from (dvr_lt R).ne']
    · exact False.elim ((dvr_lt R).not_gt h.lt)
    · exact False.elim (h.ne rfl)

private theorem dvr_coheight_g : coheight (g R) = 0 := by
  apply coheight_eq_zero.mpr
  intro y hy
  rcases dvr_cases R y with rfl | rfl
  · exact (dvr_lt R).le
  · exact le_rfl

private theorem dvr_coheight_m : coheight (m R) = 1 := by
  apply le_antisymm
  · apply (coheight_le_coe_iff (n := 1)).mpr
    intro y hy
    rcases dvr_cases R y with rfl | rfl
    · exact False.elim (lt_irrefl _ hy)
    · simp [dvr_coheight_g]
  · simpa [dvr_coheight_g] using coheight_add_one_le (dvr_lt R)

/-- The true principal cycle of a uniformizer has coefficient one at the
closed point and zero elsewhere. -/
theorem exists_dvr_principal_closedPoint :
    ∃ f : (Spec (CommRingCat.of R)).functionField, f ≠ 0 ∧
      ∀ x : Spec (CommRingCat.of R), principalCycle f x =
        if x = IsLocalRing.closedPoint R then (1 : ℤ) else 0 := by
  classical
  let X := D R
  let A := X.presheaf.stalk (m R)
  have : IsDiscreteValuationRing A :=
    IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing (stalkClosedPointIso (CommRingCat.of R)).symm.commRingCatIsoToRingEquiv
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible A
  let f := algebraMap A X.functionField π
  have hf : f ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A X.functionField)).mpr hπ.ne_zero
  refine ⟨f,hf,fun x => ?_⟩
  rcases dvr_cases R x with rfl | rfl
  · simp only
    apply (X.ord_eq_iff (dvr_coheight_m R) hf).mpr
    exact Ring.ordFrac_irreducible hπ
  · simp only [ite_eq_right (dvr_lt R).ne']
    exact X.ord_eq_zero_of_coheight_neq_one (z := g R) ((dvr_coheight_g R).trans_ne zero_ne_one) _

/-- The DVR closed point bounds a principal divisor. Every integral zero
cycle is a multiple of this point, so CH₀(Spec R) = 0. -/
theorem dvr_chowZero_subsingleton : Subsingleton (ChowGroup (dvrDimension R) 0) := by
  classical
  let X := D R
  let W : IntegralSubscheme X := ⟨X,𝟙 X⟩
  have hη : (dvrDimension R).dim (W.inclusion (genericPoint W.carrier)) = 0 + 1 := by
    change (if genericPoint X = m R then (0 : ℤ) else 1) = _
    rw [show genericPoint X = g R from dvr_generic R]
    simp [(dvr_lt R).ne']
  obtain ⟨f,hf,hd⟩ := exists_dvr_principal_closedPoint R
  let t := W.divisorInDegree (dvrDimension R) 0 hη f
  have ht : t ∈ rationalEquivalences (dvrDimension R) 0 :=
    AddSubgroup.subset_closure ⟨W,hη,f,hf,rfl⟩
  have hcoeff (y : X) : t.1 y = if y = m R then (1 : ℤ) else 0 := by
    have he := cycleExtend_apply_image (X := X) (Y := X)
      ⟨W.inclusion,W.inclusion.isClosedEmbedding.injective⟩ (principalCycle f) y
    exact he.trans (hd y)
  have hzero (a : degreeCycles (dvrDimension R) 0) :
      QuotientAddGroup.mk' (rationalEquivalences (dvrDimension R) 0) a = 0 := by
    apply (QuotientAddGroup.eq_zero_iff _).2
    have he : a = a.1 (m R) • t := by
      apply Subtype.ext
      ext y
      change a.1 y = a.1 (m R) • t.1 y
      rw [hcoeff]
      rcases dvr_cases R y with rfl | rfl
      · simp
      · have ha : a.1 (g R) = 0 := by
          by_contra hn
          have hh := (mem_degreeCycles _ _ _).1 a.property _ hn
          simp [dvrDimension,(dvr_lt R).ne'] at hh
        simp [ha,(dvr_lt R).ne']
    rw [he]
    exact AddSubgroup.zsmul_mem _ ht _
  constructor
  intro a b
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective _ a
  obtain ⟨b,rfl⟩ := QuotientAddGroup.mk'_surjective _ b
  exact (hzero a).trans (hzero b).symm

/-- The actual closed immersion of the residue field. -/
abbrev dvrClosedPointMap :
    Spec (CommRingCat.of (IsLocalRing.ResidueField R)) ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))

instance : IsClosedImmersion (dvrClosedPointMap R) :=
  IsClosedImmersion.spec_of_surjective _ IsLocalRing.residue_surjective

/-- Left injectivity really fails in the Chow localization sequence: the
closed residue point of a DVR has Chow group ℤ, and its pushforward is zero. -/
theorem not_injective_dvr_closedChowPush :
    ¬ Function.Injective (closedChowPush (dvrClosedPointMap R) (dvrDimension R) 0) := by
  classical
  let κ := IsLocalRing.ResidueField R
  let i := dvrClosedPointMap R
  let δ := dvrDimension R
  have he : δ.onClosed i = CycleDimensionFunction.ofField (𝟙 (Spec (.of κ))) := by
    apply CycleDimensionFunction.ext
    intro x
    rw [point_dim]
    change (if PrimeSpectrum.comap (IsLocalRing.residue R) x = IsLocalRing.closedPoint R then (0 : ℤ) else 1) = 0
    exact ite_eq_left (IsLocalRing.PrimeSpectrum.comap_residue R x)
  have ht : Subsingleton (ChowGroup δ 0) := dvr_chowZero_subsingleton R
  intro hinj
  have hsource : Subsingleton (ChowGroup (δ.onClosed i) 0) :=
    ⟨fun a b => hinj (ht.elim _ _)⟩
  rw [he] at hsource
  have h01 := hsource.elim ((chowPointEquivInt κ).symm 0) ((chowPointEquivInt κ).symm 1)
  exact zero_ne_one ((chowPointEquivInt κ).symm.injective h01)

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
