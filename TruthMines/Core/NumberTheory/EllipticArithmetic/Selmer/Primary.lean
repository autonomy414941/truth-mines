module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer.Finite
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer.PrimaryCohomology

/-!
# Primary elliptic Selmer comparison

The native continuous H¹ of geometric p-primary Weierstrass points,
and the all-place p-primary Selmer group, are the corresponding filtered
direct limits. The rational layer is the direct limit of the actual
point quotients under the multiplication transitions.

References: Bertolini, *Iwasawa theory for elliptic curves over imaginary quadratic
fields*, Section 1 (finite/infinite comparison), and Bhargava et al.,
*Modeling the distribution of ranks, Selmer groups, and Shafarevich–Tate
groups of elliptic curves*, Section 1.1 (the primary exact sequence).
-/

@[expose] public noncomputable section

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer

open Filter CategoryTheory
open scoped Classical Topology WeierstrassCurve.Affine
open TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Transcendence

section PrimaryShaExact

open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

abbrev primaryInclude {G : Type} [Group G] (A : Rep ℤ G) (p : ℕ) :
    primaryPointRep A p ⟶ A :=
  A.subtype (primaryPointModule p) (primaryPointModule_stable A p)

theorem finitePrimaryFullCoeff {G : Type} [Group G] (A : Rep ℤ G) (p n : ℕ) :
    finiteToPrimaryCoeff A p n ≫ primaryInclude A p = repTorsionInclusion A (p^n) := by
  apply Rep.hom_ext
  apply DFunLike.ext
  intro x
  rfl

theorem finiteHigherFullCoeff {G : Type} [Group G] (A : Rep ℤ G) (p r s : ℕ)
    (h : r ≤ s) :
    finiteToFiniteCoeff A p r s h ≫ repTorsionInclusion A (p^s) =
      repTorsionInclusion A (p^r) := by
  apply Rep.hom_ext
  apply DFunLike.ext
  intro x
  rfl

theorem primaryFiniteProjection {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (A : Rep ℤ G) (p n : ℕ) (x : nativeH1 (repTorsion A (p^n))) :
    nativeCoeffMap (primaryInclude A p) (nativeCoeffMap (finiteToPrimaryCoeff A p n) x) =
      nativeCoeffMap (repTorsionInclusion A (p^n)) x := by
  have h := nativeCoeffMap_comp_int (finiteToPrimaryCoeff A p n) (primaryInclude A p)
  rw [finitePrimaryFullCoeff] at h
  exact congrArg (fun f : nativeH1 (repTorsion A (p^n)) ⟶ nativeH1 A => f x) h

theorem primaryHigherProjection {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (A : Rep ℤ G) (p r s : ℕ) (h : r ≤ s)
    (x : nativeH1 (repTorsion A (p^r))) :
    nativeCoeffMap (repTorsionInclusion A (p^s)) (nativeCoeffMap (finiteToFiniteCoeff A p r s h) x) =
      nativeCoeffMap (repTorsionInclusion A (p^r)) x := by
  have e := nativeCoeffMap_comp_int (finiteToFiniteCoeff A p r s h) (repTorsionInclusion A (p^s))
  rw [finiteHigherFullCoeff] at e
  exact congrArg (fun f : nativeH1 (repTorsion A (p^r)) ⟶ nativeH1 A => f x) e

variable (F : IntermediateField ℚ ℂ) [NumberField F]

attribute [local instance] qbAlg

abbrev pointPrimaryH1 (W : WeierstrassCurve F) (p : ℕ) :=
  nativeH1 (primaryPointRep (pointRep W) p)

/-- The all-place Selmer subgroup on actual continuous p-primary point cohomology. -/
def pointPrimarySelmer (W : WeierstrassCurve F) (p : ℕ) : AddSubgroup (pointPrimaryH1 F W p) :=
  (pointSha F W).comap
    (nativeCoeffMap (primaryInclude (pointRep W) p)).hom.toLinearMap.toAddMonoidHom

/-- Continuous H¹ on the geometric p-primary points over a completion. -/
abbrev localPrimaryH1 (v : Place F) (W : WeierstrassCurve F) (p : ℕ) :=
  nativeH1 (primaryPointRep (absPointRep F v.Completion W) p)

def placePrimaryCoeff (v : Place F) (W : WeierstrassCurve F) (p : ℕ) :
    Rep.res (gkPlaceRestriction F v).toMonoidHom (primaryPointRep (pointRep W) p) ⟶
      primaryPointRep (absPointRep F v.Completion W) p := by
  let φ := (placePointCoeff F v W).hom.toLinearMap
  let f : primaryPointRep (pointRep W) p →ₗ[ℤ] absPointRep F v.Completion W :=
    φ.comp (primaryInclude (pointRep W) p).hom.toLinearMap
  refine Rep.ofHom ⟨f.codRestrict _ ?_, fun g => LinearMap.ext fun x => ?_⟩
  · intro x
    obtain ⟨n,hn⟩ := x.prop
    refine ⟨n,?_⟩
    change p^n • φ x.val = 0
    rw [← map_nsmul,hn,map_zero]
  · apply Subtype.ext
    exact LinearMap.congr_fun ((placePointCoeff F v W).hom.isIntertwining' g) x.val

/-- Restriction on native p-primary cohomology using the same place maps as full point H¹. -/
def placePrimaryH1Map (v : Place F) (W : WeierstrassCurve F) (p : ℕ) :
    pointPrimaryH1 F W p ⟶ localPrimaryH1 F v W p :=
  _root_.ContinuousCohomology.map (gkPlaceRestriction F v) (discreteTopHom (placePrimaryCoeff F v W p)) 1

theorem placePrimaryComm (v : Place F) (W : WeierstrassCurve F) (p : ℕ) :
    nativeCoeffMap (primaryInclude (pointRep W) p) ≫ placePointH1Map F v W =
      placePrimaryH1Map F v W p ≫ nativeCoeffMap (primaryInclude (absPointRep F v.Completion W) p) := by
  unfold nativeCoeffMap placePointH1Map placePrimaryH1Map
  rw [← _root_.ContinuousCohomology.map_comp,← _root_.ContinuousCohomology.map_comp]
  rfl

theorem placePrimary_finite (v : Place F) (W : WeierstrassCurve F) (p n : ℕ) :
    nativeCoeffMap (finiteToPrimaryCoeff (pointRep W) p n) ≫ placePrimaryH1Map F v W p =
      placeTorsionH1Map F v W (p^n) ≫
        nativeCoeffMap (finiteToPrimaryCoeff (absPointRep F v.Completion W) p n) := by
  unfold nativeCoeffMap placeTorsionH1Map placePrimaryH1Map
  rw [← _root_.ContinuousCohomology.map_comp,← _root_.ContinuousCohomology.map_comp]
  rfl

/-- A local Kummer class at level n, mapped to native p-primary H¹. -/
def localPrimaryKummerAtLevel (v : Place F) (W : WeierstrassCurve F) [W.IsElliptic]
    (p : ℕ) (hp : p.Prime) (n : ℕ) :
    (W.toAffine⁄v.Completion).Point →ₗ[ℤ] localPrimaryH1 F v W p :=
  (nativeCoeffMap (finiteToPrimaryCoeff (absPointRep F v.Completion W) p n)).hom.toLinearMap.comp
    (localPointKummerMap F v W (p^n) (pow_ne_zero n hp.ne_zero))

/-- The local Kummer image is the union of the images of the finite-level local Kummer maps. -/
def localPrimaryKummerImage (v : Place F) (W : WeierstrassCurve F) [W.IsElliptic]
    (p : ℕ) (hp : p.Prime) : Set (localPrimaryH1 F v W p) :=
  {z | ∃ n : ℕ, z ∈ Set.range (localPrimaryKummerAtLevel F v W p hp n)}

theorem mem_localPrimaryKummerImage_iff (v : Place F) (W : WeierstrassCurve F) [W.IsElliptic]
    (p : ℕ) (hp : p.Prime) (z : localPrimaryH1 F v W p) :
    z ∈ localPrimaryKummerImage F v W p hp ↔
      nativeCoeffMap (primaryInclude (absPointRep F v.Completion W) p) z = 0 := by
  let A := absPointRep F v.Completion W
  change (∃ n : ℕ, ∃ P, localPrimaryKummerAtLevel F v W p hp n P = z) ↔
    nativeCoeffMap (primaryInclude A p) z = 0
  constructor
  · rintro ⟨n,P,rfl⟩
    change nativeCoeffMap (primaryInclude A p)
      (nativeCoeffMap (finiteToPrimaryCoeff A p n)
        (localPointKummerMap F v W (p^n) (pow_ne_zero n hp.ne_zero) P)) = 0
    rw [primaryFiniteProjection]
    exact (localPointKummer_exact F v W (p^n) (pow_ne_zero n hp.ne_zero) _).2 ⟨P,rfl⟩
  · intro hz
    let : IsGalois v.Completion (AlgebraicClosure v.Completion) := ⟨⟩
    let : CompactSpace (Field.absoluteGaloisGroup v.Completion) := inferInstanceAs
      (CompactSpace (AlgebraicClosure v.Completion ≃ₐ[v.Completion] AlgebraicClosure v.Completion))
    obtain ⟨n,y,hy⟩ :=
      primary_nativeH1_from_finite A p (absPointRep_locallyConstant F v.Completion W) z
    have hy₀ : nativeCoeffMap (repTorsionInclusion A (p^n)) y = 0 := by
      rw [← primaryFiniteProjection A p n y,hy,hz]
    obtain ⟨P,hP⟩ := (localPointKummer_exact F v W (p^n) (pow_ne_zero n hp.ne_zero) y).1 hy₀
    refine ⟨n,P,?_⟩
    change nativeCoeffMap (finiteToPrimaryCoeff A p n)
      (localPointKummerMap F v W (p^n) (pow_ne_zero n hp.ne_zero) P) = z
    rw [hP,hy]

/-- At every place, the primary Selmer condition is membership in the genuine local Kummer image. -/
theorem mem_primarySelmer_iff_localKummer (W : WeierstrassCurve F) [W.IsElliptic]
    (p : ℕ) (hp : p.Prime) (x : pointPrimaryH1 F W p) :
    x ∈ pointPrimarySelmer F W p ↔ ∀ v : Place F,
      placePrimaryH1Map F v W p x ∈ localPrimaryKummerImage F v W p hp := by
  change (∀ v : Place F, placePointH1Map F v W
    (nativeCoeffMap (primaryInclude (pointRep W) p) x) = 0) ↔ _
  apply forall_congr'
  intro v
  rw [mem_localPrimaryKummerImage_iff]
  have hc := congrArg (fun f : pointPrimaryH1 F W p ⟶
    nativeH1 (absPointRep F v.Completion W) => f x) (placePrimaryComm F v W p)
  change placePointH1Map F v W (nativeCoeffMap (primaryInclude (pointRep W) p) x) =
    nativeCoeffMap (primaryInclude (absPointRep F v.Completion W) p) (placePrimaryH1Map F v W p x) at hc
  rw [hc]

/-- The p-primary torsion of the all-place Shafarevich–Tate group. -/
abbrev pointPrimarySha (W : WeierstrassCurve F) (p : ℕ) : AddSubgroup (pointSha F W) :=
  (primaryPointModule (A := ↥(pointSha F W)) p).toAddSubgroup

def finiteSelmerToPrimary (W : WeierstrassCurve F) (p r : ℕ) :
    pointSelmerN F W (p^r) →+ pointPrimarySelmer F W p :=
  ((nativeCoeffMap (finiteToPrimaryCoeff (pointRep W) p r)).hom.toLinearMap.toAddMonoidHom.comp
      (pointSelmerN F W (p^r)).subtype).codRestrict _ (by
    intro x
    change nativeCoeffMap (primaryInclude (pointRep W) p)
      (nativeCoeffMap (finiteToPrimaryCoeff (pointRep W) p r) x.val) ∈ pointSha F W
    rw [primaryFiniteProjection]
    exact x.prop)

def finiteSelmerLevelMap (W : WeierstrassCurve F) (p r s : ℕ) (h : r ≤ s) :
    pointSelmerN F W (p^r) →+ pointSelmerN F W (p^s) :=
  ((nativeCoeffMap (finiteToFiniteCoeff (pointRep W) p r s h)).hom.toLinearMap.toAddMonoidHom.comp
      (pointSelmerN F W (p^r)).subtype).codRestrict _ (by
    intro x
    change nativeCoeffMap (repTorsionInclusion (pointRep W) (p^s))
      (nativeCoeffMap (finiteToFiniteCoeff (pointRep W) p r s h) x.val) ∈ pointSha F W
    rw [primaryHigherProjection]
    exact x.prop)

theorem primarySelmer_from_finite (W : WeierstrassCurve F) (p : ℕ)
    (x : pointPrimarySelmer F W p) :
    ∃ n : ℕ, ∃ y : pointSelmerN F W (p^n), finiteSelmerToPrimary F W p n y = x := by
  obtain ⟨n,y,hy⟩ := primary_nativeH1_from_finite (pointRep W) p (locallyConstant_pointOrbit W) x.val
  have hmem : y ∈ pointSelmerN F W (p^n) := by
    change nativeCoeffMap (repTorsionInclusion (pointRep W) (p^n)) y ∈ pointSha F W
    rw [← primaryFiniteProjection,hy]
    exact x.prop
  exact ⟨n,⟨y,hmem⟩,Subtype.ext hy⟩

theorem primarySelmer_eventually_zero (W : WeierstrassCurve F) (p r : ℕ)
    (x : pointSelmerN F W (p^r)) (hx : finiteSelmerToPrimary F W p r x = 0) :
    ∃ s : ℕ, ∃ h : r ≤ s, finiteSelmerLevelMap F W p r s h x = 0 := by
  have hx' : nativeCoeffMap (finiteToPrimaryCoeff (pointRep W) p r) x.val = 0 :=
    congrArg (fun y : pointPrimarySelmer F W p => y.val) hx
  obtain ⟨s,h,hs⟩ := primary_nativeH1_eventually_zero
    (pointRep W) p (locallyConstant_pointOrbit W) r x.val hx'
  exact ⟨s,h,Subtype.ext hs⟩

def primarySelmerToSha (W : WeierstrassCurve F) [W.IsElliptic] (p : ℕ) (hp : p.Prime) :
    pointPrimarySelmer F W p →+ pointPrimarySha F W p := by
  let f : pointPrimarySelmer F W p →+ pointSha F W :=
    ((nativeCoeffMap (primaryInclude (pointRep W) p)).hom.toLinearMap.toAddMonoidHom.comp
      (pointPrimarySelmer F W p).subtype).codRestrict _ (fun x => x.prop)
  refine f.codRestrict _ (fun x => ?_)
  obtain ⟨n,y,hy⟩ := primarySelmer_from_finite F W p x
  have hfull : (f x).val = pointTorsionMap W (p^n) y.val := by
    change nativeCoeffMap (primaryInclude (pointRep W) p) x.val = _
    rw [← congrArg (fun t : pointPrimarySelmer F W p => t.val) hy]
    exact primaryFiniteProjection (pointRep W) p n y.val
  refine ⟨n,Subtype.ext ?_⟩
  change p^n • (f x).val = 0
  rw [hfull]
  exact (pointKummerProjection W (p^n) (pow_ne_zero n hp.ne_zero) y.val).prop

theorem primarySelmerToSha_surjective (W : WeierstrassCurve F) [W.IsElliptic]
    (p : ℕ) (hp : p.Prime) : Function.Surjective (primarySelmerToSha F W p hp) := by
  intro y
  obtain ⟨n,hn⟩ := y.prop
  have h : p^n ≠ 0 := pow_ne_zero n hp.ne_zero
  let y' : pointShaN F W (p^n) := ⟨y.val,hn⟩
  obtain ⟨x,hx⟩ := (pointSelmer_shortExact F W (p^n) h).2.2 y'
  refine ⟨finiteSelmerToPrimary F W p n x,Subtype.ext (Subtype.ext ?_)⟩
  change nativeCoeffMap (primaryInclude (pointRep W) p)
    (nativeCoeffMap (finiteToPrimaryCoeff (pointRep W) p n) x.val) = y.val.val
  rw [primaryFiniteProjection]
  exact congrArg (fun z : pointShaN F W (p^n) => z.val.val) hx

end PrimaryShaExact

section PrimarySelmerDirectLimit

open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

variable (F : IntermediateField ℚ ℂ) [NumberField F]

def selmerLevel (W : WeierstrassCurve F) (p n : ℕ) : Type :=
  ↥(pointSelmerN F W (p^n))

instance selmerLevelAddCommGroup (W : WeierstrassCurve F) (p n : ℕ) :
    AddCommGroup (selmerLevel F W p n) :=
  inferInstanceAs (AddCommGroup ↥(pointSelmerN F W (p^n)))

instance selmerLevelModule (W : WeierstrassCurve F) (p n : ℕ) :
    Module ℤ (selmerLevel F W p n) := AddCommGroup.toIntModule _

abbrev selmerTransition (W : WeierstrassCurve F) (p i j : ℕ) (h : i ≤ j) :
    selmerLevel F W p i →ₗ[ℤ] selmerLevel F W p j :=
  (finiteSelmerLevelMap F W p i j h).toIntLinearMap

instance selmerDirected (W : WeierstrassCurve F) (p : ℕ) :
    DirectedSystem (selmerLevel F W p) (selmerTransition F W p · · ·) where
  map_self := by
    intro i x
    apply Subtype.ext
    have h := nativeCoeffMap_id_int (repTorsion (pointRep W) (p^i))
    rw [← finiteToFiniteCoeff_id (pointRep W) p i] at h
    exact congrArg (fun f : primaryLevel (pointRep W) p i ⟶ primaryLevel (pointRep W) p i => f x.val) h
  map_map := by
    intro k j i hij hjk x
    apply Subtype.ext
    have h := nativeCoeffMap_comp_int
      (finiteToFiniteCoeff (pointRep W) p i j hij) (finiteToFiniteCoeff (pointRep W) p j k hjk)
    rw [finiteToFiniteCoeff_comp] at h
    exact congrArg (fun f : primaryLevel (pointRep W) p i ⟶ primaryLevel (pointRep W) p k => f x.val) h

theorem finiteSelmerToPrimary_comp (W : WeierstrassCurve F) (p i j : ℕ) (h : i ≤ j)
    (x : selmerLevel F W p i) :
    finiteSelmerToPrimary F W p j (finiteSelmerLevelMap F W p i j h x) =
      finiteSelmerToPrimary F W p i x := by
  apply Subtype.ext
  have e := nativeCoeffMap_comp_int
    (finiteToFiniteCoeff (pointRep W) p i j h) (finiteToPrimaryCoeff (pointRep W) p j)
  rw [finiteToPrimaryCoeff_comp] at e
  exact congrArg (fun f : primaryLevel (pointRep W) p i ⟶ pointPrimaryH1 F W p => f x.val) e

abbrev primarySelmerLimit (W : WeierstrassCurve F) (p : ℕ) :=
  DirectLimit (selmerLevel F W p) (selmerTransition F W p)

set_option synthInstance.maxHeartbeats 100000 in
def primarySelmerLimitMap (W : WeierstrassCurve F) (p : ℕ) :
    primarySelmerLimit F W p →+ pointPrimarySelmer F W p :=
  (DirectLimit.Module.lift ℤ ℕ (selmerLevel F W p) (selmerTransition F W p)
    (fun n => (finiteSelmerToPrimary F W p n).toIntLinearMap)
    (fun i j h x => finiteSelmerToPrimary_comp F W p i j h x)).toAddMonoidHom

set_option synthInstance.maxHeartbeats 100000 in
/-- The finite-level Selmer direct limit agrees with the all-place p-primary Selmer group. -/
def primarySelmerLimitEquiv (W : WeierstrassCurve F) (p : ℕ) :
    primarySelmerLimit F W p ≃+ pointPrimarySelmer F W p := by
  let f := primarySelmerLimitMap F W p
  refine AddEquiv.ofBijective f ⟨?_,?_⟩
  · have h0 (y : primarySelmerLimit F W p) : f y = 0 → y = 0 := by
      refine Quotient.inductionOn y ?_
      rintro ⟨i,x⟩ hx
      have hx₀ : finiteSelmerToPrimary F W p i x = 0 := hx
      obtain ⟨j,hij,hx'⟩ := primarySelmer_eventually_zero F W p i x hx₀
      change DirectLimit.Module.of ℤ ℕ (selmerLevel F W p) (selmerTransition F W p) i x = 0
      rw [← DirectLimit.Module.of_f (i := i) (j := j) (hij := hij),
        show selmerTransition F W p i j hij x = 0 from hx',map_zero]
    intro y z hyz
    exact sub_eq_zero.mp (h0 (y-z) (by rw [map_sub,hyz,sub_self]))
  · intro y
    obtain ⟨n,x,hx⟩ := primarySelmer_from_finite F W p y
    exact ⟨DirectLimit.Module.of ℤ ℕ (selmerLevel F W p) (selmerTransition F W p) n x,hx⟩

/-- On a finite-level representative the comparison is the native coefficient inclusion. -/
theorem primarySelmerLimitEquiv_of (W : WeierstrassCurve F) (p n : ℕ) (x : selmerLevel F W p n) :
    primarySelmerLimitEquiv F W p
      (DirectLimit.Module.of ℤ ℕ (selmerLevel F W p) (selmerTransition F W p) n x) =
      finiteSelmerToPrimary F W p n x := rfl

end PrimarySelmerDirectLimit

section PrimaryKummerNaturality

open groupCohomology Rep
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem nativeConnecting_compare_val {X : ShortComplex (Rep ℤ G)} (hX : X.ShortExact)
    (hA : ∀ a : X.X₁, IsLocallyConstant (fun g : G => X.X₁.ρ g a))
    (hB : ∀ b : X.X₂, IsLocallyConstant (fun g : G => X.X₂.ρ g b))
    (a : X.X₃.ρ.invariants) :
    (discreteH1Comparison X.X₁ hA (nativeConnecting hX hA hB a)).val =
      groupCohomology.δ hX 0 1 rfl ((H0Iso X.X₃).inv a) := by
  simp [nativeConnecting]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem groupH0_inv_natural {U V : Rep ℤ G} (f : U ⟶ V) (x : U.ρ.invariants) :
    groupCohomology.map (MonoidHom.id G) f 0 ((H0Iso U).inv x) =
      (H0Iso V).inv ((invariantsFunctor ℤ G).map f x) := by
  have h := congr($(map_id_comp_H0Iso_hom f) ((H0Iso U).inv x))
  have hx : (H0Iso U).hom ((H0Iso U).inv x) = x :=
    congr($((H0Iso U).inv_hom_id) x)
  change (H0Iso V).hom (groupCohomology.map (MonoidHom.id G) f 0 ((H0Iso U).inv x)) =
    (invariantsFunctor ℤ G).map f ((H0Iso U).hom ((H0Iso U).inv x)) at h
  rw [hx] at h
  have h' := congrArg (fun z : V.ρ.invariants => (H0Iso V).inv z) h
  have hv (z : groupCohomology V 0) : (H0Iso V).inv ((H0Iso V).hom z) = z :=
    congr($((H0Iso V).hom_inv_id) z)
  exact (hv _).symm.trans h'

set_option maxHeartbeats 350000 in
theorem nativeConnecting_natural_int {X Y : ShortComplex (Rep ℤ G)}
    (hX : X.ShortExact) (hY : Y.ShortExact) (φ : X ⟶ Y)
    (hA : ∀ a : X.X₁, IsLocallyConstant (fun g : G => X.X₁.ρ g a))
    (hB : ∀ b : X.X₂, IsLocallyConstant (fun g : G => X.X₂.ρ g b))
    (hA' : ∀ a : Y.X₁, IsLocallyConstant (fun g : G => Y.X₁.ρ g a))
    (hB' : ∀ b : Y.X₂, IsLocallyConstant (fun g : G => Y.X₂.ρ g b))
    (a : X.X₃.ρ.invariants) :
    nativeCoeffMap φ.τ₁ (nativeConnecting hX hA hB a) =
      nativeConnecting hY hA' hB' ((invariantsFunctor ℤ G).map φ.τ₃ a) := by
  apply (discreteH1Comparison Y.X₁ hA').injective
  rw [discreteH1Comparison_natural]
  apply Subtype.ext
  change groupCohomology.map (MonoidHom.id G) φ.τ₁ 1
      (discreteH1Comparison X.X₁ hA (nativeConnecting hX hA hB a)).val =
    (discreteH1Comparison Y.X₁ hA' (nativeConnecting hY hA' hB'
      ((invariantsFunctor ℤ G).map φ.τ₃ a))).val
  rw [nativeConnecting_compare_val,nativeConnecting_compare_val,← groupH0_inv_natural]
  exact congr($(groupCohomology.δ_naturality hX hY φ 0 1 rfl) ((H0Iso X.X₃).inv a))

def multiplicationShortLevelHom (A : Rep ℤ G) (p r s : ℕ) (h : r ≤ s) :
    multiplicationSequence A (p^r) ⟶ multiplicationSequence A (p^s) where
  τ₁ := finiteToFiniteCoeff A p r s h
  τ₂ := 𝟙 A
  τ₃ := repMultiplication A (p^(s-r))
  comm₁₂ := by
    apply Rep.hom_ext
    apply DFunLike.ext
    intro x
    rfl
  comm₂₃ := by
    apply Rep.hom_ext
    apply DFunLike.ext
    intro x
    exact (show p^(s-r) • (p^r • x) = p^s • x from
      by rw [← mul_smul,← pow_add,Nat.sub_add_cancel h]).symm

theorem pointKummerMap_level_natural {F : IntermediateField ℚ ℂ} [NumberField F]
    (W : WeierstrassCurve F) [W.IsElliptic] (p r s : ℕ) (hr : p^r ≠ 0) (hs : p^s ≠ 0)
    (h : r ≤ s) (P : BasePoints W) :
    nativeCoeffMap (finiteToFiniteCoeff (pointRep W) p r s h) (pointKummerMap W (p^r) hr P) =
      pointKummerMap W (p^s) hs (p^(s-r) • P) := by
  let A := pointRep W
  let X := multiplicationSequence A (p^r)
  let Y := multiplicationSequence A (p^s)
  let φ := multiplicationShortLevelHom A p r s h
  let β := basePointsEquivInvariants W
  have hX : X.ShortExact :=
    multiplicationSequence_shortExact A (p^r) (point_nsmul_surjective W (p^r) hr)
  have hY : Y.ShortExact :=
    multiplicationSequence_shortExact A (p^s) (point_nsmul_surjective W (p^s) hs)
  have hA := locallyConstant_pointOrbit W
  have hT := repTorsion_locallyConstant A (p^r) hA
  have hT' := repTorsion_locallyConstant A (p^s) hA
  change nativeCoeffMap φ.τ₁ (nativeConnecting hX hT hA (β P)) =
    nativeConnecting hY hT' hA (β (p^(s-r) • P))
  rw [nativeConnecting_natural_int hX hY φ hT hA hT' hA]
  congr 1
  rw [map_nsmul]
  rfl

end PrimaryKummerNaturality

section PrimaryRationalLimit

open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

variable (F : IntermediateField ℚ ℂ) [NumberField F]

attribute [local instance] qbAlg

abbrev rationalKummerLevel (W : WeierstrassCurve F) (p n : ℕ) :=
  KummerQuotient W (p^n)

def rationalKummerTransition (W : WeierstrassCurve F) (p r s : ℕ) (h : r ≤ s) :
    rationalKummerLevel F W p r →ₗ[ℤ] rationalKummerLevel F W p s :=
  (LinearMap.range (baseMul W (p^r))).liftQ
    ((LinearMap.range (baseMul W (p^s))).mkQ.comp (p^(s-r) • LinearMap.id)) (by
    intro P hP
    obtain ⟨Q,rfl⟩ := hP
    change (Submodule.Quotient.mk (p^(s-r) • (p^r • Q)) : rationalKummerLevel F W p s) = 0
    rw [← mul_smul,← pow_add,Nat.sub_add_cancel h]
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨Q,rfl⟩)

omit [NumberField F] in
theorem rationalKummerTransition_mk (W : WeierstrassCurve F) (p r s : ℕ) (h : r ≤ s)
    (P : BasePoints W) :
    rationalKummerTransition F W p r s h (Submodule.Quotient.mk P) =
      Submodule.Quotient.mk (p^(s-r) • P) := rfl

instance rationalKummerDirected (W : WeierstrassCurve F) (p : ℕ) :
    DirectedSystem (rationalKummerLevel F W p) (rationalKummerTransition F W p · · ·) where
  map_self := by
    intro n x
    obtain ⟨P,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [rationalKummerTransition_mk,Nat.sub_self,pow_zero,one_nsmul]
  map_map := by
    intro k j i hij hjk x
    obtain ⟨P,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [rationalKummerTransition_mk,rationalKummerTransition_mk,rationalKummerTransition_mk,
      ← mul_smul,← pow_add]
    rw [show k-j+(j-i)=k-i by omega]

theorem finiteKummerSelmer_level (W : WeierstrassCurve F) [W.IsElliptic]
    (p : ℕ) (hp : p.Prime) (r s : ℕ) (h : r ≤ s) (x : rationalKummerLevel F W p r) :
    finiteSelmerLevelMap F W p r s h (selmerInjection F W (p^r) (pow_ne_zero r hp.ne_zero) x) =
      selmerInjection F W (p^s) (pow_ne_zero s hp.ne_zero) (rationalKummerTransition F W p r s h x) := by
  obtain ⟨P,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [rationalKummerTransition_mk]
  apply Subtype.ext
  exact pointKummerMap_level_natural W p r s (pow_ne_zero r hp.ne_zero)
    (pow_ne_zero s hp.ne_zero) h P

/-- The direct limit of rational point quotients under the genuine multiplication transitions. -/
abbrev rationalPrimaryLimit (W : WeierstrassCurve F) (p : ℕ) :=
  DirectLimit (rationalKummerLevel F W p) (rationalKummerTransition F W p)

set_option synthInstance.maxHeartbeats 100000 in
def rationalPrimaryKummer (W : WeierstrassCurve F) [W.IsElliptic] (p : ℕ) (hp : p.Prime) :
    rationalPrimaryLimit F W p →+ pointPrimarySelmer F W p :=
  (DirectLimit.Module.lift ℤ ℕ (rationalKummerLevel F W p)
    (rationalKummerTransition F W p)
    (fun n => ((finiteSelmerToPrimary F W p n).comp
      (selmerInjection F W (p^n) (pow_ne_zero n hp.ne_zero))).toIntLinearMap)
    (by
      intro i j hij Q
      change finiteSelmerToPrimary F W p j
        (selmerInjection F W (p^j) (pow_ne_zero j hp.ne_zero) (rationalKummerTransition F W p i j hij Q)) =
        finiteSelmerToPrimary F W p i (selmerInjection F W (p^i) (pow_ne_zero i hp.ne_zero) Q)
      have hcomp := finiteSelmerToPrimary_comp F W p i j hij
        (selmerInjection F W (p^i) (pow_ne_zero i hp.ne_zero) Q)
      rw [← finiteKummerSelmer_level F W p hp i j hij]
      exact hcomp)).toAddMonoidHom

theorem primarySelmerProj_at_finite (W : WeierstrassCurve F) [W.IsElliptic]
    (p : ℕ) (hp : p.Prime) (n : ℕ) (x : pointSelmerN F W (p^n)) :
    (primarySelmerToSha F W p hp (finiteSelmerToPrimary F W p n x)).val.val =
      (selmerProjection F W (p^n) (pow_ne_zero n hp.ne_zero) x).val.val := by
  exact primaryFiniteProjection (pointRep W) p n x.val

/-- The short exact sequence projects a finite representative to its original Sha class. -/
theorem primarySelmerLimitEquiv_toSha_of (W : WeierstrassCurve F) [W.IsElliptic]
    (p : ℕ) (hp : p.Prime) (n : ℕ) (x : selmerLevel F W p n) :
    (primarySelmerToSha F W p hp (primarySelmerLimitEquiv F W p
      (DirectLimit.Module.of ℤ ℕ (selmerLevel F W p) (selmerTransition F W p) n x))).val.val =
      (selmerProjection F W (p^n) (pow_ne_zero n hp.ne_zero) x).val.val := by
  rw [primarySelmerLimitEquiv_of]
  exact primarySelmerProj_at_finite F W p hp n x

set_option synthInstance.maxHeartbeats 100000 in
theorem rationalPrimaryKummer_injective (W : WeierstrassCurve F) [W.IsElliptic]
    (p : ℕ) (hp : p.Prime) : Function.Injective (rationalPrimaryKummer F W p hp) := by
  let f := rationalPrimaryKummer F W p hp
  have h0 (y : rationalPrimaryLimit F W p) : f y = 0 → y = 0 := by
    refine Quotient.inductionOn y ?_
    rintro ⟨r,Q⟩ hQ
    let x := selmerInjection F W (p^r) (pow_ne_zero r hp.ne_zero) Q
    have hx : finiteSelmerToPrimary F W p r x = 0 := hQ
    obtain ⟨s,hrs,hs⟩ := primarySelmer_eventually_zero F W p r x hx
    change finiteSelmerLevelMap F W p r s hrs
      (selmerInjection F W (p^r) (pow_ne_zero r hp.ne_zero) Q) = 0 at hs
    rw [finiteKummerSelmer_level F W p hp r s hrs] at hs
    have hz : rationalKummerTransition F W p r s hrs Q = 0 := by
      apply (pointSelmer_shortExact F W (p^s) (pow_ne_zero s hp.ne_zero)).1
      simpa only [map_zero] using hs
    exact (DirectLimit.exists_eq_zero (f := rationalKummerTransition F W p) ⟨r,Q⟩).2 ⟨s,hrs,hz⟩
  intro x y hxy
  exact sub_eq_zero.mp (h0 (x-y) (by rw [map_sub,hxy,sub_self]))

set_option synthInstance.maxHeartbeats 100000 in
/-- The rational Kummer, p-primary Selmer, and p-primary Sha groups form a short exact sequence. -/
theorem pointPrimarySelmer_shortExact (W : WeierstrassCurve F) [W.IsElliptic]
    (p : ℕ) (hp : p.Prime) :
    Function.Injective (rationalPrimaryKummer F W p hp) ∧
    Function.Exact (rationalPrimaryKummer F W p hp) (primarySelmerToSha F W p hp) ∧
    Function.Surjective (primarySelmerToSha F W p hp) := by
  refine ⟨rationalPrimaryKummer_injective F W p hp, ?_,
    primarySelmerToSha_surjective F W p hp⟩
  intro y
  constructor
  · intro hy
    obtain ⟨n,x,hx⟩ := primarySelmer_from_finite F W p y
    have hz : selmerProjection F W (p^n) (pow_ne_zero n hp.ne_zero) x = 0 := by
      apply Subtype.ext
      apply Subtype.ext
      rw [← primarySelmerProj_at_finite F W p hp n x,hx,hy]
      rfl
    obtain ⟨Q,hQ⟩ := ((pointSelmer_shortExact F W (p^n) (pow_ne_zero n hp.ne_zero)).2.1 x).1 hz
    refine ⟨⟦⟨n,Q⟩⟧,?_⟩
    change finiteSelmerToPrimary F W p n (selmerInjection F W (p^n) (pow_ne_zero n hp.ne_zero) Q) = y
    rw [hQ,hx]
  · rintro ⟨Q,rfl⟩
    refine Quotient.inductionOn Q ?_
    rintro ⟨n,P⟩
    apply Subtype.ext
    apply Subtype.ext
    change (primarySelmerToSha F W p hp
      (finiteSelmerToPrimary F W p n (selmerInjection F W (p^n) (pow_ne_zero n hp.ne_zero) P))).val.val = 0
    rw [primarySelmerProj_at_finite F W p hp n
      (selmerInjection F W (p^n) (pow_ne_zero n hp.ne_zero) P)]
    have hz := ((pointSelmer_shortExact F W (p^n) (pow_ne_zero n hp.ne_zero)).2.1 _).2 ⟨P,rfl⟩
    exact congrArg (fun z : pointShaN F W (p^n) => z.val.val) hz

end PrimaryRationalLimit


end TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer
