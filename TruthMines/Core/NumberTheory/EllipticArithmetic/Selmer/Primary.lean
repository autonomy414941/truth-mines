module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer.Finite
public import Mathlib.Algebra.Colimit.DirectLimit

/-!
# Primary elliptic Selmer comparison

The native continuous H¹ of geometric p-primary Weierstrass points,
and the all-place p-primary Selmer group, are the corresponding filtered
direct limits. The rational layer is the direct limit of the actual
point quotients under the multiplication transitions.

Reference: *Iwasawa theory for elliptic curves over imaginary quadratic
fields*, Section 2 (the finite and infinite Selmer sequences over a
number field).
-/

@[expose] public noncomputable section

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer

open Filter CategoryTheory
open scoped Classical Topology WeierstrassCurve.Affine
open TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.Transcendence

section PrimaryCoefficients

def primaryPointModule {A : Type} [AddCommGroup A] [Module ℤ A] (p : ℕ) : Submodule ℤ A where
  carrier := {x | ∃ n : ℕ, p^n • x = 0}
  zero_mem' := ⟨0, nsmul_zero _⟩
  add_mem' := by
    intro x y hx hy
    change ∃ n : ℕ, p^n • x = 0 at hx
    change ∃ n : ℕ, p^n • y = 0 at hy
    obtain ⟨r,hr⟩ := hx
    obtain ⟨s,hs⟩ := hy
    refine ⟨r+s,?_⟩
    have hx' : p^(r+s) • x = 0 := by rw [Nat.add_comm r s,pow_add,mul_smul,hr,smul_zero]
    have hy' : p^(r+s) • y = 0 := by rw [pow_add,mul_smul,hs,smul_zero]
    rw [nsmul_add,hx',hy',add_zero]
  smul_mem' := by
    intro c x hx
    change ∃ n : ℕ, p^n • x = 0 at hx
    obtain ⟨n,hn⟩ := hx
    refine ⟨n,?_⟩
    rw [smul_comm,hn,smul_zero]

theorem primaryPointModule_stable {G : Type} [Group G] (A : Rep ℤ G) (p : ℕ) :
    ∀ g, primaryPointModule (A := A) p ≤ (primaryPointModule (A := A) p).comap (A.ρ g) := by
  intro g x hx
  change ∃ n : ℕ, p^n • x = 0 at hx
  obtain ⟨n,hn⟩ := hx
  refine ⟨n,?_⟩
  rw [← map_nsmul,hn,map_zero]

abbrev primaryPointRep {G : Type} [Group G] (A : Rep ℤ G) (p : ℕ) : Rep ℤ G :=
  A.subrepresentation (primaryPointModule p) (primaryPointModule_stable A p)

theorem primaryPointMap_bounded {X A : Type} [TopologicalSpace X] [CompactSpace X]
    [AddCommGroup A] [Module ℤ A] (p : ℕ) (f : X → primaryPointModule (A := A) p)
    (hf : IsLocallyConstant f) :
    ∃ n : ℕ, ∀ x, p^n • (f x).val = 0 := by
  let : Fintype (Set.range f) := hf.range_finite.fintype
  let N : Set.range f → ℕ := fun y => Classical.choose y.val.prop
  refine ⟨Finset.univ.sup N, fun x => ?_⟩
  let y : Set.range f := ⟨f x, x, rfl⟩
  have he : N y ≤ Finset.univ.sup N := Finset.le_sup (Finset.mem_univ y)
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le he
  have hy : p^(N y) • (f x).val = 0 := Classical.choose_spec y.val.prop
  rw [hk,Nat.add_comm (N y) k,pow_add,mul_smul,hy,smul_zero]

end PrimaryCoefficients

section NativePrimaryH1

open groupCohomology
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

theorem primaryCocycle_lifts {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
    (A : Rep ℤ G) (p : ℕ) (z : cocycles₁ (primaryPointRep A p))
    (hz : IsLocallyConstant (fun g => z g)) :
    ∃ n : ℕ, ∃ u : cocycles₁ (repTorsion A (p^n)),
      IsLocallyConstant (fun g => u g) ∧ ∀ g, (u g).val = (z g).val := by
  obtain ⟨n,hn⟩ := primaryPointMap_bounded p (fun g => z g) hz
  let f : G → repTorsion A (p^n) := fun g => ⟨(z g).val,hn g⟩
  have hf : f ∈ cocycles₁ (repTorsion A (p^n)) := by
    refine (mem_cocycles₁_iff f).2 fun g h => ?_
    apply Subtype.ext
    exact congrArg (fun t : primaryPointRep A p => t.val)
      ((mem_cocycles₁_iff (fun g => z g)).1 z.prop g h)
  refine ⟨n,⟨f,hf⟩,?_,fun _ => rfl⟩
  rw [IsLocallyConstant.iff_eventually_eq] at hz ⊢
  intro g
  filter_upwards [hz g] with h he
  exact Subtype.ext (congrArg (fun t : primaryPointRep A p => t.val) he)

def finiteToPrimaryCoeff {G : Type} [Group G]
    (A : Rep ℤ G) (p n : ℕ) : repTorsion A (p^n) ⟶ primaryPointRep A p := by
  letI : Module ℤ (↥(multiplicationKernel A (p^n))) := (multiplicationKernel A (p^n)).module
  letI : Module ℤ (↥(primaryPointModule (A := A) p)) := (primaryPointModule (A := A) p).module
  have h : multiplicationKernel A (p^n) ≤ primaryPointModule (A := A) p :=
    fun x hx => ⟨n,hx⟩
  refine Rep.ofHom ⟨Submodule.inclusion h, ?_⟩
  intro g
  apply DFunLike.ext
  intro x
  exact Subtype.ext rfl

theorem primary_nativeH1_from_finite {G : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (A : Rep ℤ G) (p : ℕ)
    (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a)) (x : nativeH1 (primaryPointRep A p)) :
    ∃ n : ℕ, ∃ u : nativeH1 (repTorsion A (p^n)), nativeCoeffMap (finiteToPrimaryCoeff A p n) u = x := by
  let B := primaryPointRep A p
  have hB : ∀ b : B, IsLocallyConstant (fun g : G => B.ρ g b) :=
    fun b => IsLocallyConstant.desc _ Subtype.val (hA b.val) Subtype.val_injective
  let e := discreteH1Comparison B hB
  obtain ⟨z,hz,he⟩ := (mem_continuousClasses_iff B (e x).val).1 (e x).prop
  obtain ⟨n,u,hu,huz⟩ := primaryCocycle_lifts A p z hz
  let C := repTorsion A (p^n)
  let hC := repTorsion_locallyConstant A (p^n) hA
  let b := discreteH1Comparison C hC
  let t : continuousClasses C :=
    ⟨H1π C u, (mem_continuousClasses_iff C _).2 ⟨u,hu,rfl⟩⟩
  refine ⟨n,b.symm t,e.injective ?_⟩
  change discreteH1Comparison B hB
    (nativeCoeffMap (finiteToPrimaryCoeff A p n) (b.symm t)) = e x
  rw [discreteH1Comparison_natural]
  change mapContinuous (MonoidHom.id G) continuous_id (finiteToPrimaryCoeff A p n)
    (b (b.symm t)) = e x
  rw [b.apply_symm_apply]
  apply Subtype.ext
  change groupCohomology.map (MonoidHom.id G) (finiteToPrimaryCoeff A p n) 1 (H1π C u) = (e x).val
  rw [H1π_comp_map_apply,← he]
  congr 1
  apply cocycles₁_ext
  intro g
  change (⇑(mapCocycles₁ (MonoidHom.id G) (finiteToPrimaryCoeff A p n) u)) g = z g
  rw [coe_mapCocycles₁]
  apply Subtype.ext
  change (u g).val = (z g).val
  exact huz g

theorem pPower_kills_of_le {V : Type} [AddCommGroup V] (p r s : ℕ) (h : r ≤ s)
    (x : V) (hx : p^r • x = 0) : p^s • x = 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm r k,pow_add,mul_smul,hx,smul_zero]

def finiteToFiniteCoeff {G : Type} [Group G]
    (A : Rep ℤ G) (p r s : ℕ) (h : r ≤ s) :
    repTorsion A (p^r) ⟶ repTorsion A (p^s) := by
  letI : Module ℤ (↥(multiplicationKernel A (p^r))) := (multiplicationKernel A (p^r)).module
  letI : Module ℤ (↥(multiplicationKernel A (p^s))) := (multiplicationKernel A (p^s)).module
  have h' : multiplicationKernel A (p^r) ≤ multiplicationKernel A (p^s) :=
    fun x hx => pPower_kills_of_le p r s h x hx
  refine Rep.ofHom ⟨Submodule.inclusion h', ?_⟩
  intro g
  apply DFunLike.ext
  intro x
  exact Subtype.ext rfl

theorem primaryCocycle_eventual_boundary {G : Type} [Group G] (A : Rep ℤ G)
    (p r : ℕ) (z : cocycles₁ (repTorsion A (p^r)))
    (hz : ⇑(mapCocycles₁ (MonoidHom.id G) (finiteToPrimaryCoeff A p r) z) ∈
      coboundaries₁ (primaryPointRep A p)) :
    ∃ s : ℕ, ∃ h : r ≤ s, ⇑(mapCocycles₁ (MonoidHom.id G) (finiteToFiniteCoeff A p r s h) z) ∈
      coboundaries₁ (repTorsion A (p^s)) := by
  obtain ⟨a,ha⟩ := hz
  obtain ⟨k,hk⟩ := a.prop
  let s := r+k
  have hrs : r ≤ s := Nat.le_add_right r k
  let a' : repTorsion A (p^s) := ⟨a.val,pPower_kills_of_le p k s (Nat.le_add_left k r) a.val hk⟩
  refine ⟨s,hrs,a',?_⟩
  funext g
  apply Subtype.ext
  have he := congrArg (fun t : primaryPointRep A p => t.val) (congrFun ha g)
  change A.ρ g a.val - a.val = (z g).val at he
  change A.ρ g a.val - a.val = (z g).val
  exact he

theorem nativeCoeff_zero_iff_boundary {G : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {C B : Rep ℤ G} (f : C ⟶ B)
    (hC : ∀ c : C, IsLocallyConstant (fun g : G => C.ρ g c))
    (hB : ∀ b : B, IsLocallyConstant (fun g : G => B.ρ g b))
    (x : nativeH1 C) (z : cocycles₁ C)
    (hz : H1π C z = (discreteH1Comparison C hC x).val) :
    nativeCoeffMap f x = 0 ↔
      ⇑(mapCocycles₁ (MonoidHom.id G) f z) ∈ coboundaries₁ B := by
  let e := discreteH1Comparison B hB
  have hc : (e (nativeCoeffMap f x)).val =
      H1π B (mapCocycles₁ (MonoidHom.id G) f z) := by
    rw [show e = discreteH1Comparison B hB from rfl, discreteH1Comparison_natural]
    change groupCohomology.map (MonoidHom.id G) f 1 (discreteH1Comparison C hC x).val = _
    rw [← hz,H1π_comp_map_apply]
  rw [← H1π_eq_zero_iff, ← hc]
  constructor
  · intro h
    rw [h,map_zero]
    rfl
  · intro h
    apply e.injective
    rw [map_zero]
    exact Subtype.ext h

theorem primary_nativeH1_eventually_zero {G : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (A : Rep ℤ G) (p : ℕ)
    (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a))
    (r : ℕ) (x : nativeH1 (repTorsion A (p^r)))
    (hx : nativeCoeffMap (finiteToPrimaryCoeff A p r) x = 0) :
    ∃ s : ℕ, ∃ h : r ≤ s, nativeCoeffMap (finiteToFiniteCoeff A p r s h) x = 0 := by
  let C := repTorsion A (p^r)
  let B := primaryPointRep A p
  have hC := repTorsion_locallyConstant A (p^r) hA
  have hB : ∀ b : B, IsLocallyConstant (fun g : G => B.ρ g b) :=
    fun b => IsLocallyConstant.desc _ Subtype.val (hA b.val) Subtype.val_injective
  let eC := discreteH1Comparison C hC
  obtain ⟨z,_,hze⟩ := (mem_continuousClasses_iff C (eC x).val).1 (eC x).prop
  have hz := (nativeCoeff_zero_iff_boundary (finiteToPrimaryCoeff A p r) hC hB x z hze).1 hx
  obtain ⟨s,hrs,hs⟩ := primaryCocycle_eventual_boundary A p r z hz
  have hT := repTorsion_locallyConstant A (p^s) hA
  exact ⟨s,hrs,(nativeCoeff_zero_iff_boundary (finiteToFiniteCoeff A p r s hrs) hC hT x z hze).2 hs⟩

end NativePrimaryH1

section NativePrimaryDirectLimit

open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

set_option backward.isDefEq.respectTransparency false in
theorem nativeCoeffMap_id_int (A : Rep ℤ G) :
    nativeCoeffMap (𝟙 A) = 𝟙 (nativeH1 A) := by
  have h : discreteTopHom (f := (ContinuousMonoidHom.id G : G →* G)) (𝟙 A : A ⟶ A) =
      (𝟙 (discreteTopRep A)) := by
    ext
    rfl
  unfold nativeCoeffMap
  rw [h]
  exact _root_.ContinuousCohomology.map_id _ _

theorem nativeCoeffMap_comp_int {A B C : Rep ℤ G} (f : A ⟶ B) (g : B ⟶ C) :
    nativeCoeffMap f ≫ nativeCoeffMap g = nativeCoeffMap (f ≫ g) := by
  unfold nativeCoeffMap
  rw [← _root_.ContinuousCohomology.map_comp]
  rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem finiteToFiniteCoeff_id (A : Rep ℤ G) (p n : ℕ) :
    finiteToFiniteCoeff A p n n le_rfl = 𝟙 (repTorsion A (p^n)) := by
  apply Rep.hom_ext
  apply DFunLike.ext
  intro x
  exact Subtype.ext rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem finiteToFiniteCoeff_comp (A : Rep ℤ G) (p i j k : ℕ)
    (hij : i ≤ j) (hjk : j ≤ k) :
    finiteToFiniteCoeff A p i j hij ≫ finiteToFiniteCoeff A p j k hjk =
      finiteToFiniteCoeff A p i k (hij.trans hjk) := by
  apply Rep.hom_ext
  apply DFunLike.ext
  intro x
  exact Subtype.ext rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem finiteToPrimaryCoeff_comp (A : Rep ℤ G) (p i j : ℕ) (hij : i ≤ j) :
    finiteToFiniteCoeff A p i j hij ≫ finiteToPrimaryCoeff A p j =
      finiteToPrimaryCoeff A p i := by
  apply Rep.hom_ext
  apply DFunLike.ext
  intro x
  exact Subtype.ext rfl

abbrev primaryLevel (A : Rep ℤ G) (p n : ℕ) : TopModuleCat ℤ :=
  nativeH1 (repTorsion A (p^n))

abbrev primaryTransition (A : Rep ℤ G) (p i j : ℕ) (hij : i ≤ j) :
    primaryLevel A p i →ₗ[ℤ] primaryLevel A p j :=
  (nativeCoeffMap (finiteToFiniteCoeff A p i j hij)).hom.toLinearMap

instance primaryDirected (A : Rep ℤ G) (p : ℕ) :
    DirectedSystem (fun n => (primaryLevel A p n : Type)) (primaryTransition A p · · ·) where
  map_self := by
    intro i x
    have h := nativeCoeffMap_id_int (repTorsion A (p^i))
    rw [← finiteToFiniteCoeff_id A p i] at h
    exact congrArg (fun f : primaryLevel A p i ⟶ primaryLevel A p i => f x) h
  map_map := by
    intro k j i hij hjk x
    have h := nativeCoeffMap_comp_int (finiteToFiniteCoeff A p i j hij)
      (finiteToFiniteCoeff A p j k hjk)
    rw [finiteToFiniteCoeff_comp] at h
    exact congrArg (fun f : primaryLevel A p i ⟶ primaryLevel A p k => f x) h

abbrev primaryLevelLimit (A : Rep ℤ G) (p : ℕ) :=
  DirectLimit (fun n => (primaryLevel A p n : Type)) (primaryTransition A p)

def primaryNativeLimitMap (A : Rep ℤ G) (p : ℕ) :
    primaryLevelLimit A p →+ nativeH1 (primaryPointRep A p) :=
  (DirectLimit.Module.lift ℤ ℕ (fun n => (primaryLevel A p n : Type)) (primaryTransition A p)
    (fun n => (nativeCoeffMap (finiteToPrimaryCoeff A p n)).hom.toLinearMap) (by
    intro i j h x
    have e := nativeCoeffMap_comp_int (finiteToFiniteCoeff A p i j h) (finiteToPrimaryCoeff A p j)
    rw [finiteToPrimaryCoeff_comp] at e
    exact congrArg (fun f : primaryLevel A p i ⟶ nativeH1 (primaryPointRep A p) => f x) e)).toAddMonoidHom

def primaryNativeLimitEquiv [CompactSpace G] (A : Rep ℤ G) (p : ℕ)
    (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a)) :
    primaryLevelLimit A p ≃+ nativeH1 (primaryPointRep A p) := by
  let f := primaryNativeLimitMap A p
  refine AddEquiv.ofBijective f ⟨?_,?_⟩
  · have h0 (y : primaryLevelLimit A p) : f y = 0 → y = 0 := by
      refine Quotient.inductionOn y ?_
      rintro ⟨i,x⟩ hx
      have hx₀ : nativeCoeffMap (finiteToPrimaryCoeff A p i) x = 0 := hx
      obtain ⟨j,hij,hx'⟩ := primary_nativeH1_eventually_zero A p hA i x hx₀
      change DirectLimit.Module.of ℤ ℕ (fun n => (primaryLevel A p n : Type))
          (primaryTransition A p) i x = 0
      rw [← DirectLimit.Module.of_f (i := i) (j := j) (hij := hij),
        show primaryTransition A p i j hij x = 0 from hx',map_zero]
    intro y z hyz
    exact sub_eq_zero.mp (h0 (y-z) (by rw [map_sub,hyz,sub_self]))
  · intro y
    obtain ⟨n,x,hx⟩ := primary_nativeH1_from_finite A p hA y
    exact ⟨DirectLimit.Module.of ℤ ℕ (fun n => (primaryLevel A p n : Type))
      (primaryTransition A p) n x,hx⟩

/-- The continuous H¹ of geometric p-primary elliptic points is the finite-level H¹ direct limit. -/
def ellipticNativePrimaryH1Comparison {F : IntermediateField ℚ ℂ} [NumberField F]
    (W : WeierstrassCurve F) (p : ℕ) :
    primaryLevelLimit (pointRep W) p ≃+ nativeH1 (primaryPointRep (pointRep W) p) :=
  primaryNativeLimitEquiv (pointRep W) p (locallyConstant_pointOrbit W)

end NativePrimaryDirectLimit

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

local instance selmerLevelAddCommGroup (W : WeierstrassCurve F) (p n : ℕ) :
    AddCommGroup (selmerLevel F W p n) :=
  inferInstanceAs (AddCommGroup ↥(pointSelmerN F W (p^n)))

local instance selmerLevelModule (W : WeierstrassCurve F) (p n : ℕ) :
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
