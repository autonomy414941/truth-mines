module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Kummer
public import Mathlib.Algebra.Colimit.DirectLimit
public import Mathlib.GroupTheory.Torsion

/-!
# Native continuous cohomology of primary torsion

For compact Galois groups with locally constant orbit maps, continuous H¹
with primary point coefficients is the directed limit of the finite-level
H¹ groups. Both the finite descent of cocycles and eventual vanishing of
boundaries follow from compactness and the definition of primary torsion.
-/

@[expose] public noncomputable section

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer

open Filter CategoryTheory
open scoped Classical Topology WeierstrassCurve.Affine
open TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.Transcendence

section PrimaryCoefficients

/-- Mathlib's primary component, viewed in the representation's integral module structure. -/
def primaryPointModule {A : Type} [AddCommGroup A] [M : Module ℤ A] (p : ℕ) : Submodule ℤ A :=
  @Eq.ndrec (Module ℤ A) (AddCommGroup.toIntModule A)
    (fun m => @Submodule ℤ A _ _ m)
    (AddCommGroup.primaryComponent A p).toIntSubmodule M (Subsingleton.elim _ _)

theorem mem_primaryPointModule_iff {A : Type} [AddCommGroup A] [M : Module ℤ A]
    {p : ℕ} {x : A} : x ∈ primaryPointModule p ↔ ∃ n : ℕ, p^n • x = 0 := by
  have hm : AddCommGroup.toIntModule A = M := Subsingleton.elim _ _
  cases hm
  rfl

theorem primaryPointModule_stable {G : Type} [Group G] (A : Rep ℤ G) (p : ℕ) :
    ∀ g, primaryPointModule (A := A) p ≤ (primaryPointModule (A := A) p).comap (A.ρ g) := by
  intro g x hx
  obtain ⟨n,hn⟩ := mem_primaryPointModule_iff.mp hx
  refine mem_primaryPointModule_iff.mpr ⟨n,?_⟩
  rw [← map_nsmul,hn,map_zero]

abbrev primaryPointRep {G : Type} [Group G] (A : Rep ℤ G) (p : ℕ) : Rep ℤ G :=
  A.subrepresentation (primaryPointModule p) (primaryPointModule_stable A p)

theorem primaryPointMap_bounded {X A : Type} [TopologicalSpace X] [CompactSpace X]
    [AddCommGroup A] [Module ℤ A] (p : ℕ) (f : X → primaryPointModule (A := A) p)
    (hf : IsLocallyConstant f) :
    ∃ n : ℕ, ∀ x, p^n • (f x).val = 0 := by
  let : Fintype (Set.range f) := hf.range_finite.fintype
  let N : Set.range f → ℕ := fun y => Classical.choose (mem_primaryPointModule_iff.mp y.val.prop)
  refine ⟨Finset.univ.sup N, fun x => ?_⟩
  let y : Set.range f := ⟨f x, x, rfl⟩
  have he : N y ≤ Finset.univ.sup N := Finset.le_sup (Finset.mem_univ y)
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le he
  have hy : p^(N y) • (f x).val = 0 := Classical.choose_spec (mem_primaryPointModule_iff.mp y.val.prop)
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
    fun x hx => mem_primaryPointModule_iff.mpr ⟨n,hx⟩
  refine Rep.ofHom ⟨Submodule.inclusion h, ?_⟩
  intro g
  apply DFunLike.ext
  intro x
  exact Subtype.ext rfl

theorem primaryPointRep_locallyConstant {G : Type} [Group G] [TopologicalSpace G]
    (A : Rep ℤ G) (p : ℕ) (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a)) :
    ∀ b : primaryPointRep A p, IsLocallyConstant (fun g : G => (primaryPointRep A p).ρ g b) :=
  fun b => IsLocallyConstant.desc _ Subtype.val (hA b.val) Subtype.val_injective

theorem primary_nativeH1_from_finite {G : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (A : Rep ℤ G) (p : ℕ)
    (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a)) (x : nativeH1 (primaryPointRep A p)) :
    ∃ n : ℕ, ∃ u : nativeH1 (repTorsion A (p^n)), nativeCoeffMap (finiteToPrimaryCoeff A p n) u = x := by
  let B := primaryPointRep A p
  have hB := primaryPointRep_locallyConstant A p hA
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
  obtain ⟨k,hk⟩ := mem_primaryPointModule_iff.mp a.prop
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
  have hB := primaryPointRep_locallyConstant A p hA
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

end TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer
