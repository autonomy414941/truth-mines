module

public import TruthMines.Core.NumberTheory.PadicHodge.ContinuousH1Limit

/-!
# Continuity of degree-one Galois cohomology with finite coefficients

The general inverse-limit comparison is proved here on continuous
cocycle representatives and related to native continuous cohomology.
-/

@[expose] public noncomputable section

namespace TruthMines.Core.NumberTheory.PadicHodge

open CategoryTheory groupCohomology
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

section FiniteSystems

variable (T : ℕ → Type) (p : ∀ n, T (n+1) → T n)

/-- Backward transport through a sequential system. -/
def sequenceDown {i j : ℕ} (h : i ≤ j) : T j → T i :=
  Nat.leRecOn (C := fun j => T j → T i) h (fun {k} f => f ∘ p k) id

@[simp] theorem sequenceDown_refl (i : ℕ) (a : T i) :
    sequenceDown T p (le_refl i) a = a := by simp [sequenceDown, Nat.leRecOn_self]

@[simp] theorem sequenceDown_step {i j : ℕ} (h : i ≤ j) (a : T (j+1)) :
    sequenceDown T p (Nat.le_succ_of_le h) a = sequenceDown T p h (p j a) := by
  simp [sequenceDown, Nat.leRecOn_succ h]

theorem sequenceDown_trans {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) (a : T k) :
    sequenceDown T p hij (sequenceDown T p hjk a) = sequenceDown T p (hij.trans hjk) a := by
  induction hjk with
  | refl => simp
  | @step k h ih =>
    rw [sequenceDown_step _ _ h, sequenceDown_step _ _ (hij.trans h)]
    exact ih (p k a)

/-- Nonempty finite sets with compatible downward maps admit a compatible
sequence. Surjectivity of the downward maps is not required. -/
theorem exists_compatible_of_finite [∀ n, Finite (T n)] [∀ n, Nonempty (T n)] :
    ∃ x : ∀ n, T n, ∀ n, p n (x (n+1)) = x n := by
  obtain ⟨x,hx⟩ := exists_seq_forall_proj_of_forall_finite (sequenceDown T p)
    (fun i a => sequenceDown_refl T p i a) (fun i j k hij hjk a => @sequenceDown_trans T p i j k hij hjk a) (fun _ _ => Set.toFinite _)
  exact ⟨x, fun n => by simpa using hx (Nat.le_succ n)⟩

end FiniteSystems

section Cochains

variable {k G : Type} [CommRing k] [TopologicalSpace k] [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G]
variable {X Y : TopRep k G}

/-- Continuous cocycle map induced by a continuous equivariant coefficient map. -/
def coefficientCocycleMap (f : X ⟶ Y) (z : topologicalCocycles X) :
    topologicalCocycles Y :=
  ⟨mapCocycles₁ (MonoidHom.id G) (underlyingHom (ContinuousMonoidHom.id G) f) z.val, by
    change Continuous (mapCocycles₁ (MonoidHom.id G)
      (underlyingHom (ContinuousMonoidHom.id G) f) z.val : G → Y)
    rw [coe_mapCocycles₁]
    exact f.hom.toContinuousLinearMap.continuous.comp z.prop⟩

omit [IsTopologicalGroup G] in
@[simp] theorem coefficientCocycleMap_apply (f : X ⟶ Y) (z : topologicalCocycles X) (g : G) :
    (coefficientCocycleMap f z).val g = f.hom (z.val g) := rfl

omit [IsTopologicalGroup G] in
theorem mapTopological_classMk (f : X ⟶ Y) (z : topologicalCocycles X) :
    mapTopological (ContinuousMonoidHom.id G) f (topologicalClassMk X z) =
      topologicalClassMk Y (coefficientCocycleMap f z) := by
  apply Subtype.ext
  exact H1π_comp_map_apply _ _ _

/-- The continuous coboundary of a coefficient. -/
def continuousBoundary (X : TopRep k G)
    (hact : Continuous (fun z : G × X => X.ρ z.1 z.2)) (a : X) :
    topologicalCocycles X :=
  ⟨⟨d₀₁ (underlyingRep X) a, d₀₁_apply_mem_cocycles₁ _⟩,
    (hact.comp (continuous_id.prodMk continuous_const)).sub continuous_const⟩

omit [IsTopologicalGroup G] in
@[simp] theorem continuousBoundary_apply (X : TopRep k G)
    (hact : Continuous (fun z : G × X => X.ρ z.1 z.2)) (a : X) (g : G) :
    (continuousBoundary X hact a).val g = X.ρ g a - a := rfl

omit [IsTopologicalGroup G] in
theorem topologicalClassMk_boundary (X : TopRep k G)
    (hact : Continuous (fun z : G × X => X.ρ z.1 z.2)) (a : X) :
    topologicalClassMk X (continuousBoundary X hact a) = 0 := by
  apply Subtype.ext
  exact (H1π_eq_zero_iff _).2 ⟨a,rfl⟩

omit [IsTopologicalGroup G] in
theorem topologicalClassMk_eq_iff (z w : topologicalCocycles X) :
    topologicalClassMk X z = topologicalClassMk X w ↔
      ∃ a : X, ∀ g : G, z.val g - w.val g = X.ρ g a - a := by
  rw [Subtype.ext_iff]
  change H1π _ z.val = H1π _ w.val ↔ _
  rw [H1π_eq_iff]
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨a,fun g => (congrFun ha g).symm⟩
  · rintro ⟨a,ha⟩
    exact ⟨a,funext fun g => (ha g).symm⟩

omit [IsTopologicalGroup G] in
theorem topologicalClassMk_eq_zero_iff (z : topologicalCocycles X) :
    topologicalClassMk X z = 0 ↔
      ∃ a : X, ∀ g : G, z.val g = X.ρ g a - a := by
  rw [← map_zero (topologicalClassMk X), topologicalClassMk_eq_iff]
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨a, fun g => by have h := ha g; change z.val g - (0 : X) = _ at h; simpa using h⟩
  · rintro ⟨a,ha⟩
    exact ⟨a, fun g => by change z.val g - (0 : X) = _; rw [sub_zero, ha]⟩

end Cochains

section Comparison

variable {k G : Type} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (A : ℕ → Rep.{0,0,0} k G) (q : ∀ n, A (n+1) ⟶ A n)

/-- Discrete stage of a coefficient tower. -/
abbrev discreteStage (n : ℕ) := discreteTopRep (A n)

/-- Transition between discrete stages. -/
abbrev stageHom (n : ℕ) : discreteStage A (n+1) ⟶ discreteStage A n :=
  discreteTopHom (f := MonoidHom.id G) (X := A (n+1)) (Y := A n) (q n)

/-- Inhomogeneous class inverse limit. -/
def stageClassLimit :=
  compatibleSequences (fun n => (topologicalClasses (discreteStage A n) : Type))
    (fun n => mapTopological (ContinuousMonoidHom.id G) (stageHom A q n))

omit [IsTopologicalGroup G] in
theorem projectedClass_compatible (x : topologicalClasses (limitTopRep A q)) (n : ℕ) :
    mapTopological (ContinuousMonoidHom.id G) (stageHom A q n)
      (mapTopological (ContinuousMonoidHom.id G) (limitTopProjection A q (n+1)) x) =
    mapTopological (ContinuousMonoidHom.id G) (limitTopProjection A q n) x := by
  obtain ⟨z,rfl⟩ := topologicalClassMk_surjective _ x
  rw [mapTopological_classMk, mapTopological_classMk, mapTopological_classMk]
  apply congrArg (topologicalClassMk (discreteStage A n))
  apply Subtype.ext
  apply Subtype.ext
  funext g
  change (q n).hom ((z.val g).val (n+1)) = (z.val g).val n
  exact (z.val g).prop n

/-- The linear map to the product of the stage classes. -/
def projectedClassSequence :
    topologicalClasses (limitTopRep A q) →ₗ[k] (∀ n, topologicalClasses (discreteStage A n)) :=
  LinearMap.pi (fun n => (mapTopological (X := limitTopRep A q) (Y := discreteStage A n)
    (ContinuousMonoidHom.id G) (limitTopProjection A q n) :
      topologicalClasses (limitTopRep A q) →ₗ[k] topologicalClasses (discreteStage A n)))

omit [IsTopologicalGroup G] in
theorem projectedClassSequence_mem (x : topologicalClasses (limitTopRep A q)) :
    projectedClassSequence A q x ∈ stageClassLimit A q :=
  projectedClass_compatible A q x

/-- Every class on the coefficient limit projects to a compatible sequence of classes. -/
def limitClassMap : topologicalClasses (limitTopRep A q) →ₗ[k] stageClassLimit A q :=
  (projectedClassSequence A q).codRestrict (stageClassLimit A q) (projectedClassSequence_mem A q)

omit [IsTopologicalGroup G] in
@[simp] theorem limitClassMap_apply (x : topologicalClasses (limitTopRep A q)) (n : ℕ) :
    (limitClassMap A q x).val n = mapTopological (ContinuousMonoidHom.id G)
      (limitTopProjection A q n) x := rfl

variable (horbit : ∀ n (a : A n), IsLocallyConstant (fun g : G => (A n).ρ g a))

omit [IsTopologicalGroup G] in
include horbit in
/-- Correct a chosen representative at the next stage by a lifted coboundary. -/
theorem liftClassRepresentative
    (hq : ∀ n, Function.Surjective (q n).hom)
    (x : stageClassLimit A q) (n : ℕ)
    (z : topologicalCocycles (discreteStage A n))
    (hz : topologicalClassMk _ z = x.val n) :
    ∃ w : topologicalCocycles (discreteStage A (n+1)),
      topologicalClassMk _ w = x.val (n+1) ∧ coefficientCocycleMap (stageHom A q n) w = z := by
  obtain ⟨w,hw⟩ := topologicalClassMk_surjective _ (x.val (n+1))
  have hclass : topologicalClassMk _ (coefficientCocycleMap (stageHom A q n) w) =
      topologicalClassMk _ z := by rw [← mapTopological_classMk, hw, x.prop n, hz]
  obtain ⟨a,ha⟩ := (topologicalClassMk_eq_iff _ _).1 hclass
  obtain ⟨b,hb⟩ := hq n a
  let v := continuousBoundary (discreteStage A (n+1))
    (discreteTopRep_action_continuous _ (horbit (n+1))) b
  refine ⟨w-v, ?_, ?_⟩
  · have hv : topologicalClassMk (discreteStage A (n+1)) v = 0 :=
      topologicalClassMk_boundary _ _ _
    calc
      topologicalClassMk (discreteStage A (n+1)) (w-v) =
          topologicalClassMk (discreteStage A (n+1)) w - topologicalClassMk (discreteStage A (n+1)) v :=
        map_sub (topologicalClassMk (discreteStage A (n+1))) w v
      _ = x.val (n+1) := by rw [hv, sub_zero, hw]
  · apply Subtype.ext
    ext g
    change (q n).hom (w.val g - v.val g) = z.val g
    rw [map_sub]
    change (q n).hom (w.val g) - (q n).hom ((A (n+1)).ρ g b - b) = z.val g
    rw [map_sub]
    have e := LinearMap.congr_fun ((q n).hom.isIntertwining' g) b
    change (q n).hom ((A (n+1)).ρ g b) = (A n).ρ g ((q n).hom b) at e
    rw [e, hb]
    let a' : A n := a
    have e' := ha g
    change (q n).hom (w.val g) - (show A n from z.val g) = (A n).ρ g a' - a' at e'
    change (q n).hom (w.val g) - ((A n).ρ g a' - a') = (show A n from z.val g)
    rw [sub_eq_iff_eq_add] at e'
    rw [e']
    abel

/-- Compatible representatives for every compatible sequence of cohomology classes. -/
def liftClassSequence (hq : ∀ n, Function.Surjective (q n).hom)
    (x : stageClassLimit A q) :
    ∀ n, {z : topologicalCocycles (discreteStage A n) // topologicalClassMk _ z = x.val n}
  | 0 => ⟨(topologicalClassMk_surjective _ (x.val 0)).choose,
      (topologicalClassMk_surjective _ (x.val 0)).choose_spec⟩
  | n+1 =>
      let z := liftClassSequence hq x n
      let e := liftClassRepresentative A q horbit hq x n z.val z.prop
      ⟨e.choose, e.choose_spec.1⟩

omit [IsTopologicalGroup G] in
include horbit in
theorem liftClassSequence_compatible (hq : ∀ n, Function.Surjective (q n).hom)
    (x : stageClassLimit A q) (n : ℕ) :
    coefficientCocycleMap (stageHom A q n) (liftClassSequence A q horbit hq x (n+1)).val =
      (liftClassSequence A q horbit hq x n).val := by
  rw [liftClassSequence.eq_2]
  exact (liftClassRepresentative A q horbit hq x n (liftClassSequence A q horbit hq x n).val
    (liftClassSequence A q horbit hq x n).prop).choose_spec.2

/-- A compatible family of continuous cocycles combines into a continuous
cocycle with values in the actual topological inverse limit. -/
def assembleCocycles (z : ∀ n, topologicalCocycles (discreteStage A n))
    (hz : ∀ n, coefficientCocycleMap (stageHom A q n) (z (n+1)) = z n) :
    topologicalCocycles (limitTopRep A q) := by
  let c : G → limitTopRep A q := fun g => ⟨fun n => (z n).val g, fun n =>
    congrArg (fun z : topologicalCocycles (discreteStage A n) => z.val g) (hz n)⟩
  refine ⟨⟨c, ?_⟩, ?_⟩
  · rw [mem_cocycles₁_iff]
    intro g h
    apply Subtype.ext
    funext n
    exact (mem_cocycles₁_iff _).1 (z n).val.prop g h
  · refine Continuous.subtype_mk (f := fun g : G =>
      fun n => (show discreteStage A n from (z n).val g)) ?_ _
    exact continuous_pi (A := fun n => (discreteStage A n : Type)) fun n => (z n).prop

omit [IsTopologicalGroup G] in
theorem assembleCocycles_proj (z : ∀ n, topologicalCocycles (discreteStage A n))
    (hz : ∀ n, coefficientCocycleMap (stageHom A q n) (z (n+1)) = z n) (n : ℕ) :
    coefficientCocycleMap (limitTopProjection A q n) (assembleCocycles A q z hz) = z n := by
  apply Subtype.ext
  ext g
  rfl

omit [IsTopologicalGroup G] in
include horbit in
theorem limitClassMap_surjective (hq : ∀ n, Function.Surjective (q n).hom) :
    Function.Surjective (limitClassMap A q) := by
  intro x
  let z := liftClassSequence A q horbit hq x
  let c := assembleCocycles A q (fun n => (z n).val) (liftClassSequence_compatible A q horbit hq x)
  refine ⟨topologicalClassMk _ c, ?_⟩
  apply Subtype.ext
  funext n
  rw [limitClassMap_apply, mapTopological_classMk, assembleCocycles_proj]
  exact (z n).prop

/-- Finite-stage coboundary witnesses in a compatible family. -/
def boundaryWitness (z : topologicalCocycles (limitTopRep A q)) (n : ℕ) :=
  {a : A n // ∀ g : G, (z.val g).val n = (A n).ρ g a - a}

/-- Restriction of a coboundary witness along the coefficient transition. -/
def boundaryWitnessDown (z : topologicalCocycles (limitTopRep A q)) (n : ℕ) :
    boundaryWitness A q z (n+1) → boundaryWitness A q z n :=
  fun a => ⟨(q n).hom a.val, fun g => by
    rw [← (z.val g).prop n, a.prop g]
    change (q n).hom ((A (n+1)).ρ g a.val - a.val) = (A n).ρ g ((q n).hom a.val) - (q n).hom a.val
    rw [map_sub]
    have e := LinearMap.congr_fun ((q n).hom.isIntertwining' g) a.val
    exact congrArg (fun t => t - (q n).hom a.val) e⟩

omit [IsTopologicalGroup G] in
/-- If every stage of a continuous class is zero then the class is zero. -/
theorem limitClassMap_eq_zero [∀ n, Finite (A n)]
    (x : topologicalClasses (limitTopRep A q)) (hx : limitClassMap A q x = 0) : x = 0 := by
  obtain ⟨z,rfl⟩ := topologicalClassMk_surjective _ x
  have hzero (n : ℕ) :
      topologicalClassMk _ (coefficientCocycleMap (limitTopProjection A q n) z) = 0 := by
    rw [← mapTopological_classMk]
    exact congrArg (fun x : stageClassLimit A q => x.val n) hx
  let (n : ℕ) : Finite (boundaryWitness A q z n) := Finite.of_injective Subtype.val Subtype.val_injective
  let (n : ℕ) : Nonempty (boundaryWitness A q z n) := by
    obtain ⟨a,ha⟩ := (topologicalClassMk_eq_zero_iff _).1 (hzero n)
    exact ⟨⟨a,ha⟩⟩
  obtain ⟨a,ha⟩ := exists_compatible_of_finite (boundaryWitness A q z) (boundaryWitnessDown A q z)
  let b : limitTopRep A q := ⟨fun n => (a n).val, fun n => congrArg Subtype.val (ha n)⟩
  apply (topologicalClassMk_eq_zero_iff _).2
  refine ⟨b, fun g => ?_⟩
  apply Subtype.ext
  funext n
  exact (a n).prop g

omit [IsTopologicalGroup G] in
theorem limitClassMap_injective [∀ n, Finite (A n)] :
    Function.Injective (limitClassMap A q) :=
  (LinearMap.ker_eq_bot).1 (by
    ext x
    change limitClassMap A q x = 0 ↔ x = 0
    exact ⟨limitClassMap_eq_zero A q x, fun e => by rw [e,map_zero]⟩)

end Comparison

end TruthMines.Core.NumberTheory.PadicHodge
