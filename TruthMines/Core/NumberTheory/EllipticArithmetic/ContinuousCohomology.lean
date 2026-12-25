module

public import Mathlib.RepresentationTheory.Homological.ContCohomology.Functoriality
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Continuous first cohomology and inflation–restriction

The public maps act on Mathlib's `continuousCohomology 1`. To prove exactness
for discrete coefficients, evaluate a homogeneous invariant cocycle at
`(1, g)` and identify its class with the class of a locally constant
inhomogeneous cocycle. The comparison respects Mathlib's induced maps,
so the abstract degree-one inflation–restriction sequence applies. Under joint
continuity of the action on the group times the coefficient module,
`topologicalH1Comparison` identifies native first cohomology with classes
represented by continuous cocycles for the actual coefficient topology.
`nativeH1_map_eq_zero_iff` reads the vanishing of an induced class on a
locally constant cocycle representing it.

See Fontaine and Ouyang, *Theory of p-adic Galois Representations*, Proposition 0.107.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

universe u

section AlgebraicComparison

open CategoryTheory Rep Representation groupCohomology

variable {k G H : Type u} [CommRing k] [Group G] [Group H]
  [TopologicalSpace G] [TopologicalSpace H]

/-- Locally constant cocycles, with the coefficient module viewed as discrete. -/
def locallyConstantCocycles (A : Rep k G) : Submodule k (cocycles₁ A) where
  carrier := {z | IsLocallyConstant (z : G → A)}
  zero_mem' := IsLocallyConstant.zero
  add_mem' ha hb := ha.add hb
  smul_mem' a _z hz := hz.comp (fun x => a • x)

/-- Continuous degree-one cohomology, canonically inside abstract H¹. -/
def continuousClasses (A : Rep k G) : Submodule k (H1 A) :=
  (locallyConstantCocycles A).map (H1π A).hom

/-- Canonical surjection from locally constant cocycles onto continuous degree-one classes. -/
def continuousClassMk (A : Rep k G) : locallyConstantCocycles A →ₗ[k] continuousClasses A :=
  ((H1π A).hom.comp (locallyConstantCocycles A).subtype).codRestrict _
    (fun z => ⟨z.val, z.prop, rfl⟩)

theorem continuousClassMk_surjective (A : Rep k G) :
    Function.Surjective (continuousClassMk A) := by
  intro x
  obtain ⟨z, hz, he⟩ := x.prop
  exact ⟨⟨z, hz⟩, Subtype.ext he⟩

theorem mem_continuousClasses_iff (A : Rep k G) (x : H1 A) :
    x ∈ continuousClasses A ↔ ∃ z : cocycles₁ A, IsLocallyConstant (z : G → A) ∧ H1π A z = x :=
  Iff.rfl

theorem map_mem_continuousClasses (f : G →* H) (hf : Continuous f)
    {A : Rep k H} {B : Rep k G} (φ : res f A ⟶ B)
    {x : H1 A} (hx : x ∈ continuousClasses A) :
    groupCohomology.map f φ 1 x ∈ continuousClasses B := by
  obtain ⟨z,hz,rfl⟩ := (mem_continuousClasses_iff A x).1 hx
  refine ⟨mapCocycles₁ f φ z, ?_, ?_⟩
  · change IsLocallyConstant (mapCocycles₁ f φ z : G → B)
    rw [coe_mapCocycles₁]
    exact (hz.comp_continuous hf).comp φ.hom.toLinearMap
  · exact (H1π_comp_map_apply f φ z).symm

/-- Functoriality on continuous classes for a continuous group homomorphism. -/
def mapContinuous (f : G →* H) (hf : Continuous f)
    {A : Rep k H} {B : Rep k G} (φ : res f A ⟶ B) :
    continuousClasses A →ₗ[k] continuousClasses B :=
  ((groupCohomology.map f φ 1).hom.comp (continuousClasses A).subtype).codRestrict _
    (fun x => map_mem_continuousClasses f hf φ x.prop)

private theorem coboundary_locallyConstant (A : Rep k G)
    (horbit : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a))
    {z : G → A} (hz : z ∈ coboundaries₁ A) : IsLocallyConstant z := by
  obtain ⟨a,ha⟩ := hz
  subst z
  exact (horbit a).sub (IsLocallyConstant.const a)

theorem cocycle_locallyConstant_iff_class (A : Rep k G)
    (horbit : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a))
    (z : cocycles₁ A) :
    H1π A z ∈ continuousClasses A ↔ IsLocallyConstant (z : G → A) := by
  constructor
  · intro h
    obtain ⟨z',hz',he⟩ := (mem_continuousClasses_iff A (H1π A z)).1 h
    have hd := coboundary_locallyConstant A horbit ((H1π_eq_iff z z').1 he.symm)
    convert hd.add hz' using 1
    ext g
    exact (sub_add_cancel _ _).symm
  · intro h
    exact ⟨z,h,rfl⟩

variable (A : Rep k G) (N : Subgroup G) [N.Normal]

/-- The inflation on continuous H¹. The quotient carries its quotient topology. -/
private def inflation :
    continuousClasses (A.quotientToInvariants N) →ₗ[k] continuousClasses A :=
  mapContinuous (QuotientGroup.mk' N) QuotientGroup.continuous_mk
    (Rep.ofHom (A.ρ.quotientToInvariants_lift N))

/-- The restriction on continuous H¹ to the normal subgroup. -/
private def restriction :
    continuousClasses A →ₗ[k] continuousClasses (res N.subtype A) :=
  mapContinuous N.subtype continuous_subtype_val (𝟙 _)

private theorem inflation_injective : Function.Injective (inflation A N) := by
  intro x y h
  apply Subtype.ext
  exact (ModuleCat.mono_iff_injective (H1InfRes A N).f).1 inferInstance
    (congrArg Subtype.val h)

private theorem continuous_of_inflation_continuous
    (horbit : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a))
    {x : H1 (A.quotientToInvariants N)}
    (hx : (H1InfRes A N).f x ∈ continuousClasses A) :
    x ∈ continuousClasses (A.quotientToInvariants N) := by
  induction x using H1_induction_on with
  | h z =>
      let φ : res (QuotientGroup.mk' N) (A.quotientToInvariants N) ⟶ A :=
        Rep.ofHom (A.ρ.quotientToInvariants_lift N)
      have e : (H1InfRes A N).f (H1π _ z) =
          H1π A (mapCocycles₁ (QuotientGroup.mk' N) φ z) :=
        H1π_comp_map_apply _ φ z
      rw [e] at hx
      have hc := (cocycle_locallyConstant_iff_class A horbit _).1 hx
      refine ⟨z, ?_, rfl⟩
      have hpre : IsLocallyConstant ((z : G ⧸ N → A.quotientToInvariants N) ∘
          (QuotientGroup.mk : G → G ⧸ N)) := by
        apply IsLocallyConstant.desc _ Subtype.val _ Subtype.val_injective
        rw [coe_mapCocycles₁] at hc
        exact hc
      intro U
      exact (QuotientGroup.isQuotientMap_mk N).isOpen_preimage.1 (hpre U)

/-- Continuous inflation–restriction in degree one, with no finiteness
restriction on the discrete coefficient module. -/
private theorem inflation_restriction_exact
    (horbit : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a)) :
    Function.Exact (inflation A N) (restriction A N) := by
  have he : Function.Exact (H1InfRes A N).f (H1InfRes A N).g :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 (H1InfRes_exact A N)
  intro x
  constructor
  · intro hx
    have hx' : (H1InfRes A N).g x.val = 0 := congrArg Subtype.val hx
    obtain ⟨y,hy⟩ := (he _).1 hx'
    refine ⟨⟨y, continuous_of_inflation_continuous A N horbit (by simpa only [hy] using x.prop)⟩, ?_⟩
    exact Subtype.ext hy
  · rintro ⟨y,rfl⟩
    exact Subtype.ext ((he _).2 ⟨y.val,rfl⟩)

end AlgebraicComparison

section GeneralDiscreteLift

open CategoryTheory TopRep ContRepresentation

universe v w
variable {k : Type u} {G : Type v} [CommRing k] [TopologicalSpace k] [Group G]
  [TopologicalSpace G]

/-- The underlying algebraic representation of a topological representation. -/
abbrev underlyingRep (A : TopRep.{w,u,v} k G) : Rep.{w,u,v} k G :=
  Rep.of A.ρ.toRepresentation

variable [DiscreteTopology k]

/-- Equip a representation over a discrete coefficient ring with the
discrete topology on its coefficient module. -/
def discreteTopRep (A : Rep.{w,u,v} k G) : TopRep.{w,u,v} k G := by
  letI : TopologicalSpace A.V := ⊥
  letI : DiscreteTopology A.V := ⟨rfl⟩
  letI : ContinuousSMul k A.V := ⟨continuous_of_discreteTopology⟩
  refine TopRep.of (X := A.V)
    ⟨{toFun := fun g => ⟨A.ρ g, continuous_of_discreteTopology⟩,
       map_one' := ?_, map_mul' := ?_}⟩
  · ext x
    change A.ρ 1 x = x
    rw [map_one]
    rfl
  · intro x y
    ext a
    change A.ρ (x*y) a = A.ρ x (A.ρ y a)
    rw [map_mul]
    rfl

instance (A : Rep.{w,u,v} k G) : DiscreteTopology (discreteTopRep A) := ⟨rfl⟩

theorem discreteTopRep_action_continuous (A : Rep.{w,u,v} k G)
    (horbit : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a)) :
    Continuous (fun z : G × discreteTopRep A => (discreteTopRep A).ρ z.1 z.2) :=
  continuous_prod_of_discrete_right.2 (fun a =>
    (show IsLocallyConstant (fun g => (discreteTopRep A).ρ g a) from horbit a).continuous)

/-- Regard an equivariant linear map of discrete modules as a morphism
of topological representations. -/
def discreteTopHom {H : Type v} [Group H] {f : H →* G} {X : Rep.{w,u,v} k G} {Y : Rep.{w,u,v} k H}
    (φ : Rep.res f X ⟶ Y) : TopRep.res f (discreteTopRep X) ⟶ discreteTopRep Y := by
  let ℓ : TopRep.res f (discreteTopRep X) →L[k] discreteTopRep Y :=
    ⟨φ.hom.toLinearMap, continuous_of_discreteTopology⟩
  let η : (TopRep.res f (discreteTopRep X)).ρ →ⁱL (discreteTopRep Y).ρ :=
    ⟨ℓ, fun g => ContinuousLinearMap.ext
      (LinearMap.congr_fun (φ.hom.isIntertwining' g))⟩
  exact ConcreteCategory.ofHom (C := TopRep.{w,u,v} k H)
    (X := TopRep.res f (discreteTopRep X)) (Y := discreteTopRep Y) η

end GeneralDiscreteLift

section NativeContinuous

open CategoryTheory TopRep ContRepresentation
open scoped Topology

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G]

/-- Inhomogeneous cocycles continuous for the actual coefficient topology. -/
def topologicalCocycles (A : TopRep k G) : Submodule k
    (groupCohomology.cocycles₁ (underlyingRep A)) where
  carrier := {z | Continuous (z : G → A)}
  zero_mem' := continuous_const
  add_mem' ha hb := ha.add hb
  smul_mem' _a _ hz := continuous_const.smul hz

/-- Continuous classes inside abstract degree-one cohomology, for arbitrary
topological coefficients. -/
def topologicalClasses (A : TopRep k G) : Submodule k (groupCohomology.H1 (underlyingRep A)) :=
  (topologicalCocycles A).map (groupCohomology.H1π (underlyingRep A)).hom

/-- Class of an inhomogeneous continuous cocycle. -/
def topologicalClassMk (A : TopRep k G) :
    topologicalCocycles A →ₗ[k] topologicalClasses A :=
  ((groupCohomology.H1π (underlyingRep A)).hom.comp (topologicalCocycles A).subtype).codRestrict _
    (fun z => ⟨z.val, z.prop, rfl⟩)

omit [IsTopologicalGroup G] in
theorem topologicalClassMk_surjective (A : TopRep k G) :
    Function.Surjective (topologicalClassMk A) := by
  intro x
  obtain ⟨z,hz,he⟩ := x.prop
  exact ⟨⟨z,hz⟩, Subtype.ext he⟩

omit [IsTopologicalGroup G] in
theorem mem_topologicalClasses_iff (A : TopRep k G) (x : groupCohomology.H1 (underlyingRep A)) :
    x ∈ topologicalClasses A ↔ ∃ z : groupCohomology.cocycles₁ (underlyingRep A),
      Continuous (z : G → A) ∧ groupCohomology.H1π _ z = x :=
  Iff.rfl

omit [IsTopologicalGroup G] in
/-- For discrete topologies the two descriptions of continuous classes coincide. -/
theorem topologicalClasses_eq (A : TopRep k G) [DiscreteTopology A] :
    topologicalClasses A = continuousClasses (underlyingRep A) := by
  unfold topologicalClasses continuousClasses
  congr 1
  ext z
  exact (IsLocallyConstant.iff_continuous (z : G → A)).symm

variable (A : TopRep k G)

private abbrev HomCo (i : ℕ) := (TopRep.homogeneousCochains A).X i

private abbrev forgetTopology : TopModuleCat k ⥤ ModuleCat k :=
  forget₂ (TopModuleCat k) (ModuleCat k)

private abbrev topShort := (TopRep.homogeneousCochains A).sc' 0 1 2

private abbrev shapeShort := (TopRep.homogeneousCochains A).sc 1

private def topScIso : shapeShort A ≅ topShort A :=
  (TopRep.homogeneousCochains A).isoSc' 0 1 2
    ((ComplexShape.up ℕ).prev_eq' (show (ComplexShape.up ℕ).Rel 0 1 from rfl))
    ((ComplexShape.up ℕ).next_eq' (show (ComplexShape.up ℕ).Rel 1 2 from rfl))

private theorem topScIso_middle : (topScIso A).hom.τ₂ = 𝟙 _ := rfl

private abbrev algShort := (topShort A).map (forgetTopology (k := k))

private abbrev cycleKer := (algShort A).g.hom.ker

private def eval₀ (f : HomCo A 0) (x : G) : A := f.val x

private def eval₁ (f : HomCo A 1) (x y : G) : A := f.val x y

private def eval₂ (f : HomCo A 2) (x y z : G) : A := f.val x y z

private theorem eval_d₀ (f : HomCo A 0) (x y : G) :
    eval₁ A ((TopRep.homogeneousCochains A).d 0 1 f) x y =
      eval₀ A f y - eval₀ A f x := by
  unfold eval₁ eval₀
  rw [TopRep.homogeneousCochains.d_apply]
  rfl

private theorem eval_d₁ (f : HomCo A 1) (x y z : G) :
    eval₂ A ((TopRep.homogeneousCochains A).d 1 2 f) x y z =
      eval₁ A f y z - (eval₁ A f x z - eval₁ A f x y) := by
  unfold eval₂ eval₁
  rw [TopRep.homogeneousCochains.d_apply]
  rfl

private theorem eval₀_equivariant (f : HomCo A 0) (g x : G) :
    A.ρ g (eval₀ A f (g⁻¹*x)) = eval₀ A f x := by
  have h : A.ρ.coind₁ g f.val = f.val := f.prop g
  exact DFunLike.congr_fun h x

private theorem eval₁_equivariant (f : HomCo A 1) (g x y : G) :
    A.ρ g (eval₁ A f (g⁻¹*x) (g⁻¹*y)) = eval₁ A f x y := by
  have h : A.ρ.coind₁.coind₁ g f.val = f.val := f.prop g
  exact DFunLike.congr_fun (DFunLike.congr_fun h x) y

private theorem eval₀_at (f : HomCo A 0) (x : G) :
    eval₀ A f x = A.ρ x (eval₀ A f 1) := by
  simpa only [inv_mul_cancel] using (eval₀_equivariant A f x x).symm

private theorem eval₁_at (f : HomCo A 1) (x y : G) :
    eval₁ A f x y = A.ρ x (eval₁ A f 1 (x⁻¹*y)) := by
  simpa only [inv_mul_cancel] using (eval₁_equivariant A f x x y).symm

section Topological

private def kernelToCocycle (f : cycleKer A) :
    topologicalCocycles A := by
  let c : G → A := eval₁ A f.val 1
  have hc : c ∈ groupCohomology.cocycles₁ (underlyingRep A) := by
    rw [groupCohomology.mem_cocycles₁_iff]
    intro x y
    have h0 := congrArg (fun t : HomCo A 2 => eval₂ A t 1 x (x*y))
      (LinearMap.mem_ker.mp f.prop)
    change eval₂ A ((TopRep.homogeneousCochains A).d 1 2 f.val) 1 x (x*y) = 0 at h0
    rw [eval_d₁, eval₁_at A f.val x (x*y), inv_mul_cancel_left] at h0
    change c (x*y) = A.ρ x (c y) + c x
    change A.ρ x (c y) - (c (x*y) - c x) = 0 at h0
    exact (sub_eq_iff_eq_add.mp (sub_eq_zero.mp h0).symm)
  exact ⟨⟨c,hc⟩, (f.val.val 1).continuous⟩

private theorem kernelToCocycle_apply (f : cycleKer A) (g : G) :
    (kernelToCocycle A f).val g = eval₁ A f.val 1 g := rfl

variable (hact : Continuous (fun z : G × A => A.ρ z.1 z.2))

private def homOneOf (c : topologicalCocycles A) : HomCo A 1 := by
  let z : C(G,A) := ⟨_, c.prop⟩
  let q : C(G × G,A) :=
    ⟨fun p => A.ρ p.1 (z (p.1⁻¹*p.2)), hact.comp
      (continuous_fst.prodMk (z.continuous.comp (continuous_fst.inv.mul continuous_snd)))⟩
  refine ⟨q.curry,?_⟩
  intro g
  apply ContinuousMap.ext fun x => ContinuousMap.ext fun y => ?_
  change A.ρ g (A.ρ (g⁻¹*x) (c.val ((g⁻¹*x)⁻¹*(g⁻¹*y)))) =
      A.ρ x (c.val (x⁻¹*y))
  rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]
  congr 2
  group

private theorem eval_homOneOf (c : topologicalCocycles A) (x y : G) :
    eval₁ A (homOneOf A hact c) x y = A.ρ x (c.val (x⁻¹*y)) := rfl

private def cocycleToKernel (c : topologicalCocycles A) :
    cycleKer A := by
  refine ⟨homOneOf A hact c, ?_⟩
  rw [LinearMap.mem_ker]
  apply Subtype.ext
  apply ContinuousMap.ext fun x => ContinuousMap.ext fun y => ContinuousMap.ext fun z => ?_
  change eval₂ A ((TopRep.homogeneousCochains A).d 1 2 (homOneOf A hact c)) x y z = 0
  rw [eval_d₁, eval_homOneOf, eval_homOneOf, eval_homOneOf]
  have hc := (groupCohomology.mem_cocycles₁_iff (c.val : G → A)).1 c.val.prop
    (x⁻¹*y) (y⁻¹*z)
  have e : (x⁻¹*y)*(y⁻¹*z)=x⁻¹*z := by group
  rw [e] at hc
  change c.val (x⁻¹*z) = A.ρ (x⁻¹*y) (c.val (y⁻¹*z)) + c.val (x⁻¹*y) at hc
  rw [hc, map_add, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]
  abel

private def kernelEquiv : cycleKer A ≃ₗ[k] topologicalCocycles A where
  toFun := kernelToCocycle A
  invFun := cocycleToKernel A hact
  left_inv f := by
    apply Subtype.ext
    apply Subtype.ext
    apply ContinuousMap.ext fun x => ContinuousMap.ext fun y => ?_
    change eval₁ A (homOneOf A hact (kernelToCocycle A f)) x y = eval₁ A f.val x y
    rw [eval_homOneOf, kernelToCocycle_apply, ← eval₁_at]
  right_inv c := by
    apply Subtype.ext
    apply Subtype.ext
    funext g
    change eval₁ A (homOneOf A hact c) 1 g = c.val g
    simp only [eval_homOneOf, map_one, inv_one, one_mul]
    rfl
  map_add' f f' := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  map_smul' a f := by
    apply Subtype.ext
    apply Subtype.ext
    rfl

private def orbitZero (a : A) : HomCo A 0 := by
  refine ⟨⟨fun x => A.ρ x a, hact.comp (continuous_id.prodMk continuous_const)⟩, ?_⟩
  intro g
  apply ContinuousMap.ext fun x => ?_
  change A.ρ g (A.ρ (g⁻¹*x) a) = A.ρ x a
  rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]

private theorem eval_orbitZero (a : A) (x : G) :
    eval₀ A (orbitZero A hact a) x = A.ρ x a := rfl

private abbrev classMap : topologicalCocycles A →ₗ[k]
    topologicalClasses A :=
  topologicalClassMk A

omit [IsTopologicalGroup G] in
private theorem classMap_surjective : Function.Surjective (classMap A) :=
  topologicalClassMk_surjective A

private def cycleClass : cycleKer A →ₗ[k] topologicalClasses A :=
  (classMap A).comp (kernelEquiv A hact).toLinearMap

private theorem cycleClass_surjective : Function.Surjective (cycleClass A hact) :=
  (classMap_surjective A).comp (kernelEquiv A hact).surjective

private theorem ker_cycleClass :
    LinearMap.ker (cycleClass A hact) = (algShort A).moduleCatToCycles.range := by
  ext z
  change cycleClass A hact z = 0 ↔ ∃ f : HomCo A 0, (algShort A).moduleCatToCycles f = z
  have he : cycleClass A hact z = 0 ↔
      ((kernelToCocycle A z).val : G → A) ∈ groupCohomology.coboundaries₁ (underlyingRep A) := by
    let t := (kernelToCocycle A z).val
    change cycleClass A hact z = 0 ↔ (t : G → A) ∈ _
    rw [← groupCohomology.H1π_eq_zero_iff]
    constructor
    · exact congrArg Subtype.val
    · intro ht
      apply Subtype.ext
      exact ht
  rw [he]
  constructor
  · rintro ⟨a,ha⟩
    let f := orbitZero A hact a
    refine ⟨f, ?_⟩
    apply (kernelEquiv A hact).injective
    apply Subtype.ext
    apply Subtype.ext
    funext g
    change eval₁ A ((TopRep.homogeneousCochains A).d 0 1 f) 1 g = eval₁ A z.val 1 g
    rw [eval_d₀, eval_orbitZero, eval_orbitZero, map_one]
    exact congrFun ha g
  · rintro ⟨f,rfl⟩
    refine ⟨eval₀ A f 1, ?_⟩
    funext g
    change A.ρ g (eval₀ A f 1) - eval₀ A f 1 =
      eval₁ A ((TopRep.homogeneousCochains A).d 0 1 f) 1 g
    rw [eval_d₀, eval₀_at A f g]

private def quotientComparison : (cycleKer A ⧸ (algShort A).moduleCatToCycles.range) ≃ₗ[k]
    topologicalClasses A :=
  LinearEquiv.ofBijective
    ((algShort A).moduleCatToCycles.range.liftQ (cycleClass A hact) (ker_cycleClass A hact).ge)
    ⟨LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot' _ _ (ker_cycleClass A hact).symm),
      by
        intro x
        obtain ⟨z,rfl⟩ := cycleClass_surjective A hact x
        exact ⟨_, Submodule.liftQ_apply _ _ z⟩⟩

private abbrev topHomData := (topShort A).homologyData.left

private abbrev mappedHomData := (topHomData A).map forgetTopology

private def unforgetCycles :
    forgetTopology.obj (topHomData A).K ≅ (algShort A).cycles :=
  (mappedHomData A).cyclesIso.symm

private def unforgetHomology :
    forgetTopology.obj (topHomData A).H ≅ (algShort A).homology :=
  (mappedHomData A).homologyIso.symm

private def algebraicCycles :
    (forgetTopology (k := k)).obj (shapeShort A).cycles ≅
      (algShort A).moduleCatLeftHomologyData.K :=
  forgetTopology.mapIso (ShortComplex.cyclesMapIso (topScIso A)) ≪≫
    forgetTopology.mapIso (topHomData A).cyclesIso ≪≫
    unforgetCycles A ≪≫ (algShort A).moduleCatCyclesIso

private def algebraicHomology :
    (forgetTopology (k := k)).obj (shapeShort A).homology ≅
      (algShort A).moduleCatLeftHomologyData.H :=
  forgetTopology.mapIso (ShortComplex.homologyMapIso (topScIso A)) ≪≫
    forgetTopology.mapIso (topHomData A).homologyIso ≪≫
    unforgetHomology A ≪≫ (algShort A).moduleCatHomologyIso

private theorem algebraicCycles_i :
    (algebraicCycles A).hom ≫ (algShort A).moduleCatLeftHomologyData.i =
      forgetTopology.map (shapeShort A).iCycles := by
  have hc : (unforgetCycles A).hom ≫ (algShort A).iCycles =
      forgetTopology.map (topHomData A).i :=
    (mappedHomData A).cyclesIso_inv_comp_iCycles
  simp only [algebraicCycles, Iso.trans_hom, Category.assoc, Functor.mapIso_hom,
    ShortComplex.moduleCatCyclesIso_hom_i, hc, ← Functor.map_comp]
  congr 1
  rw [ShortComplex.LeftHomologyData.cyclesIso_hom_comp_i]
  change ShortComplex.cyclesMap (topScIso A).hom ≫ (topShort A).iCycles = _
  rw [ShortComplex.cyclesMap_i, topScIso_middle]
  exact Category.comp_id _

private theorem algebraicHomology_π :
    forgetTopology.map (shapeShort A).homologyπ ≫ (algebraicHomology A).hom =
      (algebraicCycles A).hom ≫ (algShort A).moduleCatLeftHomologyData.π := by
  have hn : (shapeShort A).homologyπ ≫
      (ShortComplex.homologyMapIso (topScIso A)).hom =
    (ShortComplex.cyclesMapIso (topScIso A)).hom ≫ (topShort A).homologyπ :=
    ShortComplex.homologyπ_naturality (topScIso A).hom
  have ht := congrArg (forgetTopology (k := k)).map
    (topHomData A).homologyπ_comp_homologyIso_hom
  simp only [Functor.map_comp] at ht
  have hm : forgetTopology.map (topHomData A).π ≫ (unforgetHomology A).hom =
      (unforgetCycles A).hom ≫ (algShort A).homologyπ :=
    (mappedHomData A).π_comp_homologyIso_inv
  simp only [algebraicHomology, algebraicCycles, Iso.trans_hom, Category.assoc, Functor.mapIso_hom]
  rw [← Functor.map_comp_assoc, hn]
  simp only [Functor.map_comp, Category.assoc]
  simp only [reassoc_of% ht, reassoc_of% hm, ShortComplex.π_moduleCatCyclesIso_hom]

/-- The actual native continuous cohomology in degree one equals the continuous inhomogeneous classes. -/
private def topologicalComparison : continuousCohomology 1 A ≃ₗ[k] topologicalClasses A :=
  (algebraicHomology A).toLinearEquiv.trans (quotientComparison A hact)

private def representedCycle (z : (shapeShort A).cycles) : cycleKer A :=
  (algebraicCycles A).hom z

private theorem algebraicCycles_apply_val (z : (shapeShort A).cycles) :
    (representedCycle A z).val = (shapeShort A).iCycles z := by
  have e := congr($(algebraicCycles_i A) z)
  exact e

private theorem comparison_apply_π (z : (shapeShort A).cycles) :
    topologicalComparison A hact ((shapeShort A).homologyπ z) =
      cycleClass A hact (representedCycle A z) := by
  have e := congr($(algebraicHomology_π A) z)
  change (algebraicHomology A).hom ((shapeShort A).homologyπ z) =
    (algShort A).moduleCatToCycles.range.mkQ ((algebraicCycles A).hom z) at e
  change quotientComparison A hact ((algebraicHomology A).hom
    ((shapeShort A).homologyπ z)) = _
  rw [e]
  rfl

end Topological

section Naturality

variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {X : TopRep k G} {Y : TopRep k H}
variable (φ : H →ₜ* G) (f : TopRep.res (φ : H →* G) X ⟶ Y)

/-- Forget topology from the equivariant coefficient map after restriction. -/
abbrev underlyingHom : Rep.res (φ : H →* G) (underlyingRep X) ⟶ underlyingRep Y :=
  Rep.ofHom f.hom.toIntertwiningMap

/-- Pullback along a continuous group map followed by a continuous equivariant
coefficient map on continuous inhomogeneous classes. -/
def mapTopological : topologicalClasses X →ₗ[k] topologicalClasses Y :=
  ((groupCohomology.map (φ : H →* G) (underlyingHom φ f) 1).hom.comp
    (topologicalClasses X).subtype).codRestrict _ (fun x => by
      obtain ⟨z,hz,he⟩ := (mem_topologicalClasses_iff _ _).1 x.prop
      refine ⟨groupCohomology.mapCocycles₁ (φ : H →* G) (underlyingHom φ f) z, ?_, ?_⟩
      · change Continuous (groupCohomology.mapCocycles₁ (φ : H →* G)
          (underlyingHom φ f) z : H → Y)
        rw [groupCohomology.coe_mapCocycles₁]
        exact f.hom.toContinuousLinearMap.continuous.comp (hz.comp φ.continuous_toFun)
      · rw [← groupCohomology.H1π_comp_map_apply, he]
        rfl)

private theorem cochainsMap_eval (F : HomCo X 1) (a b : H) :
    eval₁ Y ((_root_.ContinuousCohomology.cochainsMap φ f).f 1 F) a b =
      f.hom (eval₁ X F (φ a) (φ b)) := rfl

private def nativeCyclesMap : (shapeShort X).cycles ⟶ (shapeShort Y).cycles :=
  _root_.ContinuousCohomology.cocyclesMap φ f 1

private theorem cyclesMap_val (z : (shapeShort X).cycles) :
    (shapeShort Y).iCycles (nativeCyclesMap φ f z) =
      (_root_.ContinuousCohomology.cochainsMap φ f).f 1 ((shapeShort X).iCycles z) :=
  congr($(HomologicalComplex.cyclesMap_i (_root_.ContinuousCohomology.cochainsMap φ f) 1) z)

private theorem mapCocycles_kernelToCocycle (z : (shapeShort X).cycles) :
    (kernelToCocycle Y (representedCycle Y (nativeCyclesMap φ f z))).val =
    groupCohomology.mapCocycles₁ (φ : H →* G) (underlyingHom φ f)
      (kernelToCocycle X (representedCycle X z)).val := by
  apply Subtype.ext
  funext g
  change eval₁ Y (representedCycle Y (nativeCyclesMap φ f z)).val 1 g =
    f.hom (eval₁ X (representedCycle X z).val 1 (φ g))
  rw [algebraicCycles_apply_val, algebraicCycles_apply_val, cyclesMap_val]
  let F : HomCo X 1 := (shapeShort X).iCycles z
  change eval₁ Y ((_root_.ContinuousCohomology.cochainsMap φ f).f 1 F) 1 g =
    f.hom (eval₁ X F 1 (φ g))
  rw [cochainsMap_eval, map_one]

private theorem topologicalComparison_natural
    (hx : Continuous (fun z : G × X => X.ρ z.1 z.2))
    (hy : Continuous (fun z : H × Y => Y.ρ z.1 z.2))
    (x : continuousCohomology 1 X) :
    topologicalComparison Y hy (_root_.ContinuousCohomology.map φ f 1 x) =
      mapTopological φ f
        (topologicalComparison X hx x) := by
  have hsurj : Function.Surjective
      (fun z : (shapeShort X).cycles => (shapeShort X).homologyπ z) :=
    (ModuleCat.epi_iff_surjective (forgetTopology.map (shapeShort X).homologyπ)).1 inferInstance
  obtain ⟨z,rfl⟩ := hsurj x
  have e := congr($(_root_.ContinuousCohomology.π_map φ f 1) z)
  change _root_.ContinuousCohomology.map φ f 1 ((shapeShort X).homologyπ z) =
    (shapeShort Y).homologyπ (nativeCyclesMap φ f z) at e
  rw [e, comparison_apply_π, comparison_apply_π]
  apply Subtype.ext
  change groupCohomology.H1π _ (kernelToCocycle Y (representedCycle Y (nativeCyclesMap φ f z))).val =
    groupCohomology.map (φ : H →* G) (underlyingHom φ f) 1
      (groupCohomology.H1π _ (kernelToCocycle X (representedCycle X z)).val)
  rw [groupCohomology.H1π_comp_map_apply, mapCocycles_kernelToCocycle]

variable [DiscreteTopology X] [DiscreteTopology Y]

private def comparison (A : TopRep k G) [DiscreteTopology A]
    (hact : Continuous (fun z : G × A => A.ρ z.1 z.2)) :
    continuousCohomology 1 A ≃ₗ[k] continuousClasses (underlyingRep A) :=
  (topologicalComparison A hact).trans
    (LinearEquiv.ofEq _ _ (topologicalClasses_eq A))

private theorem comparison_natural
    (hx : Continuous (fun z : G × X => X.ρ z.1 z.2))
    (hy : Continuous (fun z : H × Y => Y.ρ z.1 z.2))
    (x : continuousCohomology 1 X) :
    comparison Y hy (_root_.ContinuousCohomology.map φ f 1 x) =
      mapContinuous (φ : H →* G) φ.continuous_toFun (underlyingHom φ f)
        (comparison X hx x) := by
  apply Subtype.ext
  have e := congrArg (fun z : topologicalClasses Y => z.val)
    (topologicalComparison_natural φ f hx hy x)
  simpa only [comparison, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply, mapTopological, mapContinuous, LinearMap.codRestrict_apply, LinearMap.comp_apply, Submodule.subtype_apply] using e

end Naturality

section DiscreteLift

variable [DiscreteTopology k] {H : Type u} [Group H] [TopologicalSpace H]


section

variable (A : Rep.{u,u,u} k G) (N : Subgroup G) [N.Normal]

omit [DiscreteTopology k] [TopologicalSpace k] [IsTopologicalGroup G] in
public theorem quotient_orbit_locallyConstant
    (horbit : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a))
    (a : A.quotientToInvariants N) :
    IsLocallyConstant (fun x : G ⧸ N => (A.quotientToInvariants N).ρ x a) := by
  let ρ := A.quotientToInvariants N
  let u : G ⧸ N → ρ := fun x => ρ.ρ x a
  have h : IsLocallyConstant (u ∘ (QuotientGroup.mk : G → G ⧸ N)) :=
    IsLocallyConstant.desc _ Subtype.val (horbit a.val) Subtype.val_injective
  intro s
  exact (QuotientGroup.isQuotientMap_mk N).isOpen_preimage.1 (h s)

end

section InflationRestriction

variable (A : Rep.{u,u,u} k G) (N : Subgroup G) [N.Normal]

private abbrev quotientProjection : G →ₜ* G ⧸ N :=
  ⟨QuotientGroup.mk' N, QuotientGroup.continuous_mk⟩

private abbrev subgroupInclusion : N →ₜ* G :=
  ⟨N.subtype, continuous_subtype_val⟩

/-- Inflation is Mathlib's continuous-cohomology map for the quotient
projection and the inclusion of invariant coefficients. -/
def nativeInflation :
    continuousCohomology (k := k) (G := G ⧸ N) 1 (discreteTopRep (A.quotientToInvariants N)) ⟶
      continuousCohomology (k := k) (G := G) 1 (discreteTopRep A) :=
  _root_.ContinuousCohomology.map (k := k) (G := G ⧸ N) (H := G)
    ⟨QuotientGroup.mk' N, QuotientGroup.continuous_mk⟩
    (discreteTopHom (Rep.ofHom (A.ρ.quotientToInvariants_lift N))) 1

/-- Restriction is Mathlib's continuous-cohomology map for the subgroup
inclusion and the identity on the restricted coefficients. -/
def nativeRestriction :
    continuousCohomology (k := k) (G := G) 1 (discreteTopRep A) ⟶
      continuousCohomology (k := k) (G := N) 1 (discreteTopRep (Rep.res N.subtype A)) :=
  _root_.ContinuousCohomology.map (k := k) (G := G) (H := N)
    ⟨N.subtype, continuous_subtype_val⟩
    (discreteTopHom (𝟙 _ : Rep.res N.subtype A ⟶ _)) 1

private def discComparison (horbit : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a)) :
    continuousCohomology (k := k) (G := G) 1 (discreteTopRep A) ≃ₗ[k] continuousClasses A :=
  comparison _ (discreteTopRep_action_continuous A horbit)

variable (horbit : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a))

omit [TopologicalSpace k] [IsTopologicalGroup G] [DiscreteTopology k] [N.Normal] in
include horbit in
public theorem restricted_orbit_locallyConstant (a : Rep.res N.subtype A) :
    IsLocallyConstant (fun g : N => (Rep.res N.subtype A).ρ g a) :=
  (horbit a).comp_continuous continuous_subtype_val

private theorem inflation_natural
    (x : continuousCohomology (k := k) (G := G ⧸ N) 1 (discreteTopRep (A.quotientToInvariants N))) :
    discComparison A horbit (nativeInflation A N x) =
      inflation A N (discComparison (A.quotientToInvariants N)
        (quotient_orbit_locallyConstant A N horbit) x) :=
  comparison_natural (quotientProjection (G := G) N) _
    (discreteTopRep_action_continuous _ (quotient_orbit_locallyConstant A N horbit))
    (discreteTopRep_action_continuous A horbit) x

omit [N.Normal] in
private theorem restriction_natural (x : continuousCohomology (k := k) (G := G) 1 (discreteTopRep A)) :
    discComparison (Rep.res N.subtype A) (restricted_orbit_locallyConstant A N horbit)
      (nativeRestriction A N x) = restriction A N (discComparison A horbit x) :=
  comparison_natural (subgroupInclusion (G := G) N) _
    (discreteTopRep_action_continuous A horbit)
    (discreteTopRep_action_continuous _ (restricted_orbit_locallyConstant A N horbit)) x

include horbit in
/-- The degree-one continuous inflation–restriction exact sequence for a
discrete module with continuous action. No finiteness of the group or
coefficient module is required. -/
theorem native_inflation_restriction :
    Function.Injective (nativeInflation A N) ∧
      Function.Exact (nativeInflation A N) (nativeRestriction A N) := by
  let e₀ := discComparison (A.quotientToInvariants N) (quotient_orbit_locallyConstant A N horbit)
  let e₁ := discComparison A horbit
  let e₂ := discComparison (Rep.res N.subtype A) (restricted_orbit_locallyConstant A N horbit)
  have hi (x) : e₁ (nativeInflation A N x) = inflation A N (e₀ x) :=
    inflation_natural A N horbit x
  have hr (x) : e₂ (nativeRestriction A N x) = restriction A N (e₁ x) :=
    restriction_natural A N horbit x
  refine ⟨?_, ?_⟩
  · intro x y he
    apply e₀.injective
    apply inflation_injective A N
    rw [← hi, ← hi, he]
  · intro x
    constructor
    · intro h
      have he : restriction A N (e₁ x) = 0 := by rw [← hr, h, map_zero]
      obtain ⟨y,hy⟩ := (inflation_restriction_exact A N horbit (e₁ x)).1 he
      obtain ⟨z,rfl⟩ := e₀.surjective y
      exact ⟨z,e₁.injective ((hi z).trans hy)⟩
    · rintro ⟨z,rfl⟩
      apply e₂.injective
      rw [map_zero, hr, hi]
      exact (inflation_restriction_exact A N horbit _).2 ⟨e₀ z,rfl⟩

end InflationRestriction

end DiscreteLift

end NativeContinuous

end TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

end
end

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

open CategoryTheory ShortComplex Rep

universe w

noncomputable section

variable {k G : Type w} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

@[expose] public section

abbrev nativeH1 (A : Rep.{w,w,w} k G) := continuousCohomology (k := k) 1 (discreteTopRep A)

/-- The native continuous-cohomology map induced by a morphism of discrete representations. -/
def nativeCoeffMap {A B : Rep.{w,w,w} k G} (f : A ⟶ B) : nativeH1 A ⟶ nativeH1 B :=
  _root_.ContinuousCohomology.map (ContinuousMonoidHom.id G) (discreteTopHom f) 1

end

private theorem discCoeff_natural {A B : Rep.{w,w,w} k G} (f : A ⟶ B)
    (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a))
    (hB : ∀ b : B, IsLocallyConstant (fun g : G => B.ρ g b)) (x : nativeH1 A) :
    discComparison B hB (nativeCoeffMap f x) = mapContinuous (MonoidHom.id G) continuous_id f (discComparison A hA x) :=
  comparison_natural _ _ (discreteTopRep_action_continuous A hA)
    (discreteTopRep_action_continuous B hB) x


private theorem discMap_natural {H : Type w} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (φ : H →ₜ* G) {A : Rep.{w,w,w} k G} {B : Rep.{w,w,w} k H}
    (f : Rep.res (φ : H →* G) A ⟶ B)
    (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a))
    (hB : ∀ b : B, IsLocallyConstant (fun g : H => B.ρ g b)) (x : nativeH1 A) :
    discComparison B hB (_root_.ContinuousCohomology.map φ (discreteTopHom f) 1 x) =
      mapContinuous (φ : H →* G) φ.continuous_toFun f (discComparison A hA x) :=
  comparison_natural _ _ (discreteTopRep_action_continuous A hA)
    (discreteTopRep_action_continuous B hB) x

/-- Comparison for a discrete coefficient module with locally constant orbit maps.
The choice of internal cochain representatives is kept behind this interface. -/
public def discreteH1Comparison (A : Rep.{w,w,w} k G)
    (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a)) :
    nativeH1 A ≃ₗ[k] continuousClasses A :=
  discComparison A hA

@[expose] public section

theorem discreteH1Comparison_natural {A B : Rep.{w,w,w} k G} (f : A ⟶ B)
    (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a))
    (hB : ∀ b : B, IsLocallyConstant (fun g : G => B.ρ g b)) (x : nativeH1 A) :
    discreteH1Comparison B hB (nativeCoeffMap f x) =
      mapContinuous (MonoidHom.id G) continuous_id f (discreteH1Comparison A hA x) :=
  discCoeff_natural f hA hB x

/-- The comparison commutes with the map induced by a continuous group homomorphism and an
equivariant map of discrete coefficient modules. Restriction to a subgroup is the case of the
inclusion and the identity map. -/
theorem discreteH1Comparison_map {H : Type w} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (φ : H →ₜ* G) {A : Rep.{w,w,w} k G} {B : Rep.{w,w,w} k H}
    (f : Rep.res (φ : H →* G) A ⟶ B)
    (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a))
    (hB : ∀ b : B, IsLocallyConstant (fun g : H => B.ρ g b)) (x : nativeH1 A) :
    discreteH1Comparison B hB (_root_.ContinuousCohomology.map φ (discreteTopHom f) 1 x) =
      mapContinuous (φ : H →* G) φ.continuous_toFun f (discreteH1Comparison A hA x) :=
  discMap_natural φ f hA hB x

/-- A class maps to zero under a continuous group homomorphism and an equivariant map of
discrete coefficient modules exactly when the image of a cocycle representing it is a
coboundary. -/
theorem nativeH1_map_eq_zero_iff {H : Type w} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (φ : H →ₜ* G) {A : Rep.{w,w,w} k G} {B : Rep.{w,w,w} k H}
    (f : Rep.res (φ : H →* G) A ⟶ B)
    (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a))
    (hB : ∀ b : B, IsLocallyConstant (fun g : H => B.ρ g b)) (x : nativeH1 A)
    (z : groupCohomology.cocycles₁ A)
    (hz : groupCohomology.H1π A z = (discreteH1Comparison A hA x).val) :
    _root_.ContinuousCohomology.map φ (discreteTopHom f) 1 x = 0 ↔
      ∃ b : B, ∀ h : H, f.hom (z (φ h)) = B.ρ h b - b := by
  have hval : (discreteH1Comparison B hB
      (_root_.ContinuousCohomology.map φ (discreteTopHom f) 1 x)).val =
      groupCohomology.H1π B (groupCohomology.mapCocycles₁ (φ : H →* G) f z) := by
    rw [← groupCohomology.H1π_comp_map_apply, hz]
    exact congrArg Subtype.val (discreteH1Comparison_map φ f hA hB x)
  rw [← LinearEquiv.map_eq_zero_iff (discreteH1Comparison B hB), ← Submodule.coe_eq_zero, hval,
    groupCohomology.H1π_eq_zero_iff]
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨b, fun h => (congrFun hb h).symm⟩
  · rintro ⟨b, hb⟩
    exact ⟨b, funext fun h => (hb h).symm⟩

/-- A class restricts to zero on a subgroup exactly when a cocycle representing it is a
coboundary on that subgroup. -/
theorem nativeRestriction_eq_zero_iff (A : Rep.{w,w,w} k G)
    (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a)) (N : Subgroup G) (x : nativeH1 A)
    (z : groupCohomology.cocycles₁ A)
    (hz : groupCohomology.H1π A z = (discreteH1Comparison A hA x).val) :
    nativeRestriction A N x = 0 ↔ ∃ a : A, ∀ g : N, z g = A.ρ g a - a :=
  nativeH1_map_eq_zero_iff ⟨N.subtype, continuous_subtype_val⟩ (𝟙 (Rep.res N.subtype A)) hA
    (fun a => (hA a).comp_continuous continuous_subtype_val) x z hz

/-- The restriction of `H¹(G, A)` to an open normal subgroup `N` of a compact group `G` has finite
kernel whenever the `N`-invariants `A.quotientToInvariants N` are finite. -/
theorem finite_nativeRestriction_eq_zero_of_finite_invariants [CompactSpace G]
    (A : Rep.{w,w,w} k G) (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a))
    (N : Subgroup G) [N.Normal] (hN : IsOpen (N : Set G))
    [Finite (A.quotientToInvariants N)] :
    {x : nativeH1 A | nativeRestriction A N x = 0}.Finite := by
  have : Finite (G ⧸ N) := N.quotient_finite_of_isOpen hN
  let B := A.quotientToInvariants N
  have hH1 : Finite (groupCohomology.H1 B) :=
    Finite.of_surjective (fun z : groupCohomology.cocycles₁ B => groupCohomology.H1π B z)
      fun x => groupCohomology.H1_induction_on x fun z => ⟨z, rfl⟩
  have hdom : Finite (nativeH1 B) :=
    Finite.of_injective _ (discreteH1Comparison B (quotient_orbit_locallyConstant A N hA)).injective
  have hex := (native_inflation_restriction A N hA).2
  exact (Set.finite_range (nativeInflation A N)).subset fun x hx => (hex x).mp hx

end

end

end TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

open CategoryTheory TopRep
universe v

variable {k G : Type v} [CommRing k] [TopologicalSpace k] [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G]

/-- Degree-one native continuous cohomology, expressed by the classes of
inhomogeneous cocycles continuous for the actual coefficient topology. -/
public noncomputable def topologicalH1Comparison (A : TopRep k G)
    (hact : Continuous (fun z : G × A => A.ρ z.1 z.2)) :
    continuousCohomology 1 A ≃ₗ[k] topologicalClasses A :=
  topologicalComparison A hact

/-- Natural in a continuous group homomorphism and a continuous equivariant
coefficient map, without the hypothesis of a discrete coefficient topology. -/
public theorem topologicalH1Comparison_natural
    {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {X : TopRep k G} {Y : TopRep k H}
    (φ : H →ₜ* G) (f : TopRep.res (φ : H →* G) X ⟶ Y)
    (hx : Continuous (fun z : G × X => X.ρ z.1 z.2))
    (hy : Continuous (fun z : H × Y => Y.ρ z.1 z.2))
    (x : continuousCohomology 1 X) :
    topologicalH1Comparison Y hy (_root_.ContinuousCohomology.map φ f 1 x) =
      mapTopological φ f (topologicalH1Comparison X hx x) :=
  topologicalComparison_natural φ f hx hy x

end TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology
