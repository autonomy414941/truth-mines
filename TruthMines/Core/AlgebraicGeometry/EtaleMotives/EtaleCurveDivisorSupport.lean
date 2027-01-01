module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleCurveDivisorStalk
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleGlobalSupportExt
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleZariskiTorsors
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.PrimeDivisorLocalGenerator
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.PointSkyscraperCohomology

/-! # EtaleCurveDivisorSupport

Supported divisor generators from actual local prime equations, Zariski gluing, and the closed-support adjunction. The global section has normalized order one at its closed geometric point, with no sign ambiguity.
-/

@[expose] public section
noncomputable section

section
open CategoryTheory Limits Opposite _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open GrothendieckTopology IsLocalRing TopologicalSpace Order
open scoped nonZeroDivisors ZeroObject
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleStructureGerm
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleStructureSheaf
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.ClosedImmersionDirectImage
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleGlobalSupportExt
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleClosedSupport
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.GeometricStrictHenselization
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.PicardDescent
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.PicardChow
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.FiniteMorphismNeighborhoodRefinement
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.AffineRingPushforward TruthMines.Core.AlgebraicGeometry.EtaleMotives.CurveGenericStalk TruthMines.Core.AlgebraicGeometry.EtaleMotives.CurveDivisorStalk
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 120000
universe u
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.CurveDivisorSection
variable {X : Scheme.{u}} [IsIntegral X] [_root_.AlgebraicGeometry.IsNoetherian X]

def rationalSection (r : X.functionFieldˣ) (V : X.Etale) :
    (genericGm X).obj.obj (op V) :=
  Additive.ofMul (Units.map
    (((Scheme.ΓSpecIso (X.presheaf.stalk (genericPoint X))).inv ≫
      (pullback.snd V.hom (ChowPush.genericMap X)).appTop).hom.toMonoidHom) r)

theorem rationalSection_natural (r : X.functionFieldˣ) {V W : X.Etale} (g : V ⟶ W) :
    (genericGm X).obj.map g.op (rationalSection r W) = rationalSection r V := by
  apply congrArg Additive.ofMul
  apply Units.ext
  change (((Scheme.ΓSpecIso (X.presheaf.stalk (genericPoint X))).inv ≫
    (pullback.snd W.hom (ChowPush.genericMap X)).appTop ≫
    ((etaleBase (ChowPush.genericMap X)).map g).left.appTop) r.val) = _
  rw [← Scheme.Hom.comp_appTop,etaleBase_map_snd]
  rfl

abbrev openObject (U : X.Opens) := (opensEtale X).obj U

theorem rationalSection_of_regular (U : X.Opens) [Nonempty U] (a : Γ(X,U))
    (r : X.functionFieldˣ) (hr : r.val = X.germToFunctionField U a) :
    (rationalSection r (openObject U)).toMul.val =
      (ringPullUnit (ChowPush.genericMap X)).app (op (openObject U)) (U.topIso.inv a) := by
  have h : pullback.snd U.ι (ChowPush.genericMap X) ≫ ηU U = pullback.fst U.ι (ChowPush.genericMap X) := by
    apply (cancel_mono U.ι).1
    rw [Category.assoc,genericInclusion_fac,pullback.condition]
  have htop : (ηU U).appTop = U.topIso.hom ≫ X.germToFunctionField U ≫
      (Scheme.ΓSpecIso (X.presheaf.stalk (genericPoint X))).inv := by
    apply (cancel_mono (Scheme.ΓSpecIso (X.presheaf.stalk (genericPoint X))).hom).1
    rw [Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id,genericInOpen_appTop]
  change (((Scheme.ΓSpecIso (X.presheaf.stalk (genericPoint X))).inv ≫
    (pullback.snd U.ι (ChowPush.genericMap X)).appTop) r.val) =
      (pullback.fst U.ι (ChowPush.genericMap X)).appTop (U.topIso.inv a)
  rw [← h,Scheme.Hom.comp_appTop,htop,hr]
  change _ = (U.topIso.inv ≫ U.topIso.hom ≫ X.germToFunctionField U ≫
    (Scheme.ΓSpecIso (X.presheaf.stalk (genericPoint X))).inv ≫
    (pullback.snd U.ι (ChowPush.genericMap X)).appTop) a
  simp only [Iso.inv_hom_id_assoc]
  rfl

theorem quotientRational_zero_of_unit (U : X.Opens) [Nonempty U] (a : Γ(X,U))
    (ha : IsUnit a) (r : X.functionFieldˣ) (hr : r.val = X.germToFunctionField U a) :
    (quotientπ X).hom.app (op (openObject U)) (rationalSection r (openObject U)) = 0 := by
  let u := ha.unit
  let v : (gmSheaf X).obj.obj (op (openObject U)) :=
    Additive.ofMul (Units.map U.topIso.inv.hom.toMonoidHom u)
  have hv : (gmToGeneric X).hom.app (op (openObject U)) v = rationalSection r (openObject U) := by
    apply congrArg Additive.ofMul
    apply Units.ext
    change (ringPullUnit (ChowPush.genericMap X)).app (op (openObject U))
        (U.topIso.inv u.val) = (rationalSection r (openObject U)).toMul.val
    rw [rationalSection_of_regular U a r hr]
    change _ = (ringPullUnit (ChowPush.genericMap X)).app (op (openObject U)) (U.topIso.inv a)
    rw [show u.val = a from ha.unit_spec]
  rw [← hv]
  exact congrArg (fun f : gmSheaf X ⟶ quotientDivisor X => f.hom.app (op (openObject U)) v)
    (cokernel.condition (gmToGeneric X))

variable (x : X) (hx : IsClosed ({x} : Set X))
def complement : X.Opens := ⟨({x} : Set X)ᶜ,hx.isOpen_compl⟩

theorem complement_mem (y : X) : y ∈ complement x hx ↔ y ≠ x := Iff.rfl

theorem affineBasicOpen_complement {U : X.Opens} (hU : IsAffineOpen U) (hxU : x ∈ U)
    (a : Γ(X,U)) (he : (hU.primeIdealOf ⟨x,hxU⟩).asIdeal = Ideal.span {a}) :
    X.basicOpen a = U ⊓ complement x hx := by
  ext y
  constructor
  · intro hy
    have hyU := X.basicOpen_le a hy
    refine ⟨hyU,(complement_mem x hx y).2 ?_⟩
    intro h
    subst y
    exact (affinePrime_notMem_iff_basicOpen hU ⟨x,hxU⟩ a).2 hy (he.symm ▸ Ideal.subset_span (by simp))
  · rintro ⟨hyU,hy⟩
    apply (affinePrime_notMem_iff_basicOpen hU ⟨y,hyU⟩ a).1
    intro hy'
    have hp : (hU.primeIdealOf ⟨x,hxU⟩).asIdeal ≤ (hU.primeIdealOf ⟨y,hyU⟩).asIdeal := by
      rw [he,Ideal.span_le]
      simpa using hy'
    have hs : hU.primeIdealOf ⟨x,hxU⟩ ⤳ hU.primeIdealOf ⟨y,hyU⟩ :=
      (PrimeSpectrum.le_iff_specializes _ _).1 hp
    have hs' := hs.map hU.fromSpec.continuous
    rw [hU.fromSpec_primeIdealOf,hU.fromSpec_primeIdealOf] at hs'
    have hm := specializes_iff_mem_closure.mp hs'
    rw [hx.closure_eq] at hm
    exact (complement_mem x hx y).1 hy hm

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.CurveDivisorSection
end

section
open CategoryTheory Limits Opposite _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open GrothendieckTopology IsLocalRing TopologicalSpace Order
open scoped nonZeroDivisors ZeroObject
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleStructureGerm
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleStructureSheaf
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.ClosedImmersionDirectImage
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleGlobalSupportExt
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleClosedSupport
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleOpenImmersion
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleExtensionByZero
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.GeometricStrictHenselization
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.PicardDescent
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.PicardChow
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.FiniteMorphismNeighborhoodRefinement
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.AffineRingPushforward TruthMines.Core.AlgebraicGeometry.EtaleMotives.CurveGenericStalk TruthMines.Core.AlgebraicGeometry.EtaleMotives.CurveDivisorStalk TruthMines.Core.AlgebraicGeometry.EtaleMotives.CurveDivisorSection
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 100000
universe u
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.CurveDivisorSupport
variable {X : Scheme.{u}} [IsIntegral X] [_root_.AlgebraicGeometry.IsNoetherian X]
  (hd : krullDim X = 1) (hreg : ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x))

include hd hreg in
theorem stalkUFD (x : X) : UniqueFactorizationMonoid (X.presheaf.stalk x) := by
  rcases curveStalkFieldOrDvr hd hreg x with hf | hv
  · letI : Field (X.presheaf.stalk x) := hf.toField
    infer_instance
  · letI : IsDiscreteValuationRing (X.presheaf.stalk x) := hv
    infer_instance

abbrev ClosedPoint := {x : X // IsClosed ({x} : Set X)}

variable (p : ClosedPoint (X:=X))
abbrev i := X.fromSpecResidueField p.val
instance pointClosedImmersion : IsClosedImmersion (i p) :=
  (isClosed_singleton_iff_isClosedImmersion).1 p.property

structure PointEquation where
  U : X.Opens
  hU : IsAffineOpen U
  hxU : p.val ∈ U
  a : Γ(X,U)
  ha : a ≠ 0
  he : (hU.primeIdealOf ⟨p.val,hxU⟩).asIdeal = Ideal.span {a}

def pointEquation : PointEquation p := Classical.choice (by
  have hx := (TruthMines.Core.AlgebraicGeometry.EtaleMotives.RegularCurve.closed_iff hd).1 p.property
  obtain ⟨U,hU,hxU,_,a,ha,he⟩ := primeDivisor_affineEquation
    (stalkUFD hd hreg) (TruthMines.Core.AlgebraicGeometry.EtaleMotives.RegularCurve.coheight_one hd hx) (specializes_refl p.val)
  exact ⟨⟨U,hU,hxU,a,ha,he⟩⟩)

variable {p} (E : PointEquation p)
abbrev W (p : ClosedPoint (X:=X)) := openComplement (i p)

theorem complement_eq : W p = complement p.val p.property := by
  ext y
  change y ∉ Set.range (i p) ↔ _
  rw [Scheme.range_fromSpecResidueField]
  rfl

theorem W_mem (y : X) : y ∈ W p ↔ y ≠ p.val := by
  rw [complement_eq]
  exact complement_mem _ _ _

instance equation_nonempty : Nonempty E.U := ⟨⟨p.val,E.hxU⟩⟩

def rUnit : X.functionFieldˣ :=
  Units.mk0 (X.germToFunctionField E.U E.a)
    ((map_ne_zero_iff _ (X.germToFunctionField_injective E.U)).2 E.ha)

abbrev localClass := (quotientπ X).hom.app (op (openObject E.U)) (rationalSection (rUnit E) (openObject E.U))
abbrev restrictedD := ((opensEtale X).sheafPushforwardContinuous Ab.{u}
  (Opens.grothendieckTopology X) X.smallEtaleTopology).obj (quotientDivisor X)

theorem basicOpen_eq : X.basicOpen E.a = E.U ⊓ W p := by
  rw [complement_eq]
  exact affineBasicOpen_complement p.val p.property E.hU E.hxU E.a E.he

include hd in
theorem intersection_nonempty : Nonempty (E.U ⊓ W p : X.Opens) := by
  refine ⟨⟨genericPoint X,?_⟩⟩
  exact ⟨((genericPoint_spec X).mem_open_set_iff E.U.isOpen).mpr (by
    simpa using (inferInstance : Nonempty E.U)),
    (W_mem (p:=p) _).2 (Ne.symm ((TruthMines.Core.AlgebraicGeometry.EtaleMotives.RegularCurve.closed_iff hd).1 p.property))⟩

include hd in
theorem localClass_intersection_zero :
    (restrictedD (X:=X)).obj.map (homOfLE (x:=E.U ⊓ W p) inf_le_left).op (localClass E) = 0 := by
  let V := E.U ⊓ W p
  let l : V ⟶ E.U := homOfLE inf_le_left
  let g : openObject V ⟶ openObject E.U := (opensEtale X).map l
  letI : Nonempty V := intersection_nonempty hd E
  let b := X.presheaf.map l.op E.a
  have hb : IsUnit b := by
    let eq := (basicOpen_eq E).symm
    have h' := (X.toRingedSpace.isUnit_res_basicOpen E.a).map
      (X.presheaf.map (eqToHom eq : V ⟶ X.basicOpen E.a).op).hom
    change IsUnit ((X.presheaf.map (homOfLE (X.basicOpen_le E.a)).op ≫
      X.presheaf.map (eqToHom eq : V ⟶ X.basicOpen E.a).op) E.a) at h'
    rw [← Functor.map_comp,← op_comp] at h'
    have hh : (eqToHom eq : V ⟶ X.basicOpen E.a) ≫ homOfLE (X.basicOpen_le E.a) = l :=
      Subsingleton.elim _ _
    rwa [hh] at h'
  have hr : (rUnit E).val = X.germToFunctionField V b := by
    change X.germToFunctionField E.U E.a = X.germToFunctionField V (X.presheaf.map l.op E.a)
    exact (X.presheaf.germ_res_apply l (genericPoint X)
      (by exact ((genericPoint_spec X).mem_open_set_iff V.isOpen).mpr (by
        simpa using (inferInstance : Nonempty V))) E.a).symm
  change (quotientDivisor X).obj.map g.op ((quotientπ X).hom.app (op (openObject E.U))
    (rationalSection (rUnit E) (openObject E.U))) = 0
  rw [← ConcreteCategory.comp_apply,← (quotientπ X).hom.naturality,ConcreteCategory.comp_apply,rationalSection_natural]
  exact quotientRational_zero_of_unit V b hb (rUnit E) hr

include hd in
theorem exists_global_class : ∃ d : (quotientDivisor X).obj.obj (op (terminalEtale X)),
    (quotientDivisor X).obj.map ((isTerminalEtale X).from (openObject E.U)).op d = localClass E ∧
    (quotientDivisor X).obj.map ((isTerminalEtale X).from (openObject (W p))).op d = 0 := by
  let F : TopCat.Sheaf Ab.{u} X := restrictedD (X:=X)
  let V : Bool → X.Opens := fun b => if b then E.U else W p
  let σ (b : Bool) : F.obj.obj (op (V b)) := by
    cases b with
    | false => exact 0
    | true => exact localClass E
  have hcov : (⊤ : X.Opens) ≤ ⨆ b, V b := by
    intro y hy
    by_cases hy' : y = p.val
    · exact Opens.mem_iSup.mpr ⟨true,by simpa [V,hy'] using E.hxU⟩
    · exact Opens.mem_iSup.mpr ⟨false,(W_mem (p:=p) y).2 hy'⟩
  have hcompat : TopCat.Presheaf.IsCompatible F.obj V σ := by
    intro b c
    cases b <;> cases c
    · rfl
    · change F.obj.map (Opens.infLELeft (W p) E.U).op 0 =
        F.obj.map (Opens.infLERight (W p) E.U).op (localClass E)
      rw [map_zero]
      have hLoc : F.obj.map (Opens.infLELeft E.U (W p)).op (localClass E) = 0 :=
        localClass_intersection_zero hd E
      let a : W p ⊓ E.U ⟶ E.U ⊓ W p := eqToHom (inf_comm _ _)
      have h := congrArg (fun z => F.obj.map a.op z) hLoc
      rw [map_zero,← ConcreteCategory.comp_apply,← Functor.map_comp,← op_comp] at h
      have hh : a ≫ Opens.infLELeft E.U (W p) = Opens.infLERight (W p) E.U :=
        Subsingleton.elim _ _
      rw [hh] at h
      exact h.symm
    · change F.obj.map (homOfLE (x:=E.U ⊓ W p) inf_le_left).op (localClass E) =
        F.obj.map _ 0
      rw [map_zero]
      exact localClass_intersection_zero hd E
    · rfl
  obtain ⟨d,hd₁,-⟩ := F.existsUnique_gluing' V ⊤ (fun b => homOfLE le_top) hcov σ hcompat
  let g := openFactor (terminalEtale X) (⊤ : X.Opens) (fun _ => by trivial)
  refine ⟨(quotientDivisor X).obj.map g.op d,?_⟩
  constructor
  · rw [← ConcreteCategory.comp_apply,← Functor.map_comp,← op_comp]
    rw [openArrow_unique ((isTerminalEtale X).from (openObject E.U) ≫ g)
      ((opensEtale X).map (homOfLE (x:=E.U) le_top))]
    exact hd₁ true
  · rw [← ConcreteCategory.comp_apply,← Functor.map_comp,← op_comp]
    rw [openArrow_unique ((isTerminalEtale X).from (openObject (W p)) ≫ g)
      ((opensEtale X).map (homOfLE (x:=W p) le_top))]
    exact hd₁ false

def globalClass : (quotientDivisor X).obj.obj (op (terminalEtale X)) :=
  Classical.choose (exists_global_class hd E)

theorem globalClass_restrict_U :
    (quotientDivisor X).obj.map ((isTerminalEtale X).from (openObject E.U)).op (globalClass hd E) =
      localClass E := (Classical.choose_spec (exists_global_class hd E)).1
theorem globalClass_restrict_W :
    (quotientDivisor X).obj.map ((isTerminalEtale X).from (openObject (W p))).op (globalClass hd E) =
      0 := (Classical.choose_spec (exists_global_class hd E)).2

theorem globalClass_support :
    (quotientDivisor X).obj.map
       ((postBaseAdjunction (W p).ι).counit.app (terminalEtale X)).op (globalClass hd E) = 0 := by
  let Q := (postcomposeEtale (W p).ι).obj ((etaleBase (W p).ι).obj (terminalEtale X))
  let k : Q ⟶ openObject (W p) := openFactor Q (W p) (fun z => by
    change (W p).ι (pullback.snd (terminalEtale X).hom (W p).ι z) ∈ W p
    exact (pullback.snd (terminalEtale X).hom (W p).ι z).prop)
  have h : k ≫ (isTerminalEtale X).from (openObject (W p)) =
      (postBaseAdjunction (W p).ι).counit.app (terminalEtale X) :=
    (isTerminalEtale X).hom_ext _ _
  rw [← h,op_comp,Functor.map_comp,ConcreteCategory.comp_apply]
  have hg := congrArg (fun z : (quotientDivisor X).obj.obj (op (openObject (W p))) =>
    (quotientDivisor X).obj.map k.op z) (globalClass_restrict_W hd E)
  rw [map_zero] at hg
  exact hg

def supportedClass : (supportedGlobalSections (i p)).obj (quotientDivisor X) :=
  (supportSectionsEquiv (i p) (quotientDivisor X) (terminalEtale X)).symm
    ⟨globalClass hd E,globalClass_support hd E⟩

def pointGenerator : closedSupportGenerator (i p) ⟶ quotientDivisor X :=
  (supportedGlobalHomEquiv (i p) (quotientDivisor X)).symm (supportedClass hd E)

theorem pointGenerator_global :
    closedGlobalHomEquiv (quotientDivisor X) (closedConstantRestriction (i p) ≫ pointGenerator hd E) =
      globalClass hd E := by
  rw [← supportedGlobalHomEquiv_eval,pointGenerator,AddEquiv.apply_symm_apply]
  exact (supportSectionsEquiv_apply (i p) (quotientDivisor X) (terminalEtale X)
      (supportedClass hd E)).symm.trans (by
    rw [supportedClass,AddEquiv.apply_symm_apply])

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.CurveDivisorSupport
end

section
open CategoryTheory Limits Opposite _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open GrothendieckTopology IsLocalRing TopologicalSpace Order
open scoped nonZeroDivisors ZeroObject
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleStructureGerm
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleStructureSheaf
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.ClosedImmersionDirectImage
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleGlobalSupportExt
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleClosedSupport
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.GeometricStrictHenselization
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.StrictHenselization
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.PicardDescent
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.PicardChow
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.AffineEtalePointColimit
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.AffineRingPushforward TruthMines.Core.AlgebraicGeometry.EtaleMotives.CurveGenericStalk TruthMines.Core.AlgebraicGeometry.EtaleMotives.CurveDivisorStalk TruthMines.Core.AlgebraicGeometry.EtaleMotives.CurveDivisorSection
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.CurveDivisorSupport TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleUnitStalk TruthMines.Core.AlgebraicGeometry.EtaleMotives.DvrUnitOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 120000
universe u
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.CurveDivisorAssembly
variable {X : Scheme.{u}} [IsIntegral X] [_root_.AlgebraicGeometry.IsNoetherian X]
  (hd : krullDim X = 1) (hreg : ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x))
variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)

private theorem irreducible_of_comp_iso {A B C : CommRingCat.{u}}
    {f : A ⟶ B} {e : B ≅ C} {g : A ⟶ C} (h : f ≫ e.hom = g) (t : A)
    (ht : Irreducible (g t)) : Irreducible (f t) := by
  apply (MulEquiv.irreducible_iff (e.commRingCatIsoToRingEquiv : B ≃+* C)).mp
  change Irreducible ((f ≫ e.hom) t)
  rw [h]
  exact ht

theorem ordinaryUniformizer_maps_irreducible
    (hv : IsDiscreteValuationRing (X.presheaf.stalk (underlyingPoint s)))
    (t : X.presheaf.stalk (underlyingPoint s)) (ht : maximalIdeal (X.presheaf.stalk (underlyingPoint s)) =
      Ideal.span {t}) (ht₀ : t ≠ 0) :
    Irreducible (TruthMines.Core.AlgebraicGeometry.EtaleMotives.CurveGeometricGerm.ordinaryMap s t) := by
  let R := X.presheaf.stalk (underlyingPoint s)
  letI : IsDiscreteValuationRing R := hv
  obtain ⟨hD,hV⟩ := TruthMines.Core.AlgebraicGeometry.EtaleMotives.StrictHenselDvr.strictDvr R
  letI : IsDomain (strictHenselization R) := hD
  letI : IsDiscreteValuationRing (strictHenselization R) := hV
  apply irreducible_of_comp_iso (geometricStrictHenselizationIso_base s) t
  apply IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal
    (baseMap R t) ((map_ne_zero_iff _ (baseMap_faithfullyFlat R).injective).2 ht₀)
  rw [← baseMap_maximalIdeal R,ht,Ideal.map_span,Set.image_singleton]

private theorem affineEquation_uniformizer {U : X.Opens} (hU : IsAffineOpen U) {x : X} (hxU : x ∈ U)
    (a : Γ(X,U)) (he : (hU.primeIdealOf ⟨x,hxU⟩).asIdeal = Ideal.span {a}) :
    maximalIdeal (X.presheaf.stalk x) = Ideal.span {X.presheaf.germ U x hxU a} := by
  let S := X.presheaf.stalk x
  letI : Algebra Γ(X,U) S := TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x,hxU⟩
  letI : IsLocalization.AtPrime S (hU.primeIdealOf ⟨x,hxU⟩).asIdeal :=
    hU.isLocalization_stalk ⟨x,hxU⟩
  have H := IsLocalization.AtPrime.map_eq_maximalIdeal (hU.primeIdealOf ⟨x,hxU⟩).asIdeal S
  rw [he,Ideal.map_span,Set.image_singleton] at H
  exact H.symm

variable {p : ClosedPoint (X:=X)} (E : PointEquation p) (hp : underlyingPoint s = p.val)
abbrev atClosed : underlyingPoint s ≠ genericPoint X :=
  hp.symm ▸ (TruthMines.Core.AlgebraicGeometry.EtaleMotives.RegularCurve.closed_iff hd).1 p.property

theorem globalClass_order_one :
    (divisorFiberOrder s hd hreg (atClosed (s:=s) hd hp)).hom
      ((Φ s).toPresheafFiber (terminalEtale X) (terminalPoint s) (quotientDivisor X).obj
        (globalClass hd E)) = 1 := by
  let x := underlyingPoint s
  have hx : x ≠ genericPoint X := atClosed (s:=s) hd hp
  have hxU : x ∈ E.U := by
    change underlyingPoint s ∈ E.U
    rw [hp]
    exact E.hxU
  let t := X.presheaf.germ E.U x hxU E.a
  have ht : maximalIdeal (X.presheaf.stalk x) = Ideal.span {t} := by
    apply affineEquation_uniformizer E.hU hxU E.a
    simpa [x,hp] using E.he
  have ht₀ : t ≠ 0 :=
    (map_ne_zero_iff _ (germ_injective_of_isIntegral X x hxU)).2 E.ha
  have hirr := ordinaryUniformizer_maps_irreducible s (TruthMines.Core.AlgebraicGeometry.EtaleMotives.RegularCurve.stalk_dvr hd hreg hx) t ht ht₀
  let V := openObject E.U
  let v : (Φ s).fiber.obj V := openPoint s x (TruthMines.Core.AlgebraicGeometry.EtaleMotives.CurveGeometricGerm.pointEq s) E.U hxU
  let g := (isTerminalEtale X).from V
  have hg : (Φ s).fiber.map g v = terminalPoint s := by
    apply Over.OverMorphism.ext
    change v.left ≫ g.left = s
    have hh : g.left = V.hom := by simpa [terminalEtale] using MorphismProperty.Over.w g
    rw [hh]
    exact Over.w v
  have h := Point.toPresheafFiber_w (Φ s) (P:=(quotientDivisor X).obj) g v
  rw [hg] at h
  have hdg : (Φ s).toPresheafFiber (terminalEtale X) (terminalPoint s) (quotientDivisor X).obj
      (globalClass hd E) = (Φ s).toPresheafFiber V v (quotientDivisor X).obj (localClass E) := by
    rw [← h,ConcreteCategory.comp_apply,show (quotientDivisor X).obj.map g.op (globalClass hd E) =
      localClass E from globalClass_restrict_U hd E]
  rw [hdg]
  let a := rationalSection (rUnit E) V
  change (divisorFiberOrder s hd hreg hx).hom
    ((Φ s).toPresheafFiber V v (quotientDivisor X).obj ((quotientπ X).hom.app (op V) a)) = 1
  rw [← Point.toPresheafFiber_naturality_apply (Φ s) (quotientπ X).hom V v a]
  let z := (Φ s).toPresheafFiber V v (genericGm X).obj a
  change (divisorFiberOrder s hd hreg hx).hom ((fiber s).map (quotientπ X) z) = 1
  have hh' := ConcreteCategory.congr_hom (divisorFiberOrder_π s hd hreg hx) z
  change (divisorFiberOrder s hd hreg hx).hom ((fiber s).map (quotientπ X) z) =
    valuationDvrUnits s hd hreg hx ((pushGmFiberIso (ChowPush.genericMap X) s).hom z) at hh'
  rw [hh']
  apply valuationDvrUnits_uniformizer s hd hreg hx (TruthMines.Core.AlgebraicGeometry.EtaleMotives.CurveGeometricGerm.ordinaryMap s t) hirr
  change (unitsStalkEval s (pullRing (ChowPush.genericMap X)) ((Φ s).toPresheafFiber V v
    ((pullRing (ChowPush.genericMap X)) ⋙ TruthMines.Core.AlgebraicGeometry.EtaleMotives.unitsAbFunctor) a)).toMul.val = _
  rw [TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleUnitStalk.unitsStalkEval_val]
  change (Φ s).toPresheafFiber V v (pullRing (ChowPush.genericMap X)) a.toMul.val = _
  have hval : a.toMul.val = (ringPullUnit (ChowPush.genericMap X)).app (op V) (E.U.topIso.inv E.a) :=
    rationalSection_of_regular E.U E.a (rUnit E) rfl
  rw [hval,← Point.toPresheafFiber_naturality_apply (Φ s) (ringPullUnit (ChowPush.genericMap X)) V v]
  congr 1
  have hh := ordinaryGermMap_germ s x (TruthMines.Core.AlgebraicGeometry.EtaleMotives.CurveGeometricGerm.pointEq s) E.U hxU
  exact (ConcreteCategory.congr_hom hh E.a).symm

abbrev L := AddCommGrpCat.of (ULift.{u} ℤ)
abbrev constP := (Functor.const X.Etaleᵒᵖ).obj (L.{u})
abbrev constOneSec := closedGlobalHomEquiv (constantGenerator X) (𝟙 (constantGenerator X))

theorem constOneSec_eq :
    constOneSec (X:=X) = (CategoryTheory.toSheafify X.smallEtaleTopology (constP (X:=X))).app
      (op (terminalEtale X)) (ULift.up 1) := by
  simp only [constOneSec,closedGlobalHomEquiv,AddEquiv.trans_apply,Adjunction.homAddEquiv_apply,
    Adjunction.homEquiv_id]
  change (AddCommGrpCat.uliftZMultiplesAddEquiv _) (((constantSheafAdj X.smallEtaleTopology Ab.{u}
    (isTerminalEtale X)).unit.app (L.{u}))) = _
  rw [constantSheafAdj,Adjunction.comp_unit_app]
  rfl

theorem constOneSec_germ :
    (constantSheafFiberIso (Φ s) (L.{u})).hom
      ((Φ s).toPresheafFiber (terminalEtale X) (terminalPoint s) (constantGenerator X).obj
        (constOneSec (X:=X))) = ULift.up 1 := by
  rw [constOneSec_eq]
  change (constantSheafFiberIso (Φ s) (L.{u})).hom
    ((Φ s).toPresheafFiber (terminalEtale X) (terminalPoint s)
      (CategoryTheory.sheafify X.smallEtaleTopology (constP (X:=X)))
      ((CategoryTheory.toSheafify X.smallEtaleTopology (constP (X:=X))).app
        (op (terminalEtale X)) (ULift.up 1))) = _
  rw [← Point.toPresheafFiber_naturality_apply (Φ s) (CategoryTheory.toSheafify
    X.smallEtaleTopology (constP (X:=X)))]
  change ((constantSheafFiberIso (Φ s) (L.{u})).hom)
    (((Φ s).presheafFiber.map (CategoryTheory.toSheafify X.smallEtaleTopology (constP (X:=X))))
      ((Φ s).toPresheafFiber (terminalEtale X) (terminalPoint s) (constP (X:=X)) (ULift.up 1))) = _
  rw [← ConcreteCategory.comp_apply]
  change (((((Φ s).presheafToSheafCompSheafFiberIso Ab.{u}).app (constP (X:=X))).inv ≫
    (constantSheafFiberIso (Φ s) (L.{u})).hom)
    ((Φ s).toPresheafFiber (terminalEtale X) (terminalPoint s) (constP (X:=X)) (ULift.up 1))) = _
  simp only [constantSheafFiberIso,Iso.trans_hom,Iso.inv_hom_id_assoc]
  exact ConcreteCategory.congr_hom (IsColimit.comp_coconePointUniqueUpToIso_hom
    (colimit.isColimit ((Functor.const (Φ s).fiber.Elementsᵒᵖ).obj (L.{u})))
    (isColimitConstCocone _ (L.{u})) (op ((Φ s).fiber.elementsMk (terminalEtale X)
      (terminalPoint s)))) (ULift.up 1)

theorem composite_constGenerator_order :
    let d := divisorFiberOrder s hd hreg (atClosed (s:=s) hd hp)
    (fiber s).map (closedConstantRestriction (i p) ≫ pointGenerator hd E) ≫ d.hom
      = (constantSheafFiberIso (Φ s) (L.{u})).hom := by
  let d := divisorFiberOrder s hd hreg (atClosed (s:=s) hd hp)
  let e := constantSheafFiberIso (Φ s) (L.{u})
  let g := closedConstantRestriction (i p) ≫ pointGenerator hd E
  let M := (fiber s).map g ≫ d.hom
  let v := (Φ s).toPresheafFiber (terminalEtale X) (terminalPoint s) (constantGenerator X).obj
    (constOneSec (X:=X))
  have hv : e.hom v = ULift.up 1 := constOneSec_germ s
  have hM : M v = 1 := by
    have h := closedGlobalHomEquiv_natural g (𝟙 (constantGenerator X))
    rw [Category.id_comp,pointGenerator_global hd E] at h
    change globalClass hd E = g.hom.app (op (terminalEtale X)) (constOneSec (X:=X)) at h
    change d.hom ((Φ s).presheafFiber.map g.hom v) = 1
    rw [Point.toPresheafFiber_naturality_apply,← h]
    exact globalClass_order_one hd hreg s E hp
  apply (cancel_epi e.inv).1
  rw [← Category.assoc,Iso.inv_hom_id]
  apply ConcreteCategory.hom_ext
  intro z
  have hz : z = z.down • (ULift.up 1 : ULift.{u} ℤ) := by
    cases z with
    | up n =>
      apply ULift.ext
      change n = n • (1 : ℤ)
      simp [zsmul_eq_mul]
  have he : e.inv (ULift.up 1) = v := by
    have hh := congrArg e.inv hv
    simpa only [Iso.hom_inv_id_apply] using hh.symm
  change M (e.inv z) = z
  nth_rw 1 [hz]
  rw [map_zsmul,he,map_zsmul,hM]
  exact hz.symm

include hreg hp in
theorem pointGenerator_iso_at_point : IsIso ((fiber s).map (pointGenerator hd E)) := by
  let d := divisorFiberOrder s hd hreg (atClosed (s:=s) hd hp)
  let g := (fiber s).map (closedConstantRestriction (i p))
  let h := (fiber s).map (pointGenerator hd E)
  haveI : Epi g := inferInstance
  haveI : IsIso (g ≫ h ≫ d.hom) := by
    rw [← Category.assoc,← Functor.map_comp,composite_constGenerator_order hd hreg s E hp]
    infer_instance
  haveI : Mono g := mono_of_mono g (h ≫ d.hom)
  haveI : IsIso g := isIso_of_mono_of_epi g
  haveI : IsIso (h ≫ d.hom) := IsIso.of_isIso_comp_left g _
  exact IsIso.of_isIso_comp_right h d.hom

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.CurveDivisorAssembly
end
