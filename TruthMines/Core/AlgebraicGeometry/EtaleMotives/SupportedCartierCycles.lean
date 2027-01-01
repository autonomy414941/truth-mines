/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.LineBundleZeroBaseChange
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.LineBundleZeroFundamental
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ClosedCapProjection

/-! # The zero-section intersection on cycles, valued in the Chow group of its support

The zero scheme, both legs of its fibre product with an integral closed subscheme, and
the first Chern class used when the section vanishes identically are all intrinsic.
Stacks Project, Definition 42.29.1. -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u
variable {X Y Z : Scheme.{u}}

theorem closedChowPushCompatible_comp [_root_.AlgebraicGeometry.IsNoetherian X]
    [_root_.AlgebraicGeometry.IsNoetherian Y] [_root_.AlgebraicGeometry.IsNoetherian Z]
    (p : X ⟶ Y) (q : Y ⟶ Z) [IsClosedImmersion p] [IsClosedImmersion q] (r : X ⟶ Z)
    [IsClosedImmersion r] (e : p ≫ q = r)
    (dX : CycleDimensionFunction X) (dY : CycleDimensionFunction Y) (dZ : CycleDimensionFunction Z)
    (k : ℤ) (hp : ∀ x,dY.dim (p x) = dX.dim x) (hq : ∀ y,dZ.dim (q y) = dY.dim y)
    (hr : ∀ x,dZ.dim (r x) = dX.dim x) (z : ChowGroup dX k) :
    closedChowPushCompatible q dY dZ k hq (closedChowPushCompatible p dX dY k hp z) =
      closedChowPushCompatible r dX dZ k hr z := by
  induction z using QuotientAddGroup.induction_on with
  | _ z =>
    apply congrArg (QuotientAddGroup.mk' (rationalEquivalences dZ k))
    apply Subtype.ext
    change cycleExtend _ (cycleExtend _ z.val) = cycleExtend _ z.val
    rw [cycleExtend_comp]
    apply congrArg (fun a : X ↪ Z ↦ cycleExtend a z.val)
    ext x
    exact congrArg (fun t : X ⟶ Z ↦ t x) e

variable [_root_.AlgebraicGeometry.IsNoetherian X] {M : X.Modules}
variable (hM : IsRankOneSchemeModule M) (s : Γ(M,⊤))
local notation "D" => sectionZeroScheme hM s
local notation "ιD" => sectionZeroImmersion hM s
instance sectionZeroScheme_isNoetherian : _root_.AlgebraicGeometry.IsNoetherian D := noetherian_of_immersion ιD

section OnOne
variable (W : IntegralSubscheme X)
local notation "i" => W.inclusion
local notation "hN" => isRankOneSchemeModule_pullback i hM
local notation "v" => pullModuleSection i M ⊤ s
local notation "E" => sectionZeroScheme hN v
local notation "ιE" => sectionZeroImmersion hN v

/-- If the restricted section vanishes, the integral subscheme factors scheme-theoretically. -/
def zeroComponentLift (hv : v = 0) : W.carrier ⟶ D :=
  IsClosedImmersion.lift ιD i (by
    change (sectionZeroIdeal hM s).subschemeι.ker ≤ _
    rw [Scheme.IdealSheafData.ker_subschemeι]
    exact (sectionZeroIdeal_le_ker i hM s).mpr hv)

@[reassoc (attr := simp)] theorem zeroComponentLift_fac (hv : v = 0) :
    zeroComponentLift hM s W hv ≫ ιD = i := IsClosedImmersion.lift_fac _ _ _

instance (hv : v = 0) : IsClosedImmersion (zeroComponentLift hM s W hv) := by
  have : IsClosedImmersion (zeroComponentLift hM s W hv ≫ ιD) := by rw [zeroComponentLift_fac]; infer_instance
  exact IsClosedImmersion.of_comp_isClosedImmersion (zeroComponentLift hM s W hv) ιD

/-- The inclusion of the scheme-theoretic section intersection into the original support. -/
def zeroIntersectionToSupport : E ⟶ D :=
  (sectionZeroBaseChangeIso i hM s).hom ≫ pullback.snd i ιD

instance : IsClosedImmersion (zeroIntersectionToSupport hM s W) := by
  unfold zeroIntersectionToSupport
  infer_instance

@[reassoc] theorem zeroIntersectionToSupport_fac :
    zeroIntersectionToSupport hM s W ≫ ιD = ιE ≫ i := by
  unfold zeroIntersectionToSupport
  rw [Category.assoc,←pullback.condition,←Category.assoc,sectionZeroBaseChangeIso_over]



theorem supportDim_zero (δ : CycleDimensionFunction X) (hv : v = 0) (x : W.carrier) :
    (δ.onClosed ιD).dim (zeroComponentLift hM s W hv x) = (δ.onClosed i).dim x :=
  congrArg (fun f : W.carrier ⟶ X ↦ δ.dim (f x)) (zeroComponentLift_fac hM s W hv)

theorem supportDim_inter (δ : CycleDimensionFunction X) (x : E) :
    (δ.onClosed ιD).dim (zeroIntersectionToSupport hM s W x) = ((δ.onClosed i).onClosed ιE).dim x :=
  congrArg (fun f : E ⟶ X ↦ δ.dim (f x)) (zeroIntersectionToSupport_fac hM s W)


/-- For a component not contained in the zero scheme we use the fundamental cycle of its
scheme-theoretic intersection. In the contained case we instead push the genuine Chow Chern
class of the restricted sheaf into the support. Neither operation lifts a Chow class by choice. -/
def zeroSupportComponent (δ : CycleDimensionFunction X) :
    ChowGroup (δ.onClosed ιD) ((δ.onClosed i).dim (genericPoint W.carrier)-1) := by
  classical
  have : _root_.AlgebraicGeometry.IsNoetherian E := noetherian_of_immersion ιE
  by_cases hv : v = 0
  · exact closedChowPushCompatible (zeroComponentLift hM s W hv) (δ.onClosed i) (δ.onClosed ιD) _
      (supportDim_zero hM s W δ hv) (lineBundleChowClass (δ.onClosed i) hN)
  · exact closedChowPushCompatible (zeroIntersectionToSupport hM s W) ((δ.onClosed i).onClosed ιE)
      (δ.onClosed ιD) _ (supportDim_inter hM s W δ)
      (QuotientAddGroup.mk (⟨fundamentalCycle E,sectionZeroFundamentalCycle_mem (δ.onClosed i) hN v hv⟩ :
        degreeCycles ((δ.onClosed i).onClosed ιE) _))

/-- The support-valued component formula really lifts the first Chern class of its integral
component along the closed immersion. No injectivity of the closed Chow push is needed. -/
theorem zeroSupportComponent_push (δ : CycleDimensionFunction X) :
    closedChowPush ιD δ _ (zeroSupportComponent hM s W δ) =
      closedChowPush i δ _ (lineBundleChowClass (δ.onClosed i) hN) := by
  classical
  have : _root_.AlgebraicGeometry.IsNoetherian E := noetherian_of_immersion ιE
  unfold zeroSupportComponent
  split_ifs with hv
  · exact closedChowPushCompatible_comp _ _ _ (zeroComponentLift_fac hM s W hv) _ _ _ _
      (supportDim_zero hM s W δ hv) (fun _ ↦ rfl) (fun _ ↦ rfl) _
  · rw [lineBundleChowClass_eq_closedChowPush (δ.onClosed i) hN v hv]
    let z : ChowGroup ((δ.onClosed i).onClosed ιE) ((δ.onClosed i).dim (genericPoint W.carrier)-1) :=
      QuotientAddGroup.mk (⟨fundamentalCycle E,sectionZeroFundamentalCycle_mem (δ.onClosed i) hN v hv⟩ :
        degreeCycles ((δ.onClosed i).onClosed ιE) _)
    exact (closedChowPushCompatible_comp (zeroIntersectionToSupport hM s W) ιD (ιE ≫ i)
      (zeroIntersectionToSupport_fac hM s W) _ _ _ _ (supportDim_inter hM s W δ)
      (fun _ ↦ rfl) (fun _ ↦ rfl) z).trans
      (closedChowPushCompatible_comp ιE i (ιE ≫ i) rfl _ _ _ _
        (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) z).symm

end OnOne

def IntegralSubscheme.zeroSupportInDegree (W : IntegralSubscheme X) (δ : CycleDimensionFunction X)
    (k : ℤ) (hw : δ.dim (W.inclusion (genericPoint W.carrier)) = k+1) :
    ChowGroup (δ.onClosed ιD) k := by
  have h : (δ.onClosed W.inclusion).dim (genericPoint W.carrier)-1 = k := by
    change δ.dim (W.inclusion (genericPoint W.carrier))-1 = k; omega
  exact h ▸ zeroSupportComponent hM s W δ

theorem IntegralSubscheme.zeroSupportInDegree_push (W : IntegralSubscheme X) (δ : CycleDimensionFunction X)
    (k : ℤ) (hw : δ.dim (W.inclusion (genericPoint W.carrier)) = k+1) :
    closedChowPush ιD δ k (W.zeroSupportInDegree hM s δ k hw) = W.capLineBundle δ k hw hM := by
  have e : k = (δ.onClosed W.inclusion).dim (genericPoint W.carrier)-1 := by
    change k = δ.dim (W.inclusion (genericPoint W.carrier))-1; omega
  subst k
  exact zeroSupportComponent_push hM s W δ

/-- The full integral cycle operator valued in the Chow group of the scheme-theoretic
zero locus, before rational equivalence on the source. -/
def zeroSupportCycleCap (δ : CycleDimensionFunction X) (k : ℤ) :
    degreeCycles δ (k+1) →+ ChowGroup (δ.onClosed ιD) k :=
  (extendPointCycles (fun x ↦ if hx : δ.dim x = k+1 then
    (pointClosure X x).zeroSupportInDegree hM s δ k (by simpa only [pointClosure_generic] using hx)
    else 0)).comp (degreeCycles δ (k+1)).subtype

/-- Forgetting support recovers the ordinary first-Chern operator on *all* cycles,
also for nonregular sections on nonreduced ambient schemes. -/
theorem zeroSupportCycleCap_push (δ : CycleDimensionFunction X) (k : ℤ) :
    (closedChowPush ιD δ k).comp (zeroSupportCycleCap hM s δ k) = lineBundleCapCycles δ k hM := by
  apply degreeHom_ext_on_points
  intro x hx
  rw [AddMonoidHom.comp_apply,lineBundleCapCycles_point δ k x hx hM]
  simpa [zeroSupportCycleCap,extendPointCycles,pointBasisOne,hx] using
    (pointClosure X x).zeroSupportInDegree_push hM s δ k (by simpa using hx)

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
