module

public import TruthMines.Core.NumberTheory.PadicHodge.ContinuousResolutionLimit
public import TruthMines.Core.NumberTheory.PadicHodge.ContinuousCohomologyLocalization
public import TruthMines.Core.NumberTheory.PadicHodge.SequentialCochainComplex

/-!
# Native continuous cochains of a sequential coefficient limit

The actual projection-induced maps identify the homogeneous cochain
complex of the genuine topological coefficient inverse limit with the
termwise compatible-sequence complex. This is an isomorphism of the
underlying module cochain complexes; invariance of the lifted cochain
is checked by the jointly injective resolution projections.
-/

@[expose] public noncomputable section

namespace TruthMines.Core.NumberTheory.PadicHodge

open CategoryTheory TopRep ContRepresentation ContinuousCohomology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {k G : Type} [CommRing k] [TopologicalSpace k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The actual native coefficient cochain map, with topology forgotten
degreewise. -/
def algebraicNativeCochainMap {X Y : TopRep k G} (f : X ⟶ Y) :
    algebraicContinuousCochains X ⟶ algebraicContinuousCochains Y :=
  ((forget₂ (TopModuleCat k) (ModuleCat k)).mapHomologicalComplex (ComplexShape.up ℕ)).map
    (cochainsMap (ContinuousMonoidHom.id G) f)

/-- Naturality of the canonical comparison from native topological
continuous homology to the underlying module complex. -/
theorem nativeAlgebraicContinuousHomologyEquiv_natural {X Y : TopRep k G} (f : X ⟶ Y)
    (n : ℕ) (x : continuousCohomology n X) :
    nativeAlgebraicContinuousHomologyEquiv Y n
      (_root_.ContinuousCohomology.map (ContinuousMonoidHom.id G) f n x) =
      HomologicalComplex.homologyMap (algebraicNativeCochainMap f) n
        (nativeAlgebraicContinuousHomologyEquiv X n x) := by
  let φ := (HomologicalComplex.shortComplexFunctor (TopModuleCat k) (ComplexShape.up ℕ) n).map
    (cochainsMap (ContinuousMonoidHom.id G) f)
  exact congr($(ShortComplex.mapHomologyIso_inv_naturality
    (F := forget₂ (TopModuleCat k) (ModuleCat k)) φ) x)

variable [DiscreteTopology k] [LocallyCompactSpace G]
variable (A : ℕ → Rep k G) (q : ∀ m, A (m+1) ⟶ A m)

/-- The family of native continuous cochain complexes of the stages. -/
abbrev nativeStageCochains (m : ℕ) :=
  algebraicContinuousCochains (discreteStage A m)

abbrev nativeStageCochainTransition (m : ℕ) :
    nativeStageCochains A (m+1) ⟶ nativeStageCochains A m :=
  algebraicNativeCochainMap (stageHom A q m)

abbrev nativeLimitCochains := algebraicContinuousCochains (limitTopRep A q)

abbrev nativeLimitCochainProjection (m : ℕ) :
    nativeLimitCochains A q ⟶ nativeStageCochains A m :=
  algebraicNativeCochainMap (limitTopProjection A q m)

/-- Projection of a native limit cochain commutes with every stage
transition. -/
theorem nativeLimitCochainProjection_compatible (n : ℕ) (x : (nativeLimitCochains A q).X n)
    (m : ℕ) :
    (nativeStageCochainTransition A q m).f n ((nativeLimitCochainProjection A q (m+1)).f n x) =
      (nativeLimitCochainProjection A q m).f n x := by
  apply Subtype.ext
  exact limitResolutionProjection_compatible A q (n+1) x.val m

/-- The projection map to compatible sequences of native cochains. -/
def nativeCochainLimitMap (n : ℕ) :
    ((nativeLimitCochains A q).X n : Type) →ₗ[k]
      compatibleCochainTerms (nativeStageCochains A) (nativeStageCochainTransition A q) n :=
  (LinearMap.pi fun m => ((nativeLimitCochainProjection A q m).f n).hom).codRestrict
    _ (fun x m => nativeLimitCochainProjection_compatible A q n x m)

@[simp] theorem nativeCochainLimitMap_coordinate (n m : ℕ) (x : (nativeLimitCochains A q).X n) :
    (nativeCochainLimitMap A q n x).val m = (nativeLimitCochainProjection A q m).f n x := rfl

theorem nativeCochainLimitMap_injective (n : ℕ) :
    Function.Injective (nativeCochainLimitMap A q n) := by
  intro x y h
  apply Subtype.ext
  apply limitResolutionProjection_joint_injective A q (n+1)
  intro m
  exact congrArg (fun z : compatibleCochainTerms (nativeStageCochains A)
    (nativeStageCochainTransition A q) n => (z.val m).val) h

theorem nativeCochainLimitMap_surjective (n : ℕ) :
    Function.Surjective (nativeCochainLimitMap A q n) := by
  intro x
  let f (m : ℕ) : Unit → stageResolution A (n+1) m := fun _ => (x.val m).val
  have hcompat (m : ℕ) (d : Unit) :
      (stageResolutionTransition A q (n+1) m).hom (f (m+1) d) = f m d :=
    congrArg Subtype.val (x.prop m)
  obtain ⟨v,_,hv⟩ := limitResolution_lift_family A q (n+1) Unit f
    (fun _ => continuous_const) hcompat
  let u := v ()
  have hu (m : ℕ) : (limitResolutionProjection A q (n+1) m).hom u = (x.val m).val := hv m ()
  have hinv : ∀ g, (limitResolution A q (n+1)).ρ g u = u := by
    intro g
    apply limitResolutionProjection_joint_injective A q (n+1)
    intro m
    have hmap := (limitResolutionProjection A q (n+1) m).hom.isIntertwining g u
    calc
      _ = (stageResolution A (n+1) m).ρ g ((limitResolutionProjection A q (n+1) m).hom u) := hmap
      _ = (stageResolution A (n+1) m).ρ g (x.val m).val :=
        congrArg (fun z : stageResolution A (n+1) m => (stageResolution A (n+1) m).ρ g z) (hu m)
      _ = (x.val m).val := (x.val m).prop g
      _ = _ := (hu m).symm
  refine ⟨⟨u,hinv⟩,Subtype.ext ?_⟩
  funext m
  apply Subtype.ext
  exact hu m

/-- The projection map is an equivalence in each degree. -/
def nativeCochainLimitEquiv (n : ℕ) :
    ((nativeLimitCochains A q).X n : Type) ≃ₗ[k]
      compatibleCochainTerms (nativeStageCochains A) (nativeStageCochainTransition A q) n :=
  LinearEquiv.ofBijective (nativeCochainLimitMap A q n)
    ⟨nativeCochainLimitMap_injective A q n,nativeCochainLimitMap_surjective A q n⟩

/-- The isomorphism of the actual underlying cochain complexes. -/
def nativeCochainLimitIso :
    nativeLimitCochains A q ≅
      compatibleCochainComplex (nativeStageCochains A) (nativeStageCochainTransition A q) :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (nativeCochainLimitEquiv A q n).toModuleIso)
    (by
      intro i j _
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      funext m
      change (nativeStageCochains A m).d i j ((nativeLimitCochainProjection A q m).f i x) =
        (nativeLimitCochainProjection A q m).f j ((nativeLimitCochains A q).d i j x)
      exact congr($((nativeLimitCochainProjection A q m).comm i j) x))

/-- The comparison commutes with each actual projection. -/
theorem nativeCochainLimitIso_projection (m : ℕ) :
    (nativeCochainLimitIso A q).hom ≫
      compatibleCochainProjection (nativeStageCochains A) (nativeStageCochainTransition A q) m =
      nativeLimitCochainProjection A q m := by
  ext n x
  rfl

/-- Surjectivity of the tower's native cochain transitions follows
from the discrete coefficient lifting theorem and continuity of each
stage's group action. -/
theorem nativeStageCochainTransition_surjective
    (horbit : ∀ m (a : A m), IsLocallyConstant (fun g : G => (A m).ρ g a))
    (hq : ∀ m, Function.Surjective (q m).hom) (m n : ℕ) :
    Function.Surjective ((nativeStageCochainTransition A q m).f n) :=
  cochainsMap_surjective_of_discrete (stageHom A q m) (hq m)
    (TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology.discreteTopRep_action_continuous
      (A (m+1)) (horbit (m+1))) n

end TruthMines.Core.NumberTheory.PadicHodge
