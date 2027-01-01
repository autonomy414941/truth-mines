module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.AdicConstantComparison
public import Mathlib.Topology.Instances.ZMod
public import TruthMines.Core.NumberTheory.PadicHodge.PadicResidueLimit
public import TruthMines.Core.NumberTheory.PadicHodge.TateIntegralScalars
public import Mathlib.CategoryTheory.Sites.Limits

/-!
# The finite coefficient tower on the native small pro-étale site

The coefficient transitions are the actual reduction maps of ZMod and
the integral coefficient sheaf maps to this tower by the native p-adic
reductions. Discrete constant sheaves and topological finite coefficient
sheaves are compared by the natural isomorphism of AdicConstantComparison.
-/

@[expose] public section
open CategoryTheory Limits Opposite _root_.AlgebraicGeometry Filter
open scoped Topology

universe u
noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Coefficients
variable (X : Scheme.{u}) {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  [TopologicalSpace R] [TopologicalSpace S] [TopologicalSpace T]
  [IsTopologicalRing R] [IsTopologicalRing S] [IsTopologicalRing T]

lemma coefficientChange_id :
    coefficientChange (RingHom.id R) continuous_id X = 𝟙 _ := by
  ext U a
  rfl

lemma coefficientChange_comp (c : R →+* S) (d : S →+* T)
    (hc : Continuous c) (hd : Continuous d) :
    coefficientChange (d.comp c) (hd.comp hc) X =
      coefficientChange c hc X ≫ coefficientChange d hd X := by
  ext U a
  rfl
end Coefficients

variable (l : ℕ) [Fact l.Prime] (X : Scheme.{u})

/-- The actual transition in the finite adic coefficient tower. -/
def finiteAdicReduction {m n : ℕᵒᵖ} (f : m ⟶ n) :
    ZMod (l ^ m.unop) →+* ZMod (l ^ n.unop) :=
  ZMod.castHom (pow_dvd_pow l (leOfHom f.unop)) _

/-- The actual finite ZMod coefficient sheaves, using native discrete topology. -/
def finiteAdicDiagram : ℕᵒᵖ ⥤ proAb X where
  obj n := adicCoeff (ZMod (l ^ n.unop)) X
  map f := coefficientChange (finiteAdicReduction l f) continuous_of_discreteTopology X
  map_id n := by
    have e : finiteAdicReduction l (𝟙 n) = RingHom.id _ := Subsingleton.elim _ _
    simpa [e] using (coefficientChange_id (R := ZMod (l ^ n.unop)) X)
  map_comp {n m k} f g := by
    have e : finiteAdicReduction l (f ≫ g) =
        (finiteAdicReduction l g).comp (finiteAdicReduction l f) :=
      Subsingleton.elim _ _
    simpa [e] using coefficientChange_comp X (finiteAdicReduction l f)
      (finiteAdicReduction l g) continuous_of_discreteTopology continuous_of_discreteTopology

/-- The corresponding tower of actual constant sheaves with canonical
finite-ring reduction maps. -/
def finiteConstantDiagram : ℕᵒᵖ ⥤ proAb X where
  obj n := (constantSheaf (Scheme.ProEt.topology X) Ab.{u+1}).obj
    (AddCommGrpCat.of (ULift.{u+1} (ZMod (l ^ n.unop))))
  map f := (constantSheaf (Scheme.ProEt.topology X) Ab.{u+1}).map
    (discreteConstantValueMap.{u} (finiteAdicReduction l f))
  map_id n := by
    have e : finiteAdicReduction l (𝟙 n) = RingHom.id _ := Subsingleton.elim _ _
    have h : discreteConstantValueMap.{u} (RingHom.id (ZMod (l ^ n.unop))) =
        𝟙 _ := by ext a; rfl
    rw [e, h, CategoryTheory.Functor.map_id]
  map_comp f g := by
    have e : finiteAdicReduction l (f ≫ g) =
        (finiteAdicReduction l g).comp (finiteAdicReduction l f) :=
      Subsingleton.elim _ _
    have h : discreteConstantValueMap.{u}
        ((finiteAdicReduction l g).comp (finiteAdicReduction l f)) =
      discreteConstantValueMap.{u} (finiteAdicReduction l f) ≫
        discreteConstantValueMap.{u} (finiteAdicReduction l g) := by ext a; rfl
    rw [e, h, CategoryTheory.Functor.map_comp]

/-- The comparison with discrete continuous coefficients respects every
transition of the genuine finite tower. -/
def finiteConstantDiagramIso : finiteConstantDiagram l X ≅ finiteAdicDiagram l X :=
  NatIso.ofComponents (fun n => discreteCoefficientIso X (ZMod (l ^ n.unop)))
    (fun f => discreteCoefficientIso_natural X (finiteAdicReduction l f)
      continuous_of_discreteTopology)

section ContinuousSections

variable (T : Type u) [TopologicalSpace T]

/-- Compatibility of a family of genuine continuous finite-coefficient sections. -/
def compatibleFiniteSections (g : ∀ n : ℕ, C(T, ZMod (l ^ n))) : Prop :=
  ∀ m n : ℕ, ∀ h : m ≤ n, ∀ x : T,
    ZMod.castHom (pow_dvd_pow l h) (ZMod (l ^ m)) (g n x) = g m x


/-- Compatible continuous finite sections lift to a continuous integral section.
Continuity follows from equality of one finite reduction in a neighborhood
and the actual p-adic norm description of its kernel. -/
def integralSectionLift (g : ∀ n : ℕ, C(T, ZMod (l ^ n)))
    (hg : compatibleFiniteSections l T g) : C(T, ℤ_[l]) := by
  let z : T → ℤ_[l] := fun x =>
    (TruthMines.Core.NumberTheory.PadicHodge.exists_of_compatible_residues l (fun n => g n x) (fun m n h => hg m n h x)).choose
  have hz : ∀ x n, PadicInt.toZModPow n (z x) = g n x :=
    fun x n => (TruthMines.Core.NumberTheory.PadicHodge.exists_of_compatible_residues l (fun n => g n x) (fun m n h => hg m n h x)).choose_spec n
  refine ⟨z, ?_⟩
  apply continuous_iff_continuousAt.mpr
  intro x
  rw [Metric.continuousAt_iff']
  intro ε hε
  obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt l hε
  have hopen : IsOpen ((g n) ⁻¹' {g n x}) :=
    (isOpen_discrete _).preimage (g n).continuous
  have hlocal : ∀ᶠ y in 𝓝 x, g n y = g n x :=
    hopen.mem_nhds (by rfl)
  filter_upwards [hlocal] with y hy
  have hker : z y - z x ∈ RingHom.ker (PadicInt.toZModPow n) := by
    rw [RingHom.mem_ker, map_sub, hz, hz, hy, sub_self]
  rw [PadicInt.ker_toZModPow] at hker
  rw [dist_eq_norm]
  exact ((PadicInt.norm_le_pow_iff_mem_span_pow _ n).mpr hker).trans_lt hn

theorem integralSectionLift_spec (g : ∀ n : ℕ, C(T, ZMod (l ^ n)))
    (hg : compatibleFiniteSections l T g) (x : T) (n : ℕ) :
    PadicInt.toZModPow n (integralSectionLift l T g hg x) = g n x :=
  (TruthMines.Core.NumberTheory.PadicHodge.exists_of_compatible_residues l (fun n => g n x) (fun m n h => hg m n h x)).choose_spec n

end ContinuousSections

section Integral

/-- Native continuity of reduction, using the already proved local constancy. -/
lemma integralReductionContinuous (n : ℕ) :
    Continuous (PadicInt.toZModPow n : ℤ_[l] →+* ZMod (l ^ n)) :=
  (TruthMines.Core.NumberTheory.PadicHodge.toZModPow_locallyConstant l n).continuous

/-- The integral coefficient sheaf maps to the finite coefficient tower
by actual residue reductions. -/
def integralAdicCone : Cone (finiteAdicDiagram l X) where
  pt := adicCoeff ℤ_[l] X
  π :=
    { app n := coefficientChange (PadicInt.toZModPow n.unop) (integralReductionContinuous l n.unop) X
      naturality {m n} f := by
        have h : (finiteAdicReduction l f).comp (PadicInt.toZModPow m.unop) =
            PadicInt.toZModPow n.unop :=
          PadicInt.zmod_cast_comp_toZModPow n.unop m.unop (leOfHom f.unop)
        change 𝟙 _ ≫ coefficientChange (PadicInt.toZModPow n.unop) (integralReductionContinuous l n.unop) X =
          coefficientChange (PadicInt.toZModPow m.unop) (integralReductionContinuous l m.unop) X ≫
            coefficientChange (finiteAdicReduction l f) continuous_of_discreteTopology X
        rw [Category.id_comp, ← coefficientChange_comp]
        simp [h] }

section Pointwise

variable (U : X.ProEtᵒᵖ)

abbrev finiteAdicDiagramAt : ℕᵒᵖ ⥤ Ab.{u+1} :=
  (finiteAdicDiagram l X ⋙ sheafToPresheaf _ _) ⋙
    (evaluation X.ProEtᵒᵖ Ab.{u+1}).obj U

abbrev integralAdicConeAt : Cone (finiteAdicDiagramAt l X U) :=
  ((evaluation X.ProEtᵒᵖ Ab.{u+1}).obj U).mapCone
    ((sheafToPresheaf _ _).mapCone (integralAdicCone l X))

variable (s : Cone (finiteAdicDiagramAt l X U))

def finiteSectionsOf (a : s.pt) (n : ℕ) : C(U.unop.left, ZMod (l ^ n)) :=
  let q : s.pt ⟶ AddCommGrpCat.of (ULift.{u+1} C(U.unop.left, ZMod (l ^ n))) :=
    s.π.app (op n)
  (q.hom a).down

omit [Fact l.Prime] in
theorem finiteSectionsOf_compatible (a : s.pt) :
    compatibleFiniteSections l U.unop.left (finiteSectionsOf l X U s a) := by
  intro m n h x
  let f : op n ⟶ op m := (homOfLE h).op
  have e := congrArg
    (fun k : s.pt ⟶ AddCommGrpCat.of (ULift.{u+1} C(U.unop.left, ZMod (l ^ m))) =>
      (k.hom a).down x) (s.w f)
  exact e

omit [Fact l.Prime] in
lemma finiteSectionsOf_zero (n : ℕ) : finiteSectionsOf l X U s 0 n = 0 := by
  dsimp [finiteSectionsOf]
  rw [map_zero]
  rfl

omit [Fact l.Prime] in
lemma finiteSectionsOf_add (a b : s.pt) (n : ℕ) :
    finiteSectionsOf l X U s (a+b) n =
      finiteSectionsOf l X U s a n + finiteSectionsOf l X U s b n := by
  dsimp [finiteSectionsOf]
  rw [map_add]
  rfl

/-- The genuine integral continuous lift of a cone at any site object. -/
def integralLiftFromCone : s.pt ⟶ (integralAdicConeAt l X U).pt :=
  AddCommGrpCat.ofHom
    { toFun := fun a => ULift.up (integralSectionLift l U.unop.left
        (finiteSectionsOf l X U s a) (finiteSectionsOf_compatible l X U s a))
      map_zero' := by
        apply ULift.ext
        apply ContinuousMap.ext
        intro x
        apply PadicInt.ext_of_toZModPow.mp
        intro n
        change PadicInt.toZModPow n
          (integralSectionLift l U.unop.left (finiteSectionsOf l X U s 0)
            (finiteSectionsOf_compatible l X U s 0) x) =
          PadicInt.toZModPow n 0
        rw [integralSectionLift_spec, finiteSectionsOf_zero, map_zero]
        rfl
      map_add' a b := by
        apply ULift.ext
        apply ContinuousMap.ext
        intro x
        apply PadicInt.ext_of_toZModPow.mp
        intro n
        change PadicInt.toZModPow n
          (integralSectionLift l U.unop.left (finiteSectionsOf l X U s (a+b))
            (finiteSectionsOf_compatible l X U s (a+b)) x) =
          PadicInt.toZModPow n
            (integralSectionLift l U.unop.left (finiteSectionsOf l X U s a)
                (finiteSectionsOf_compatible l X U s a) x +
              integralSectionLift l U.unop.left (finiteSectionsOf l X U s b)
                (finiteSectionsOf_compatible l X U s b) x)
        rw [map_add, integralSectionLift_spec, integralSectionLift_spec,
          integralSectionLift_spec, finiteSectionsOf_add]
        rfl }

/-- The pointwise universal property of the actual integral coefficient cone. -/
def integralAdicIsLimitAt : IsLimit (integralAdicConeAt l X U) where
  lift := integralLiftFromCone l X U
  fac s n := by
    ext a
    apply ULift.ext
    apply ContinuousMap.ext
    intro x
    exact integralSectionLift_spec l U.unop.left (finiteSectionsOf l X U s a)
      (finiteSectionsOf_compatible l X U s a) x n.unop
  uniq s m w := by
    ext a
    apply ULift.ext
    apply ContinuousMap.ext
    intro x
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    have e := congrArg
      (fun k : s.pt ⟶ AddCommGrpCat.of (ULift.{u+1} C(U.unop.left, ZMod (l ^ n))) =>
        (k.hom a).down x) (w (op n))
    exact e.trans (integralSectionLift_spec l U.unop.left
      (finiteSectionsOf l X U s a) (finiteSectionsOf_compatible l X U s a) x n).symm

end Pointwise


/-- The integral native coefficient sheaf has the limit property on the
topological finite coefficient tower. -/
def integralAdicIsLimit : IsLimit (integralAdicCone l X) :=
  isLimitOfReflects (sheafToPresheaf _ _)
    (evaluationJointlyReflectsLimits _ (integralAdicIsLimitAt l X))

/-- The same cone transported to the actual constant finite coefficient tower. -/
def integralConstantCone :=
  (Cone.postcompose (finiteConstantDiagramIso l X).inv).obj (integralAdicCone l X)

def integralConstantIsLimit : IsLimit (integralConstantCone l X) :=
  (IsLimit.postcomposeHomEquiv (finiteConstantDiagramIso l X).symm _).2
    (integralAdicIsLimit l X)

/-- Canonical identification with the limit of the finite constant sheaf
tower, on the same lifted native coefficient category as adic cohomology. -/
def integralFiniteConstantIso :
    adicCoeff ℤ_[l] X ≅ limit (finiteConstantDiagram l X) :=
  (limit.isoLimitCone ⟨integralConstantCone l X, integralConstantIsLimit l X⟩).symm

end Integral

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
