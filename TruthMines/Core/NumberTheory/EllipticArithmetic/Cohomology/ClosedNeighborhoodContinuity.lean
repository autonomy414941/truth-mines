/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.NativeContinuousTupleComplex
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ProfiniteCochainStages
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.FilteredHomology
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.OpenSubgroupTupleComparison
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.TupleCoefficientFunctor
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ContinuousCorestriction
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.CohomologicalDimensionFinite
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.CohomologicalDimension
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ClosedContinuousShapiro
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ProfiniteSylow

@[expose] public noncomputable section
open CategoryTheory HomologicalComplex TopRep ContRepresentation
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology
open TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
open TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.FiniteTuples
set_option backward.isDefEq.respectTransparency false

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ClosedNeighborhood

universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (A : Rep.{u} k G)

/-- Actual equivariant tuples on the unchanged ambient group. -/
abbrev ambientTupleSubmodule (H : Subgroup G) (n : ℕ) :=
  equivariantTupleSubmodule (Rep.res H.subtype A) G n

abbrev ambientTupleComplex (H : Subgroup G) :=
  equivariantTupleComplex (Rep.res H.subtype A) G

/-- Forget part of equivariance, keeping the same function of ambient tuples. -/
def ambientTupleRestrictionLinear {H S : Subgroup G} (h : H ≤ S) (n : ℕ) :
    ambientTupleSubmodule A S n →ₗ[k] ambientTupleSubmodule A H n where
  toFun c := ⟨c.val,c.prop.1,fun g v => by
    exact c.prop.2 (⟨g.val,h g.prop⟩ : S) v⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def ambientTupleRestriction {H S : Subgroup G} (h : H ≤ S) :
    ambientTupleComplex A S ⟶ ambientTupleComplex A H where
  f n := ModuleCat.ofHom (ambientTupleRestrictionLinear A h n)
  comm' i j hij := by
    subst hij
    apply ModuleCat.hom_ext
    ext c : 1
    apply Subtype.ext
    funext v
    change ((ambientTupleComplex A H).d i (i+1)
      (ambientTupleRestrictionLinear A h i c)).val v =
      ((ambientTupleComplex A S).d i (i+1) c).val v
    rw [equivariantTupleComplex_d_apply,equivariantTupleComplex_d_apply]
    rfl

theorem ambientTupleRestriction_injective {H S : Subgroup G} (h : H ≤ S) (n : ℕ) :
    Function.Injective ((ambientTupleRestriction A h).f n) := by
  intro c d e
  apply Subtype.ext
  exact congrArg (fun b : ambientTupleSubmodule A H n => b.val) e

theorem ambientTupleRestriction_comp {K H S : Subgroup G} (h : H ≤ S) (g : K ≤ H) :
    ambientTupleRestriction A h ≫ ambientTupleRestriction A g =
      ambientTupleRestriction A (g.trans h) := by
  ext n : 1
  apply ModuleCat.hom_ext
  ext c : 1
  apply Subtype.ext
  rfl

variable [CompactSpace G] [ZeroDimensionalSpace G]

/-- A discrete-continuous coefficient action and compactness allow any
ambient H-equivariant cochain to satisfy the stronger equivariance
condition on some actual open overgroup of H. -/
theorem ambientTupleRestriction_joint_surj (H : Subgroup G)
    (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a))
    (n : ℕ) (c : ambientTupleSubmodule A H n) :
    ∃ S : OpenSubgroup G, ∃ h : H ≤ S.toSubgroup,
      ∃ b : ambientTupleSubmodule A S.toSubgroup n,
        (ambientTupleRestriction A h).f n b = c := by
  let f : (Fin (n+1) → G) → A := c.val
  have hf : IsLocallyConstant f := c.prop.1
  obtain ⟨N,F,hF⟩ := locallyConstant_tuple_factors f hf
  letI := openNormalQuotient_finite N
  let O : Set G := ⋂ q : Fin (n+1) → G ⧸ N.toSubgroup,
    {g | A.ρ g (F q) = F q}
  have hO : IsOpen O := isOpen_iInter_of_finite fun q =>
    (hA (F q)).isOpen_fiber (F q)
  have h1 : (1:G) ∈ O := by
    apply Set.mem_iInter.mpr
    intro q
    change A.ρ 1 (F q) = F q
    rw [map_one]
    rfl
  obtain ⟨V,hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hO h1
  let W : OpenNormalSubgroup G := N ⊓ V
  let Q := openNormalProjection W
  let S : OpenSubgroup G :=
    ⟨(H.map Q.toMonoidHom).comap Q.toMonoidHom,
      (isOpen_discrete _).preimage Q.continuous⟩
  have hHS : H ≤ S.toSubgroup := Subgroup.le_comap_map Q.toMonoidHom H
  have he (s : S) (x : Fin (n+1) → G) :
      f (fun i => (s:G)*x i) = A.ρ s.val (f x) := by
    have hs : Q s.val ∈ H.map Q.toMonoidHom := s.prop
    obtain ⟨g,hg,heq⟩ := hs
    change Q g = Q s.val at heq
    have hq : openNormalProjection N g = openNormalProjection N s.val :=
      congrArg (openNormalTransition N W inf_le_left) heq
    have hfun : f (fun i => (s:G)*x i) = f (fun i => g*x i) := by
      rw [← hF,← hF]
      congr 1
      funext i
      change openNormalProjection N ((s:G)*x i) = openNormalProjection N (g*x i)
      rw [map_mul,map_mul,hq]
    have hgw : g⁻¹ * s.val ∈ W := by
      change (g⁻¹ * s.val) ∈ W.toSubgroup
      apply (QuotientGroup.eq_one_iff _).mp
      change Q (g⁻¹ * s.val) = 1
      rw [map_mul,map_inv,heq]
      simp
    have hgv : g⁻¹ * s.val ∈ V := (show W ≤ V from inf_le_right) hgw
    have hgO : g⁻¹ * s.val ∈ O := hV hgv
    have hfix : A.ρ (g⁻¹*s.val) (f x) = f x := by
      rw [← hF x]
      exact Set.mem_iInter.mp hgO _
    calc
      f (fun i => (s:G)*x i) = f (fun i => g*x i) := hfun
      _ = A.ρ g (f x) := c.prop.2 (⟨g,hg⟩ : H) x
      _ = A.ρ g (A.ρ (g⁻¹*s.val) (f x)) := by rw [hfix]
      _ = A.ρ s.val (f x) := by
        change (A.ρ g * A.ρ (g⁻¹*s.val)) (f x) = _
        rw [← map_mul,mul_inv_cancel_left]
  let b : ambientTupleSubmodule A S.toSubgroup n :=
    ⟨f,hf,fun s x => he ⟨s.val,s.prop⟩ x⟩
  exact ⟨S,hHS,b,Subtype.ext rfl⟩


/-- Reverse inclusion of genuine open overgroups. -/
abbrev NeighborhoodIndex (H : Subgroup G) :=
  {S : OpenSubgroup G // H ≤ S.toSubgroup}ᵒᵈ

instance neighborhoodNonempty (H : Subgroup G) : Nonempty (NeighborhoodIndex H) :=
  ⟨OrderDual.toDual ⟨⊤,show H ≤ (⊤ : Subgroup G) from le_top⟩⟩

instance neighborhoodDirected (H : Subgroup G) : IsDirectedOrder (NeighborhoodIndex H) :=
  ⟨fun i j => by
    let I := OrderDual.ofDual i
    let J := OrderDual.ofDual j
    have h : H ≤ (I.val ⊓ J.val).toSubgroup := by
      intro g hg
      exact ⟨I.property hg,J.property hg⟩
    refine ⟨OrderDual.toDual ⟨I.val ⊓ J.val,h⟩, ?_, ?_⟩
    · exact (inf_le_left : I.val ⊓ J.val ≤ I.val)
    · exact (inf_le_right : I.val ⊓ J.val ≤ J.val)⟩

abbrev ambientNeighborhoodStage {H : Subgroup G} (i : NeighborhoodIndex H) :=
  ambientTupleComplex A (OrderDual.ofDual i).val.toSubgroup

abbrev ambientNeighborhoodTransition {H : Subgroup G} (i j : NeighborhoodIndex H) (h : i ≤ j) :
    ambientNeighborhoodStage A i ⟶ ambientNeighborhoodStage A j :=
  ambientTupleRestriction A (show (OrderDual.ofDual j).val.toSubgroup ≤
      (OrderDual.ofDual i).val.toSubgroup from h)

abbrev ambientNeighborhoodTarget {H : Subgroup G} (i : NeighborhoodIndex H) :
    ambientNeighborhoodStage A i ⟶ ambientTupleComplex A H :=
  ambientTupleRestriction A (OrderDual.ofDual i).property

theorem ambientNeighborhoodTarget_compatible {H : Subgroup G}
    (i j : NeighborhoodIndex H) (h : i ≤ j) :
    ambientNeighborhoodTransition A i j h ≫ ambientNeighborhoodTarget A j =
      ambientNeighborhoodTarget A i :=
  ambientTupleRestriction_comp A _ _

theorem ambientNeighborhoodTarget_injective {H : Subgroup G}
    (i : NeighborhoodIndex H) (n : ℕ) :
    Function.Injective ((ambientNeighborhoodTarget A i).f n) :=
  ambientTupleRestriction_injective A _ n

theorem ambientNeighborhoodTarget_joint_surj {H : Subgroup G}
    (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a))
    (n : ℕ) (x : (ambientTupleComplex A H).X n) :
    ∃ i : NeighborhoodIndex H, ∃ y : (ambientNeighborhoodStage A i).X n,
      (ambientNeighborhoodTarget A i).f n y = x := by
  obtain ⟨S,h,b,hb⟩ := ambientTupleRestriction_joint_surj A H hA n x
  exact ⟨OrderDual.toDual ⟨S,h⟩,b,hb⟩

/-- Ambient equivariant-tuple homology for a subgroup is the actual
module direct limit over its open overgroups. This is the exact
directed-union step for native closed-subgroup cohomology continuity. -/
def ambientNeighborhoodHomologyEquiv (H : Subgroup G) [DecidableEq (NeighborhoodIndex H)]
    (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a)) (n : ℕ) :
    Module.DirectLimit (fun i : NeighborhoodIndex H => ((ambientNeighborhoodStage A i).homology n : Type u))
      (fun i j h => (homologyMap (ambientNeighborhoodTransition A i j h) n).hom) ≃ₗ[k]
        (ambientTupleComplex A H).homology n :=
  directedHomologyEquiv (ambientNeighborhoodStage A) (ambientTupleComplex A H)
    (ambientNeighborhoodTransition A) (ambientNeighborhoodTarget A)
    (ambientNeighborhoodTarget_compatible A) (ambientNeighborhoodTarget_injective A)
    (ambientNeighborhoodTarget_joint_surj A hA) n

theorem ambientNeighborhoodHomologyEquiv_of (H : Subgroup G) [DecidableEq (NeighborhoodIndex H)]
    (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a)) (n : ℕ)
    (i : NeighborhoodIndex H) (x : (ambientNeighborhoodStage A i).homology n) :
    ambientNeighborhoodHomologyEquiv A H hA n
      (Module.DirectLimit.of k (NeighborhoodIndex H) _ _ i x) =
        homologyMap (ambientNeighborhoodTarget A i) n x :=
  directedHomologyEquiv_of (ambientNeighborhoodStage A) (ambientTupleComplex A H)
    (ambientNeighborhoodTransition A) (ambientNeighborhoodTarget A)
    (ambientNeighborhoodTarget_compatible A) (ambientNeighborhoodTarget_injective A)
    (ambientNeighborhoodTarget_joint_surj A hA) n i x


section NativeComparison

variable [TopologicalSpace k] [DiscreteTopology k]

/-- Genuine continuous inclusion of nested subgroups. -/
abbrev nestedSubgroupInclusion {H S : Subgroup G} (h : H ≤ S) : H →ₜ* S :=
  ⟨Subgroup.inclusion h, continuous_subtype_val.subtype_mk (fun g : H => h g.prop)⟩

/-- Restriction of ambient tuple vertices to the actual subgroup. -/
abbrev ambientVertexRestriction (H : Subgroup G) :
    ambientTupleComplex A H ⟶ equivariantTupleComplex (Rep.res H.subtype A) H :=
  equivariantTupleComplexMap (Rep.res H.subtype A) (fun x : H => (x:G))
    continuous_subtype_val (fun _ _ => rfl)

/-- Native restriction in the subgroup cohomology groups, not a separately
chosen homology map. -/
abbrev nestedNativeRestriction {H S : Subgroup G} (h : H ≤ S) (n : ℕ) :=
  _root_.ContinuousCohomology.map (nestedSubgroupInclusion h)
    (discreteTopHom (f := (nestedSubgroupInclusion h).toMonoidHom)
      (X := Rep.res S.subtype A) (Y := Rep.res H.subtype A) (𝟙 _)) n

theorem ambientVertexRestriction_natural {H S : Subgroup G}
    [LocallyCompactSpace H] [LocallyCompactSpace S] (h : H ≤ S) :
    ambientTupleRestriction A h ≫ ambientVertexRestriction A H =
      ambientVertexRestriction A S ≫ nativeContinuousTupleMap (nestedSubgroupInclusion h)
        (𝟙 (Rep.res H.subtype A)) := by
  ext n : 1
  apply ModuleCat.hom_ext
  ext c : 1
  apply Subtype.ext
  funext v
  change c.val (fun i => (v i:G)) =
    ((nativeContinuousTupleMap (nestedSubgroupInclusion h) (𝟙 (Rep.res H.subtype A))).f n
      ((ambientVertexRestriction A S).f n c)).val v
  rw [nativeContinuousTupleMap_eval]
  rfl

variable [T2Space G]

/-- The native cohomology of an open overgroup is identified with
the homology of its ambient equivariant-tuple complex. -/
def openAmbientCohomologyEquiv (S : OpenSubgroup G) (n : ℕ) :
    (continuousCohomology n (discreteTopRep (Rep.res S.toSubgroup.subtype A)) : Type u) ≃ₗ[k]
      (ambientTupleComplex A S.toSubgroup).homology n := by
  letI : CompactSpace S.toSubgroup := isCompact_iff_compactSpace.mp S.isClosed.isCompact
  exact (nativeContinuousTupleCohomologyEquiv (Rep.res S.toSubgroup.subtype A) n).trans
    ((openSubgroupTupleHomotopyEquiv S (Rep.res S.toSubgroup.subtype A)).toHomologyIso n).symm.toLinearEquiv

theorem openAmbientCohomologyEquiv_natural (H S : OpenSubgroup G) (h : H ≤ S) (n : ℕ)
    (x : continuousCohomology n (discreteTopRep (Rep.res S.toSubgroup.subtype A))) :
    openAmbientCohomologyEquiv A H n
      (nestedNativeRestriction A (show H.toSubgroup ≤ S.toSubgroup from h) n x) =
    homologyMap (ambientTupleRestriction A (show H.toSubgroup ≤ S.toSubgroup from h)) n
      (openAmbientCohomologyEquiv A S n x) := by
  letI : CompactSpace H.toSubgroup := isCompact_iff_compactSpace.mp H.isClosed.isCompact
  letI : CompactSpace S.toSubgroup := isCompact_iff_compactSpace.mp S.isClosed.isCompact
  let h' : H.toSubgroup ≤ S.toSubgroup := h
  let eH := (openSubgroupTupleHomotopyEquiv H (Rep.res H.toSubgroup.subtype A)).toHomologyIso n
  let eS := (openSubgroupTupleHomotopyEquiv S (Rep.res S.toSubgroup.subtype A)).toHomologyIso n
  let y := openAmbientCohomologyEquiv A S n x
  apply eH.toLinearEquiv.injective
  have hLeft : eH.toLinearEquiv (openAmbientCohomologyEquiv A H n
      (nestedNativeRestriction A h' n x)) =
      nativeContinuousTupleCohomologyEquiv (Rep.res H.toSubgroup.subtype A) n
        (nestedNativeRestriction A h' n x) := by
    change eH.toLinearEquiv (eH.toLinearEquiv.symm _) = _
    exact eH.toLinearEquiv.apply_symm_apply _
  rw [hLeft,nativeContinuousTupleCohomologyEquiv_map]
  have hy : homologyMap (ambientVertexRestriction A S.toSubgroup) n y =
      nativeContinuousTupleCohomologyEquiv (Rep.res S.toSubgroup.subtype A) n x := by
    exact eS.toLinearEquiv.apply_symm_apply _
  change _ = homologyMap (ambientVertexRestriction A H.toSubgroup) n
    (homologyMap (ambientTupleRestriction A h') n y)
  rw [← ConcreteCategory.comp_apply,← homologyMap_comp,ambientVertexRestriction_natural,
    homologyMap_comp,ConcreteCategory.comp_apply,hy]
  rfl


abbrev neighborhoodNativeStage {H : Subgroup G} (i : NeighborhoodIndex H) (n : ℕ) :=
  continuousCohomology n (discreteTopRep (Rep.res (OrderDual.ofDual i).val.toSubgroup.subtype A))

abbrev neighborhoodNativeStageMap {H : Subgroup G} (i j : NeighborhoodIndex H) (h : i ≤ j) (n : ℕ) :
    (neighborhoodNativeStage A i n : Type u) →ₗ[k] neighborhoodNativeStage A j n :=
  (nestedNativeRestriction A (show (OrderDual.ofDual j).val.toSubgroup ≤
      (OrderDual.ofDual i).val.toSubgroup from h) n).hom.toLinearMap

abbrev neighborhoodNativeStageEquiv {H : Subgroup G} (i : NeighborhoodIndex H) (n : ℕ) :
    (neighborhoodNativeStage A i n : Type u) ≃ₗ[k] (ambientNeighborhoodStage A i).homology n :=
  openAmbientCohomologyEquiv A (OrderDual.ofDual i).val n

theorem neighborhoodNativeStageEquiv_compatible {H : Subgroup G}
    (i j : NeighborhoodIndex H) (h : i ≤ j) (n : ℕ) :
    (neighborhoodNativeStageEquiv A j n).toLinearMap ∘ₗ neighborhoodNativeStageMap A i j h n =
      (homologyMap (ambientNeighborhoodTransition A i j h) n).hom ∘ₗ
        (neighborhoodNativeStageEquiv A i n).toLinearMap := by
  apply LinearMap.ext
  intro x
  exact openAmbientCohomologyEquiv_natural A (OrderDual.ofDual j).val
    (OrderDual.ofDual i).val h n x

/-- Direct limit of actual native continuous cohomology of open
overgroups, identified with ambient H-equivariant tuple homology. -/
def nativeNeighborhoodAmbientEquiv (H : Subgroup G) [DecidableEq (NeighborhoodIndex H)]
    (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a)) (n : ℕ) :
    Module.DirectLimit (fun i : NeighborhoodIndex H => (neighborhoodNativeStage A i n : Type u))
      (fun i j h => neighborhoodNativeStageMap A i j h n) ≃ₗ[k]
        (ambientTupleComplex A H).homology n :=
  (Module.DirectLimit.congr (fun i => neighborhoodNativeStageEquiv A i n)
    (fun i j h => neighborhoodNativeStageEquiv_compatible A i j h n)).trans
    (ambientNeighborhoodHomologyEquiv A H hA n)

theorem nativeNeighborhoodAmbientEquiv_of (H : Subgroup G) [DecidableEq (NeighborhoodIndex H)]
    (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a)) (n : ℕ)
    (i : NeighborhoodIndex H) (x : neighborhoodNativeStage A i n) :
    nativeNeighborhoodAmbientEquiv A H hA n
      (Module.DirectLimit.of k (NeighborhoodIndex H) _ _ i x) =
        homologyMap (ambientNeighborhoodTarget A i) n (neighborhoodNativeStageEquiv A i n x) := by
  unfold nativeNeighborhoodAmbientEquiv
  rw [LinearEquiv.trans_apply,Module.DirectLimit.congr_apply_of,ambientNeighborhoodHomologyEquiv_of]


theorem ambientTupleRestriction_id (H : Subgroup G) :
    ambientTupleRestriction A (le_rfl : H ≤ H) = 𝟙 _ := by
  ext n : 1
  apply ModuleCat.hom_ext
  ext c : 1
  apply Subtype.ext
  rfl

theorem neighborhoodNativeStageEquiv_map {H : Subgroup G}
    (i j : NeighborhoodIndex H) (h : i ≤ j) (n : ℕ)
    (x : neighborhoodNativeStage A i n) :
    neighborhoodNativeStageEquiv A j n (neighborhoodNativeStageMap A i j h n x) =
      homologyMap (ambientNeighborhoodTransition A i j h) n
        (neighborhoodNativeStageEquiv A i n x) :=
  DFunLike.congr_fun (neighborhoodNativeStageEquiv_compatible A i j h n) x

instance neighborhoodNativeDirectedSystem (H : Subgroup G) (n : ℕ) :
    DirectedSystem (fun i : NeighborhoodIndex H => (neighborhoodNativeStage A i n : Type u))
      (fun i j h => neighborhoodNativeStageMap A i j h n) where
  map_self := by
    intro i x
    apply (neighborhoodNativeStageEquiv A i n).injective
    rw [neighborhoodNativeStageEquiv_map]
    change homologyMap (ambientTupleRestriction A (le_rfl :
      (OrderDual.ofDual i).val.toSubgroup ≤ (OrderDual.ofDual i).val.toSubgroup)) n
      (neighborhoodNativeStageEquiv A i n x) = _
    rw [ambientTupleRestriction_id,homologyMap_id]
    rfl
  map_map := by
    intro l j i h h' x
    apply (neighborhoodNativeStageEquiv A l n).injective
    rw [neighborhoodNativeStageEquiv_map,neighborhoodNativeStageEquiv_map,
      neighborhoodNativeStageEquiv_map]
    rw [← ConcreteCategory.comp_apply,← homologyMap_comp]
    congr 1

/-- The final comparison once the certified normalized-retract
homotopy equivalence for the closed subgroup is inserted. -/
def nativeNeighborhoodCohomologyEquiv_aux (H : Subgroup G) [LocallyCompactSpace H]
    [DecidableEq (NeighborhoodIndex H)]
    (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a))
    (eH : HomotopyEquiv (ambientTupleComplex A H)
      (equivariantTupleComplex (Rep.res H.subtype A) H)) (n : ℕ) :
    Module.DirectLimit (fun i : NeighborhoodIndex H => (neighborhoodNativeStage A i n : Type u))
      (fun i j h => neighborhoodNativeStageMap A i j h n) ≃ₗ[k]
        continuousCohomology n (discreteTopRep (Rep.res H.subtype A)) :=
  (nativeNeighborhoodAmbientEquiv A H hA n).trans
    ((eH.toHomologyIso n).toLinearEquiv.trans
      (nativeContinuousTupleCohomologyEquiv (Rep.res H.subtype A) n).symm)

private theorem nativeNeighborhoodCohomologyEquiv_aux_of (H : Subgroup G) [LocallyCompactSpace H]
    [DecidableEq (NeighborhoodIndex H)]
    (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a))
    (eH : HomotopyEquiv (ambientTupleComplex A H)
      (equivariantTupleComplex (Rep.res H.subtype A) H))
    (heH : eH.hom = ambientVertexRestriction A H)
    (n : ℕ) (i : NeighborhoodIndex H) (x : neighborhoodNativeStage A i n) :
    nativeNeighborhoodCohomologyEquiv_aux A H hA eH n
      (Module.DirectLimit.of k (NeighborhoodIndex H) _ _ i x) =
        nestedNativeRestriction A (OrderDual.ofDual i).property n x := by
  let S := (OrderDual.ofDual i).val
  letI : CompactSpace S.toSubgroup := isCompact_iff_compactSpace.mp S.isClosed.isCompact
  let h' : H ≤ S.toSubgroup := (OrderDual.ofDual i).property
  let eS := (openSubgroupTupleHomotopyEquiv S (Rep.res S.toSubgroup.subtype A)).toHomologyIso n
  let y := neighborhoodNativeStageEquiv A i n x
  apply (nativeContinuousTupleCohomologyEquiv (Rep.res H.subtype A) n).injective
  unfold nativeNeighborhoodCohomologyEquiv_aux
  rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,
    nativeNeighborhoodAmbientEquiv_of,nativeContinuousTupleCohomologyEquiv_map]
  have hy : homologyMap (ambientVertexRestriction A S.toSubgroup) n y =
      nativeContinuousTupleCohomologyEquiv (Rep.res S.toSubgroup.subtype A) n x :=
    eS.toLinearEquiv.apply_symm_apply _
  change homologyMap eH.hom n (homologyMap (ambientTupleRestriction A h') n y) = _
  rw [heH,← ConcreteCategory.comp_apply,← homologyMap_comp,ambientVertexRestriction_natural,
    homologyMap_comp,ConcreteCategory.comp_apply,hy]
  rfl

private theorem nativeNeighborhoodRestriction_eventually_zero_aux (H : Subgroup G)
    [LocallyCompactSpace H] [DecidableEq (NeighborhoodIndex H)]
    (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a))
    (eH : HomotopyEquiv (ambientTupleComplex A H)
      (equivariantTupleComplex (Rep.res H.subtype A) H))
    (heH : eH.hom = ambientVertexRestriction A H)
    (n : ℕ) (i : NeighborhoodIndex H) (x : neighborhoodNativeStage A i n)
    (hx : nestedNativeRestriction A (OrderDual.ofDual i).property n x = 0) :
      ∃ j : NeighborhoodIndex H, ∃ h : i ≤ j, neighborhoodNativeStageMap A i j h n x = 0 := by
  have hz : Module.DirectLimit.of k (NeighborhoodIndex H)
      (fun i : NeighborhoodIndex H => (neighborhoodNativeStage A i n : Type u))
      (fun i j h => neighborhoodNativeStageMap A i j h n) i x = 0 := by
    apply (nativeNeighborhoodCohomologyEquiv_aux A H hA eH n).injective
    rw [nativeNeighborhoodCohomologyEquiv_aux_of A H hA eH heH n i x,hx,map_zero]
  exact Module.DirectLimit.of.zero_exact hz


/-- Transitivity of the genuine native restriction maps for nested subgroups. -/
theorem nestedNativeRestriction_comp_nativeSubgroupRestriction {H S : Subgroup G}
    [LocallyCompactSpace H] [LocallyCompactSpace S] (h : H ≤ S) (n : ℕ)
    (x : continuousCohomology n (discreteTopRep A)) :
    nestedNativeRestriction A h n (nativeSubgroupRestriction A S n x) =
      nativeSubgroupRestriction A H n x := by
  apply (nativeContinuousTupleCohomologyEquiv (Rep.res H.subtype A) n).injective
  unfold nestedNativeRestriction nativeSubgroupRestriction
  rw [nativeContinuousTupleCohomologyEquiv_map,nativeContinuousTupleCohomologyEquiv_map,
    nativeContinuousTupleCohomologyEquiv_map]
  rw [← ConcreteCategory.comp_apply,← homologyMap_comp]
  have e : nativeContinuousTupleMap (continuousSubgroupInclusion S) (𝟙 (Rep.res S.subtype A)) ≫
      nativeContinuousTupleMap (nestedSubgroupInclusion h) (𝟙 (Rep.res H.subtype A)) =
        nativeContinuousTupleMap (continuousSubgroupInclusion H) (𝟙 (Rep.res H.subtype A)) := by
    ext m : 1
    apply ModuleCat.hom_ext
    ext c : 1
    apply Subtype.ext
    funext v
    change (((nativeContinuousTupleMap (nestedSubgroupInclusion h) _).f m
      ((nativeContinuousTupleMap (continuousSubgroupInclusion S) _).f m c)).val v) =
      (((nativeContinuousTupleMap (continuousSubgroupInclusion H) _).f m c).val v)
    rw [nativeContinuousTupleMap_eval,nativeContinuousTupleMap_eval,nativeContinuousTupleMap_eval]
    rfl
  exact congrArg (fun F : equivariantTupleComplex A G ⟶
    equivariantTupleComplex (Rep.res H.subtype A) H =>
      homologyMap F n (nativeContinuousTupleCohomologyEquiv A n x)) e

/-- A native cohomology class restricting to zero on the closed subgroup
already restricts to zero on some open overgroup. -/
private theorem nativeSubgroupRestriction_zero_near_aux (H : Subgroup G)
    [LocallyCompactSpace H]
    (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a))
    (eH : HomotopyEquiv (ambientTupleComplex A H)
      (equivariantTupleComplex (Rep.res H.subtype A) H))
    (heH : eH.hom = ambientVertexRestriction A H)
    (n : ℕ) (x : continuousCohomology n (discreteTopRep A))
    (hx : nativeSubgroupRestriction A H n x = 0) :
    ∃ S : OpenSubgroup G, H ≤ S.toSubgroup ∧ nativeOpenSubgroupRestriction S A n x = 0 := by
  classical
  let T : OpenSubgroup G := ⊤
  letI : CompactSpace T.toSubgroup := isCompact_iff_compactSpace.mp T.isClosed.isCompact
  let hT : H ≤ T.toSubgroup := by change H ≤ ⊤; exact le_top
  let i : NeighborhoodIndex H := OrderDual.toDual ⟨T,hT⟩
  let y : neighborhoodNativeStage A i n := nativeOpenSubgroupRestriction T A n x
  have hy : nestedNativeRestriction A (OrderDual.ofDual i).property n y = 0 := by
    change nestedNativeRestriction A hT n (nativeSubgroupRestriction A T.toSubgroup n x) = 0
    rwa [nestedNativeRestriction_comp_nativeSubgroupRestriction]
  obtain ⟨j,hj,hz⟩ := nativeNeighborhoodRestriction_eventually_zero_aux A H hA eH heH n i y hy
  let S := (OrderDual.ofDual j).val
  letI : CompactSpace S.toSubgroup := isCompact_iff_compactSpace.mp S.isClosed.isCompact
  let hST : S.toSubgroup ≤ T.toSubgroup := hj
  refine ⟨S,(OrderDual.ofDual j).property,?_⟩
  change nestedNativeRestriction A hST n (nativeSubgroupRestriction A T.toSubgroup n x) = 0 at hz
  rwa [nestedNativeRestriction_comp_nativeSubgroupRestriction] at hz

/-- Genuine p-primary restriction injectivity when every open
overgroup of the closed subgroup has index prime to p. -/
private theorem nativeSubgroupRestriction_pPrimary_zero_aux (H : Subgroup G)
    [LocallyCompactSpace H]
    (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a))
    (eH : HomotopyEquiv (ambientTupleComplex A H)
      (equivariantTupleComplex (Rep.res H.subtype A) H))
    (heH : eH.hom = ambientVertexRestriction A H)
    (p : ℕ) [Fact p.Prime]
    (hindex : ∀ S : OpenSubgroup G, H ≤ S.toSubgroup → ¬ p ∣ S.toSubgroup.index)
    (n : ℕ) (x : continuousCohomology n (discreteTopRep A))
    (r : ℕ) (hpx : (p^r) • x = 0)
    (hx : nativeSubgroupRestriction A H n x = 0) : x = 0 := by
  obtain ⟨S,hS,hres⟩ := nativeSubgroupRestriction_zero_near_aux A H hA eH heH n x hx
  have hkill := continuousCorestriction_restriction S A n x
  rw [hres,map_zero] at hkill
  have hc : Nat.Coprime p S.toSubgroup.index :=
    (Fact.out : p.Prime).coprime_iff_not_dvd.mpr (hindex S hS)
  have hcr : Nat.Coprime (p^r) S.toSubgroup.index := hc.pow_left _
  have hd : addOrderOf x ∣ Nat.gcd (p^r) S.toSubgroup.index :=
    Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hpx)
      (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hkill.symm)
  rw [hcr.gcd_eq_one] at hd
  exact AddMonoid.addOrderOf_eq_one_iff.mp (Nat.dvd_one.mp hd)


end NativeComparison

section Dimension

/-- The reverse ordinary p-cohomological-dimension inequality at
prime-to-p index, after supplying the certified subgroup tuple comparison. -/
private theorem hasPCohomologicalDimensionLE_of_primeToPIndex_aux
    {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [CompactSpace Γ] [ZeroDimensionalSpace Γ] [T2Space Γ]
    (H : Subgroup Γ) [LocallyCompactSpace H] (p n : ℕ) [Fact p.Prime]
    (hindex : ∀ S : OpenSubgroup Γ, H ≤ S.toSubgroup → ¬ p ∣ S.toSubgroup.index)
    (eH : ∀ B : Rep.{0,0,0} ℤ Γ, HomotopyEquiv (ambientTupleComplex B H)
      (equivariantTupleComplex (Rep.res H.subtype B) H))
    (heH : ∀ B, (eH B).hom = ambientVertexRestriction B H)
    (hH : HasPCohomologicalDimensionLE p H n) : HasPCohomologicalDimensionLE p Γ n := by
  apply hasPCohomologicalDimensionLE_of_primeTorsion p n
  intro B hB ht
  let M := Rep.res H.subtype B
  have hM (m : M) : IsLocallyConstant (fun h : H => M.ρ h m) :=
    (hB m).comp_continuous continuous_subtype_val
  have htM (m : M) : ∃ r : ℕ, (p^r) • m = 0 := ⟨1, by simpa using ht m⟩
  have hz := hH M hM htM (n+1) (Nat.lt_succ_self n)
  refine ⟨fun x y => ?_⟩
  apply sub_eq_zero.mp
  refine nativeSubgroupRestriction_pPrimary_zero_aux B H hB (eH B) (heH B) p hindex
    (n+1) (x-y) 1 ?_ ?_
  · simpa using continuousCohomology_nsmul_eq_zero_of_coeff B p (n+1) ht (x-y)
  · exact hz.elim _ _

end Dimension


section ClosedNativeContinuity

variable [TopologicalSpace k] [DiscreteTopology k] [T2Space G]
variable (H : Subgroup G) (hc : IsClosed (H : Set G))
include hc

/-- NSW I.5.1, the closed subgroup case: restriction identifies the
actual continuous cohomology with the direct limit over open overgroups,
in every nonnegative degree. -/
def nativeClosedNeighborhoodCohomologyEquiv [DecidableEq (NeighborhoodIndex H)]
    (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a)) (n : ℕ) :
    Module.DirectLimit (fun i : NeighborhoodIndex H => (neighborhoodNativeStage A i n : Type u))
      (fun i j h => neighborhoodNativeStageMap A i j h n) ≃ₗ[k]
        continuousCohomology n (discreteTopRep (Rep.res H.subtype A)) := by
  letI : CompactSpace H := isCompact_iff_compactSpace.mp hc.isCompact
  exact nativeNeighborhoodCohomologyEquiv_aux A H hA
    (closedSubgroupTupleHomotopyEquiv H (Rep.res H.subtype A) hc) n

theorem nativeClosedNeighborhoodCohomologyEquiv_of [DecidableEq (NeighborhoodIndex H)]
    (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a))
    (n : ℕ) (i : NeighborhoodIndex H) (x : neighborhoodNativeStage A i n) :
    nativeClosedNeighborhoodCohomologyEquiv A H hc hA n
      (Module.DirectLimit.of k (NeighborhoodIndex H) _ _ i x) =
        nestedNativeRestriction A (OrderDual.ofDual i).property n x := by
  letI : CompactSpace H := isCompact_iff_compactSpace.mp hc.isCompact
  exact nativeNeighborhoodCohomologyEquiv_aux_of A H hA
    (closedSubgroupTupleHomotopyEquiv H (Rep.res H.subtype A) hc) rfl n i x

/-- A native class vanishing on the actual closed subgroup already
vanishes upon restriction to some open overgroup. -/
theorem nativeClosedSubgroupRestriction_zero_near
    (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a))
    (n : ℕ) (x : continuousCohomology n (discreteTopRep A))
    (hx : nativeSubgroupRestriction A H n x = 0) :
    ∃ S : OpenSubgroup G, H ≤ S.toSubgroup ∧ nativeOpenSubgroupRestriction S A n x = 0 := by
  letI : CompactSpace H := isCompact_iff_compactSpace.mp hc.isCompact
  exact nativeSubgroupRestriction_zero_near_aux A H hA
    (closedSubgroupTupleHomotopyEquiv H (Rep.res H.subtype A) hc) rfl n x hx

/-- NSW I.6.10: native restriction to a closed subgroup of prime-to-p
index is injective on p-primary classes, with arbitrary coefficients. -/
theorem nativeClosedSubgroupRestriction_pPrimary_zero
    (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a))
    (p : ℕ) [Fact p.Prime]
    (hindex : ∀ S : OpenSubgroup G, H ≤ S.toSubgroup → ¬ p ∣ S.toSubgroup.index)
    (n : ℕ) (x : continuousCohomology n (discreteTopRep A))
    (r : ℕ) (hpx : (p^r) • x = 0)
    (hx : nativeSubgroupRestriction A H n x = 0) : x = 0 := by
  letI : CompactSpace H := isCompact_iff_compactSpace.mp hc.isCompact
  exact nativeSubgroupRestriction_pPrimary_zero_aux A H hA
    (closedSubgroupTupleHomotopyEquiv H (Rep.res H.subtype A) hc) rfl p hindex n x r hpx hx

end ClosedNativeContinuity

section ClosedDimension

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [CompactSpace Γ] [ZeroDimensionalSpace Γ] [T2Space Γ]

/-- NSW III.3.3.5: closed subgroups inherit the actual ordinary
p-cohomological dimension bound, without any index hypothesis. -/
theorem hasPCohomologicalDimensionLE_closedSubgroup (H : Subgroup Γ)
    (hc : IsClosed (H : Set Γ)) (p n : ℕ) [Fact p.Prime]
    (hG : HasPCohomologicalDimensionLE p Γ n) :
    HasPCohomologicalDimensionLE p H n := by
  letI : CompactSpace H := isCompact_iff_compactSpace.mp hc.isCompact
  letI : IsClosed (H : Set Γ) := hc
  apply hasPCohomologicalDimensionLE_of_primeTorsion p n
  intro A hA ht
  let B := closedCoinduced H A
  have hB := closedCoinduced_orbit_locallyConstant H A
  have htB (b : B) : ∃ r : ℕ, (p^r) • b = 0 := by
    refine ⟨1,?_⟩
    rw [pow_one]
    apply Subtype.ext
    apply Subtype.ext
    funext g
    exact ht (b.val.val g)
  have hz := hG B hB htB (n+1) (Nat.lt_succ_self _)
  let E := closedContinuousShapiroEquiv H A (n+1)
  exact ⟨fun x y => E.symm.injective (hz.elim _ _)⟩

/-- NSW III.3.3.5(i): arbitrary closed prime-to-p-index subgroups have
the same ordinary p-cohomological dimension bound. -/
theorem hasPCohomologicalDimensionLE_iff_closed_primeToPIndex (H : Subgroup Γ)
    (hc : IsClosed (H : Set Γ)) (p n : ℕ) [Fact p.Prime]
    (hindex : ∀ S : OpenSubgroup Γ, H ≤ S.toSubgroup → ¬ p ∣ S.toSubgroup.index) :
    HasPCohomologicalDimensionLE p Γ n ↔ HasPCohomologicalDimensionLE p H n := by
  letI : CompactSpace H := isCompact_iff_compactSpace.mp hc.isCompact
  refine ⟨hasPCohomologicalDimensionLE_closedSubgroup H hc p n, ?_⟩
  intro hH
  exact hasPCohomologicalDimensionLE_of_primeToPIndex_aux H p n hindex
    (fun A => closedSubgroupTupleHomotopyEquiv H (Rep.res H.subtype A) hc)
    (fun _ => rfl) hH

/-- NSW III.3.3.6: ordinary p-cohomological dimension can be computed
on any actual profinite Sylow p-subgroup. -/
theorem hasPCohomologicalDimensionLE_iff_profiniteSylow (p n : ℕ) [Fact p.Prime]
    (P : Subgroup Γ) (hP : ProfiniteSylow.IsProfiniteSylow p P) :
    HasPCohomologicalDimensionLE p Γ n ↔ HasPCohomologicalDimensionLE p P n :=
  hasPCohomologicalDimensionLE_iff_closed_primeToPIndex P hP.1 p n
    ((ProfiniteSylow.isProfiniteSylow_iff_open_indices p).mp hP).2

end ClosedDimension

section OpenFiniteDimension

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [CompactSpace Γ] [ZeroDimensionalSpace Γ] [T2Space Γ]

/-- The canonical coefficient trace from an actual open-coinduced
representation is surjective; a preimage is supported on the identity
coset. This does not require the index to be invertible. -/
private theorem openTrace_surjective (S : OpenSubgroup Γ) (A : Rep.{0,0,0} ℤ Γ) :
    Function.Surjective (openCoinducedTrace S A).hom := by
  classical
  intro a
  let b : openCoinduced S (openSubgroupRestricted S A) := ⟨
    fun x => if x ∈ S then A.ρ x a else 0, fun s x => by
      change (if (s : Γ)*x ∈ S then A.ρ ((s:Γ)*x) a else 0) =
        A.ρ (s:Γ) (if x ∈ S then A.ρ x a else 0)
      have hsx : (s:Γ)*x ∈ S ↔ x ∈ S := S.toSubgroup.mul_mem_cancel_left s.prop
      rw [hsx]
      by_cases hx : x ∈ S
      · simp only [if_pos hx,map_mul]; rfl
      · simp [hx]⟩
  refine ⟨b,?_⟩
  letI := Fintype.ofFinite (Γ ⧸ S.toSubgroup)
  change (∑ q : Γ ⧸ S.toSubgroup,
    openCoinducedTraceTerm S A b (rightCosetSection S q)) = a
  rw [Finset.sum_eq_single (rightCosetProjection S 1)]
  · rw [rightCosetSection_one]
    unfold openCoinducedTraceTerm b
    simp
  · intro q _ hq
    have hn : rightCosetSection S q ∉ S := by
      intro hx
      apply hq
      have hh := (rightCosetProjection_eq_iff S (rightCosetSection S q) 1).mpr
        (by simpa using hx)
      rwa [rightCosetProjection_section] at hh
    unfold openCoinducedTraceTerm b
    simp [hn]
  · simp

private theorem dimension_drop (p n : ℕ) [Fact p.Prime] (S : OpenSubgroup Γ)
    (hG : HasPCohomologicalDimensionLE p Γ (n+1))
    (hS : HasPCohomologicalDimensionLE p S n) :
    HasPCohomologicalDimensionLE p Γ n := by
  apply hasPCohomologicalDimensionLE_of_primeTorsion p n
  intro A hA ht
  let C := openCoinduced S (openSubgroupRestricted S A)
  letI : Module ℤ (C : Type) := C.hV2
  let f : C ⟶ A := openCoinducedTrace S A
  let W := f.hom.ker.toSubmodule
  let hW : ∀ g : Γ, W ≤ W.comap (C.ρ g) :=
    fun g a ha => f.hom.ker.apply_mem_toSubmodule g ha
  let B := C.subrepresentation W hW
  letI : Module ℤ (B : Type) := B.hV2
  let ι : B ⟶ C := Rep.ofHom ⟨W.subtype,fun g => by ext a; rfl⟩
  let X : ShortComplex (Rep.{0,0,0} ℤ Γ) := ShortComplex.mk ι f (by
    apply Rep.hom_ext
    apply DFunLike.ext
    intro a
    exact a.prop)
  have hX : X.ShortExact := by
    refine ShortComplex.ShortExact.mk'
      ((forget₂ (Rep ℤ Γ) (ModuleCat ℤ)).reflects_exact_of_faithful X ?_) ?_ ?_
    · apply (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2
      intro c
      change f.hom c = 0 ↔ ∃ b : B, b.val = c
      constructor
      · intro hc; exact ⟨⟨c,hc⟩,rfl⟩
      · rintro ⟨b,rfl⟩; exact b.prop
    · exact (Rep.mono_iff_injective _).2 Subtype.val_injective
    · exact (Rep.epi_iff_surjective _).2 (openTrace_surjective S A)
  have hAS (a : openSubgroupRestricted S A) :
      IsLocallyConstant (fun g : S => (openSubgroupRestricted S A).ρ g a) :=
    (hA a).comp_continuous continuous_subtype_val
  have hC := openCoinduced_orbit_locallyConstant S _ hAS
  have hB (b : B) : IsLocallyConstant (fun g : Γ => B.ρ g b) :=
    IsLocallyConstant.desc _ Subtype.val (hC b.val) Subtype.val_injective
  have htC (c : C) : p • c = 0 := by
    apply Subtype.ext
    funext g
    exact ht (c.val g)
  have htB (b : B) : ∃ r : ℕ, (p^r) • b = 0 := ⟨1,by
    rw [pow_one]
    exact Subtype.ext (htC b.val)⟩
  have hzB := hG B hB htB ((n+1)+1) (Nat.lt_succ_self _)
  have hzAS := hS (openSubgroupRestricted S A) hAS
    (fun a => ⟨1,by simpa using ht a⟩) (n+1) (Nat.lt_succ_self _)
  have hzC : Subsingleton (continuousCohomology (n+1) (discreteTopRep C)) := by
    let e := continuousShapiroEquiv S (openSubgroupRestricted S A) (n+1)
    exact ⟨fun a b => e.injective (hzAS.elim _ _)⟩
  have he := (nativeContinuousLongExact hX hC (n+1)).2.1
  have hz (x : continuousCohomology (n+1) (discreteTopRep A)) : x = 0 := by
    obtain ⟨y,hy⟩ := (he x).1 (hzB.elim _ _)
    rw [hzC.elim y 0,map_zero] at hy
    exact hy.symm
  exact ⟨fun a b => (hz a).trans (hz b).symm⟩

/-- NSW III.3.3.5(ii), ordinary p-dimension: every open subgroup of a
profinite group of finite p-cohomological dimension has the same
p-cohomological dimension, even when index is divisible by p. -/
theorem hasPCohomologicalDimensionLE_iff_open_of_finite (p n : ℕ) [Fact p.Prime]
    (S : OpenSubgroup Γ) (hfin : ∃ d, HasPCohomologicalDimensionLE p Γ d) :
    HasPCohomologicalDimensionLE p Γ n ↔ HasPCohomologicalDimensionLE p S n := by
  refine ⟨fun h => hasPCohomologicalDimensionLE_closedSubgroup S.toSubgroup S.isClosed p n h, ?_⟩
  intro hS
  obtain ⟨d,hd⟩ := hfin
  have hd' : HasPCohomologicalDimensionLE p Γ (n+d) :=
    fun A hA ht q hq => hd A hA ht q (by omega)
  clear hd
  induction d with
  | zero => simpa using hd'
  | succ d ih =>
    apply ih
    apply dimension_drop p (n+d) S hd'
    exact fun A hA ht q hq => hS A hA ht q (by omega)

end OpenFiniteDimension


end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ClosedNeighborhood
