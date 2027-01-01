module

import all TruthMines.Results.WeakSemiregularityObstruction.PPAVNativeExtComparison
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVTwoTermComplex

import all TruthMines.Results.WeakSemiregularityObstruction.PPAVNativeMatrixBridge
import TruthMines.Core.AlgebraicGeometry.Hodge.ComplexTori.DeRhamAveraging

import all TruthMines.Results.WeakSemiregularityObstruction.ThetaKernelSimplicity
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVWeakSemiregularity
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVSecondOrderObstruction

namespace TruthMines.Results.WeakSemiregularityObstruction

open Bundle Set Filter Complex TruthMines.Core.AlgebraicGeometry.Hodge
open TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodge
open TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodge.Spectral
open TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodgeRiemann
open scoped BigOperators ContDiff Manifold Matrix Topology DirectSum TensorProduct ExteriorAlgebra
noncomputable section

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false


section ActualHomCohomology

variable {g m n p k : ℕ}
local notation "L₀" => PolarizedPeriodData.L₀ (ppavPeriodData g)
local notation "PV" => AbelianCover g
local notation "δ" => ttDifferential

local instance ttHSectionAdd {m n : ℕ} (C : HolomorphicCocycle L₀ (Fin m))
    (D : HolomorphicCocycle L₀ (Fin n)) (k : ℕ) :
    AddCommGroup ↥(ttSections C D k) := (ttSections C D k).addCommGroup
local instance ttHSectionModule {m n : ℕ} (C : HolomorphicCocycle L₀ (Fin m))
    (D : HolomorphicCocycle L₀ (Fin n)) (k : ℕ) :
    Module ℂ ↥(ttSections C D k) := (ttSections C D k).module

private abbrev ttHomClosed (C : HolomorphicCocycle L₀ (Fin m))
    (B : HolomorphicCocycle L₀ (Fin n)) (q : ℕ) :=
  LinearMap.ker (δ C B (q+1))

local instance ttHClosedAdd {m n : ℕ} (C : HolomorphicCocycle L₀ (Fin m))
    (D : HolomorphicCocycle L₀ (Fin n)) (k : ℕ) :
    AddCommGroup ↥(ttHomClosed C D k) := (ttHomClosed C D k).addCommGroup
local instance ttHClosedModule {m n : ℕ} (C : HolomorphicCocycle L₀ (Fin m))
    (D : HolomorphicCocycle L₀ (Fin n)) (k : ℕ) :
    Module ℂ ↥(ttHomClosed C D k) := (ttHomClosed C D k).module

private def ttHomBoundary (C : HolomorphicCocycle L₀ (Fin m))
    (B : HolomorphicCocycle L₀ (Fin n)) (q : ℕ) : Submodule ℂ (ttHomClosed C B q) :=
  (LinearMap.range (δ C B q)).comap (ttHomClosed C B q).subtype

private abbrev ttHomCohom (C : HolomorphicCocycle L₀ (Fin m))
    (B : HolomorphicCocycle L₀ (Fin n)) (q : ℕ) :=
  ↥(ttHomClosed C B q) ⧸ ttHomBoundary C B q

private def ttHomClass (C : HolomorphicCocycle L₀ (Fin m))
    (B : HolomorphicCocycle L₀ (Fin n)) (q : ℕ) :
    ttHomClosed C B q →ₗ[ℂ] ttHomCohom C B q :=
  (ttHomBoundary C B q).mkQ

private theorem ttHomClass_exact (C : HolomorphicCocycle L₀ (Fin m))
    (B : HolomorphicCocycle L₀ (Fin n)) (q : ℕ) (F : ttHomClosed C B q) :
    ttHomClass C B q F=0 ↔ ∃ H : ttSections C B q, δ C B q H=F.val := by
  change (ttHomBoundary C B q).mkQ F=0 ↔ _
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  rfl

private theorem ttHomClass_surj (C : HolomorphicCocycle L₀ (Fin m))
    (B : HolomorphicCocycle L₀ (Fin n)) (q : ℕ) :
    Function.Surjective (ttHomClass C B q) :=
  (ttHomBoundary C B q).mkQ_surjective

/-- The induced map on actual cohomology of any degree-preserving
map of these section complexes. -/
private def ttHomMap {r s : ℕ} (C : HolomorphicCocycle L₀ (Fin m))
    (B : HolomorphicCocycle L₀ (Fin n))
    (C' : HolomorphicCocycle L₀ (Fin r))
    (B' : HolomorphicCocycle L₀ (Fin s))
    (q : ℕ) (f : ∀ i, ttSections C B i →ₗ[ℂ] ttSections C' B' i)
    (hf : ∀ i x, δ C' B' i (f i x)=f (i+1) (δ C B i x)) :
    ttHomCohom C B q →ₗ[ℂ] ttHomCohom C' B' q := by
  let L : ttHomClosed C B q →ₗ[ℂ] ttHomClosed C' B' q :=
    ((f (q+1)).comp (ttHomClosed C B q).subtype).codRestrict _
      (fun x=>by
        change δ C' B' (q+1) (f (q+1) x.val)=0
        rw [hf,show δ C B (q+1) x.val=0 from x.property,map_zero])
  refine (ttHomBoundary C B q).liftQ ((ttHomClass C' B' q).comp L) ?_
  intro x hx
  have h0 : ttHomClass C B q x=0 := by
    change (ttHomBoundary C B q).mkQ x=0
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact hx
  obtain ⟨z,hz⟩ := (ttHomClass_exact C B q x).mp h0
  change ttHomClass C' B' q (L x)=0
  apply (ttHomClass_exact C' B' q _).mpr
  refine ⟨f q z,?_⟩
  change δ C' B' q (f q z)=f (q+1) x.val
  rw [hf,hz]

private theorem ttHomMap_class {r s : ℕ} (C : HolomorphicCocycle L₀ (Fin m))
    (B : HolomorphicCocycle L₀ (Fin n))
    (C' : HolomorphicCocycle L₀ (Fin r))
    (B' : HolomorphicCocycle L₀ (Fin s))
    (q : ℕ) (f : ∀ i, ttSections C B i →ₗ[ℂ] ttSections C' B' i)
    (hf : ∀ i x, δ C' B' i (f i x)=f (i+1) (δ C B i x))
    (x : ttHomClosed C B q) :
    ttHomMap C B C' B' q f hf (ttHomClass C B q x) =
      ttHomClass C' B' q ⟨f (q+1) x.val,by
        change δ C' B' (q+1) (f (q+1) x.val)=0
        rw [hf,show δ C B (q+1) x.val=0 from x.property,map_zero]⟩ := rfl

private theorem ttHomClass_boundary (C : HolomorphicCocycle L₀ (Fin m))
    (B : HolomorphicCocycle L₀ (Fin n)) (q : ℕ) (F : ttSections C B q) :
    ttHomClass C B q ⟨δ C B q F,ttDifferential_squared C B q F⟩=0 :=
  (ttHomClass_exact C B q _).mpr ⟨F,rfl⟩

end ActualHomCohomology

section DimensionThroughMiddle

variable {V W U H T M : Type*}
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  [AddCommGroup H] [Module ℂ H]
  [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
  [AddCommGroup M] [Module ℂ M]

/-- The exact two-column lower bound needs only a finite test subspace
of the middle cohomology. No global finite-dimensionality theorem for
Ext is required. -/
private theorem ttDimensionThroughMiddle
    (f : V→ₗ[ℂ] W) (z : LinearMap.ker f→ₗ[ℂ] H)
    (e : V→ₗ[ℂ] M) (he : Function.Injective e)
    (incoming : U→ₗ[ℂ] M)
    (hker : ∀ x : LinearMap.ker z, e x.val.val ∈ LinearMap.range incoming)
    (σ : H→ₗ[ℂ] T)
    (hd : Module.finrank ℂ W+Module.finrank ℂ U+Module.finrank ℂ T <
      Module.finrank ℂ V) : ¬ Function.Injective σ := by
  intro hσ
  let i : LinearMap.ker z→ₗ[ℂ] LinearMap.range incoming :=
    ((e.comp (LinearMap.ker f).subtype).comp (LinearMap.ker z).subtype).codRestrict _ hker
  have hi : Function.Injective i := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    exact he (congrArg Subtype.val h)
  have hU : Module.finrank ℂ (LinearMap.ker z) ≤ Module.finrank ℂ U :=
    (LinearMap.finrank_le_finrank_of_injective hi).trans incoming.finrank_range_le
  have hf := f.finrank_range_add_finrank_ker
  have hf' : Module.finrank ℂ (LinearMap.range f) ≤ Module.finrank ℂ W :=
    Submodule.finrank_le _
  have hz := z.finrank_range_add_finrank_ker
  let j : LinearMap.range z→ₗ[ℂ] T := σ.comp (LinearMap.range z).subtype
  have hj : Function.Injective j := hσ.comp Subtype.val_injective
  have hT := LinearMap.finrank_le_finrank_of_injective hj
  omega

end DimensionThroughMiddle

section NativeMiddleCohomology

variable {g : ℕ} (hg : 3 ≤ g)
local notation "PV" => AbelianCover g
local notation "L₀" => PolarizedPeriodData.L₀ (ppavPeriodData g)
local notation "A" => ppavCocycle10 hg
local notation "B" => ppavCocycle6 hg
local notation "δ" => ttDifferential
local notation "S" => ttSections

local instance ttMiddleSectionAdd {m n : ℕ} (C : HolomorphicCocycle L₀ (Fin m))
    (D : HolomorphicCocycle L₀ (Fin n)) (k : ℕ) :
    AddCommGroup ↥(S C D k) := (S C D k).addCommGroup
local instance ttMiddleSectionModule {m n : ℕ} (C : HolomorphicCocycle L₀ (Fin m))
    (D : HolomorphicCocycle L₀ (Fin n)) (k : ℕ) :
    Module ℂ ↥(S C D k) := (S C D k).module
local instance ttMiddleCycleAdd {m n : ℕ} (C : HolomorphicCocycle L₀ (Fin m))
    (D : HolomorphicCocycle L₀ (Fin n)) (k : ℕ) :
    AddCommGroup ↥(ttHomClosed C D k) := (ttHomClosed C D k).addCommGroup
local instance ttMiddleCycleModule {m n : ℕ} (C : HolomorphicCocycle L₀ (Fin m))
    (D : HolomorphicCocycle L₀ (Fin n)) (k : ℕ) :
    Module ℂ ↥(ttHomClosed C D k) := (ttHomClosed C D k).module

-- The number 1 is the quotient index: actual (0,2) cohomology.
private abbrev ttMiddleCycles := ttHomClosed A A 1 × ttHomClosed B B 1
private abbrev ttMiddleCohom := ttHomCohom A A 1 × ttHomCohom B B 1

private def ttMiddleClass : ttMiddleCycles hg→ₗ[ℂ]ttMiddleCohom hg :=
  ((ttHomClass A A 1).comp (LinearMap.fst ℂ _ _)).prod
    ((ttHomClass B B 1).comp (LinearMap.snd ℂ _ _))

private def ttMiddleOutLM : ttMiddleCycles hg→ₗ[ℂ]S B A 2 :=
  ((ttGA hg A 2).comp ((ttHomClosed A A 1).subtype.comp (LinearMap.fst ℂ _ _))) -
    ((ttAG hg B 2).comp ((ttHomClosed B B 1).subtype.comp (LinearMap.snd ℂ _ _)))

private theorem ttMiddleOutLM_closed (F : ttMiddleCycles hg) :
    δ B A 2 (ttMiddleOutLM hg F)=0 := by
  change δ B A 2 (ttGA hg A 2 F.1.val-ttAG hg B 2 F.2.val)=0
  rw [ttSec_map_sub,ttD_GA,ttD_AG,show δ A A 2 F.1.val=0 from F.1.property,
    show δ B B 2 F.2.val=0 from F.2.property,map_zero,map_zero,sub_self]

private def ttMiddleOut : ttMiddleCycles hg→ₗ[ℂ]ttHomClosed B A 1 :=
  (ttMiddleOutLM hg).codRestrict _ (ttMiddleOutLM_closed hg)

private def ttMiddleObstruction : ttMiddleCycles hg→ₗ[ℂ]ttHomCohom B A 1 :=
  (ttHomClass B A 1).comp (ttMiddleOut hg)

private def ttMiddleIncoming : ttHomCohom A B 1→ₗ[ℂ]ttMiddleCohom hg :=
  (ttHomMap A B A A 1 (ttAG hg A) (fun i x=>ttD_AG hg A i x)).prod
    (ttHomMap A B B B 1 (ttGA hg B) (fun i x=>ttD_GA hg B i x))

private theorem ttMiddleIncoming_class (U : ttHomClosed A B 1) :
    ttMiddleIncoming hg (ttHomClass A B 1 U)=
    (ttHomClass A A 1 ⟨ttAG hg A 2 U.val,by
      change δ A A 2 (ttAG hg A 2 U.val)=0
      rw [ttD_AG,show δ A B 2 U.val=0 from U.property,map_zero]⟩,
     ttHomClass B B 1 ⟨ttGA hg B 2 U.val,by
      change δ B B 2 (ttGA hg B 2 U.val)=0
      rw [ttD_GA,show δ A B 2 U.val=0 from U.property,map_zero]⟩) := by
  apply Prod.ext
  · exact ttHomMap_class A B A A 1 (ttAG hg A) _ U
  · exact ttHomMap_class A B B B 1 (ttGA hg B) _ U

private theorem ttMiddle_with_primitive (F : ttMiddleCycles hg) (V : S B A 1)
    (hV : δ B A 1 V= -(ttMiddleOutLM hg F)) :
    ttTotalD hg 1 (0,F.1.val,F.2.val,V)=0 := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · exact map_zero _
  · change δ A A 2 F.1.val+ttSign 3 • ttAG hg A 3 0=0
    rw [show δ A A 2 F.1.val=0 from F.1.property,map_zero,smul_zero,add_zero]
  · change δ B B 2 F.2.val+ttSign 3 • ttGA hg B 3 0=0
    rw [show δ B B 2 F.2.val=0 from F.2.property,map_zero,smul_zero,add_zero]
  · change δ B A 1 V+ttSign 2 • (ttGA hg A 2 F.1.val-ttAG hg B 2 F.2.val)=0
    rw [hV,show ttSign 2=1 by norm_num [ttSign],one_smul]
    change -(ttMiddleOutLM hg F)+ttMiddleOutLM hg F=0
    exact neg_add_cancel _

private theorem ttMiddle_boundary_incoming (F : ttMiddleCycles hg) (V : S B A 1)
    (u : ttTotal hg 0) (h : ttTotalD hg 0 u=(0,F.1.val,F.2.val,V)) :
    ttMiddleClass hg F ∈ LinearMap.range (ttMiddleIncoming hg) := by
  have hU := congrArg Prod.fst h
  change δ A B 2 u.1=0 at hU
  let U : ttHomClosed A B 1 := ⟨u.1,hU⟩
  refine ⟨ttHomClass A B 1 U,?_⟩
  rw [ttMiddleIncoming_class]
  apply Prod.ext
  · have he := congrArg (fun t : ttTotal hg 1=>t.2.1) h
    change δ A A 1 u.2.1+ttSign 2 • ttAG hg A 2 u.1=F.1.val at he
    rw [show ttSign 2=1 by norm_num [ttSign],one_smul] at he
    change _ = ttHomClass A A 1 F.1
    let X : ttHomClosed A A 1 := ⟨ttAG hg A 2 U.val,by
      change δ A A 2 (ttAG hg A 2 U.val)=0
      rw [ttD_AG,show δ A B 2 U.val=0 from U.property,map_zero]⟩
    have hsum : F.1=⟨δ A A 1 u.2.1,ttDifferential_squared A A 1 u.2.1⟩+X := by
      apply Subtype.ext
      exact he.symm
    rw [hsum,map_add,ttHomClass_boundary,zero_add]
  · have he := congrArg (fun t : ttTotal hg 1=>t.2.2.1) h
    change δ B B 1 u.2.2.1+ttSign 2 • ttGA hg B 2 u.1=F.2.val at he
    rw [show ttSign 2=1 by norm_num [ttSign],one_smul] at he
    change _ = ttHomClass B B 1 F.2
    let X : ttHomClosed B B 1 := ⟨ttGA hg B 2 U.val,by
      change δ B B 2 (ttGA hg B 2 U.val)=0
      rw [ttD_GA,show δ A B 2 U.val=0 from U.property,map_zero]⟩
    have hsum : F.2=⟨δ B B 1 u.2.2.1,ttDifferential_squared B B 1 u.2.2.1⟩+X := by
      apply Subtype.ext
      exact he.symm
    change ttHomClass B B 1 X=ttHomClass B B 1 F.2
    have hq := congrArg (ttHomClass B B 1) hsum
    rw [map_add,ttHomClass_boundary B B 1 u.2.2.1,zero_add] at hq
    exact hq.symm

variable {V T : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]

/-- The actual endomorphism two-column complex produces noninjectivity
from a linearly independent finite family of genuine middle cohomology
classes and explicit bounds on the two off-diagonal cohomologies.
Both the lifting and the possible incoming boundaries are proved here. -/
private theorem ttMiddle_dimension_noninjective
    [FiniteDimensional ℂ (ttHomCohom A B 1)]
    [FiniteDimensional ℂ (ttHomCohom B A 1)]
    (j : V→ₗ[ℂ]ttMiddleCycles hg) (hj : Function.Injective ((ttMiddleClass hg).comp j))
    (σ : ttCohom₂ hg→ₗ[ℂ]T)
    (hd : Module.finrank ℂ (ttHomCohom B A 1)+Module.finrank ℂ (ttHomCohom A B 1)+
      Module.finrank ℂ T < Module.finrank ℂ V) : ¬ Function.Injective σ := by
  let f := (ttMiddleObstruction hg).comp j
  let e := (ttMiddleClass hg).comp j
  let out := (ttMiddleOutLM hg).comp (j.comp (LinearMap.ker f).subtype)
  have hrange (x : LinearMap.ker f) : out x ∈ LinearMap.range (δ B A 1) := by
    have hx : ttHomClass B A 1 (ttMiddleOut hg (j x.val))=0 := x.property
    exact (ttHomClass_exact B A 1 _).mp hx
  let o := out.codRestrict (LinearMap.range (δ B A 1)) hrange
  obtain ⟨r,hr⟩ := (δ B A 1).rangeRestrict.exists_rightInverse_of_surjective
    (δ B A 1).range_rangeRestrict
  let primitive := -(r.comp o)
  have hp (x : LinearMap.ker f) :
      δ B A 1 (primitive x)= -(ttMiddleOutLM hg (j x.val)) := by
    have hh := congrArg Subtype.val (LinearMap.congr_fun hr (o x))
    change δ B A 1 (r (o x))=out x at hh
    change δ B A 1 (-(r (o x)))=_
    rw [ttSec_map_neg,hh]
    rfl
  let sec : LinearMap.ker f→ₗ[ℂ]ttTotal hg 1 :=
    (0 : LinearMap.ker f→ₗ[ℂ]S A B 3).prod
      ((((ttHomClosed A A 1).subtype.comp (LinearMap.fst ℂ _ _)).comp
        (j.comp (LinearMap.ker f).subtype)).prod
      ((((ttHomClosed B B 1).subtype.comp (LinearMap.snd ℂ _ _)).comp
        (j.comp (LinearMap.ker f).subtype)).prod primitive))
  have hc (x : LinearMap.ker f) : ttTotalD hg 1 (sec x)=0 :=
    ttMiddle_with_primitive hg (j x.val) (primitive x) (hp x)
  let z := (ttBoundaries₂ hg).mkQ.comp (sec.codRestrict _ hc)
  apply ttDimensionThroughMiddle f z e hj (ttMiddleIncoming hg) _ σ hd
  intro x
  have hx : z x.val=0 := x.property
  change (ttBoundaries₂ hg).mkQ ⟨sec x.val,hc x.val⟩=0 at hx
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at hx
  obtain ⟨u,hu⟩ := hx
  exact ttMiddle_boundary_incoming hg (j x.val.val) (primitive x.val) u hu

end NativeMiddleCohomology

end
end TruthMines.Results.WeakSemiregularityObstruction
