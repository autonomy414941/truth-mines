/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ClosedCoinduced
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.EquivariantTupleHomotopy

/-! Evaluation at the identity identifies genuine continuous tuple
cochains in continuous coinduced coefficients with subgroup-equivariant
continuous tuples on the ambient group. For a closed subgroup the genuine
equivariant retract gives the usual simplex-prism homotopy equivalence. -/

@[expose] public noncomputable section

open CategoryTheory Filter Opposite
open scoped Topology Simplicial
open TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.FiniteTuples

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (H : Subgroup G) (A : Rep.{u} k H)

set_option backward.isDefEq.respectTransparency false

/-- The canonical evaluation of a coinduced-valued continuous tuple. -/
def closedCoinducedTupleEval (n : ℕ) :
    equivariantTupleSubmodule (closedCoinduced H A) G n →ₗ[k] equivariantTupleSubmodule A G n where
  toFun f := ⟨fun v => (f.val v).val.val 1, f.prop.1.comp (fun a => a.val.val 1), fun s v => by
    change (f.val (fun i => (s : G) • v i)).val.val 1 = A.ρ s ((f.val v).val.val 1)
    rw [f.prop.2]
    change (f.val v).val.val (1*(s : G)) = _
    rw [one_mul, ← mul_one (s : G)]
    exact (f.val v).val.prop s 1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Translation of all tuple vertices reconstructs a locally constant
native coinduced function: no open-index hypothesis is needed. -/
def closedCoinducedTupleValue (n : ℕ) (c : equivariantTupleSubmodule A G n)
    (v : Fin (n+1) → G) : closedCoinduced H A :=
  ⟨⟨fun x => c.val (fun i => x*v i),fun s x => by
    change c.val (fun i => ((s:G)*x)*v i) = A.ρ s (c.val (fun i => x*v i))
    have hh : (fun i => ((s:G)*x)*v i) = fun i => s • (x*v i) :=
      funext fun i => mul_assoc _ _ _
    rw [hh,c.prop.2]⟩,
    c.prop.1.comp_continuous (continuous_pi fun i => continuous_id.mul_const (v i))⟩

variable [CompactSpace G] [ZeroDimensionalSpace G]

/-- Uniform local constancy in all tuple arguments gives continuity
of the actual coinduced-valued cochain into its discrete module. -/
theorem closedCoinducedTupleValue_locallyConstant (n : ℕ) (c : equivariantTupleSubmodule A G n) :
    IsLocallyConstant (closedCoinducedTupleValue H A n c) := by
  obtain ⟨U,hU⟩ := locallyConstant_tuple_uniform c.val c.prop.1
  rw [IsLocallyConstant.iff_eventually_eq]
  intro v
  have hopen (i : Fin (n+1)) : IsOpen {w : Fin (n+1) → G | (v i)⁻¹*w i ∈ U} :=
    U.toOpenSubgroup.isOpen.preimage (continuous_const.mul (continuous_apply i))
  have hevt : ∀ᶠ w in 𝓝 v, ∀ i, (v i)⁻¹*w i ∈ U :=
    Filter.eventually_all.mpr (fun i => (hopen i).mem_nhds (show (v i)⁻¹*v i ∈ U by simp))
  filter_upwards [hevt] with w hw
  apply Subtype.ext
  apply Subtype.ext
  funext x
  change c.val (fun i => x*w i) = c.val (fun i => x*v i)
  let z : Fin (n+1) → G := fun i => x*v i
  let t : Fin (n+1) → G := fun i => (v i)⁻¹*w i
  have he : (fun i => x*w i) = z*t := by
    funext i
    simp [z,t,mul_assoc]
  rw [he]
  exact hU z t hw

/-- The inverse actual continuous tuple reconstruction. -/
def closedCoinducedTuplePack (n : ℕ) :
    equivariantTupleSubmodule A G n →ₗ[k] equivariantTupleSubmodule (closedCoinduced H A) G n where
  toFun c := ⟨closedCoinducedTupleValue H A n c,
    closedCoinducedTupleValue_locallyConstant H A n c,fun g v => by
      apply Subtype.ext
      apply Subtype.ext
      funext x
      change c.val (fun i => x*(g*v i)) = c.val (fun i => (x*g)*v i)
      exact congrArg c.val (funext fun i => (mul_assoc _ _ _).symm)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation and translation are inverse on the genuine continuous
tuple coefficient modules. -/
def closedCoinducedTupleEquiv (n : ℕ) :
    equivariantTupleSubmodule (closedCoinduced H A) G n ≃ₗ[k] equivariantTupleSubmodule A G n :=
  { closedCoinducedTupleEval H A n with
    invFun := closedCoinducedTuplePack H A n
    left_inv := fun f => by
      apply Subtype.ext
      funext v
      apply Subtype.ext
      apply Subtype.ext
      funext x
      change (f.val (fun i => x • v i)).val.val 1 = (f.val v).val.val x
      rw [f.prop.2]
      change (f.val v).val.val (1*x) = _
      rw [one_mul]
    right_inv := fun c => by
      apply Subtype.ext
      funext v
      change c.val (fun i => 1*v i) = c.val v
      simp }

/-- Evaluation at the identity is compatible with all simplex maps. -/
def closedCoinducedTupleSimplicialIso :
    equivariantTupleSimplicial A G ≅ equivariantTupleSimplicial (closedCoinduced H A) G :=
  NatIso.ofComponents (fun n => (closedCoinducedTupleEquiv H A (unop n).len).toModuleIso.op) (by
    intro m n φ
    apply Quiver.Hom.unop_inj
    apply ModuleCat.hom_ext
    ext c : 1
    apply Subtype.ext
    rfl)

/-- Evaluation is the actual isomorphism of alternating complexes. -/
def closedCoinducedTupleComplexIso :
    equivariantTupleComplex (closedCoinduced H A) G ≅ equivariantTupleComplex A G :=
  (HomologicalComplex.unopFunctor (ModuleCat.{u} k) (ComplexShape.down ℕ)).mapIso
    (((AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{u} k)ᵒᵖ).mapIso
      (closedCoinducedTupleSimplicialIso H A)).op)

@[simp] theorem closedCoinducedTupleComplexIso_hom_apply (n : ℕ)
    (c : equivariantTupleSubmodule (closedCoinduced H A) G n) (v : Fin (n+1) → G) :
    ((closedCoinducedTupleComplexIso H A).hom.f n c).val v = (c.val v).val.val 1 := rfl

/-- Restriction of an ambient tuple to the actual subgroup. -/
abbrev closedSubgroupTupleRestriction :
    equivariantTupleComplex A G ⟶ equivariantTupleComplex A H :=
  equivariantTupleComplexMap A (fun h : H => (h : G)) continuous_subtype_val (fun _ _ => rfl)

variable [T2Space G]

/-- The true normalized continuous subgroup retract and the existing
simplex prism give a homotopy equivalence for arbitrary closed H. -/
def closedSubgroupTupleHomotopyEquiv (hH : IsClosed (H : Set G)) :
    HomotopyEquiv (equivariantTupleComplex A G) (equivariantTupleComplex A H) := by
  let r := (exists_closed_subgroup_retract H hH).choose
  have hr := (exists_closed_subgroup_retract H hH).choose_spec
  let e : equivariantTupleComplex A H ⟶ equivariantTupleComplex A G :=
    equivariantTupleComplexMap A r r.continuous (fun h x => hr.1 h x)
  refine {
    hom := closedSubgroupTupleRestriction H A
    inv := e
    homotopyHomInvId := ?_
    homotopyInvHomId := ?_ }
  · unfold closedSubgroupTupleRestriction e
    rw [equivariantTupleComplexMap_comp]
    simpa only [equivariantTupleComplexMap_id] using
      (equivariantTupleComplexHomotopy A
        ((fun h : H => (h : G)) ∘ r) id
        (continuous_subtype_val.comp r.continuous) continuous_id
        (fun h x => by
          change (r ((h:G)*x):G) = (h:G)*(r x:G)
          rw [hr.1]
          rfl)
        (fun _ _ => rfl))
  · have he : e ≫ closedSubgroupTupleRestriction H A = 𝟙 _ := by
      unfold closedSubgroupTupleRestriction e
      rw [equivariantTupleComplexMap_comp]
      simp only [show (r : G → H) ∘ (fun h : H => (h : G)) = id from
        funext fun h => hr.2 h, equivariantTupleComplexMap_id]
    rw [he]

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
