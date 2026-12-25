/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.FieldTheory.RationalFunction.ClosedPointDivisors
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.TupleCoefficientFunctor
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.NativeEquivariantUnitTransport
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.LocallyFiniteHomology

/-! Continuous cohomology of the finite divisor group decomposes as the
direct sum of the cohomologies of the actual closed-point modules.
Compactness of the tuples guarantees finite support on every cochain. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

open CategoryTheory TopRep ContRepresentation HomologicalComplex
open scoped DirectSum
open TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

namespace TruthMines.Core.FieldTheory.RationalFunction

variable {K L : Type} [Field K] [Field L] [Algebra K L] [IsGalois K L]

local notation "Γ" => (Gal(L/K))
local notation "CX" c => (equivariantTupleComplex (closedPointRep c) Γ)
local notation "DX" => (equivariantTupleComplex (divisorRep K L) Γ)
/-- The support of a locally constant cochain is contained in finitely
many actual conjugacy fibers, uniformly over all its tuples. -/
theorem closedPointTuple_finite (n : ℕ) (x : (DX).X n) :
    ∃ s : Finset (ConjRootClass K L),
      ∑ c ∈ s, (tupleCoefficientMap (closedPointInclusion c)).f n
        ((tupleCoefficientMap (closedPointProjection c)).f n x) = x := by
  classical
  let f := (show equivariantTupleSubmodule (divisorRep K L) Γ n from x).val
  have hf : (Set.range f).Finite := x.prop.1.range_finite
  let s := hf.toFinset.biUnion (fun d => ((show L →₀ ℤ from d).support.image (ConjRootClass.mk K)))
  refine ⟨s,?_⟩
  apply Subtype.ext
  funext v
  let ev : (DX).X n →ₗ[ULift.{0} ℤ] divisorRep K L := {
    toFun y := y.val v
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  change ev _ = ev x
  rw [map_sum]
  have he (c : ConjRootClass K L) :
      ev ((tupleCoefficientMap (closedPointInclusion c)).f n
        ((tupleCoefficientMap (closedPointProjection c)).f n x)) =
        (closedPointInclusion c).hom ((closedPointProjection c).hom (f v)) := by
    change (((tupleCoefficientMap (closedPointInclusion c)).f n
      ((tupleCoefficientMap (closedPointProjection c)).f n x) :
      equivariantTupleSubmodule (divisorRep K L) Γ n).val v) = _
    exact (tupleCoefficientMap_eval (closedPointInclusion c) n
      ((tupleCoefficientMap (closedPointProjection c)).f n x) v).trans
      (congrArg (closedPointInclusion c).hom
        (tupleCoefficientMap_eval (closedPointProjection c) n x v))
  simp_rw [he]
  apply closedPoint_finite_sum (f v) s
  intro a ha
  apply Finset.mem_biUnion.mpr
  exact ⟨f v, hf.mem_toFinset.mpr ⟨v,rfl⟩, Finset.mem_image.mpr ⟨a,ha,rfl⟩⟩

/-- Native continuous cohomology of all affine geometric divisors is
the direct sum of native continuous cohomologies of the closed-point
permutation modules, in every degree. -/
def closedPointCohomologyEquiv (n : ℕ) :
    (⨁ c : ConjRootClass K L,
      (continuousCohomology n (discreteTopRep (closedPointRep c)) : Type)) ≃+
      (continuousCohomology n (discreteTopRep (divisorRep K L)) : Type) := by
  classical
  let F := tupleCoefficientFunctor (k := ULift.{0} ℤ) (G := Γ)
  let e := locallyFiniteHomologyEquiv (k := ULift.{0} ℤ) (I := ConjRootClass K L) (fun c : ConjRootClass K L => CX c) DX
    (fun c => (F).map (closedPointInclusion c)) (fun c => (F).map (closedPointProjection c))
    (fun c => ((F).map_comp (closedPointInclusion c) (closedPointProjection c)).symm.trans
      (by change F.map (closedPointInclusion c ≫ closedPointProjection c) = 𝟙 (F.obj (closedPointRep c))
          rw [closedPointInclusion_projection, F.map_id]))
    (fun c e h => ((F).map_comp (closedPointInclusion c) (closedPointProjection e)).symm.trans
      (by change F.map (closedPointInclusion c ≫ closedPointProjection e) = (0 : F.obj (closedPointRep c) ⟶ F.obj (closedPointRep e))
          rw [closedPointInclusion_projection_ne h]
          exact F.map_zero _ _))
    closedPointTuple_finite n
  letI : Module (ULift.{0} ℤ) (⨁ c : ConjRootClass K L, ((CX c).homology n : Type)) :=
    DirectSum.instModule
  exact (DirectSum.congrAddEquiv (fun c : ConjRootClass K L =>
    (nativeContinuousTupleCohomologyEquiv (closedPointRep c) n).toAddEquiv)).trans
    (e.toAddEquiv.trans (nativeContinuousTupleCohomologyEquiv (divisorRep K L) n).symm.toAddEquiv)

/-- Every coordinate of the native direct-sum comparison is the
actual cohomology map of the closed-point projection. -/
theorem closedPointCohomologyEquiv_symm_apply (n : ℕ) (c : ConjRootClass K L)
    (x : continuousCohomology n (discreteTopRep (divisorRep K L))) :
    ((closedPointCohomologyEquiv (K := K) (L := L) n).symm x) c =
      _root_.ContinuousCohomology.map (ContinuousMonoidHom.id Γ)
        (discreteTopHom (f := MonoidHom.id Γ) (closedPointProjection c)) n x := by
  classical
  let e := closedPointCohomologyEquiv (K := K) (L := L) n
  let z := e.symm x
  have hx : e z = x := e.apply_symm_apply x
  rw [← hx,e.symm_apply_apply]
  apply (nativeContinuousTupleCohomologyEquiv (closedPointRep c) n).injective
  rw [nativeContinuousTupleCohomologyEquiv_natural]
  let F := tupleCoefficientFunctor (k := ULift.{0} ℤ) (G := Γ)
  letI : Module (ULift.{0} ℤ) (⨁ c : ConjRootClass K L, ((CX c).homology n : Type)) :=
    DirectSum.instModule
  let w := (DirectSum.congrAddEquiv (fun c : ConjRootClass K L =>
    (nativeContinuousTupleCohomologyEquiv (closedPointRep c) n).toAddEquiv)) z
  have hw : w c = nativeContinuousTupleCohomologyEquiv (closedPointRep c) n (z c) := rfl
  rw [← hw]
  let ee := locallyFiniteHomologyEquiv (k := ULift.{0} ℤ) (I := ConjRootClass K L)
    (fun c : ConjRootClass K L => CX c) DX
    (fun c => F.map (closedPointInclusion c)) (fun c => F.map (closedPointProjection c))
    (fun c => ((F).map_comp (closedPointInclusion c) (closedPointProjection c)).symm.trans
      (by change F.map (closedPointInclusion c ≫ closedPointProjection c) = 𝟙 (F.obj (closedPointRep c))
          rw [closedPointInclusion_projection, F.map_id]))
    (fun c e h => ((F).map_comp (closedPointInclusion c) (closedPointProjection e)).symm.trans
      (by change F.map (closedPointInclusion c ≫ closedPointProjection e) = (0 : F.obj (closedPointRep c) ⟶ F.obj (closedPointRep e))
          rw [closedPointInclusion_projection_ne h]
          exact F.map_zero _ _))
    closedPointTuple_finite n
  have he : nativeContinuousTupleCohomologyEquiv (divisorRep K L) n (e z) =
      locallyFiniteHomologyMap (fun c : ConjRootClass K L => CX c) DX
        (fun c => F.map (closedPointInclusion c)) n w := by
    change nativeContinuousTupleCohomologyEquiv (divisorRep K L) n
      ((nativeContinuousTupleCohomologyEquiv (divisorRep K L) n).symm (ee w)) = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  rw [he]
  symm
  exact locallyFiniteHomologyMap_proj (fun c : ConjRootClass K L => CX c) DX
    (fun c => F.map (closedPointInclusion c)) (fun c => F.map (closedPointProjection c))
    (fun c => ((F).map_comp (closedPointInclusion c) (closedPointProjection c)).symm.trans
      (by change F.map (closedPointInclusion c ≫ closedPointProjection c) = 𝟙 (F.obj (closedPointRep c))
          rw [closedPointInclusion_projection,F.map_id]))
    (fun c e h => ((F).map_comp (closedPointInclusion c) (closedPointProjection e)).symm.trans
      (by change F.map (closedPointInclusion c ≫ closedPointProjection e) = (0 : F.obj (closedPointRep c) ⟶ F.obj (closedPointRep e))
          rw [closedPointInclusion_projection_ne h,F.map_zero])) n c w

/-- The direct-sum inclusion of one actual closed point induces exactly
the native cohomology map of its permutation submodule. -/
local instance : DecidableEq (ConjRootClass K L) := Classical.decEq _
theorem closedPointCohomologyEquiv_of (n : ℕ) (c : ConjRootClass K L)
    (x : continuousCohomology n (discreteTopRep (closedPointRep c))) :
    closedPointCohomologyEquiv (K := K) (L := L) n (DirectSum.of _ c x) =
      nativeDiscreteCohomologyMap (closedPointInclusion c) n x := by
  classical
  let e := closedPointCohomologyEquiv (K := K) (L := L) n
  apply e.symm.injective
  rw [e.symm_apply_apply]
  ext d
  rw [closedPointCohomologyEquiv_symm_apply]
  change _ = nativeDiscreteCohomologyMap (closedPointProjection d) n
    (nativeDiscreteCohomologyMap (closedPointInclusion c) n x)
  rw [← nativeDiscreteCohomologyMap_comp_apply]
  by_cases h : c = d
  · subst d
    rw [closedPointInclusion_projection,nativeDiscreteCohomologyMap_id_apply]
    simp
  · rw [closedPointInclusion_projection_ne h,nativeDiscreteCohomologyMap_zero_apply]
    exact DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)

end TruthMines.Core.FieldTheory.RationalFunction
