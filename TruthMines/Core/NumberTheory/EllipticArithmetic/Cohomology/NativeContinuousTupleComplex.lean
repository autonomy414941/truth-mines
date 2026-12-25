/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.DiscreteResolutionFunctions
public import TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.EquivariantTupleHomotopy

@[expose] public noncomputable section

open CategoryTheory TopRep ContRepresentation HomologicalComplex
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

open NativeBar ContinuousClassAdd

universe u

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]

variable (A : Rep.{u} k G)

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation in the existing native resolution on the actual locally
constant equivariant tuple module. -/
def nativeContinuousTupleEval (n : ℕ) :
    (homogeneousCochains (discreteTopRep A)).X n →ₗ[k] equivariantTupleSubmodule A G n where
  toFun c := by
    let T := discreteTopRep A
    let F : (Fin (n+1) → G) → T := resolutionEval T (n+1) c.val
    have hc : Continuous F := (resolutionEval_continuous T (n+1)).comp
      (continuous_const.prodMk continuous_id)
    have he (g : G) (v : Fin (n+1) → G) : F (fun i => g • v i) = T.ρ g (F v) :=
      invariantTupleEval_mul T n c g v
    exact ⟨F, (IsLocallyConstant.iff_continuous F).mpr hc, he⟩
  map_add' a b := by
    apply Subtype.ext
    funext v
    exact resolutionEval_add (discreteTopRep A) (n+1) a.val b.val v
  map_smul' r a := by
    apply Subtype.ext
    funext v
    exact resolutionEval_smul (discreteTopRep A) (n+1) r a.val v

set_option backward.isDefEq.respectTransparency false in
/-- The comparison is invertible by the existing native resolution
homeomorphism and its invariant tuple-surjectivity theorem. -/
def nativeContinuousTupleEquiv (n : ℕ) :
    (homogeneousCochains (discreteTopRep A)).X n ≃ₗ[k] equivariantTupleSubmodule A G n :=
  LinearEquiv.ofBijective (nativeContinuousTupleEval A n) ⟨by
    intro a b h
    apply Subtype.ext
    apply resolutionEval_injective
    exact congrArg Subtype.val h, by
    intro c
    let T := discreteTopRep A
    let f : (Fin (n+1) → G) → T := c.val
    have hLC : IsLocallyConstant f := c.prop.1
    let F : C(Fin (n+1) → G, T) := ⟨f, hLC.continuous⟩
    have he (g : G) (q : Fin (n+1) → G) : T.ρ g (F (fun i => g⁻¹*q i)) = F q := by
      change A.ρ g (c.val (fun i => g⁻¹ • q i)) = c.val q
      rw [c.prop.2]
      change (A.ρ g * A.ρ g⁻¹) (c.val q) = c.val q
      rw [← map_mul, mul_inv_cancel, map_one]
      rfl
    obtain ⟨a,ha⟩ := homogeneousCochain_eval_surj T n F he
    exact ⟨a,Subtype.ext (funext ha)⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- The underlying continuous homogeneous complex is exactly the actual
alternating cochain complex of locally constant equivariant tuples. -/
def nativeContinuousTupleComplexIso :
    ((forget₂ (TopModuleCat.{u} k) (ModuleCat.{u} k)).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj (homogeneousCochains (discreteTopRep A)) ≅
      equivariantTupleComplex A G :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (nativeContinuousTupleEquiv A n).toModuleIso) (by
      intro i j hij
      subst hij
      ext : 1
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      funext v
      change ((equivariantTupleComplex A G).d i (i+1) (nativeContinuousTupleEval A i x)).val v =
        resolutionEval (discreteTopRep A) (i+2)
          ((homogeneousCochains (discreteTopRep A)).d i (i+1) x).val v
      rw [equivariantTupleComplex_d_apply, homogeneousCochains.d_apply, resolutionEval_d]
      rfl)

/-- All-degree native continuous cohomology with its topology forgotten
is the homology of the tuple complex. -/
def nativeContinuousTupleCohomologyEquiv (n : ℕ) :
    (continuousCohomology n (discreteTopRep A) : Type u) ≃ₗ[k]
      (equivariantTupleComplex A G).homology n :=
  (((homogeneousCochains (discreteTopRep A)).sc n).mapHomologyIso
    (forget₂ (TopModuleCat.{u} k) (ModuleCat.{u} k))).symm.toLinearEquiv.trans
      (homologyMapIso (nativeContinuousTupleComplexIso A) n).toLinearEquiv

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
