module

public import TruthMines.Core.RingTheory.LocalHomological.BaseLength
public import TruthMines.Core.RingTheory.LocalHomological.Averaging
public import TruthMines.Core.RingTheory.LocalHomological.ZeroDifferential
public import Mathlib.LinearAlgebra.DirectSum.Finsupp

@[expose] public noncomputable section

namespace TruthMines.Core.RingTheory.LocalHomological

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.MonoidalCategory
open HomologicalComplex ComplexShape IsLocalRing Finset
open ComplexTensor HomologyBasics
open TruthMines.Core.AlgebraicGeometry.Hodge.PolynomialHKR.Koszul
open scoped TensorProduct

universe u
variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

abbrev unitCpx (R : Type u) [CommRing R] : FiniteComplex R :=
  FiniteComplex.single (ModuleCat.of R R)

abbrev residueCpx (R : Type u) [CommRing R] [IsLocalRing R] : FiniteComplex R :=
  FiniteComplex.single (ModuleCat.of R (ResidueField R))

namespace ComplexTensor

/-- Extension to nonpositive cochain degrees preserves the fact that
tensoring the differentials on the right with M gives zero. -/
theorem extend_whiskerRight_zero (K : ChainComplex (ModuleCat.{u} R) ℕ)
    (M : ModuleCat.{u} R) (hK : ∀ i j, K.d i j ▷ M=0) (i j : ℤ) :
    (K.extend embeddingDownNat).d i j ▷ M=0 := by
  by_cases hi : (0:ℤ) < i
  · exact (Functor.map_isZero (tensorRight M) (K.isZero_extend_X embeddingDownNat i
      (fun n h => by change -(n:ℤ)=i at h; omega))).eq_of_src _ _
  by_cases hj : (0:ℤ) < j
  · exact (Functor.map_isZero (tensorRight M) (K.isZero_extend_X embeddingDownNat j
      (fun n h => by change -(n:ℤ)=j at h; omega))).eq_of_tgt _ _
  have h₁ : embeddingDownNat.f (-i).toNat=i := by
    change -(((-i).toNat:ℕ):ℤ)=i; omega
  have h₂ : embeddingDownNat.f (-j).toNat=j := by
    change -(((-j).toNat:ℕ):ℤ)=j; omega
  rw [HomologicalComplex.extend_d_eq _ _ h₁ h₂, comp_whiskerRight, comp_whiskerRight,
    hK, zero_comp, comp_zero]

end ComplexTensor

namespace FiniteMod

/-- The minimal free resolution tensored with the actual residue point
complex has zero differentials, in every degree. -/
theorem residueTotal_zero_d (X : FiniteMod R) (i j : ℤ) :
    (tensor X.freeCpx.obj (residueCpx R).obj).d i j=0 := by
  apply pointTensor_zero_d
  apply extend_whiskerRight_zero
  intro a b
  apply whiskerRight_zero_of_left
  exact X.residueComplex_d_zero a b

/-- Its term in homological degree n is the rank-n finite sum of actual
residue modules. -/
def residueTermIso (X : FiniteMod R) (n : ℕ) :
    (tensor X.freeCpx.obj (residueCpx R).obj).X (-(n:ℤ)) ≅
      ModuleCat.of R (Fin (X.rank n) →₀ ResidueField R) :=
  pointTermIso X.freeCpx.obj (ModuleCat.of R (ResidueField R)) (-(n:ℤ)) ≪≫
    whiskerRightIso (X.freeCpx.termIso n) (ModuleCat.of R (ResidueField R)) ≪≫
    (TensorProduct.finsuppScalarLeft R (ResidueField R) (Fin (X.rank n))).toModuleIso

end FiniteMod

namespace LengthTheory

/-- The residue point complex of a finite sum of residue modules is the
genuine finite biproduct of copies of the residue point complex. -/
def residueFinsuppIso (n : ℕ) :
    (FiniteComplex.single (ModuleCat.of R (Fin n →₀ ResidueField R))).obj ≅
      (FiniteComplex.sum (fun _ : Fin n => residueCpx R)).obj := by
  let F := HomologicalComplex.single (ModuleCat.{u} R) (.up ℤ) 0
  let e : ModuleCat.of R (Fin n →₀ ResidueField R) ≅
      ⨁ (fun _ : Fin n => ModuleCat.of R (ResidueField R)) :=
    (Finsupp.linearEquivFunOnFinite R (ResidueField R) (Fin n)).toModuleIso ≪≫
      (ModuleCat.biproductIsoPi (fun _ : Fin n => ModuleCat.of R (ResidueField R))).symm
  exact F.mapIso e ≪≫ Functor.mapBiproduct F _

theorem residueTensor_value (F : LengthTheory R) (X : FiniteMod R) (i : ℕ) :
    F.value i (finiteTensor X.freeCpx.toFiniteComplex (residueCpx R)) =
      ∑ j∈range (i+1), (X.rank j:ℝ)*F.value ((i:ℤ)-j) (residueCpx R) := by
  rw [F.zeroDifferential_value _ X.residueTotal_zero_d]
  apply sum_congr rfl
  intro j _
  rw [F.iso _ _ (FiniteComplex.sum (fun _ : Fin (X.rank j) => residueCpx R))
    (((HomologicalComplex.single (ModuleCat R) (.up ℤ) 0).mapIso (X.residueTermIso j)) ≪≫
      residueFinsuppIso (R := R) (X.rank j)), F.sum]
  simp

end LengthTheory

variable (X : FiniteMod R) {r : ℝ}
variable (hb : ∀ n, 0 < (X.rank n : ℝ)) (hr : 0 < r)
variable (hu : SubexpUpper (normalized (bettiSeq X) r))
variable (A : RateMean (envelope (bettiSeq X) r) r)

include hb hr hu in
theorem averageValue_residue (F : LengthTheory R) (i : ℕ) :
    averageValue X A F i (residueCpx R) =
      ∑ j∈range (i+1), r^j*F.value ((i:ℤ)-j) (residueCpx R) := by
  have he : averagingProfile X F i (residueCpx R) =
      (fun n => ∑ j∈range (i+1), F.value ((i:ℤ)-j) (residueCpx R)*bettiSeq X (n+j)) := by
    funext n
    rw [averagingProfile, F.residueTensor_value]
    apply sum_congr rfl
    intro j _
    change ((X.syzygy n).freeCpx.rank j:ℝ)*_ = _
    rw [X.freeCpx_rank_syzygy,mul_comm]
  rw [averageValue, he, (bettiMean_finset hb hr hu A _ _).2]
  exact sum_congr rfl (fun j _ => mul_comm _ _)

namespace MaximalGenerators

variable (G : MaximalGenerators R)

theorem generator_mem (j : Fin G.e) : G.x j ∈ maximalIdeal R := by
  rw [← G.generates]
  exact Ideal.subset_span (Set.mem_range_self _)

/-- The standard Koszul contraction is linear in its covector. -/
theorem contract_covector_expansion (n : ℕ) (z : ⋀[R]^(n+1) (Fin G.e → R)) :
    contract G.covector n z =
      ∑ j, G.x j • contract (LinearMap.proj j) n z :=
  TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.coordinateCovector_contract G.x n z

theorem differential_residue_zero (i j : ℕ) :
    G.chain.d i j ▷ ModuleCat.of R (ResidueField R)=0 := by
  by_cases h : i=j+1
  · subst i
    rw [TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.covectorComplex_d]
    apply ModuleCat.hom_ext
    apply TensorProduct.ext
    apply LinearMap.ext
    intro z
    apply LinearMap.ext
    intro a
    change (contract G.covector j z) ⊗ₜ[R] a = 0
    rw [G.contract_covector_expansion, TensorProduct.sum_tmul]
    apply sum_eq_zero
    intro k _
    rw [TensorProduct.smul_tmul]
    have hz : G.x k • a=0 := by
      rw [Algebra.smul_def]
      change residue R (G.x k)*a=0
      rw [(IsLocalRing.residue_eq_zero_iff _).mpr (G.generator_mem k),zero_mul]
    rw [hz,TensorProduct.tmul_zero]
  · have hz : G.chain.d i j=0 := G.chain.shape _ _ (by
      intro hj
      exact h hj.symm)
    rw [hz]
    exact (tensorRight (ModuleCat.of R (ResidueField R))).map_zero _ _

theorem koszulResidue_zero_d (i j : ℤ) :
    (tensor G.complex.obj (residueCpx R).obj).d i j=0 :=
  pointTensor_zero_d _ _ (extend_whiskerRight_zero _ _ G.differential_residue_zero) i j

/-- The genuine zeroth Koszul homology with residue coefficients is the
residue module itself. -/
def koszulResidueHomologyZeroIso :
    (tensor G.complex.obj (residueCpx R).obj).homology 0 ≅ ModuleCat.of R (ResidueField R) := by
  let K := tensor G.complex.obj (residueCpx R).obj
  refine (ShortComplex.LeftHomologyData.ofZeros (K.sc 0)
    (G.koszulResidue_zero_d _ _) (G.koszulResidue_zero_d _ _)).homologyIso ≪≫ ?_
  refine pointTermIso G.complex.obj (ModuleCat.of R (ResidueField R)) 0 ≪≫ ?_
  exact (whiskerRightIso (G.chain.extendXIso embeddingDownNat (show embeddingDownNat.f 0=0 from rfl) ≪≫
    (exteriorPower.zeroEquiv R (Fin G.e → R)).toModuleIso) (ModuleCat.of R (ResidueField R))) ≪≫
      λ_ (ModuleCat.of R (ResidueField R))

theorem baseResidueZero : G.length (residueCpx R) 0=1 := by
  have h := G.koszulResidueHomologyZeroIso.toLinearEquiv.length_eq
  have hk : Module.length R (ResidueField R)=1 := by
    rw [Module.length_eq_of_surjective (R := ResidueField R) residue_surjective,
      Module.length_eq_finrank, Module.finrank_self]
    rfl
  rw [hk] at h
  change ((Module.length R ((tensor G.complex.obj (residueCpx R).obj).homology 0)).toNat:ℝ)=1
  rw [h,ENat.toNat_one,Nat.cast_one]

/-- The base length vanishes beyond the Koszul length on every genuine
single finite module, hence also on its free resolution. -/
theorem baseSingle_vanish (M : ModuleCat.{u} R) [Module.Finite R M] (i : ℤ) (hi : (G.e:ℤ) < i) :
    G.length (FiniteComplex.single M) i=0 := by
  let T := tensor G.complex.obj (FiniteComplex.single M).obj
  have hz : IsZero (T.X (-i)) := tensor_zero_lower G.complex (FiniteComplex.single M) (-(G.e:ℤ)) 0 (-i)
    G.complex_zero_lower (fun j hj => isZero_single_obj_X (.up ℤ) 0 M j (by omega)) (by omega)
  have he : T.ExactAt (-i) :=
    (HomologicalComplex.exactAt_iff T (-i)).2 (ShortComplex.exact_of_isZero_X₂ (T.sc (-i)) hz)
  letI : Subsingleton (T.homology (-i)) := ModuleCat.subsingleton_of_isZero he.isZero_homology
  change ((Module.length R (T.homology (-i))).toNat:ℝ)=0
  simp [Module.length_eq_zero]

/-- The identical base-length bound transported through the actual free resolution. -/
theorem base_resolution_vanish (X : FiniteMod R) (i : ℤ) (hi : (G.e:ℤ)< i) :
    G.baseTheory.value i X.freeCpx.toFiniteComplex = 0 := by
  rw [G.baseTheory.quasiIso i X.freeCpx.toFiniteComplex X.pointCpx X.augmentation]
  exact G.baseSingle_vanish X.obj i hi

end MaximalGenerators

end TruthMines.Core.RingTheory.LocalHomological
