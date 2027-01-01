module

public import TruthMines.Core.RingTheory.LocalHomological.ComplexTensor
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.CoordinateKoszulContraction
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.KoszulContractionCocycle
public import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
public import Mathlib.Algebra.Homology.Linear
public import Mathlib.Algebra.Homology.ShortComplex.Linear
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.LocalRing.Length
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.Basic.Real.Basic

@[expose] public noncomputable section

namespace TruthMines.Core.RingTheory.LocalHomological

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.MonoidalCategory
open HomologicalComplex ComplexShape IsLocalRing Module
open ComplexTensor
open TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild
open TruthMines.Core.AlgebraicGeometry.Hodge.PolynomialHKR.Koszul
open scoped TensorProduct

universe u

variable {R : Type u} [CommRing R]

/-- The finite tuple of elements generates the full maximal ideal. -/
structure MaximalGenerators (R : Type u) [CommRing R] [IsLocalRing R] where
  e : ℕ
  x : Fin e → R
  generates : Ideal.span (Set.range x) = maximalIdeal R

def maximalGenerators (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] :
    MaximalGenerators R := by
  apply Classical.choice
  obtain ⟨e,x,hx⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (IsNoetherian.noetherian (maximalIdeal R))
  exact ⟨⟨e,x,hx⟩⟩

namespace MaximalGenerators

variable [IsLocalRing R] (G : MaximalGenerators R)

/-- The Koszul contraction is the actual covector with the chosen ideal
generators as coordinates. -/
def covector : (Fin G.e → R) →ₗ[R] R :=
  coordinateCovector G.x

theorem covector_basis (j : Fin G.e) :
    G.covector (Pi.basisFun R (Fin G.e) j) = G.x j := by
  simp [covector, coordinateCovector, Pi.basisFun_apply, Pi.single_apply]

abbrev chain : ChainComplex (ModuleCat.{u} R) ℕ := covectorComplex G.covector

theorem chain_finite (n : ℕ) : Module.Finite R (G.chain.X n) := by
  change Module.Finite R (⋀[R]^n (Fin G.e → R))
  infer_instance

theorem chain_free (n : ℕ) : Module.Free R (G.chain.X n) := by
  change Module.Free R (⋀[R]^n (Fin G.e → R))
  infer_instance

theorem chain_zero (n : ℕ) (h : G.e < n) : IsZero (G.chain.X n) := by
  apply ModuleCat.isZero_iff_subsingleton.mpr
  change Subsingleton (⋀[R]^n (Fin G.e → R))
  exact exteriorPower.subsingleton_of_span_eq_top_of_card_lt
    (Pi.basisFun R (Fin G.e)) (Pi.basisFun R (Fin G.e)).span_eq n (by simpa using h)

/-- Wedge insertion homotopy in consecutive actual exterior degrees. -/
def wedgeMap (v : Fin G.e → R) (i j : ℕ) : G.chain.X i ⟶ G.chain.X j :=
  if h : j=i+1 then
    ModuleCat.ofHom (wedge v i) ≫ eqToHom (congrArg G.chain.X h.symm)
  else 0

@[simp] theorem wedgeMap_succ (v : Fin G.e → R) (i : ℕ) :
    G.wedgeMap v i (i+1) = ModuleCat.ofHom (wedge v i) := by
  rw [wedgeMap, dite_eq_left rfl]
  exact Category.comp_id _

/-- The standard contraction-wedge identity makes every generator scalar
null-homotopic on the entire Koszul complex. -/
def wedgeHomotopy (v : Fin G.e → R) :
    Homotopy (G.covector v • 𝟙 G.chain) 0 where
  hom := G.wedgeMap v
  zero i j h := by
    rw [wedgeMap, dif_neg (by
      intro hj
      apply h
      change i+1=j
      exact hj.symm)]
  comm i := by
    rw [dNext_nat]
    rw [prevD_eq _ (show (ComplexShape.down ℕ).Rel (i+1) i by simp)]
    cases i with
    | zero =>
      simp only [Nat.zero_sub, HomologicalComplex.smul_f_apply, HomologicalComplex.id_f,
        HomologicalComplex.zero_f_apply, wedgeMap_succ, covectorComplex_d, add_zero]
      have hd : G.chain.d 0 0 = 0 := G.chain.shape _ _ (by simp)
      rw [hd, zero_comp, zero_add]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro z
      change G.covector v • z = contract G.covector 0 (wedge v 0 z)
      exact (contract_wedge_zero G.covector v z).symm
    | succ i =>
      simp only [Nat.succ_sub_one, HomologicalComplex.smul_f_apply, HomologicalComplex.id_f,
        HomologicalComplex.zero_f_apply, wedgeMap_succ, covectorComplex_d, add_zero]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro z
      change G.covector v • z = wedge v i (contract G.covector i z) +
        contract G.covector (i+1) (wedge v (i+1) z)
      change (⋀[R]^(i+1) (Fin G.e → R)) at z
      rw [contract_wedge_succ]
      abel

/-- Place the native homological complex in nonpositive cochain
degrees, so the standard shift and totalization API applies. -/
def complex : FiniteComplex R where
  obj := intKoszul G.covector
  finite i := by
    by_cases hi : 0 < i
    · letI := ModuleCat.subsingleton_of_isZero
        (G.chain.isZero_extend_X embeddingDownNat i (fun n h => by
          change -(n:ℤ)=i at h
          omega))
      infer_instance
    · have h : embeddingDownNat.f (-i).toNat = i := by
        change -(((-i).toNat:ℕ):ℤ)=i
        omega
      letI := G.chain_finite (-i).toNat
      exact (Module.Finite.equiv_iff (G.chain.extendXIso embeddingDownNat h).toLinearEquiv).mpr inferInstance
  zero i hi := G.chain.isZero_extend_X embeddingDownNat i (fun n h => by
    change -(n:ℤ)=i at h
    omega)

theorem complex_zero_lower (i : ℤ) (hi : i < -(G.e:ℤ)) :
    IsZero (G.complex.obj.X i) := by
  have h : embeddingDownNat.f (-i).toNat = i := by
    change -(((-i).toNat:ℕ):ℤ)=i
    omega
  exact (G.chain_zero (-i).toNat (by omega)).of_iso (G.chain.extendXIso embeddingDownNat h)

theorem extend_smul_id (a : R) :
    HomologicalComplex.extendMap (a • 𝟙 G.chain) embeddingDownNat =
      a • 𝟙 G.complex.obj := by
  apply HomologicalComplex.hom_ext
  intro i
  by_cases hi : ∃ j : ℕ, embeddingDownNat.f j=i
  · obtain ⟨j,hj⟩ := hi
    rw [HomologicalComplex.extendMap_f _ _ hj]
    simp [HomologicalComplex.smul_f_apply, HomologicalComplex.id_f, Linear.comp_smul, Linear.smul_comp] <;> rfl
  · exact (G.chain.isZero_extend_X embeddingDownNat i (fun j h => hi ⟨j,h⟩)).eq_of_src _ _

def complexHomotopy (v : Fin G.e → R) :
    Homotopy (G.covector v • 𝟙 G.complex.obj) 0 := by
  have h := (G.wedgeHomotopy v).extend embeddingDownNat
  rw [G.extend_smul_id, HomologicalComplex.extendMap_zero] at h
  exact h

end MaximalGenerators

namespace ComplexTensor

theorem map_smul_id_left (K L : Cpx R) (a : R) :
    map (a • 𝟙 K) (𝟙 L) = a • 𝟙 (tensor K L) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro i j h
  rw [HomologicalComplex.ι_mapBifunctorMap]
  simp [MonoidalLinear.smul_whiskerRight, Linear.comp_smul, Linear.smul_comp]

theorem map_zero_left (K L : Cpx R) :
    map (0 : K ⟶ K) (𝟙 L) = 0 := by
  apply HomologicalComplex.hom_ext
  intro n
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro i j h
  rw [HomologicalComplex.ι_mapBifunctorMap]
  simp

theorem homologyMap_scalar (K : Cpx R) (i : ℤ) (a : R) :
    homologyMap (a • 𝟙 K) i = a • 𝟙 (K.homology i) := by
  change ShortComplex.homologyMap (a • 𝟙 (K.sc i)) = _
  simp [ShortComplex.homologyMap_smul] <;> rfl

/-- A zero scalar map on actual homology means that scalar belongs to
the annihilator. This is the common final step for scalar null-homotopies. -/
theorem scalar_mem_annihilator_of_homologyMap_eq_zero (K : Cpx R) (i : ℤ) (a : R)
    (h : homologyMap (a • 𝟙 K) i = homologyMap (0 : K ⟶ K) i) :
    a ∈ Module.annihilator R (K.homology i) := by
  rw [homologyMap_scalar, homologyMap_zero] at h
  apply Module.mem_annihilator.mpr
  intro z
  have hz := congrArg (fun f : K.homology i ⟶ _ => f.hom z) h
  simpa [ModuleCat.hom_smul] using hz

end ComplexTensor

variable [IsLocalRing R] [IsNoetherianRing R]

theorem finite_homology (K : FiniteComplex R) (i : ℤ) :
    Module.Finite R (K.obj.homology i) := by
  letI : Module.Finite R (K.obj.cycles i) := Module.Finite.of_injective
    (K.obj.iCycles i).hom ((ModuleCat.mono_iff_injective _).mp inferInstance)
  exact Module.Finite.of_surjective (K.obj.homologyπ i).hom
    ((ModuleCat.epi_iff_surjective _).mp inferInstance)

namespace MaximalGenerators

variable (G : MaximalGenerators R)

omit [IsNoetherianRing R] in
/-- The scalar wedge homotopies annihilate the actual Koszul homology. -/
theorem complex_homology_annihilated (i : ℤ) :
    maximalIdeal R ≤ Module.annihilator R (G.complex.obj.homology i) := by
  rw [← G.generates, Ideal.span_le]
  rintro _ ⟨j,rfl⟩
  let v := Pi.basisFun R (Fin G.e) j
  have e := (G.complexHomotopy v).homologyMap_eq i
  rw [G.covector_basis j] at e
  exact scalar_mem_annihilator_of_homologyMap_eq_zero _ i _ e

omit [IsNoetherianRing R] in
/-- All generators of the maximal ideal act trivially on the actual
homology of the tensor totalization, by the tensor of the wedge homotopy. -/
theorem tensor_homology_annihilated (W : FiniteComplex R) (i : ℤ) :
    maximalIdeal R ≤ Module.annihilator R ((tensor G.complex.obj W.obj).homology i) := by
  rw [← G.generates, Ideal.span_le]
  rintro _ ⟨j,rfl⟩
  let v := Pi.basisFun R (Fin G.e) j
  have h := HomologicalComplex.mapBifunctorMapHomotopy₁
    (G.complexHomotopy v) (𝟙 W.obj) (curriedTensor (ModuleCat R)) (.up ℤ)
  have e := h.homologyMap_eq i
  change homologyMap (map (G.covector v • 𝟙 G.complex.obj) (𝟙 W.obj)) i =
    homologyMap (map (0 : G.complex.obj ⟶ G.complex.obj) (𝟙 W.obj)) i at e
  rw [map_smul_id_left, map_zero_left, G.covector_basis j] at e
  exact scalar_mem_annihilator_of_homologyMap_eq_zero _ i _ e

/-- Koszul homology lengths are finite for every finite connective complex.
The module is finite over R and annihilated by the maximal ideal, hence a
finite-dimensional actual residue-field module. -/
theorem tensor_homology_length_ne_top (W : FiniteComplex R) (i : ℤ) :
    Module.length R ((tensor G.complex.obj W.obj).homology i) ≠ ⊤ := by
  let H := (tensor G.complex.obj W.obj).homology i
  letI : Module.Finite R H := finite_homology (finiteTensor G.complex W) i
  have ht : Module.IsTorsionBySet R H (maximalIdeal R) := by
    intro z a
    exact Module.mem_annihilator.mp (G.tensor_homology_annihilated W i a.property) z
  letI : Module (ResidueField R) H := ht.module
  letI : IsScalarTower R (ResidueField R) H := ht.isScalarTower (S := R)
  letI : Module.Finite (ResidueField R) H :=
    Module.Finite.of_surjective ht.semilinearMap Function.surjective_id
  change Module.length R H ≠ ⊤
  rw [Module.length_eq_of_surjective (R := ResidueField R) residue_surjective]
  exact Module.length_ne_top

/-- The base homology length, now known to be finite on its entire domain. -/
def length (W : FiniteComplex R) (i : ℤ) : ℝ :=
  ((Module.length R ((tensor G.complex.obj W.obj).homology (-i))).toNat:ℝ)

theorem length_nonneg (W : FiniteComplex R) (i : ℤ) : 0 ≤ G.length W i := by
  unfold length
  positivity

end MaximalGenerators

end TruthMines.Core.RingTheory.LocalHomological
