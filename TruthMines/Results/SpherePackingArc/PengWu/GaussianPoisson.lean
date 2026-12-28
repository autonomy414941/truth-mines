/-
SPDX-License-Identifier: CC-BY-4.0
Adapted from GaussianPoisson.lean by Qian Peng and Peiwei Wu (2026),
Sphere packing and a strict asymptotic bound for the Hermite constant, v1.2.0.
Source https://doi.org/10.5281/zenodo.25408059
License https://creativecommons.org/licenses/by/4.0/
Module paths, namespace and documentation changed. See NOTICE.md in this directory.
Restricted the Poisson construction to the periodic case. A basis vector witnesses nonzero mass.
-/
module

public import TruthMines.Results.SpherePackingArc.PengWu.CrossingPair
public import Mathlib.Algebra.Module.ZLattice.Summable
public import Mathlib.LinearAlgebra.BilinearForm.DualLattice
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

@[expose] public section

/-!
# Gaussian Poisson summation and the crossing pair of a periodic packing
-/

noncomputable section

open Set Filter MeasureTheory Topology Complex Function
open scoped Real RealInnerProductSpace FourierTransform Matrix

namespace SpherePackingPW

/-! ### Bases and dual lattices -/

/-- Canonical embedding `(Fin n → ℝ) → Euc n`. -/
abbrev toEuc {n : ℕ} (x : Fin n → ℝ) : Euc n := WithLp.toLp 2 x

/-- Canonical integer-grid vector in `Euc n`. -/
def intVec {n : ℕ} (k : Fin n → ℤ) : Euc n := WithLp.toLp 2 (fun i => (k i : ℝ))

/-- The standard real inner product as a symmetric nondegenerate bilinear form on `Euc n`. -/
def innerBilin (n : ℕ) : LinearMap.BilinForm ℝ (Euc n) := innerₗ (Euc n)

lemma innerBilin_nondegenerate (n : ℕ) : (innerBilin n).Nondegenerate :=
  ⟨fun x hx => inner_self_eq_zero.mp (hx x), fun y hy => inner_self_eq_zero.mp (hy y)⟩

lemma dualLattice_eq_dualSubmodule {n : ℕ} (L : Submodule ℤ (Euc n)) :
    dualLattice L = (innerBilin n).dualSubmodule L := by
  ext w
  simp only [dualLattice, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
    Set.mem_ofPred_eq, LinearMap.BilinForm.mem_dualSubmodule, Submodule.mem_one]
  constructor
  · intro hw v hv
    rcases hw v hv with ⟨k, hk⟩
    exact ⟨k, hk.symm⟩
  · intro hw v hv
    rcases hw v hv with ⟨k, hk⟩
    exact ⟨k, hk.symm⟩

/-- Extract a `Fin n`-indexed `ℤ`-basis of any full-rank lattice `L ⊂ Euc n`. -/
def latticeBasis {n : ℕ} {L : Submodule ℤ (Euc n)} (hL : IsFullRankLattice L) :
    Module.Basis (Fin n) ℤ L := by
  haveI : DiscreteTopology L := hL.1
  haveI : IsZLattice ℝ L := hL.2
  haveI : Module.Free ℤ L := ZLattice.module_free ℝ L
  haveI : Module.Finite ℤ L := ZLattice.module_finite ℝ L
  let b0 := Module.Free.chooseBasis ℤ L
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ L) = n := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ L, finrank_euclideanSpace_fin]
  exact b0.reindex (Fintype.equivFinOfCardEq hcard)

/-- The corresponding `ℝ`-basis of `Euc n` formed by a `ℤ`-basis of `L`. -/
def latticeRealBasis {n : ℕ} {L : Submodule ℤ (Euc n)} (hL : IsFullRankLattice L) :
    Module.Basis (Fin n) ℝ (Euc n) :=
  letI : DiscreteTopology L := hL.1
  letI : IsZLattice ℝ L := hL.2
  Module.Basis.ofZLatticeBasis ℝ L (latticeBasis hL)

lemma latticeRealBasis_apply {n : ℕ} {L : Submodule ℤ (Euc n)} (hL : IsFullRankLattice L)
    (i : Fin n) : latticeRealBasis hL i = ((latticeBasis hL i : L) : Euc n) := by
  let : DiscreteTopology L := hL.1
  let : IsZLattice ℝ L := hL.2
  exact Module.Basis.ofZLatticeBasis_apply ℝ L (latticeBasis hL) i

lemma span_latticeRealBasis_eq {n : ℕ} {L : Submodule ℤ (Euc n)} (hL : IsFullRankLattice L) :
    Submodule.span ℤ (Set.range (latticeRealBasis hL)) = L := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [latticeRealBasis_apply]
    exact (latticeBasis hL i).2
  · intro x hx
    let b := latticeBasis hL
    have hx_eq : (⟨x, hx⟩ : L) = ∑ i : Fin n, (b.repr ⟨x, hx⟩ i) • b i :=
      (b.sum_repr ⟨x, hx⟩).symm
    have hx_val : x = ∑ i : Fin n, (b.repr ⟨x, hx⟩ i) • latticeRealBasis hL i := by
      have hsub := congrArg Subtype.val hx_eq
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at hsub
      simpa only [latticeRealBasis_apply] using hsub
    rw [hx_val]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- The dual `ℝ`-basis of `Euc n` with respect to the Euclidean inner product. -/
def dualRealBasis {n : ℕ} {L : Submodule ℤ (Euc n)} (hL : IsFullRankLattice L) :
    Module.Basis (Fin n) ℝ (Euc n) :=
  (innerBilin n).dualBasis (innerBilin_nondegenerate n) (latticeRealBasis hL)

lemma inner_dualRealBasis_latticeRealBasis {n : ℕ} {L : Submodule ℤ (Euc n)}
    (hL : IsFullRankLattice L) (i j : Fin n) :
    ⟪dualRealBasis hL i, latticeRealBasis hL j⟫ = if j = i then 1 else 0 :=
  (innerBilin n).apply_dualBasis_left (innerBilin_nondegenerate n) (latticeRealBasis hL) i j

lemma inner_latticeRealBasis_dualRealBasis {n : ℕ} {L : Submodule ℤ (Euc n)}
    (hL : IsFullRankLattice L) (i j : Fin n) :
    ⟪latticeRealBasis hL i, dualRealBasis hL j⟫ = if i = j then 1 else 0 := by
  rw [real_inner_comm, inner_dualRealBasis_latticeRealBasis]

lemma dualLattice_eq_span_dualRealBasis {n : ℕ} {L : Submodule ℤ (Euc n)}
    (hL : IsFullRankLattice L) :
    dualLattice L = Submodule.span ℤ (Set.range (dualRealBasis hL)) := by
  conv_lhs => rw [dualLattice_eq_dualSubmodule, ← span_latticeRealBasis_eq hL]
  exact LinearMap.BilinForm.dualSubmodule_span_of_basis (innerBilin n) (innerBilin_nondegenerate n)
    (latticeRealBasis hL)

/-- The dual lattice `L*` of a full-rank lattice `L` is full-rank. -/
lemma dualLattice_isFullRank {n : ℕ} {L : Submodule ℤ (Euc n)} (hL : IsFullRankLattice L) :
    IsFullRankLattice (dualLattice L) := by
  rw [dualLattice_eq_span_dualRealBasis hL]
  exact ⟨inferInstance, inferInstance⟩

/-- Standard orthonormal basis of `Euc n` as an `ℝ`-basis. -/
abbrev stdBasis (n : ℕ) : Module.Basis (Fin n) ℝ (Euc n) :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis

lemma stdBasis_repr_apply {n : ℕ} (x : Euc n) (i : Fin n) :
    (stdBasis n).repr x i = x i := by
  simp [stdBasis, EuclideanSpace.basisFun_repr]

lemma volume_real_fundamentalDomain_stdBasis (n : ℕ) :
    volume.real (ZSpan.fundamentalDomain (stdBasis n)) = 1 := by
  have hset : ZSpan.fundamentalDomain (stdBasis n) =
      (@WithLp.ofLp 2 (Fin n → ℝ)) ⁻¹' Set.univ.pi (fun _ : Fin n => Set.Ico (0 : ℝ) 1) := by
    ext x
    simp [ZSpan.mem_fundamentalDomain]
  rw [hset, (PiLp.volume_preserving_ofLp (Fin n)).measureReal_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet]
  rw [Measure.real, MeasureTheory.volume_pi_pi]
  simp [Real.volume_Ico]

lemma covol_pos {n : ℕ} {L : Submodule ℤ (Euc n)} (hL : IsFullRankLattice L) :
    0 < covol L := by
  have : DiscreteTopology L := hL.1
  have : IsZLattice ℝ L := hL.2
  exact ZLattice.covolume_pos L volume

/-- Linear equivalence sending the standard basis `stdBasis n` to `latticeRealBasis hL`. -/
def latticeLinEquiv {n : ℕ} {L : Submodule ℤ (Euc n)} (hL : IsFullRankLattice L) :
    Euc n ≃ₗ[ℝ] Euc n :=
  (stdBasis n).equiv (latticeRealBasis hL) (Equiv.refl (Fin n))

/-- Continuous linear equivalence sending `stdBasis n` to `latticeRealBasis hL`. -/
def latticeCLE {n : ℕ} {L : Submodule ℤ (Euc n)} (hL : IsFullRankLattice L) :
    Euc n ≃L[ℝ] Euc n :=
  (latticeLinEquiv hL).toContinuousLinearEquiv

/-- Linear equivalence sending `stdBasis n` to `dualRealBasis hL`. -/
def dualLinEquiv {n : ℕ} {L : Submodule ℤ (Euc n)} (hL : IsFullRankLattice L) :
    Euc n ≃ₗ[ℝ] Euc n :=
  (stdBasis n).equiv (dualRealBasis hL) (Equiv.refl (Fin n))

/-- Continuous linear equivalence sending `stdBasis n` to `dualRealBasis hL`. -/
def dualCLE {n : ℕ} {L : Submodule ℤ (Euc n)} (hL : IsFullRankLattice L) :
    Euc n ≃L[ℝ] Euc n :=
  (dualLinEquiv hL).toContinuousLinearEquiv

lemma latticeCLE_apply_stdBasis {n : ℕ} {L : Submodule ℤ (Euc n)} (hL : IsFullRankLattice L)
    (i : Fin n) : latticeCLE hL (stdBasis n i) = latticeRealBasis hL i := by
  change ((stdBasis n).equiv (latticeRealBasis hL) (Equiv.refl (Fin n))) (stdBasis n i) = _
  rw [Module.Basis.equiv_apply, Equiv.refl_apply]

lemma dualCLE_apply_stdBasis {n : ℕ} {L : Submodule ℤ (Euc n)} (hL : IsFullRankLattice L)
    (i : Fin n) : dualCLE hL (stdBasis n i) = dualRealBasis hL i := by
  change ((stdBasis n).equiv (dualRealBasis hL) (Equiv.refl (Fin n))) (stdBasis n i) = _
  rw [Module.Basis.equiv_apply, Equiv.refl_apply]

lemma inner_latticeCLE_dualCLE {n : ℕ} {L : Submodule ℤ (Euc n)} (hL : IsFullRankLattice L)
    (x y : Euc n) : ⟪latticeCLE hL x, dualCLE hL y⟫ = ⟪x, y⟫ := by
  have hx : x = ∑ i : Fin n, (x i) • stdBasis n i := by
    have := ((stdBasis n).sum_repr x).symm
    simpa [stdBasis_repr_apply] using this
  have hy : y = ∑ j : Fin n, (y j) • stdBasis n j := by
    have := ((stdBasis n).sum_repr y).symm
    simpa [stdBasis_repr_apply] using this
  conv_lhs => rw [hx, hy]
  simp only [map_sum, map_smul, latticeCLE_apply_stdBasis, dualCLE_apply_stdBasis,
    sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    inner_latticeRealBasis_dualRealBasis, mul_ite, mul_one, mul_zero]
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_comm]

lemma basis_det_eq_linearMap_det {n : ℕ} (b : Module.Basis (Fin n) ℝ (Euc n)) :
    (stdBasis n).det b =
      LinearMap.det (((stdBasis n).equiv b (Equiv.refl (Fin n)) : Euc n ≃ₗ[ℝ] Euc n) :
        Euc n →ₗ[ℝ] Euc n) := by
  rw [(stdBasis n).det_apply, ← LinearMap.det_toMatrix (stdBasis n)]
  congr 1
  ext i j
  simp only [Module.Basis.toMatrix_apply, LinearMap.toMatrix_apply, LinearEquiv.coe_coe,
    Module.Basis.equiv_apply, Equiv.refl_apply]

lemma covol_eq_abs_det_latticeCLE {n : ℕ} {L : Submodule ℤ (Euc n)} (hL : IsFullRankLattice L) :
    covol L = |LinearMap.det ((latticeCLE hL : Euc n ≃L[ℝ] Euc n) : Euc n →ₗ[ℝ] Euc n)| := by
  have : DiscreteTopology L := hL.1
  have : IsZLattice ℝ L := hL.2
  have h1 := ZLattice.covolume_eq_det_mul_measureReal L volume (latticeBasis hL) (stdBasis n)
  rw [volume_real_fundamentalDomain_stdBasis, mul_one] at h1
  unfold covol
  rw [h1]
  congr 1
  have hfn : (((↑) : L → Euc n) ∘ ⇑(latticeBasis hL)) = ⇑(latticeRealBasis hL) := by
    funext i; exact (latticeRealBasis_apply hL i).symm
  rw [hfn, basis_det_eq_linearMap_det (latticeRealBasis hL)]
  rfl

lemma covol_eq_abs_det_span {n : ℕ} (b : Module.Basis (Fin n) ℝ (Euc n)) :
    covol (Submodule.span ℤ (Set.range b)) =
      |LinearMap.det (((stdBasis n).equiv b (Equiv.refl (Fin n)) : Euc n ≃ₗ[ℝ] Euc n) :
        Euc n →ₗ[ℝ] Euc n)| := by
  unfold covol
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ volume (ZSpan.isAddFundamentalDomain b volume),
    ZSpan.measureReal_fundamentalDomain b volume (stdBasis n),
    volume_real_fundamentalDomain_stdBasis, mul_one, basis_det_eq_linearMap_det b]

lemma intVec_eq_sum {n : ℕ} (k : Fin n → ℤ) :
    intVec k = ∑ i : Fin n, (k i : ℝ) • stdBasis n i := by
  have h := ((stdBasis n).sum_repr (intVec k)).symm
  simpa [stdBasis_repr_apply, intVec] using h

/-- Integer-coordinate bijection `(Fin n → ℤ) ≃ L` via `latticeCLE hL`. -/
def latticeIntEquiv {n : ℕ} {L : Submodule ℤ (Euc n)} (hL : IsFullRankLattice L) :
    (Fin n → ℤ) ≃ L where
  toFun k := ⟨latticeCLE hL (intVec k), by
    rw [intVec_eq_sum, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul, latticeCLE_apply_stdBasis, latticeRealBasis_apply, Int.cast_smul_eq_zsmul ℝ]
    exact Submodule.smul_mem _ _ (latticeBasis hL i).2⟩
  invFun v := fun i => (latticeBasis hL).repr v i
  left_inv k := by
    ext i
    have hmem : latticeCLE hL (intVec k) =
        ((∑ j : Fin n, k j • latticeBasis hL j : L) : Euc n) := by
      rw [intVec_eq_sum, map_sum, AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, latticeCLE_apply_stdBasis, latticeRealBasis_apply, SetLike.val_smul,
        Int.cast_smul_eq_zsmul ℝ]
    have hsub : (⟨latticeCLE hL (intVec k), by
        rw [hmem]; exact (∑ j : Fin n, k j • latticeBasis hL j).2⟩ : L) =
        ∑ j : Fin n, k j • latticeBasis hL j := Subtype.ext hmem
    change (latticeBasis hL).repr ⟨latticeCLE hL (intVec k), _⟩ i = k i
    rw [hsub, map_sum]
    simp [Module.Basis.repr_self, Finsupp.single_apply]
  right_inv v := by
    apply Subtype.ext
    change latticeCLE hL (intVec (fun i => (latticeBasis hL).repr v i)) = (v : Euc n)
    rw [intVec_eq_sum, map_sum]
    have hv : (v : Euc n) = ∑ i : Fin n, (((latticeBasis hL).repr v i : ℤ) : ℝ) • latticeRealBasis hL i := by
      have h1 := congrArg Subtype.val ((latticeBasis hL).sum_repr v).symm
      rw [AddSubmonoidClass.coe_finsetSum] at h1
      rw [h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [SetLike.val_smul, latticeRealBasis_apply, Int.cast_smul_eq_zsmul ℝ]
    rw [hv]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, latticeCLE_apply_stdBasis]

lemma lattice_countable {n : ℕ} {L : Submodule ℤ (Euc n)} (hL : IsFullRankLattice L) :
    Countable L := (Equiv.countable_iff (latticeIntEquiv hL)).mp inferInstance

/-- Integer-coordinate bijection `(Fin n → ℤ) ≃ dualLattice L` via `dualCLE hL`. -/
def dualIntEquiv {n : ℕ} {L : Submodule ℤ (Euc n)} (hL : IsFullRankLattice L) :
    (Fin n → ℤ) ≃ dualLattice L where
  toFun m := ⟨dualCLE hL (intVec m), by
    rw [dualLattice_eq_span_dualRealBasis hL, intVec_eq_sum, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul, dualCLE_apply_stdBasis, Int.cast_smul_eq_zsmul ℝ]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩
  invFun w := fun i => (w.2 (latticeRealBasis hL i) (by
    rw [latticeRealBasis_apply]; exact (latticeBasis hL i).2)).choose
  left_inv m := by
    ext i
    have hval : ⟪dualCLE hL (intVec m), latticeRealBasis hL i⟫ = (m i : ℝ) := by
      rw [real_inner_comm, ← latticeCLE_apply_stdBasis hL i, inner_latticeCLE_dualCLE]
      simp [stdBasis, EuclideanSpace.basisFun_apply, PiLp.inner_apply, intVec]
    have hmem_m : dualCLE hL (intVec m) ∈ dualLattice L := by
      rw [dualLattice_eq_span_dualRealBasis hL, intVec_eq_sum, map_sum]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [map_smul, dualCLE_apply_stdBasis, Int.cast_smul_eq_zsmul ℝ]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have hch := (hmem_m (latticeRealBasis hL i)
      (by rw [latticeRealBasis_apply]; exact (latticeBasis hL i).2)).choose_spec
    exact Int.cast_injective (hch.symm.trans hval)
  right_inv w := by
    apply Subtype.ext
    change dualCLE hL (intVec (fun i => (w.2 (latticeRealBasis hL i)
      (by rw [latticeRealBasis_apply]; exact (latticeBasis hL i).2)).choose)) = w.1
    rw [intVec_eq_sum, map_sum]
    conv_rhs => rw [← (dualRealBasis hL).sum_repr w.1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, dualCLE_apply_stdBasis]
    congr 1
    have hrep : (dualRealBasis hL).repr w.1 i = ⟪w.1, latticeRealBasis hL i⟫ :=
      (innerBilin n).dualBasis_repr_apply (innerBilin_nondegenerate n) (latticeRealBasis hL) w.1 i
    rw [hrep]
    exact (w.2 (latticeRealBasis hL i)
      (by rw [latticeRealBasis_apply]; exact (latticeBasis hL i).2)).choose_spec.symm

@[simp]
lemma dualIntEquiv_coe {n : ℕ} {L : Submodule ℤ (Euc n)} (hL : IsFullRankLattice L)
    (m : Fin n → ℤ) : ((dualIntEquiv hL m : dualLattice L) : Euc n) = dualCLE hL (intVec m) := rfl

lemma dualLattice_countable {n : ℕ} {L : Submodule ℤ (Euc n)} (hL : IsFullRankLattice L) :
    Countable (dualLattice L) := (Equiv.countable_iff (dualIntEquiv hL)).mp inferInstance

/-- Lattice scaling `c • L`. -/
def scaleLattice {n : ℕ} (c : ℝ) (L : Submodule ℤ (Euc n)) : Submodule ℤ (Euc n) :=
  L.map ((c • (LinearMap.id : Euc n →ₗ[ℝ] Euc n)).restrictScalars ℤ)

lemma mem_scaleLattice_iff {n : ℕ} {c : ℝ} {L : Submodule ℤ (Euc n)} (hc : c ≠ 0) (v : Euc n) :
    v ∈ scaleLattice c L ↔ c⁻¹ • v ∈ L := by
  simp only [scaleLattice, Submodule.mem_map, LinearMap.coe_restrictScalars, LinearMap.smul_apply,
    LinearMap.id_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rwa [inv_smul_smul₀ hc]
  · intro hx
    exact ⟨c⁻¹ • v, hx, smul_inv_smul₀ hc v⟩

lemma scaleLattice_eq_span {n : ℕ} {c : ℝ} {L : Submodule ℤ (Euc n)} (hL : IsFullRankLattice L)
    (hc : c ≠ 0) :
    scaleLattice c L =
      Submodule.span ℤ (Set.range ((latticeRealBasis hL).unitsSMul (fun _ => Units.mk0 c hc))) := by
  conv_lhs => rw [← span_latticeRealBasis_eq hL]
  simp only [scaleLattice, Submodule.map_span, LinearMap.coe_restrictScalars]
  congr 1
  ext x
  simp [Module.Basis.unitsSMul_apply]

lemma scaleLattice_isFullRank {n : ℕ} {c : ℝ} {L : Submodule ℤ (Euc n)}
    (hL : IsFullRankLattice L) (hc : c ≠ 0) :
    IsFullRankLattice (scaleLattice c L) := by
  rw [scaleLattice_eq_span hL hc]
  exact ⟨inferInstance, inferInstance⟩

lemma covol_scaleLattice {n : ℕ} {c : ℝ} {L : Submodule ℤ (Euc n)}
    (hL : IsFullRankLattice L) (hc : 0 < c) :
    covol (scaleLattice c L) = c ^ n * covol L := by
  rw [scaleLattice_eq_span hL hc.ne', covol_eq_abs_det_span, covol_eq_abs_det_latticeCLE hL]
  let b1 := (latticeRealBasis hL).unitsSMul (fun _ => Units.mk0 c hc.ne')
  have hcomp : (((stdBasis n).equiv b1 (Equiv.refl (Fin n)) : Euc n ≃ₗ[ℝ] Euc n) :
      Euc n →ₗ[ℝ] Euc n) =
      c • ((latticeCLE hL : Euc n ≃L[ℝ] Euc n) : Euc n →ₗ[ℝ] Euc n) := by
    apply (stdBasis n).ext
    intro i
    change ((stdBasis n).equiv b1 (Equiv.refl (Fin n))) (stdBasis n i) =
      c • (latticeCLE hL) (stdBasis n i)
    rw [Module.Basis.equiv_apply, Equiv.refl_apply, latticeCLE_apply_stdBasis]
    simp [b1, Module.Basis.unitsSMul_apply]
  rw [hcomp, LinearMap.det_smul, finrank_euclideanSpace_fin, abs_mul, abs_pow, abs_of_pos hc]

/-- Cubic integer lattice `ℤ^n` inside `Euc n`. -/
def stdLattice (n : ℕ) : Submodule ℤ (Euc n) :=
  Submodule.span ℤ (Set.range (stdBasis n))

lemma stdLattice_isFullRank (n : ℕ) : IsFullRankLattice (stdLattice n) := by
  unfold stdLattice
  exact ⟨inferInstance, inferInstance⟩

lemma stdBasis_coord {n : ℕ} (j i : Fin n) :
    (stdBasis n j) i = if j = i then 1 else 0 := by
  rw [← stdBasis_repr_apply, Module.Basis.repr_self, Finsupp.single_apply]

lemma mem_stdLattice_iff {n : ℕ} (v : Euc n) :
    v ∈ stdLattice n ↔ ∀ i : Fin n, ∃ k : ℤ, v i = (k : ℝ) := by
  constructor
  · intro hv i
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨j, rfl⟩
      rw [stdBasis_coord]
      split_ifs
      · exact ⟨1, by simp⟩
      · exact ⟨0, by simp⟩
    · exact ⟨0, by simp⟩
    · rintro x y _ _ ⟨kx, hkx⟩ ⟨ky, hky⟩
      exact ⟨kx + ky, by simp [hkx, hky]⟩
    · rintro a x _ ⟨kx, hkx⟩
      exact ⟨a * kx, by simp [hkx, zsmul_eq_mul]⟩
  · intro hv
    choose k hk using hv
    have hv_eq : v = ∑ i : Fin n, k i • stdBasis n i := by
      ext i
      rw [WithLp.ofLp_sum, Finset.sum_apply, hk i]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hv_eq]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

lemma covol_stdLattice (n : ℕ) : covol (stdLattice n) = 1 := by
  rw [stdLattice, covol_eq_abs_det_span (stdBasis n)]
  have h1 : (((stdBasis n).equiv (stdBasis n) (Equiv.refl (Fin n)) : Euc n ≃ₗ[ℝ] Euc n) :
      Euc n →ₗ[ℝ] Euc n) = LinearMap.id := by
    apply (stdBasis n).ext; intro i; simp
  rw [h1, LinearMap.det_id, abs_one]

/-- Direct bijection `(Fin n → ℤ) ≃ stdLattice n`. -/
def stdIntEquiv (n : ℕ) : (Fin n → ℤ) ≃ stdLattice n where
  toFun k := ⟨intVec k, (mem_stdLattice_iff _).mpr fun i => ⟨k i, rfl⟩⟩
  invFun v := fun i => ((mem_stdLattice_iff v.1).mp v.2 i).choose
  left_inv k := by
    ext i
    exact Int.cast_injective (((mem_stdLattice_iff (intVec k)).mp
      ((mem_stdLattice_iff _).mpr fun j => ⟨k j, rfl⟩) i).choose_spec.symm)
  right_inv v := by
    apply Subtype.ext
    ext i
    exact (((mem_stdLattice_iff v.1).mp v.2 i).choose_spec).symm

/-! ### 2. Lattice Summability of Polynomial-Decay & Gaussian Functions -/

lemma summable_one_add_norm_rpow_lattice {n : ℕ} {L : Submodule ℤ (Euc n)}
    (hL : IsFullRankLattice L) {η : ℝ} (hη : 0 < η) (a : Euc n) :
    Summable (fun v : L => (1 + ‖(v : Euc n) + a‖) ^ (-(n : ℝ) - η)) := by
  have : DiscreteTopology L := hL.1
  have : IsZLattice ℝ L := hL.2
  have hrank : (Module.finrank ℤ L : ℝ) = (n : ℝ) := by
    rw [ZLattice.rank ℝ L, finrank_euclideanSpace_fin]
  have hr : -(n : ℝ) - η < -(Module.finrank ℤ L : ℝ) := by linarith
  have hbase := ZLattice.summable_norm_sub_rpow L (-(n : ℝ) - η) hr (-a)
  have hsub : ∀ v : L, ‖(v : Euc n) - (-a)‖ = ‖(v : Euc n) + a‖ := fun v => by rw [sub_neg_eq_add]
  refine Summable.of_norm_bounded_eventually hbase ?_
  have hfin : ({v : L | ‖(v : Euc n) + a‖ = 0}).Finite := by
    refine Set.Finite.subset (s := {v : L | (v : Euc n) = -a}) ?_ (fun v hv => by
      simp only [Set.mem_ofPred_eq] at hv ⊢
      exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp hv))
    exact Set.Finite.preimage (Subtype.val_injective.injOn) (Set.finite_singleton (-a))
  have hne_cofin : ∀ᶠ v : L in cofinite, ‖(v : Euc n) + a‖ ≠ 0 := by
    rw [Filter.eventually_cofinite]
    simpa only [not_not] using hfin
  filter_upwards [hne_cofin] with v hv
  have hpos : 0 < ‖(v : Euc n) + a‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), hsub v]
  exact Real.rpow_le_rpow_of_nonpos hpos (by linarith) (by linarith)

lemma summable_one_add_norm_rpow_int {n : ℕ} {η : ℝ} (hη : 0 < η) :
    Summable (fun k : Fin n → ℤ => (1 + ‖intVec k‖) ^ (-(n : ℝ) - η)) := by
  have hsum := summable_one_add_norm_rpow_lattice (stdLattice_isFullRank n) hη 0
  have hcomp := hsum.comp_injective (stdIntEquiv n).injective
  simpa [Function.comp_def, stdIntEquiv] using hcomp

lemma exp_neg_mul_sq_le_rpow {c s : ℝ} (hc : 0 < c) (hs : 0 ≤ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 ≤ r → Real.exp (-c * r ^ 2) ≤ C * (1 + r) ^ (-s) := by
  let K : ℕ := Nat.ceil s
  have hsK : s ≤ (K : ℝ) := Nat.le_ceil s
  let C : ℝ := max ((2 : ℝ) ^ s) ((K.factorial : ℝ) * c ^ (-(K : ℝ)) * (2 : ℝ) ^ s)
  have hC : 0 < C := lt_of_lt_of_le (Real.rpow_pos_of_pos two_pos s) (le_max_left _ _)
  refine ⟨C, hC, fun r hr => ?_⟩
  by_cases hr1 : r ≤ 1
  · have h1 : (2 : ℝ) ^ (-s) ≤ (1 + r) ^ (-s) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
    calc Real.exp (-c * r ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg r])
      _ = (2 : ℝ) ^ s * (2 : ℝ) ^ (-s) := by rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]
      _ ≤ (2 : ℝ) ^ s * (1 + r) ^ (-s) := mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos two_pos s).le
      _ ≤ C * (1 + r) ^ (-s) := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _)
  · push Not at hr1
    have hpow : (c * r ^ 2) ^ K / (K.factorial : ℝ) ≤ Real.exp (c * r ^ 2) :=
      Real.pow_div_factorial_le_exp (c * r ^ 2) (by positivity) K
    have hK_le : r ^ K ≤ (r ^ 2) ^ K := by
      refine pow_le_pow_left₀ hr (by nlinarith) K
    have hexp_ge : c ^ K * r ^ K / (K.factorial : ℝ) ≤ Real.exp (c * r ^ 2) := by
      refine le_trans ?_ hpow
      rw [mul_pow]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hK_le (pow_nonneg hc.le K)) (by positivity)
    have hr_pos : 0 < r := lt_trans zero_lt_one hr1
    have hexp_le : Real.exp (-c * r ^ 2) ≤ (K.factorial : ℝ) * c ^ (-(K : ℝ)) * r ^ (-(K : ℝ)) := by
      rw [neg_mul, Real.exp_neg]
      have hpos_lhs : 0 < c ^ K * r ^ K / (K.factorial : ℝ) := by positivity
      have hinv := inv_anti₀ hpos_lhs hexp_ge
      refine hinv.trans_eq ?_
      rw [Real.rpow_neg hc.le, Real.rpow_neg hr_pos.le, Real.rpow_natCast, Real.rpow_natCast]
      field_simp [hc.ne', hr_pos.ne', (Nat.factorial_pos K).ne']
    have hr_rpow : r ^ (-(K : ℝ)) ≤ r ^ (-s) :=
      Real.rpow_le_rpow_of_exponent_le hr1.le (by linarith)
    have h2r : r ^ (-s) ≤ (2 : ℝ) ^ s * (1 + r) ^ (-s) := by
      have h1r : (1 + r) ^ (-s) ≥ (2 * r) ^ (-s) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
      rw [Real.mul_rpow two_pos.le hr_pos.le] at h1r
      have hmul := mul_le_mul_of_nonneg_left h1r (Real.rpow_pos_of_pos two_pos s).le
      rw [← mul_assoc, ← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero, one_mul] at hmul
      exact hmul
    calc Real.exp (-c * r ^ 2)
        ≤ (K.factorial : ℝ) * c ^ (-(K : ℝ)) * r ^ (-(K : ℝ)) := hexp_le
      _ ≤ (K.factorial : ℝ) * c ^ (-(K : ℝ)) * r ^ (-s) :=
          mul_le_mul_of_nonneg_left hr_rpow (by positivity)
      _ ≤ (K.factorial : ℝ) * c ^ (-(K : ℝ)) * ((2 : ℝ) ^ s * (1 + r) ^ (-s)) :=
          mul_le_mul_of_nonneg_left h2r (by positivity)
      _ = ((K.factorial : ℝ) * c ^ (-(K : ℝ)) * (2 : ℝ) ^ s) * (1 + r) ^ (-s) := by ring
      _ ≤ C * (1 + r) ^ (-s) := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by linarith) _)

lemma summable_exp_neg_mul_norm_sq_lattice {n : ℕ} {L : Submodule ℤ (Euc n)}
    (hL : IsFullRankLattice L) {c : ℝ} (hc : 0 < c) (a : Euc n) :
    Summable (fun v : L => Real.exp (-c * ‖(v : Euc n) + a‖ ^ 2)) := by
  rcases exp_neg_mul_sq_le_rpow hc (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity) with ⟨C, _, hC⟩
  have hbase := (summable_one_add_norm_rpow_lattice hL one_pos a).mul_left C
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun v => ?_) hbase
  simpa [show -(n : ℝ) - 1 = -((n : ℝ) + 1) by ring] using hC ‖(v : Euc n) + a‖ (norm_nonneg _)

/-! ### 3. Linear Change of Variables for Lebesgue Integrals & Fourier Transform -/

lemma measure_map_continuousLinearEquiv {n : ℕ} (e : Euc n ≃L[ℝ] Euc n) :
    Measure.map e volume =
      ENNReal.ofReal |LinearMap.det ((e.symm : Euc n ≃L[ℝ] Euc n) : Euc n →ₗ[ℝ] Euc n)| • volume := by
  ext s hs
  rw [Measure.map_apply e.continuous.measurable hs, Measure.smul_apply, smul_eq_mul,
    Measure.addHaar_preimage_continuousLinearEquiv]

lemma integral_comp_continuousLinearEquiv {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (e : Euc n ≃L[ℝ] Euc n) (g : Euc n → E) :
    ∫ x : Euc n, g (e x) =
      |LinearMap.det ((e : Euc n ≃L[ℝ] Euc n) : Euc n →ₗ[ℝ] Euc n)|⁻¹ • ∫ y : Euc n, g y := by
  have h1 : ∫ y : Euc n, g y ∂(Measure.map e volume) = ∫ x : Euc n, g (e x) :=
    MeasureTheory.integral_map_equiv (μ := (volume : Measure (Euc n)))
      e.toHomeomorph.toMeasurableEquiv g
  rw [← h1, measure_map_continuousLinearEquiv e, integral_smul_measure]
  have hdet : |LinearMap.det ((e.symm : Euc n ≃L[ℝ] Euc n) : Euc n →ₗ[ℝ] Euc n)| =
      |LinearMap.det ((e : Euc n ≃L[ℝ] Euc n) : Euc n →ₗ[ℝ] Euc n)|⁻¹ := by
    rw [← abs_inv]
    congr 1
    exact LinearEquiv.det_coe_symm e.toLinearEquiv
  rw [hdet, ENNReal.toReal_ofReal (inv_nonneg.mpr (abs_nonneg _))]

lemma fourier_comp_latticeCLE {n : ℕ} {L : Submodule ℤ (Euc n)} (hL : IsFullRankLattice L)
    (h : Euc n → ℂ) (y : Euc n) :
    𝓕 (fun x : Euc n => h (latticeCLE hL x)) y =
      (((covol L)⁻¹ : ℝ) : ℂ) * 𝓕 h (dualCLE hL y) := by
  rw [Real.fourier_eq, Real.fourier_eq]
  have hinner : ∀ x : Euc n, 𝐞 (-⟪x, y⟫) • h (latticeCLE hL x) =
      (fun v : Euc n => 𝐞 (-⟪v, dualCLE hL y⟫) • h v) (latticeCLE hL x) := fun x => by
    simp only [inner_latticeCLE_dualCLE]
  simp_rw [hinner]
  rw [integral_comp_continuousLinearEquiv (latticeCLE hL)
      (fun v : Euc n => 𝐞 (-⟪v, dualCLE hL y⟫) • h v),
    ← covol_eq_abs_det_latticeCLE hL, Complex.real_smul]

/-! ### 4. Multidimensional Poisson Summation on `ℤ^n` and Arbitrary Full-Rank Lattices -/

/-- Projection `(Fin n → ℝ) → UnitAddTorus (Fin n)`. -/
def torusProj (n : ℕ) (x : Fin n → ℝ) : UnitAddTorus (Fin n) :=
  fun i => (x i : AddCircle (1 : ℝ))

lemma continuous_torusProj (n : ℕ) : Continuous (torusProj n) :=
  continuous_pi fun i => continuous_quotient_mk'.comp (continuous_apply i)

lemma surjective_torusProj (n : ℕ) : Function.Surjective (torusProj n) := by
  intro t
  refine ⟨fun i => (QuotientAddGroup.mk_surjective (t i)).choose, ?_⟩
  ext i
  exact (QuotientAddGroup.mk_surjective (t i)).choose_spec

lemma isOpenMap_torusProj (n : ℕ) : IsOpenMap (torusProj n) := by
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hxU, rfl⟩
  have hmem : U ∈ 𝓝 x := hU.mem_nhds hxU
  rw [nhds_pi, Filter.mem_pi] at hmem
  rcases hmem with ⟨I, _, t, ht, hsub⟩
  have hopen_i : ∀ i : Fin n, ∃ s ⊆ t i, IsOpen s ∧ x i ∈ s := fun i =>
    mem_nhds_iff.mp (ht i)
  choose s hs_sub hs_open hs_mem using hopen_i
  have hbox_sub : Set.univ.pi s ⊆ U := by
    intro y hy
    exact hsub (fun i _ => hs_sub i (hy i (Set.mem_univ i)))
  have himg_eq : torusProj n '' (Set.univ.pi s) =
      Set.univ.pi (fun i : Fin n => ((↑) : ℝ → AddCircle (1 : ℝ)) '' s i) := by
    ext z
    simp only [Set.mem_image, Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · rintro ⟨y, hy, rfl⟩ i
      exact ⟨y i, hy i, rfl⟩
    · intro hz
      choose y hy_mem hy_eq using hz
      exact ⟨y, hy_mem, funext hy_eq⟩
  refine Filter.mem_of_superset (IsOpen.mem_nhds ?_ ?_) (Set.image_mono hbox_sub)
  · rw [himg_eq]
    exact isOpen_set_pi Set.finite_univ fun i _ => QuotientAddGroup.isOpenMap_coe _ (hs_open i)
  · exact ⟨x, fun i _ => hs_mem i, rfl⟩

lemma isQuotientMap_torusProj (n : ℕ) : Topology.IsQuotientMap (torusProj n) :=
  (isOpenMap_torusProj n).isQuotientMap (continuous_torusProj n) (surjective_torusProj n)

lemma torusProj_eq_iff {n : ℕ} (x y : Fin n → ℝ) :
    torusProj n x = torusProj n y ↔ ∃ k : Fin n → ℤ, y = x + fun i => (k i : ℝ) := by
  constructor
  · intro h
    have hcoord : ∀ i : Fin n, ∃ k : ℤ, y i = x i + (k : ℝ) := by
      intro i
      have hi : (x i : AddCircle (1 : ℝ)) = (y i : AddCircle (1 : ℝ)) := congrFun h i
      rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hi
      rcases hi with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      simp only [zsmul_eq_mul, mul_one] at hk
      linarith
    choose k hk using hcoord
    exact ⟨k, funext hk⟩
  · rintro ⟨k, rfl⟩
    ext i
    simp only [torusProj, Pi.add_apply]
    have hper : ((x i + (k i : ℝ) : ℝ) : AddCircle (1 : ℝ)) = (x i : AddCircle (1 : ℝ)) := by
      rw [QuotientAddGroup.eq]
      rw [show -(x i + (k i : ℝ)) + x i = (-k i : ℤ) • (1 : ℝ) by simp]
      exact AddSubgroup.zsmul_mem_zmultiples _ _
    exact hper.symm

lemma mFourier_torusProj {n : ℕ} (m : Fin n → ℤ) (x : Fin n → ℝ) :
    UnitAddTorus.mFourier m (torusProj n x) =
      Complex.exp (2 * Real.pi * Complex.I * ((∑ i : Fin n, (m i : ℝ) * x i : ℝ) : ℂ)) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, torusProj, fourier_coe_apply,
    Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 1
  push_cast
  ring

lemma mFourier_neg_torusProj {n : ℕ} (m : Fin n → ℤ) (x : Fin n → ℝ) :
    UnitAddTorus.mFourier (-m) (torusProj n x) =
      Complex.exp (((-2 * Real.pi * ⟪toEuc x, intVec m⟫ : ℝ) : ℂ) * Complex.I) := by
  rw [mFourier_torusProj]
  congr 1
  have hinner : ⟪toEuc x, intVec m⟫ = ∑ i : Fin n, (m i : ℝ) * x i := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [intVec]
  rw [hinner]
  simp only [Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]
  push_cast
  ring

/-- **Multidimensional Poisson summation on `ℤ^n`** for continuous functions with polynomial decay
`O((1 + ‖v‖)^(-n - η))` and summable Fourier lattice samples. -/
theorem std_poisson_summation {n : ℕ} {f : Euc n → ℂ} (hc : Continuous f)
    (hdecay : ∃ η : ℝ, 0 < η ∧ ∃ C : ℝ, 0 < C ∧
      ∀ v : Euc n, ‖f v‖ ≤ C * (1 + ‖v‖) ^ (-(n : ℝ) - η))
    (hhat : Summable (fun m : Fin n → ℤ => 𝓕 f (intVec m))) (a : Euc n) :
    ∑' k : Fin n → ℤ, f (a + intVec k) =
      ∑' m : Fin n → ℤ,
        𝓕 f (intVec m) * Complex.exp (2 * Real.pi * Complex.I * (⟪a, intVec m⟫ : ℂ)) := by
  rcases hdecay with ⟨η, hη, C, hC, hbound⟩
  -- Step 1: Locally uniform summability and continuity of periodization `g : (Fin n → ℝ) → ℂ`.
  have hsum_int : Summable (fun k : Fin n → ℤ => (1 + ‖intVec k‖) ^ (-(n : ℝ) - η)) :=
    summable_one_add_norm_rpow_int hη
  have hshift_bound : ∀ (R : ℝ), 0 ≤ R → ∀ (x : Fin n → ℝ), ‖toEuc x‖ ≤ R →
      ∀ (k : Fin n → ℤ),
        ‖f (toEuc (x + fun i => (k i : ℝ)))‖ ≤
          (C * (1 + R) ^ ((n : ℝ) + η)) * (1 + ‖intVec k‖) ^ (-(n : ℝ) - η) := by
    intro R hR x hx k
    have hadd : toEuc (x + fun i => (k i : ℝ)) = toEuc x + intVec k := rfl
    rw [hadd]
    have htri : 1 + ‖intVec k‖ ≤ (1 + R) * (1 + ‖toEuc x + intVec k‖) := by
      have h1 : ‖intVec k‖ ≤ ‖toEuc x + intVec k‖ + ‖toEuc x‖ := by
        have h := norm_le_norm_add_norm_sub' (intVec k) (-toEuc x)
        simp only [sub_neg_eq_add, norm_neg] at h
        rw [add_comm (intVec k), add_comm ‖toEuc x‖] at h
        exact h
      nlinarith [norm_nonneg (toEuc x + intVec k)]
    have hrpow : (1 + ‖toEuc x + intVec k‖) ^ (-(n : ℝ) - η) ≤
        (1 + R) ^ ((n : ℝ) + η) * (1 + ‖intVec k‖) ^ (-(n : ℝ) - η) := by
      have h1 := Real.rpow_le_rpow_of_nonpos (show 0 < 1 + ‖intVec k‖ by positivity)
        htri (show -(n : ℝ) - η ≤ 0 by linarith)
      rw [Real.mul_rpow (by linarith) (by positivity)] at h1
      have hmul := mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos (by linarith : 0 < 1 + R) ((n : ℝ) + η)).le
      rw [← mul_assoc, ← Real.rpow_add (by linarith : 0 < 1 + R),
        show (n : ℝ) + η + (-(n : ℝ) - η) = 0 by ring, Real.rpow_zero, one_mul] at hmul
      exact hmul
    calc ‖f (toEuc x + intVec k)‖
        ≤ C * (1 + ‖toEuc x + intVec k‖) ^ (-(n : ℝ) - η) := hbound _
      _ ≤ C * ((1 + R) ^ ((n : ℝ) + η) * (1 + ‖intVec k‖) ^ (-(n : ℝ) - η)) :=
          mul_le_mul_of_nonneg_left hrpow hC.le
      _ = (C * (1 + R) ^ ((n : ℝ) + η)) * (1 + ‖intVec k‖) ^ (-(n : ℝ) - η) := by ring
  let g : (Fin n → ℝ) → ℂ := fun x => ∑' k : Fin n → ℤ, f (toEuc (x + fun i => (k i : ℝ)))
  have hg_cont : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro x₀
    let R : ℝ := ‖toEuc x₀‖ + 1
    let S : Set (Fin n → ℝ) := {x | ‖toEuc x‖ ≤ R}
    have hS_nhds : S ∈ 𝓝 x₀ := by
      have hcont_norm : Continuous (fun x : Fin n → ℝ => ‖toEuc x‖) :=
        continuous_norm.comp (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ))
      refine Filter.mem_of_superset (IsOpen.mem_nhds (isOpen_lt hcont_norm continuous_const)
        (show ‖toEuc x₀‖ < R by dsimp only [R]; linarith)) (fun y hy => hy.le)
    have hcont_on : ContinuousOn g S := by
      refine continuousOn_tsum (u := fun k => (C * (1 + R) ^ ((n : ℝ) + η)) * (1 + ‖intVec k‖) ^ (-(n : ℝ) - η))
        (fun k => (hc.comp ((PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp (continuous_id.add continuous_const))).continuousOn)
        (hsum_int.mul_left _) (fun k x hx => hshift_bound R (by dsimp only [R]; positivity) x hx k)
    exact hcont_on.continuousAt hS_nhds
  have hg_per : ∀ (x : Fin n → ℝ) (m : Fin n → ℤ), g (x + fun i => (m i : ℝ)) = g x := by
    intro x m
    dsimp only [g]
    have hfun : (fun k : Fin n → ℤ => f (toEuc ((x + fun i => (m i : ℝ)) + fun i => (k i : ℝ)))) =
        (fun k : Fin n → ℤ => f (toEuc (x + fun i => ((m + k) i : ℝ)))) := by
      funext k; congr 2; ext i; simp [add_assoc]
    rw [hfun]
    exact (Equiv.addLeft m).tsum_eq (fun k => f (toEuc (x + fun i => (k i : ℝ))))
  -- Step 2: Descend `g` to `G : C(UnitAddTorus (Fin n), ℂ)`.
  let Gfun : UnitAddTorus (Fin n) → ℂ :=
    fun t => g (surjective_torusProj n t).choose
  have hGfun_comp : ∀ x : Fin n → ℝ, Gfun (torusProj n x) = g x := by
    intro x
    have hspec : torusProj n (surjective_torusProj n (torusProj n x)).choose = torusProj n x :=
      (surjective_torusProj n (torusProj n x)).choose_spec
    rcases (torusProj_eq_iff _ _).mp hspec.symm with ⟨m, hm⟩
    dsimp only [Gfun]
    rw [hm, hg_per]
  have hG_cont : Continuous Gfun :=
    (isQuotientMap_torusProj n).continuous_iff.mpr (by simpa [Function.comp_def, hGfun_comp] using hg_cont)
  let G : C(UnitAddTorus (Fin n), ℂ) := ⟨Gfun, hG_cont⟩
  -- Step 3: Compute `mFourierCoeff G m = 𝓕 f (intVec m)`.
  have hf_int_euc : Integrable f volume := by
    have h1 := (integrable_one_add_norm (E := Euc n) (μ := (volume : Measure (Euc n)))
      (r := (n : ℝ) + η) (by rw [finrank_euclideanSpace_fin]; linarith)).const_mul C
    refine h1.mono' hc.aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    have hexp : -(n : ℝ) - η = -((n : ℝ) + η) := by ring
    simpa [hexp] using hbound v
  have hf_int_pi : Integrable (fun y : Fin n → ℝ => f (toEuc y)) volume :=
    (PiLp.volume_preserving_toLp (Fin n)).integrable_comp_of_integrable hf_int_euc
  have hcoeff : ∀ m : Fin n → ℤ, UnitAddTorus.mFourierCoeff G m = 𝓕 f (intVec m) := by
    intro m
    let Q : Set (Fin n → ℝ) := {x : Fin n → ℝ | ∀ i : Fin n, x i ∈ Set.Ioc (0 : ℝ) 1}
    let Qk : (Fin n → ℤ) → Set (Fin n → ℝ) :=
      fun k => {y : Fin n → ℝ | ∀ i : Fin n, y i ∈ Set.Ioc (k i : ℝ) ((k i : ℝ) + 1)}
    have hQ_meas : MeasurableSet Q := by
      have : Q = Set.univ.pi (fun _ : Fin n => Set.Ioc (0 : ℝ) 1) := by ext x; simp [Q]
      rw [this]; exact MeasurableSet.univ_pi fun _ => measurableSet_Ioc
    have hQk_meas : ∀ k : Fin n → ℤ, MeasurableSet (Qk k) := fun k => by
      have : Qk k = Set.univ.pi (fun i : Fin n => Set.Ioc (k i : ℝ) ((k i : ℝ) + 1)) := by
        ext y; simp [Qk]
      rw [this]; exact MeasurableSet.univ_pi fun _ => measurableSet_Ioc
    have hQk_disj : Pairwise (Disjoint on Qk) := by
      intro k₁ k₂ hne
      change Disjoint (Qk k₁) (Qk k₂)
      rw [Set.disjoint_left]
      intro y hy₁ hy₂
      apply hne; ext i
      have h1 := hy₁ i; have h2 := hy₂ i
      have hlt1 : (k₁ i : ℝ) < (k₂ i : ℝ) + 1 := lt_of_lt_of_le h1.1 h2.2
      have hlt2 : (k₂ i : ℝ) < (k₁ i : ℝ) + 1 := lt_of_lt_of_le h2.1 h1.2
      have hi1 : k₁ i < k₂ i + 1 := by exact_mod_cast hlt1
      have hi2 : k₂ i < k₁ i + 1 := by exact_mod_cast hlt2
      omega
    have hQk_univ : (⋃ k : Fin n → ℤ, Qk k) = Set.univ := by
      ext y
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      refine ⟨fun i => ⌈y i⌉ - 1, fun i => ?_⟩
      simp only [Set.mem_Ioc, Int.cast_sub, Int.cast_one, sub_add_cancel]
      exact ⟨by linarith [Int.ceil_lt_add_one (y i)], Int.le_ceil (y i)⟩
    have hshift_pre : ∀ k : Fin n → ℤ,
        (fun x : Fin n → ℝ => x + fun i => (k i : ℝ)) ⁻¹' Qk k = Q := by
      intro k; ext x
      simp only [Set.mem_preimage, Qk, Q, Set.mem_ofPred_eq, Set.mem_Ioc, Pi.add_apply]
      refine forall_congr' fun i => ⟨fun h => ⟨by linarith, by linarith⟩, fun h => ⟨by linarith, by linarith⟩⟩
    have hshift_meas : ∀ k : Fin n → ℤ, Measurable (fun x : Fin n → ℝ => x + fun i => (k i : ℝ)) :=
      fun k => measurable_id.add_const (fun i => (k i : ℝ))
    have hmap_Q : ∀ k : Fin n → ℤ,
        Measure.map (fun x : Fin n → ℝ => x + fun i => (k i : ℝ)) (volume.restrict Q) =
          volume.restrict (Qk k) := by
      intro k
      let c : Fin n → ℝ := fun i => (k i : ℝ)
      have hmp : MeasurePreserving (fun x : Fin n → ℝ => x + c) volume volume :=
        measurePreserving_add_right volume c
      ext s hs
      rw [Measure.map_apply (hshift_meas k) hs, Measure.restrict_apply (hs.preimage (hshift_meas k)),
        Measure.restrict_apply hs, ← hshift_pre k, ← Set.preimage_inter]
      exact hmp.measure_preimage (hs.inter (hQk_meas k)).nullMeasurableSet
    let e_m : (Fin n → ℝ) → ℂ := fun x => UnitAddTorus.mFourier (-m) (torusProj n x)
    have he_m_norm : ∀ x : Fin n → ℝ, ‖e_m x‖ = 1 := fun x => by
      dsimp only [e_m]
      rw [mFourier_neg_torusProj, Complex.norm_exp]
      simp [mul_re, ofReal_re, ofReal_im, I_re, I_im, Real.exp_zero]
    have he_m_per : ∀ (x : Fin n → ℝ) (k : Fin n → ℤ), e_m (x + fun i => (k i : ℝ)) = e_m x := by
      intro x k
      dsimp only [e_m]
      have hq : torusProj n (x + fun i => (k i : ℝ)) = torusProj n x :=
        ((torusProj_eq_iff x (x + fun i => (k i : ℝ))).mpr ⟨k, rfl⟩).symm
      rw [hq]
    have he_m_cont : Continuous e_m :=
      (UnitAddTorus.mFourier (-m)).continuous.comp (continuous_torusProj n)
    have hterm_int : Integrable (fun y : Fin n → ℝ => e_m y * f (toEuc y)) volume := by
      refine hf_int_pi.norm.mono' (he_m_cont.mul (hc.comp (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)))).aestronglyMeasurable
        (Eventually.of_forall fun y => ?_)
      rw [norm_mul, he_m_norm, one_mul]
    rw [UnitAddTorus.mFourierCoeff_eq_integral G m 0]
    have hQ0 : {x : Fin n → ℝ | ∀ i : Fin n, x i ∈ Set.Ioc ((0 : Fin n → ℝ) i) ((0 : Fin n → ℝ) i + 1)} = Q := by
      ext x; simp [Q]
    rw [hQ0]
    have hrew : (∫ x in Q, UnitAddTorus.mFourier (-m) (fun i => (x i : AddCircle (1 : ℝ))) •
        G (fun i => (x i : AddCircle (1 : ℝ)))) =
        ∫ x in Q, ∑' k : Fin n → ℤ, e_m x * f (toEuc (x + fun i => (k i : ℝ))) := by
      refine setIntegral_congr_fun hQ_meas fun x _ => ?_
      change e_m x * Gfun (torusProj n x) = _
      rw [hGfun_comp x]
      exact (tsum_mul_left).symm
    rw [hrew]
    have htsum_swap : (∫ x in Q, ∑' k : Fin n → ℤ, e_m x * f (toEuc (x + fun i => (k i : ℝ)))) =
        ∑' k : Fin n → ℤ, ∫ x in Q, e_m x * f (toEuc (x + fun i => (k i : ℝ))) := by
      refine MeasureTheory.integral_tsum
        (fun k => (he_m_cont.mul (hc.comp ((PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp
          (continuous_id.add continuous_const)))).aestronglyMeasurable) ?_
      have hterm_lint : ∀ k : Fin n → ℤ,
          (∫⁻ x in Q, ‖e_m x * f (toEuc (x + fun i => (k i : ℝ)))‖ₑ) =
            ∫⁻ y in Qk k, ‖f (toEuc y)‖ₑ := by
        intro k
        have hnorm : ∀ x, ‖e_m x * f (toEuc (x + fun i => (k i : ℝ)))‖ₑ =
            ‖f (toEuc (x + fun i => (k i : ℝ)))‖ₑ := fun x => by
          rw [enorm_mul, show ‖e_m x‖ₑ = 1 by rw [← ofReal_norm, he_m_norm, ENNReal.ofReal_one], one_mul]
        simp_rw [hnorm]
        have hmeas_g : Measurable (fun y : Fin n → ℝ => ‖f (toEuc y)‖ₑ) :=
          continuous_enorm.comp (hc.comp (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ))) |>.measurable
        rw [← hmap_Q k, lintegral_map hmeas_g (hshift_meas k)]
      simp_rw [hterm_lint]
      rw [← lintegral_iUnion hQk_meas hQk_disj, hQk_univ, Measure.restrict_univ]
      exact hf_int_pi.2.ne
    rw [htsum_swap]
    have hterm_eq : ∀ k : Fin n → ℤ,
        (∫ x in Q, e_m x * f (toEuc (x + fun i => (k i : ℝ)))) =
          ∫ y in Qk k, e_m y * f (toEuc y) := by
      intro k
      have h1 : (∫ x in Q, e_m x * f (toEuc (x + fun i => (k i : ℝ)))) =
          ∫ x in Q, (fun y => e_m y * f (toEuc y)) (x + fun i => (k i : ℝ)) := by
        refine setIntegral_congr_fun hQ_meas fun x _ => ?_
        dsimp only []
        rw [he_m_per x k]
      have haesm_g : AEStronglyMeasurable (fun y : Fin n → ℝ => e_m y * f (toEuc y))
          (Measure.map (fun x : Fin n → ℝ => x + fun i => (k i : ℝ)) (volume.restrict Q)) :=
        (he_m_cont.mul (hc.comp (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)))).aestronglyMeasurable
      rw [h1, ← hmap_Q k, integral_map (hshift_meas k).aemeasurable haesm_g]
    simp_rw [hterm_eq]
    rw [← MeasureTheory.integral_iUnion hQk_meas hQk_disj hterm_int.integrableOn, hQk_univ,
      setIntegral_univ]
    -- Transfer back from `Fin n → ℝ` to `Euc n` to match `𝓕 f (intVec m)`:
    rw [Real.fourier_eq']
    have hcomp : ∫ y : Fin n → ℝ,
        Complex.exp (((-2 * Real.pi * ⟪toEuc y, intVec m⟫ : ℝ) : ℂ) * Complex.I) • f (toEuc y) =
        ∫ v : Euc n, Complex.exp (((-2 * Real.pi * ⟪v, intVec m⟫ : ℝ) : ℂ) * Complex.I) • f v :=
      (PiLp.volume_preserving_toLp (Fin n)).integral_comp
        (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding
        (fun v : Euc n => Complex.exp (((-2 * Real.pi * ⟪v, intVec m⟫ : ℝ) : ℂ) * Complex.I) • f v)
    rw [← hcomp]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [e_m, mFourier_neg_torusProj, smul_eq_mul]
  -- Step 4: Evaluate Fourier series at `torusProj n (WithLp.ofLp a)`!
  have hsumG : Summable (UnitAddTorus.mFourierCoeff G) := by
    have hfn : UnitAddTorus.mFourierCoeff G = fun m => 𝓕 f (intVec m) := funext hcoeff
    rwa [hfn]
  have hpt := (UnitAddTorus.hasSum_mFourier_series_apply_of_summable hsumG
    (torusProj n (WithLp.ofLp a))).tsum_eq.symm
  have hlhs : G (torusProj n (WithLp.ofLp a)) = ∑' k : Fin n → ℤ, f (a + intVec k) := by
    change Gfun (torusProj n (WithLp.ofLp a)) = _
    rw [hGfun_comp]
    rfl
  rw [hlhs] at hpt
  rw [hpt]
  refine tsum_congr fun m => ?_
  rw [hcoeff m, smul_eq_mul, mFourier_torusProj]
  have hinner : ⟪a, intVec m⟫ = ∑ i : Fin n, (m i : ℝ) * (WithLp.ofLp a i) := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [intVec]
  rw [hinner]

/-- **General lattice shifted Poisson summation** for any full-rank lattice `L ⊂ Euc n`:
`∑_{v ∈ L} h(a + v) = covol(L)⁻¹ ∑_{w ∈ L*} ĥ(w) e^{2πi ⟪a, w⟫}`. -/
theorem lattice_poisson_summation {n : ℕ} {L : Submodule ℤ (Euc n)} (hL : IsFullRankLattice L)
    {h : Euc n → ℂ} (hc : Continuous h)
    (hdecay : ∃ η : ℝ, 0 < η ∧ ∃ C : ℝ, 0 < C ∧
      ∀ v : Euc n, ‖h v‖ ≤ C * (1 + ‖v‖) ^ (-(n : ℝ) - η))
    (hhat : Summable (fun w : dualLattice L => 𝓕 h (w : Euc n))) (a : Euc n) :
    ∑' v : L, h (a + (v : Euc n)) =
      (((covol L)⁻¹ : ℝ) : ℂ) *
        ∑' w : dualLattice L,
          𝓕 h (w : Euc n) * Complex.exp (2 * Real.pi * Complex.I * (⟪a, (w : Euc n)⟫ : ℂ)) := by
  let e := latticeCLE hL
  let eStar := dualCLE hL
  let f : Euc n → ℂ := fun x => h (e x)
  have hf_cont : Continuous f := hc.comp e.continuous
  have hf_decay : ∃ η : ℝ, 0 < η ∧ ∃ C' : ℝ, 0 < C' ∧
      ∀ x : Euc n, ‖f x‖ ≤ C' * (1 + ‖x‖) ^ (-(n : ℝ) - η) := by
    rcases hdecay with ⟨η, hη, C, hC, hbound⟩
    let M : ℝ := ‖e.symm.toContinuousLinearMap‖
    have hM : 0 ≤ M := norm_nonneg _
    refine ⟨η, hη, C * (1 + M) ^ ((n : ℝ) + η), by positivity, fun x => ?_⟩
    have hx_le : ‖x‖ ≤ M * ‖e x‖ := by
      have := e.symm.toContinuousLinearMap.le_opNorm (e x)
      simpa [M] using this
    have h1x : 1 + ‖x‖ ≤ (1 + M) * (1 + ‖e x‖) := by
      nlinarith [norm_nonneg (e x)]
    have hrpow : (1 + ‖e x‖) ^ (-(n : ℝ) - η) ≤
        (1 + M) ^ ((n : ℝ) + η) * (1 + ‖x‖) ^ (-(n : ℝ) - η) := by
      have h1 := Real.rpow_le_rpow_of_nonpos (show 0 < 1 + ‖x‖ by positivity)
        h1x (show -(n : ℝ) - η ≤ 0 by linarith)
      rw [Real.mul_rpow (by linarith) (by positivity)] at h1
      have hmul := mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos (by linarith : 0 < 1 + M) ((n : ℝ) + η)).le
      rw [← mul_assoc, ← Real.rpow_add (by linarith : 0 < 1 + M),
        show (n : ℝ) + η + (-(n : ℝ) - η) = 0 by ring, Real.rpow_zero, one_mul] at hmul
      exact hmul
    calc ‖h (e x)‖ ≤ C * (1 + ‖e x‖) ^ (-(n : ℝ) - η) := hbound (e x)
      _ ≤ C * ((1 + M) ^ ((n : ℝ) + η) * (1 + ‖x‖) ^ (-(n : ℝ) - η)) :=
          mul_le_mul_of_nonneg_left hrpow hC.le
      _ = (C * (1 + M) ^ ((n : ℝ) + η)) * (1 + ‖x‖) ^ (-(n : ℝ) - η) := by ring
  have hf_hat : Summable (fun m : Fin n → ℤ => 𝓕 f (intVec m)) := by
    have hrew : (fun m : Fin n → ℤ => 𝓕 f (intVec m)) =
        fun m => (((covol L)⁻¹ : ℝ) : ℂ) * 𝓕 h ((dualIntEquiv hL m : dualLattice L) : Euc n) := by
      funext m
      rw [dualIntEquiv_coe]
      exact fourier_comp_latticeCLE hL h (intVec m)
    rw [hrew]
    exact (hhat.comp_injective (dualIntEquiv hL).injective).mul_left _
  have hpois := std_poisson_summation hf_cont hf_decay hf_hat (e.symm a)
  have hlhs : ∑' v : L, h (a + (v : Euc n)) = ∑' k : Fin n → ℤ, f (e.symm a + intVec k) := by
    rw [← (latticeIntEquiv hL).tsum_eq]
    refine tsum_congr fun k => ?_
    simp only [f, map_add, e, ContinuousLinearEquiv.apply_symm_apply]
    rfl
  have hrhs : ∑' m : Fin n → ℤ, 𝓕 f (intVec m) *
        Complex.exp (2 * Real.pi * Complex.I * (⟪e.symm a, intVec m⟫ : ℂ)) =
      (((covol L)⁻¹ : ℝ) : ℂ) *
        ∑' w : dualLattice L,
          𝓕 h (w : Euc n) * Complex.exp (2 * Real.pi * Complex.I * (⟪a, (w : Euc n)⟫ : ℂ)) := by
    rw [← (dualIntEquiv hL).tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun m => ?_
    rw [fourier_comp_latticeCLE hL h (intVec m), mul_assoc, dualIntEquiv_coe]
    have hinner : ⟪e.symm a, intVec m⟫ = ⟪a, eStar (intVec m)⟫ := by
      rw [← inner_latticeCLE_dualCLE hL (e.symm a) (intVec m)]
      simp [e, eStar]
    rw [hinner]
  rw [hlhs, hpois, hrhs]

/-! ### 5. Shifted & Modulated Complex Gaussian Poisson Summation -/

lemma fourier_complex_gaussian {n : ℕ} {z : ℂ} (hz : 0 < z.re) (ξ w : Euc n) :
    𝓕 (fun v : Euc n =>
        Complex.exp (-Real.pi * z * (‖v‖ ^ 2 : ℂ) + 2 * Real.pi * Complex.I * (⟪ξ, v⟫ : ℂ))) w =
      z ^ (-(n : ℂ) / 2) * Complex.exp (-Real.pi * (‖w - ξ‖ ^ 2 : ℂ) / z) := by
  have hbz : 0 < ((Real.pi : ℂ) * z).re := by
    simp [mul_re, Real.pi_pos, hz]
  have h1 := _root_.fourier_gaussian_innerProductSpace' (V := Euc n) (b := (Real.pi : ℂ) * z) hbz ξ w
  have hrew_fn : (fun v : Euc n =>
      Complex.exp (-((Real.pi : ℂ) * z) * (‖v‖ ^ 2 : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (⟪ξ, v⟫ : ℂ))) =
      (fun v : Euc n =>
        Complex.exp (-Real.pi * z * (‖v‖ ^ 2 : ℂ) + 2 * Real.pi * Complex.I * (⟪ξ, v⟫ : ℂ))) := by
    funext v; congr 1; ring
  rw [hrew_fn] at h1
  rw [h1, finrank_euclideanSpace_fin]
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hz0 : z ≠ 0 := by intro h0; rw [h0, zero_re] at hz; exact lt_irrefl 0 hz
  have hpi_div : (Real.pi : ℂ) / ((Real.pi : ℂ) * z) = z⁻¹ := by
    field_simp [hpi0, hz0]
  have hcpow : (z⁻¹) ^ ((n : ℂ) / 2) = z ^ (-(n : ℂ) / 2) := by
    rw [Complex.inv_cpow_eq_ite]
    have harg : z.arg ≠ Real.pi := by
      have := Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hz)
      linarith [Real.pi_pos]
    simp only [harg, ↓reduceIte, ← Complex.cpow_neg]
    congr 1; ring
  rw [hpi_div, hcpow]
  congr 2
  rw [norm_sub_rev]
  field_simp [hpi0, hz0]

lemma re_ofReal_sq (x : ℝ) : ((x : ℂ) ^ 2).re = x ^ 2 := by
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

lemma im_ofReal_sq (x : ℝ) : ((x : ℂ) ^ 2).im = 0 := by
  rw [← Complex.ofReal_pow, Complex.ofReal_im]

/-- **Shifted & modulated complex Gaussian Poisson summation** on any full-rank lattice `L`:
`∑_{v ∈ L} exp(-π z ‖a + v‖² + 2πi ⟪ξ, a + v⟫)
  = covol(L)⁻¹ z^(-n/2) ∑_{w ∈ L*} exp(2πi ⟪a, w⟫ - π ‖w - ξ‖² / z)`. -/
theorem lattice_gaussian_poisson {n : ℕ} {L : Submodule ℤ (Euc n)} (hL : IsFullRankLattice L)
    {z : ℂ} (hz : 0 < z.re) (a ξ : Euc n) :
    ∑' v : L, Complex.exp (-Real.pi * z * (‖a + (v : Euc n)‖ ^ 2 : ℂ) +
        2 * Real.pi * Complex.I * (⟪ξ, a + (v : Euc n)⟫ : ℂ)) =
      (((covol L)⁻¹ : ℝ) : ℂ) * z ^ (-(n : ℂ) / 2) *
        ∑' w : dualLattice L,
          Complex.exp (2 * Real.pi * Complex.I * (⟪a, (w : Euc n)⟫ : ℂ) -
            Real.pi * (‖(w : Euc n) - ξ‖ ^ 2 : ℂ) / z) := by
  let h : Euc n → ℂ := fun v =>
    Complex.exp (-Real.pi * z * (‖v‖ ^ 2 : ℂ) + 2 * Real.pi * Complex.I * (⟪ξ, v⟫ : ℂ))
  have hc : Continuous h := by
    refine Complex.continuous_exp.comp ?_
    exact (continuous_const.mul ((Complex.continuous_ofReal.comp continuous_norm).pow 2)).add
      (continuous_const.mul (Complex.continuous_ofReal.comp ((continuous_const (y := ξ)).inner continuous_id)))
  have hdecay : ∃ η : ℝ, 0 < η ∧ ∃ C : ℝ, 0 < C ∧
      ∀ v : Euc n, ‖h v‖ ≤ C * (1 + ‖v‖) ^ (-(n : ℝ) - η) := by
    rcases exp_neg_mul_sq_le_rpow (mul_pos Real.pi_pos hz)
      (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity) with ⟨C, hC, hbound⟩
    refine ⟨1, one_pos, C, hC, fun v => ?_⟩
    dsimp only [h]
    rw [Complex.norm_exp]
    have hre : (-Real.pi * z * (‖v‖ ^ 2 : ℂ) + 2 * Real.pi * Complex.I * (⟪ξ, v⟫ : ℂ)).re =
        -(Real.pi * z.re) * ‖v‖ ^ 2 := by
      simp [add_re, mul_re, re_ofReal_sq, im_ofReal_sq, ofReal_re, ofReal_im, I_re, I_im]
    rw [hre]
    simpa [show -(n : ℝ) - 1 = -((n : ℝ) + 1) by ring] using hbound ‖v‖ (norm_nonneg _)
  have hinv_re : 0 < (z⁻¹).re := by
    rw [Complex.inv_re]
    exact div_pos hz (Complex.normSq_pos.mpr fun h0 => by rw [h0, zero_re] at hz; exact lt_irrefl 0 hz)
  have hhat : Summable (fun w : dualLattice L => 𝓕 h (w : Euc n)) := by
    have hrew : (fun w : dualLattice L => 𝓕 h (w : Euc n)) = fun w : dualLattice L =>
        z ^ (-(n : ℂ) / 2) * Complex.exp (-Real.pi * (‖(w : Euc n) - ξ‖ ^ 2 : ℂ) / z) := by
      funext w; exact fourier_complex_gaussian hz ξ (w : Euc n)
    rw [hrew]
    refine Summable.mul_left _ ?_
    have hbase := summable_exp_neg_mul_norm_sq_lattice (dualLattice_isFullRank hL)
      (mul_pos Real.pi_pos hinv_re) (-ξ)
    refine Summable.of_norm_bounded hbase fun w => ?_
    rw [Complex.norm_exp]
    have hre : (-Real.pi * (‖(w : Euc n) - ξ‖ ^ 2 : ℂ) / z).re =
        -(Real.pi * (z⁻¹).re) * ‖(w : Euc n) + (-ξ)‖ ^ 2 := by
      rw [div_eq_mul_inv, show (w : Euc n) + -ξ = (w : Euc n) - ξ by abel]
      simp [mul_re, re_ofReal_sq, im_ofReal_sq, ofReal_re, ofReal_im]; ring
    rw [hre]
  have hpois := lattice_poisson_summation hL hc hdecay hhat a
  rw [hpois, mul_assoc (((covol L)⁻¹ : ℝ) : ℂ)]
  congr 1
  rw [← tsum_mul_left]
  refine tsum_congr fun w => ?_
  rw [fourier_complex_gaussian hz ξ (w : Euc n), mul_assoc, ← Complex.exp_add]
  congr 2; ring

lemma ofReal_cpow_neg_div_two {t : ℝ} (ht : 0 < t) (n : ℕ) :
    (t : ℂ) ^ (-(n : ℂ) / 2) = ((t ^ (-((n : ℝ) / 2)) : ℝ) : ℂ) := by
  have hexp : -(n : ℂ) / 2 = ((-((n : ℝ) / 2) : ℝ) : ℂ) := by push_cast; ring
  rw [hexp, Complex.ofReal_cpow ht.le]

lemma tsum_eq_sum_add_tsum_compl_real {α : Type*} {f : α → ℝ} (hf : Summable f) (s : Finset α) :
    ∑' x : α, f x = (∑ x ∈ s, f x) + ∑' x : {x : α // x ∉ (s : Set α)}, f x := by
  have h1 := (hf.subtype (s : Set α)).tsum_add_tsum_compl (hf.subtype (s : Set α)ᶜ)
  have h2 : (∑' x : (s : Set α), f x) = ∑ x ∈ s, f x := by
    rw [tsum_fintype]
    exact Finset.sum_coe_sort s f
  rw [← h1]
  change (∑' x : (s : Set α), f x) + ∑' x : {x : α // x ∉ (s : Set α)}, f x = _
  rw [h2]

/-- Elementary exponential-sum modulus identity:
`∑_{x ∈ S} ∑_{y ∈ S} exp(2πi ⟪x - y, w⟫) = (‖∑_{c ∈ S} exp(2πi ⟪w, c⟫)‖² : ℂ)`. -/
lemma sum_exp_inner_sub_eq_norm_sq {n : ℕ} (S : Finset (Euc n)) (w : Euc n) :
    ∑ x ∈ S, ∑ y ∈ S, Complex.exp (2 * Real.pi * Complex.I * (⟪x - y, w⟫ : ℂ)) =
      ((‖∑ c ∈ S, Complex.exp (2 * Real.pi * Complex.I * (⟪w, c⟫ : ℂ))‖ ^ 2 : ℝ) : ℂ) := by
  have hprod : ∑ x ∈ S, ∑ y ∈ S, Complex.exp (2 * Real.pi * Complex.I * (⟪x - y, w⟫ : ℂ)) =
      (∑ x ∈ S, Complex.exp (2 * Real.pi * Complex.I * (⟪w, x⟫ : ℂ))) *
        starRingEnd ℂ (∑ y ∈ S, Complex.exp (2 * Real.pi * Complex.I * (⟪w, y⟫ : ℂ))) := by
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    rw [inner_sub_left, real_inner_comm x w, real_inner_comm y w]
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_sub]
    ring
  rw [hprod, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- **Section 1 (Periodic point-set crossing pair, eqs. (3)–(4))**: Given a full-rank lattice `L`
and a nonempty finite set `S` of translates with minimum periodic distance at least `r > 0`,
constructs `CrossingPair (n / 2) (π r² / (n / 2))` with `ν({0}) = #S / covol(L)`. -/
def periodicCrossingPair {n : ℕ} (hn : 1 ≤ n) {L : Submodule ℤ (Euc n)}
    (hL : IsFullRankLattice L) {S : Finset (Euc n)} (hS : S.Nonempty)
    {r : ℝ} (hr : 0 < r)
    (hsep : ∀ v ∈ L, ∀ x ∈ S, ∀ y ∈ S, (v ≠ 0 ∨ x ≠ y) → r ≤ ‖(v : Euc n) + x - y‖) :
    CrossingPair ((n : ℝ) / 2) (Real.pi * r ^ 2 / ((n : ℝ) / 2)) where
  μ := Measure.sum (fun p : {p : L × S × S // (p.1 : Euc n) ≠ 0 ∨ p.2.1 ≠ p.2.2} =>
    ENNReal.ofReal (1 / (S.card : ℝ)) •
      Measure.dirac (Real.pi * ‖(p.1.1 : Euc n) + p.1.2.1 - p.1.2.2‖ ^ 2 / ((n : ℝ) / 2)))
  ν := Measure.sum (fun w : dualLattice L =>
    ENNReal.ofReal ((‖∑ c ∈ S, Complex.exp (2 * Real.pi * Complex.I * (⟪(w : Euc n), c⟫ : ℂ))‖ ^ 2) /
      ((S.card : ℝ) * covol L)) •
      Measure.dirac (Real.pi * ‖(w : Euc n)‖ ^ 2 / ((n : ℝ) / 2)))
  hm := by positivity
  hq := by
    have hm : (0 : ℝ) < (n : ℝ) / 2 := by positivity
    positivity
  hμ_ne := by
    intro h0
    let v := latticeRealBasis hL ⟨0, hn⟩
    have hvL : v ∈ L := by
      rw [← span_latticeRealBasis_eq hL]
      exact Submodule.subset_span ⟨⟨0, hn⟩, rfl⟩
    have hv0 : v ≠ 0 := (latticeRealBasis hL).ne_zero _
    rcases hS with ⟨c₀, hc₀⟩
    have hN : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨c₀, hc₀⟩)
    have hval := congrArg (fun M : Measure ℝ => M Set.univ) h0
    simp only [Measure.sum_apply _ MeasurableSet.univ, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one,
      Measure.coe_zero, Pi.zero_apply] at hval
    let p₀ : {p : L × S × S // (p.1 : Euc n) ≠ 0 ∨ p.2.1 ≠ p.2.2} :=
      ⟨(⟨v, hvL⟩, ⟨c₀, hc₀⟩, ⟨c₀, hc₀⟩), Or.inl hv0⟩
    have hpos : (0 : ENNReal) < ∑' _ : {p : L × S × S // (p.1 : Euc n) ≠ 0 ∨ p.2.1 ≠ p.2.2},
        ENNReal.ofReal (1 / (S.card : ℝ)) :=
      lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity))
        (ENNReal.le_tsum (f := fun _ : {p : L × S × S // (p.1 : Euc n) ≠ 0 ∨ p.2.1 ≠ p.2.2} =>
          ENNReal.ofReal (1 / (S.card : ℝ))) p₀)
    exact hpos.ne' hval
  hμ_supp := by
    rw [Measure.sum_apply _ measurableSet_Iio]
    refine ENNReal.tsum_eq_zero.mpr fun p => ?_
    simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Iio]
    rw [Set.indicator_of_notMem, mul_zero]
    simp only [Set.mem_Iio, not_lt]
    have hdisj : (p.1.1 : Euc n) ≠ 0 ∨ (p.1.2.1 : Euc n) ≠ (p.1.2.2 : Euc n) := by
      rcases p.2 with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (fun heq => h2 (Subtype.ext heq))
    have hle := hsep p.1.1.1 p.1.1.2 p.1.2.1.1 p.1.2.1.2 p.1.2.2.1 p.1.2.2.2 hdisj
    have hsq : r ^ 2 ≤ ‖(p.1.1 : Euc n) + p.1.2.1 - p.1.2.2‖ ^ 2 := pow_le_pow_left₀ hr.le hle 2
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq Real.pi_pos.le) (by positivity)
  hν_supp := by
    rw [Measure.sum_apply _ measurableSet_Iio]
    refine ENNReal.tsum_eq_zero.mpr fun w => ?_
    simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Iio]
    rw [Set.indicator_of_notMem, mul_zero]
    simp only [Set.mem_Iio, not_lt]
    positivity
  hμ_int := by
    intro t ht
    have : Countable L := lattice_countable hL
    have hN : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
    have hm : (0 : ℝ) < (n : ℝ) / 2 := by positivity
    refine MeasureTheory.integrable_sum_measure
      (fun _ => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne) ?_
    have hprod : Summable (fun p : L × S × S =>
        (1 / (S.card : ℝ)) * Real.exp (-(Real.pi * t) * ‖(p.1 : Euc n) + ((p.2.1 : Euc n) - (p.2.2 : Euc n))‖ ^ 2)) := by
      refine Summable.mul_left _ ?_
      rw [summable_prod_of_nonneg (fun _ => (Real.exp_pos _).le)]
      refine ⟨fun _ => Summable.of_finite, ?_⟩
      -- Sum over finite `S × S` first, then `L`!
      have hswap : (fun v : L => ∑' q : S × S,
          Real.exp (-(Real.pi * t) * ‖(v : Euc n) + ((q.1 : Euc n) - (q.2 : Euc n))‖ ^ 2)) =
          fun v : L => ∑ q : S × S, Real.exp (-(Real.pi * t) * ‖(v : Euc n) + ((q.1 : Euc n) - (q.2 : Euc n))‖ ^ 2) := by
        funext v; exact tsum_fintype _
      rw [hswap]
      exact summable_sum fun q _ =>
        summable_exp_neg_mul_norm_sq_lattice hL (mul_pos Real.pi_pos ht) ((q.1 : Euc n) - (q.2 : Euc n))
    have hsub := hprod.subtype (fun p : L × S × S => (p.1 : Euc n) ≠ 0 ∨ p.2.1 ≠ p.2.2)
    have hrew : (fun p : {p : L × S × S // (p.1 : Euc n) ≠ 0 ∨ p.2.1 ≠ p.2.2} =>
        ∫ x : ℝ, ‖Real.exp (-((n : ℝ) / 2 * t * x))‖
          ∂(ENNReal.ofReal (1 / (S.card : ℝ)) •
            Measure.dirac (Real.pi * ‖(p.1.1 : Euc n) + p.1.2.1 - p.1.2.2‖ ^ 2 / ((n : ℝ) / 2)))) =
        fun p => (1 / (S.card : ℝ)) *
          Real.exp (-(Real.pi * t) * ‖(p.1.1 : Euc n) + ((p.1.2.1 : Euc n) - (p.1.2.2 : Euc n))‖ ^ 2) := by
      funext p
      rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      congr 2
      rw [add_sub_assoc]
      field_simp [hm.ne']
    rw [hrew]; exact hsub
  hν_int := by
    intro t ht
    have : Countable (dualLattice L) := dualLattice_countable hL
    have hN : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
    have hd : 0 < covol L := covol_pos hL
    have hm : (0 : ℝ) < (n : ℝ) / 2 := by positivity
    refine MeasureTheory.integrable_sum_measure
      (fun _ => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne) ?_
    have hbase := (summable_exp_neg_mul_norm_sq_lattice (dualLattice_isFullRank hL)
      (mul_pos Real.pi_pos ht) 0).mul_left ((S.card : ℝ) / covol L)
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun w => ?_) hbase
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    have htr : ‖∑ c ∈ S, Complex.exp (2 * Real.pi * Complex.I * (⟪(w : Euc n), c⟫ : ℂ))‖ ≤ (S.card : ℝ) := by
      calc ‖∑ c ∈ S, Complex.exp (2 * Real.pi * Complex.I * (⟪(w : Euc n), c⟫ : ℂ))‖
          ≤ ∑ c ∈ S, ‖Complex.exp (2 * Real.pi * Complex.I * (⟪(w : Euc n), c⟫ : ℂ))‖ := norm_sum_le _ _
        _ = ∑ _ ∈ S, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Complex.norm_exp]
            have : (2 * Real.pi * Complex.I * (⟪(w : Euc n), c⟫ : ℂ)).re = 0 := by
              simp [mul_re, ofReal_re, ofReal_im, I_re, I_im]
            rw [this, Real.exp_zero]
        _ = (S.card : ℝ) := by simp
    have hsq : ‖∑ c ∈ S, Complex.exp (2 * Real.pi * Complex.I * (⟪(w : Euc n), c⟫ : ℂ))‖ ^ 2 /
        ((S.card : ℝ) * covol L) ≤ (S.card : ℝ) / covol L := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) htr 2
      rw [div_le_div_iff₀ (mul_pos hN hd) hd]
      nlinarith [hd]
    have hexp : Real.exp (-((n : ℝ) / 2 * t * (Real.pi * ‖(w : Euc n)‖ ^ 2 / ((n : ℝ) / 2)))) =
        Real.exp (-(Real.pi * t) * ‖(w : Euc n) + 0‖ ^ 2) := by
      congr 1; simp; field_simp [hm.ne']
    rw [hexp]
    exact mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
  hcross := by
    intro t ht
    have : Countable L := lattice_countable hL
    have : Countable (dualLattice L) := dualLattice_countable hL
    have hN : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
    have hd : 0 < covol L := covol_pos hL
    have hm : (0 : ℝ) < (n : ℝ) / 2 := by positivity
    -- First compute `laplaceReal m ν t` as a sum over `dualLattice L`:
    have hν_int_t : Integrable (fun x : ℝ => Real.exp (-((n : ℝ) / 2 * t * x)))
        (Measure.sum (fun w : dualLattice L =>
          ENNReal.ofReal ((‖∑ c ∈ S, Complex.exp (2 * Real.pi * Complex.I * (⟪(w : Euc n), c⟫ : ℂ))‖ ^ 2) /
            ((S.card : ℝ) * covol L)) •
            Measure.dirac (Real.pi * ‖(w : Euc n)‖ ^ 2 / ((n : ℝ) / 2)))) := by
      refine MeasureTheory.integrable_sum_measure
        (fun _ => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne) ?_
      have hbase := (summable_exp_neg_mul_norm_sq_lattice (dualLattice_isFullRank hL)
        (mul_pos Real.pi_pos ht) 0).mul_left ((S.card : ℝ) / covol L)
      refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun w => ?_) hbase
      rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      have htr : ‖∑ c ∈ S, Complex.exp (2 * Real.pi * Complex.I * (⟪(w : Euc n), c⟫ : ℂ))‖ ≤ (S.card : ℝ) := by
        calc _ ≤ ∑ c ∈ S, ‖Complex.exp (2 * Real.pi * Complex.I * (⟪(w : Euc n), c⟫ : ℂ))‖ := norm_sum_le _ _
          _ = (S.card : ℝ) := by
              have h1 : ∀ c ∈ S, ‖Complex.exp (2 * Real.pi * Complex.I * (⟪(w : Euc n), c⟫ : ℂ))‖ = 1 := fun c _ => by
                rw [Complex.norm_exp]; simp [mul_re, ofReal_re, ofReal_im, I_re, I_im]
              rw [Finset.sum_congr rfl h1]; simp
      have hsq : ‖∑ c ∈ S, Complex.exp (2 * Real.pi * Complex.I * (⟪(w : Euc n), c⟫ : ℂ))‖ ^ 2 /
          ((S.card : ℝ) * covol L) ≤ (S.card : ℝ) / covol L := by
        rw [div_le_div_iff₀ (mul_pos hN hd) hd]
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) htr 2, hd]
      have hexp : Real.exp (-((n : ℝ) / 2 * t * (Real.pi * ‖(w : Euc n)‖ ^ 2 / ((n : ℝ) / 2)))) =
          Real.exp (-(Real.pi * t) * ‖(w : Euc n) + 0‖ ^ 2) := by
        congr 1; simp; field_simp [hm.ne']
      rw [hexp]; exact mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
    have hμ_int_inv : Integrable (fun x : ℝ => Real.exp (-((n : ℝ) / 2 * (1 / t) * x)))
        (Measure.sum (fun p : {p : L × S × S // (p.1 : Euc n) ≠ 0 ∨ p.2.1 ≠ p.2.2} =>
          ENNReal.ofReal (1 / (S.card : ℝ)) •
            Measure.dirac (Real.pi * ‖(p.1.1 : Euc n) + p.1.2.1 - p.1.2.2‖ ^ 2 / ((n : ℝ) / 2)))) := by
      refine MeasureTheory.integrable_sum_measure
        (fun _ => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne) ?_
      have hprod : Summable (fun p : L × S × S =>
          (1 / (S.card : ℝ)) * Real.exp (-(Real.pi * (1 / t)) * ‖(p.1 : Euc n) + ((p.2.1 : Euc n) - (p.2.2 : Euc n))‖ ^ 2)) := by
        refine Summable.mul_left _ ?_
        rw [summable_prod_of_nonneg (fun _ => (Real.exp_pos _).le)]
        refine ⟨fun _ => Summable.of_finite, ?_⟩
        have hswap : (fun v : L => ∑' q : S × S,
            Real.exp (-(Real.pi * (1 / t)) * ‖(v : Euc n) + ((q.1 : Euc n) - (q.2 : Euc n))‖ ^ 2)) =
            fun v : L => ∑ q : S × S, Real.exp (-(Real.pi * (1 / t)) * ‖(v : Euc n) + ((q.1 : Euc n) - (q.2 : Euc n))‖ ^ 2) := by
          funext v; exact tsum_fintype _
        rw [hswap]
        exact summable_sum fun q _ =>
          summable_exp_neg_mul_norm_sq_lattice hL (mul_pos Real.pi_pos (one_div_pos.mpr ht))
            ((q.1 : Euc n) - (q.2 : Euc n))
      have hsub := hprod.subtype (fun p : L × S × S => (p.1 : Euc n) ≠ 0 ∨ p.2.1 ≠ p.2.2)
      have hrew : (fun p : {p : L × S × S // (p.1 : Euc n) ≠ 0 ∨ p.2.1 ≠ p.2.2} =>
          ∫ x : ℝ, ‖Real.exp (-((n : ℝ) / 2 * (1 / t) * x))‖
            ∂(ENNReal.ofReal (1 / (S.card : ℝ)) •
              Measure.dirac (Real.pi * ‖(p.1.1 : Euc n) + p.1.2.1 - p.1.2.2‖ ^ 2 / ((n : ℝ) / 2)))) =
          fun p => (1 / (S.card : ℝ)) *
            Real.exp (-(Real.pi * (1 / t)) * ‖(p.1.1 : Euc n) + ((p.1.2.1 : Euc n) - (p.1.2.2 : Euc n))‖ ^ 2) := by
        funext p
        rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
          Real.norm_of_nonneg (Real.exp_pos _).le]
        congr 2; rw [add_sub_assoc]; field_simp [hm.ne']
      rw [hrew]; exact hsub
    -- Sum `lattice_gaussian_poisson` over `x ∈ S, y ∈ S` at `z = 1 / t`, `a = x - y`, `ξ = 0`!
    have hpois_xy : ∀ x y : Euc n,
        ∑' v : L, Complex.exp (-Real.pi * ((1 / t : ℝ) : ℂ) * (‖(x - y) + (v : Euc n)‖ ^ 2 : ℂ)) =
          (((covol L)⁻¹ : ℝ) : ℂ) * (((1 / t : ℝ) : ℂ) ^ (-(n : ℂ) / 2)) *
            ∑' w : dualLattice L,
              Complex.exp (2 * Real.pi * Complex.I * (⟪x - y, (w : Euc n)⟫ : ℂ) -
                Real.pi * (‖(w : Euc n)‖ ^ 2 : ℂ) / ((1 / t : ℝ) : ℂ)) := by
      intro x y
      simpa using lattice_gaussian_poisson hL (z := ((1 / t : ℝ) : ℂ))
        (by simpa using one_div_pos.mpr ht) (x - y) 0
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    have hdiv_t : ∀ c : ℂ, c / ((1 / t : ℝ) : ℂ) = c * (t : ℂ) := fun c => by
      rw [Complex.ofReal_div, Complex.ofReal_one]
      field_simp [htC]
    have hsum_w : ∀ x y : Euc n, Summable (fun w : dualLattice L =>
        Complex.exp (2 * Real.pi * Complex.I * (⟪x - y, (w : Euc n)⟫ : ℂ) -
          Real.pi * (‖(w : Euc n)‖ ^ 2 : ℂ) / ((1 / t : ℝ) : ℂ))) := by
      intro x y
      refine Summable.of_norm_bounded (summable_exp_neg_mul_norm_sq_lattice (dualLattice_isFullRank hL)
        (mul_pos Real.pi_pos ht) 0) fun w => ?_
      rw [Complex.norm_exp]
      have hre : (2 * Real.pi * Complex.I * (⟪x - y, (w : Euc n)⟫ : ℂ) -
          Real.pi * (‖(w : Euc n)‖ ^ 2 : ℂ) / ((1 / t : ℝ) : ℂ)).re =
          -(Real.pi * t) * ‖(w : Euc n) + 0‖ ^ 2 := by
        rw [hdiv_t]
        simp [sub_re, mul_re, re_ofReal_sq, im_ofReal_sq, ofReal_re, ofReal_im, I_re, I_im]; ring
      rw [hre]
    have hsum_C : ∑ x ∈ S, ∑ y ∈ S,
          (∑' v : L, Complex.exp (-Real.pi * ((1 / t : ℝ) : ℂ) * (‖(x - y) + (v : Euc n)‖ ^ 2 : ℂ))) =
        (((covol L)⁻¹ : ℝ) : ℂ) * (((1 / t : ℝ) : ℂ) ^ (-(n : ℂ) / 2)) *
          ∑' w : dualLattice L,
            ((‖∑ c ∈ S, Complex.exp (2 * Real.pi * Complex.I * (⟪(w : Euc n), c⟫ : ℂ))‖ ^ 2 : ℝ) : ℂ) *
              Complex.exp (-Real.pi * (t : ℂ) * (‖(w : Euc n)‖ ^ 2 : ℂ)) := by
      simp_rw [hpois_xy, ← Finset.mul_sum]
      congr 1
      have h1 : ∀ x ∈ S, ∑ y ∈ S, (∑' w : dualLattice L,
          Complex.exp (2 * Real.pi * Complex.I * (⟪x - y, (w : Euc n)⟫ : ℂ) -
            Real.pi * (‖(w : Euc n)‖ ^ 2 : ℂ) / ((1 / t : ℝ) : ℂ))) =
          ∑' w : dualLattice L, ∑ y ∈ S,
            Complex.exp (2 * Real.pi * Complex.I * (⟪x - y, (w : Euc n)⟫ : ℂ) -
              Real.pi * (‖(w : Euc n)‖ ^ 2 : ℂ) / ((1 / t : ℝ) : ℂ)) := fun x _ =>
        (Summable.tsum_finsetSum (fun y _ => hsum_w x y)).symm
      rw [Finset.sum_congr rfl h1, ← Summable.tsum_finsetSum (fun x _ => summable_sum fun y _ => hsum_w x y)]
      refine tsum_congr fun w => ?_
      have hfac : ∀ x y : Euc n,
          Complex.exp (2 * Real.pi * Complex.I * (⟪x - y, (w : Euc n)⟫ : ℂ) -
            Real.pi * (‖(w : Euc n)‖ ^ 2 : ℂ) / ((1 / t : ℝ) : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * (⟪x - y, (w : Euc n)⟫ : ℂ)) *
            Complex.exp (-Real.pi * (t : ℂ) * (‖(w : Euc n)‖ ^ 2 : ℂ)) := fun x y => by
        rw [← Complex.exp_add]
        congr 1
        rw [hdiv_t]
        ring
      simp_rw [hfac, ← Finset.sum_mul]
      rw [sum_exp_inner_sub_eq_norm_sq S (w : Euc n)]
    -- Take real parts and divide by `S.card`!
    have hre := congrArg Complex.re hsum_C
    have hpow : ((1 / t : ℝ) : ℂ) ^ (-(n : ℂ) / 2) = ((t ^ ((n : ℝ) / 2) : ℝ) : ℂ) := by
      rw [ofReal_cpow_neg_div_two (one_div_pos.mpr ht) n]
      congr 1
      rw [one_div, Real.inv_rpow ht.le, ← Real.rpow_neg ht.le, neg_neg]
    have hLHS_real : (∑ x ∈ S, ∑ y ∈ S,
          ∑' v : L, Complex.exp (-Real.pi * ((1 / t : ℝ) : ℂ) * (‖(x - y) + (v : Euc n)‖ ^ 2 : ℂ))).re =
        ∑ x ∈ S, ∑ y ∈ S, ∑' v : L, Real.exp (-Real.pi * (1 / t) * ‖(v : Euc n) + x - y‖ ^ 2) := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hterm : (∑' v : L, Complex.exp (-Real.pi * ((1 / t : ℝ) : ℂ) * (‖(x - y) + (v : Euc n)‖ ^ 2 : ℂ))) =
          ((∑' v : L, Real.exp (-Real.pi * (1 / t) * ‖(v : Euc n) + x - y‖ ^ 2) : ℝ) : ℂ) := by
        rw [Complex.ofReal_tsum]
        refine tsum_congr fun v => ?_
        rw [Complex.ofReal_exp]
        congr 1
        have hadd : (x - y) + (v : Euc n) = (v : Euc n) + x - y := by abel
        rw [hadd]; push_cast; ring
      rw [hterm, Complex.ofReal_re]
    have hRHS_real : ((((covol L)⁻¹ : ℝ) : ℂ) * (((1 / t : ℝ) : ℂ) ^ (-(n : ℂ) / 2)) *
          ∑' w : dualLattice L,
            ((‖∑ c ∈ S, Complex.exp (2 * Real.pi * Complex.I * (⟪(w : Euc n), c⟫ : ℂ))‖ ^ 2 : ℝ) : ℂ) *
              Complex.exp (-Real.pi * (t : ℂ) * (‖(w : Euc n)‖ ^ 2 : ℂ))).re =
        (covol L)⁻¹ * t ^ ((n : ℝ) / 2) *
          ∑' w : dualLattice L,
            ‖∑ c ∈ S, Complex.exp (2 * Real.pi * Complex.I * (⟪(w : Euc n), c⟫ : ℂ))‖ ^ 2 *
              Real.exp (-Real.pi * t * ‖(w : Euc n)‖ ^ 2) := by
      rw [hpow]
      have htsum_eq : (∑' w : dualLattice L,
            ((‖∑ c ∈ S, Complex.exp (2 * Real.pi * Complex.I * (⟪(w : Euc n), c⟫ : ℂ))‖ ^ 2 : ℝ) : ℂ) *
              Complex.exp (-Real.pi * (t : ℂ) * (‖(w : Euc n)‖ ^ 2 : ℂ))) =
          ((∑' w : dualLattice L,
            ‖∑ c ∈ S, Complex.exp (2 * Real.pi * Complex.I * (⟪(w : Euc n), c⟫ : ℂ))‖ ^ 2 *
              Real.exp (-Real.pi * t * ‖(w : Euc n)‖ ^ 2) : ℝ) : ℂ) := by
        rw [Complex.ofReal_tsum]
        refine tsum_congr fun w => ?_
        rw [Complex.ofReal_mul, Complex.ofReal_exp]
        congr 2; push_cast; ring
      rw [htsum_eq]
      simp [mul_re, ofReal_re, ofReal_im]
    rw [hLHS_real, hRHS_real] at hre
    -- Now connect `laplaceReal` of `μ` and `ν` to the two sides of `hre`!
    unfold laplaceReal
    rw [MeasureTheory.integral_sum_measure hν_int_t, MeasureTheory.integral_sum_measure hμ_int_inv]
    have hν_eval : (∑' w : dualLattice L,
        ∫ x : ℝ, Real.exp (-((n : ℝ) / 2 * t * x))
          ∂(ENNReal.ofReal ((‖∑ c ∈ S, Complex.exp (2 * Real.pi * Complex.I * (⟪(w : Euc n), c⟫ : ℂ))‖ ^ 2) /
            ((S.card : ℝ) * covol L)) •
            Measure.dirac (Real.pi * ‖(w : Euc n)‖ ^ 2 / ((n : ℝ) / 2)))) =
        ((S.card : ℝ) * covol L)⁻¹ *
          ∑' w : dualLattice L,
            ‖∑ c ∈ S, Complex.exp (2 * Real.pi * Complex.I * (⟪(w : Euc n), c⟫ : ℂ))‖ ^ 2 *
              Real.exp (-Real.pi * t * ‖(w : Euc n)‖ ^ 2) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun w => ?_
      rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
      have hexp : Real.exp (-((n : ℝ) / 2 * t * (Real.pi * ‖(w : Euc n)‖ ^ 2 / ((n : ℝ) / 2)))) =
          Real.exp (-Real.pi * t * ‖(w : Euc n)‖ ^ 2) := by
        congr 1; field_simp [hm.ne']
      rw [hexp]; ring
    have hμ_eval : 1 + (∑' p : {p : L × S × S // (p.1 : Euc n) ≠ 0 ∨ p.2.1 ≠ p.2.2},
        ∫ x : ℝ, Real.exp (-((n : ℝ) / 2 * (1 / t) * x))
          ∂(ENNReal.ofReal (1 / (S.card : ℝ)) •
            Measure.dirac (Real.pi * ‖(p.1.1 : Euc n) + p.1.2.1 - p.1.2.2‖ ^ 2 / ((n : ℝ) / 2)))) =
        (S.card : ℝ)⁻¹ * ∑ x ∈ S, ∑ y ∈ S,
          ∑' v : L, Real.exp (-Real.pi * (1 / t) * ‖(v : Euc n) + x - y‖ ^ 2) := by
      let F : L × S × S → ℝ := fun p => Real.exp (-Real.pi * (1 / t) * ‖(p.1 : Euc n) + p.2.1 - p.2.2‖ ^ 2)
      have hF_v : ∀ x y : Euc n, Summable (fun v : L => Real.exp (-Real.pi * (1 / t) * ‖(v : Euc n) + x - y‖ ^ 2)) :=
        fun x y => by
          simpa [neg_mul, add_sub_assoc] using summable_exp_neg_mul_norm_sq_lattice hL
            (mul_pos Real.pi_pos (one_div_pos.mpr ht)) (x - y)
      have hprod_sum : Summable F := by
        rw [summable_prod_of_nonneg (fun _ => (Real.exp_pos _).le)]
        refine ⟨fun _ => Summable.of_finite, ?_⟩
        have hswap : (fun v : L => ∑' q : S × S, F (v, q)) = fun v : L => ∑ q : S × S, F (v, q) := by
          funext v; exact tsum_fintype _
        rw [hswap]
        exact summable_sum fun q _ => hF_v q.1 q.2
      have htot : ∑ x ∈ S, ∑ y ∈ S, ∑' v : L, Real.exp (-Real.pi * (1 / t) * ‖(v : Euc n) + x - y‖ ^ 2) =
          ∑' p : L × S × S, F p := by
        have h1 : ∀ x ∈ S, ∑ y ∈ S, ∑' v : L, Real.exp (-Real.pi * (1 / t) * ‖(v : Euc n) + x - y‖ ^ 2) =
            ∑' v : L, ∑ y ∈ S, Real.exp (-Real.pi * (1 / t) * ‖(v : Euc n) + x - y‖ ^ 2) :=
          fun x _ => (Summable.tsum_finsetSum (fun y _ => hF_v x y)).symm
        rw [Finset.sum_congr rfl h1, ← Summable.tsum_finsetSum (fun x _ => summable_sum fun y _ => hF_v x y),
          hprod_sum.tsum_prod]
        refine tsum_congr fun v => ?_
        rw [tsum_fintype, Fintype.sum_prod_type]
        rw [← Finset.sum_attach S]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_attach S]
        rfl
      rw [htot]
      let diag : Finset (L × S × S) := Finset.univ.image (fun x : S => ((0 : L), x, x))
      rw [tsum_eq_sum_add_tsum_compl_real hprod_sum diag]
      have hdiag_sum : ∑ p ∈ diag, F p = (S.card : ℝ) := by
        rw [Finset.sum_image (by intro a _ b _ h; exact (Prod.mk.inj (Prod.mk.inj h).2).1)]
        simp [F, Finset.card_attach]
      rw [hdiag_sum, mul_add, inv_mul_cancel₀ hN.ne']
      congr 1
      rw [← tsum_mul_left]
      let heq_sub : ({p : L × S × S // p ∉ (diag : Set (L × S × S))}) ≃
          {p : L × S × S // (p.1 : Euc n) ≠ 0 ∨ p.2.1 ≠ p.2.2} :=
        Equiv.subtypeEquivRight fun p => by
          simp only [Finset.mem_coe, diag, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
          constructor
          · intro h
            by_contra hall; push Not at hall
            exact h p.2.1 (Prod.ext (Subtype.ext hall.1.symm) (Prod.ext rfl hall.2))
          · rintro (hv | hxy) x hx
            · have := congrArg Prod.fst hx; exact hv (by simp [← this])
            · have h2 := congrArg Prod.snd hx
              have h21 := congrArg Prod.fst h2
              have h22 := congrArg Prod.snd h2
              exact hxy (h21.symm.trans h22)
      rw [← heq_sub.tsum_eq]
      refine tsum_congr fun p => ?_
      rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
      simp only [heq_sub, Equiv.subtypeEquivRight_apply_coe, one_div, F]
      congr 2
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hn0, ht.ne']
    rw [hν_eval, hμ_eval, hre]
    have hpow_c : t ^ (-((n : ℝ) / 2)) * t ^ ((n : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero]
    calc ((S.card : ℝ) * covol L)⁻¹ * _
        = (S.card : ℝ)⁻¹ * (covol L)⁻¹ * (1 * _) := by rw [mul_inv, one_mul]
      _ = (S.card : ℝ)⁻¹ * (covol L)⁻¹ * (t ^ (-((n : ℝ) / 2)) * t ^ ((n : ℝ) / 2) * _) := by
          rw [hpow_c]
      _ = t ^ (-((n : ℝ) / 2)) * ((S.card : ℝ)⁻¹ * ((covol L)⁻¹ * t ^ ((n : ℝ) / 2) * _)) := by ring

lemma periodicCrossingPair_nu_zero {n : ℕ} (hn : 1 ≤ n) {L : Submodule ℤ (Euc n)}
    (hL : IsFullRankLattice L) {S : Finset (Euc n)} (hS : S.Nonempty)
    {r : ℝ} (hr : 0 < r)
    (hsep : ∀ v ∈ L, ∀ x ∈ S, ∀ y ∈ S, (v ≠ 0 ∨ x ≠ y) → r ≤ ‖(v : Euc n) + x - y‖) :
    (periodicCrossingPair hn hL hS hr hsep).ν.real {(0 : ℝ)} = (S.card : ℝ) / covol L := by
  have hN : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hd : 0 < covol L := covol_pos hL
  have hm : (0 : ℝ) < (n : ℝ) / 2 := by positivity
  unfold Measure.real
  simp only [periodicCrossingPair]
  rw [Measure.sum_apply _ (measurableSet_singleton 0), tsum_eq_single (0 : dualLattice L)]
  · simp only [Measure.smul_apply, smul_eq_mul, ZeroMemClass.coe_zero, norm_zero, sq, mul_zero, zero_div,
      inner_zero_left, Complex.ofReal_zero, Complex.exp_zero, Finset.sum_const, nsmul_eq_mul,
      Complex.norm_natCast, mul_one]
    rw [Measure.dirac_apply' _ (measurableSet_singleton 0), Set.indicator_of_mem (Set.mem_singleton 0),
      Pi.one_apply, mul_one, ENNReal.toReal_ofReal (by positivity)]
    field_simp [hN.ne', hd.ne']
  · intro w hw
    simp only [Measure.smul_apply, smul_eq_mul]
    rw [Measure.dirac_apply' _ (measurableSet_singleton 0), Set.indicator_of_notMem, mul_zero]
    simp only [Set.mem_singleton_iff]
    have hw0 : (w : Euc n) ≠ 0 := fun h => hw (Subtype.ext h)
    have hpos : 0 < Real.pi * ‖(w : Euc n)‖ ^ 2 / ((n : ℝ) / 2) := by
      have := norm_pos_iff.mpr hw0; positivity
    exact hpos.ne'

end SpherePackingPW
