/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson.Lattice
public import TruthMines.Core.NumberTheory.Automorphic.Global.NormOne
public import Mathlib.MeasureTheory.Group.GeometryOfNumbers
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson.Poisson
public import TruthMines.Core.LinearAlgebra.GeneralLinear.Basic
public import TruthMines.Core.NumberTheory.Automorphic.Global.MirabolicEisenstein.RowFourier
public import TruthMines.Core.NumberTheory.Automorphic.Global.MirabolicEisenstein.StandardTest

/-! # Additive adelic matrix action and uniform rational short vectors -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange

section
open Matrix NumberField Set _root_.MeasureTheory _root_.MeasureTheory.Measure Topology Function
open scoped Classical ENNReal Pointwise
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Global
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson

variable {K : Type*} [Field K] [NumberField K] (n : ℕ)
local notation "V" => Fin n → Adele K
local notation "G" => AdelicGL n K

/-- The genuine continuous linear action of the adelic matrix group. -/
def vectorEquiv (g : G) : V ≃L[Adele K] V where
  __ := (GeneralLinearGroup.toLin g).toLinearEquiv
  continuous_toFun := by
    change Continuous (fun x : V => g.val *ᵥ x)
    apply continuous_pi
    intro i
    change Continuous (fun x : V => ∑ j, g.val i j * x j)
    exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)
  continuous_invFun := by
    change Continuous (fun x : V => g.inv *ᵥ x)
    apply continuous_pi
    intro i
    change Continuous (fun x : V => ∑ j, g.inv i j * x j)
    exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)

@[simp] theorem vectorEquiv_apply (g : G) (x : V) :
    vectorEquiv n g x = g.val *ᵥ x := rfl

@[simp] theorem vectorEquiv_symm_apply (g : G) (x : V) :
    (vectorEquiv n g).symm x = g.inv *ᵥ x := rfl

private theorem noncompact_vector (hn : 0 < n) : NoncompactSpace V := by
  let i : Fin n := ⟨0,hn⟩
  let v : Place K := Place.inf (Classical.choice (inferInstance : Nonempty (InfinitePlace K)))
  let f : V → v.Completion := fun x => x i v
  have hf : Continuous f := (Adele.continuous_eval v).comp (continuous_apply i)
  have hs : Surjective f := fun z => ⟨fun _ => Adele.single v z,Adele.single_same v z⟩
  constructor
  intro h
  have hc := h.image hf
  rw [image_univ, hs.range_eq] at hc
  exact NoncompactSpace.noncompact_univ hc

/-- A fixed compact adelic set contains a nonzero rational vector of
every volume-preserving transform of the actual rational vector lattice.
This is Blichfeldt applied on the original lattice to the image of
one large compact set. -/
theorem exists_shortVector (hn : 0 < n) :
    ∃ C : Set V, IsCompact C ∧
      ∀ g : G, (dxVec (Fin n) K).map (vectorEquiv n g) = dxVec (Fin n) K →
        ∃ x : Fin n → K, x ≠ 0 ∧ (vectorEquiv n g).symm (diagVec (Fin n) K x) ∈ C := by
  let : NoncompactSpace V := noncompact_vector n hn
  let μ := dxVec (Fin n) K
  let : IsAddHaarMeasure μ := by unfold μ dxVec; infer_instance
  obtain ⟨D,hD,hDf⟩ := exists_domain_vec (Fin n) K
  have hm : μ D < μ univ := by rw [measure_univ_of_isAddLeftInvariant μ]; exact hDf.lt_top
  have hci : μ univ = ⨆ k, μ (compactCovering V k) := by
    rw [← (show Monotone (compactCovering V) from fun _ _ h => compactCovering_subset V h).measure_iUnion,
      iUnion_compactCovering]
  obtain ⟨k,hCm⟩ := lt_iSup_iff.mp (hci ▸ hm)
  let C := compactCovering V k
  have hC : IsCompact C := isCompact_compactCovering V k
  let C' := (fun p : V × V => p.1 - p.2) '' (C ×ˢ C)
  refine ⟨C',(hC.prod hC).image (continuous_fst.sub continuous_snd),?_⟩
  intro g hg
  let e := vectorEquiv n g
  have heC : IsCompact (e '' C) := hC.image e.continuous
  have hμ : μ (e '' C) = μ C := calc
    μ (e '' C) = (μ.map e) (e '' C) := by rw [hg]
    _ = μ C := by rw [Measure.map_apply e.continuous.measurable heC.measurableSet,
      preimage_image_eq _ e.injective]
  obtain ⟨a,b,hab,hnd⟩ := exists_pair_mem_lattice_not_disjoint_vadd hD
    heC.measurableSet.nullMeasurableSet (by rw [hμ]; exact hCm)
  obtain ⟨w,hw₁,hw₂⟩ := not_disjoint_iff.mp hnd
  obtain ⟨y,⟨c,hc,rfl⟩,hy⟩ := hw₁
  obtain ⟨z,⟨d,hd,rfl⟩,hz⟩ := hw₂
  let x := (principalEquivVec (Fin n) K).symm (a-b)
  have hx : x ≠ 0 := by
    intro h
    have hval : principalEquivVec (Fin n) K x = a-b := (principalEquivVec (Fin n) K).apply_symm_apply _
    rw [h] at hval
    have hzero : principalEquivVec (Fin n) K 0 = 0 := by ext i; simp [principalEquivVec,diagVec]
    rw [hzero] at hval
    exact hab (sub_eq_zero.mp hval.symm)
  refine ⟨x,hx,?_⟩
  have hdiag : diagVec (Fin n) K x = (↑(a-b) : V) :=
    congrArg Subtype.val ((principalEquivVec (Fin n) K).apply_symm_apply (a-b))
  have hdiff : (↑(a-b) : V) = e d - e c := by
    change (a : V) + e c = w at hy
    change (b : V) + e d = w at hz
    change (a : V) - (b : V) = _
    calc
      _ = ((a : V) + e c) - ((b : V) + e c) := by abel
      _ = ((b : V) + e d) - ((b : V) + e c) := by rw [hy, ← hz]
      _ = _ := by abel
  rw [hdiag,hdiff,map_sub,e.symm_apply_apply,e.symm_apply_apply]
  exact ⟨(d,c),⟨hd,hc⟩,rfl⟩
end

section
open Matrix NumberField _root_.MeasureTheory _root_.MeasureTheory.Measure Topology
open scoped Classical ENNReal
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Global
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open TruthMines.Core.LinearAlgebra.GeneralLinear

variable {K : Type*} [Field K] [NumberField K] (n : ℕ)
local notation "V" => Fin n → Adele K
local notation "G" => AdelicGL n K

private theorem vecFourier_zero_eq_integral (f : V → ℂ) :
    vecFourier (Fin n) K f 0 = ∫ x,f x ∂dxVec (Fin n) K := by
  simp [vecFourier]

/-- A normalized test and its transformed integral determine the
actual additive Haar scaling factor. -/
private theorem map_vectorEquiv_of_normalized_test (g : G) (Φ : V → ℂ)
    (hΦ : (∫ x,Φ x ∂dxVec (Fin n) K) = 1)
    (hScale : (∫ x, Φ (vectorEquiv n g x) ∂dxVec (Fin n) K) =
      ((determinantModulus n K g : ℝ) : ℂ)⁻¹) :
    (dxVec (Fin n) K).map (vectorEquiv n g) =
      ENNReal.ofReal ((determinantModulus n K g)⁻¹) • dxVec (Fin n) K := by
  let μ := dxVec (Fin n) K
  let e := vectorEquiv n g
  let : IsAddHaarMeasure μ := by unfold μ dxVec; infer_instance
  let : IsAddHaarMeasure (μ.map e) := e.isAddHaarMeasure_map μ
  have hEq := isAddLeftInvariant_eq_smul (μ.map e) μ
  let r := addHaarScalarFactor (μ.map e) μ
  have hcalc : ((r : ℝ) : ℂ) = ((determinantModulus n K g : ℝ) : ℂ)⁻¹ := calc
    _ = (r : ℝ) • (∫ x, Φ x ∂μ) := by rw [hΦ]; simp [Complex.real_smul]
    _ = ∫ x, Φ x ∂μ.map e := by rw [hEq]; simp [r,NNReal.smul_def,Complex.real_smul]
    _ = ∫ x, Φ (e x) ∂μ := integral_map_equiv e.toHomeomorph.toMeasurableEquiv Φ
    _ = _ := hScale
  have hr : (r : ℝ) = (determinantModulus n K g)⁻¹ :=
    Complex.ofReal_injective (by simpa using hcalc)
  change μ.map e = ENNReal.ofReal ((determinantModulus n K g)⁻¹) • μ
  rw [hEq, ← hr]
  simp [r]
/-- Column multiplication is the existing row action by the transpose
of the matrix, obtained from the inverse-transpose group automorphism. -/
private theorem vectorEquiv_eq_rowScaleRight (g : G) (x : V) :
    vectorEquiv n g x =
      TruthMines.Core.NumberTheory.Automorphic.Global.rowScaleRight 1 (Gn.tinv g⁻¹) x := by
  funext i
  rw [vectorEquiv_apply]
  simp only [TruthMines.Core.NumberTheory.Automorphic.Global.rowScaleRight,
    map_one,one_mul,Gn.val_tinv,inv_inv,Matrix.mulVec,Matrix.vecMul,dotProduct,
    Matrix.transpose_apply]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

/-- Change of variables for the actual additive adelic vector Haar,
with the same determinant modulus as the Eisenstein and automorphic
quotient packages. The normalized standard Schwartz--Bruhat test and
the proved global row Fourier formula determine the Haar scalar. -/
theorem map_vectorEquiv (g : G) :
    (dxVec (Fin n) K).map (vectorEquiv n g) =
      ENNReal.ofReal ((determinantModulus n K g)⁻¹) • dxVec (Fin n) K := by
  let Φ := (TruthMines.Core.NumberTheory.Automorphic.Global.standardVectorTest n K).eval
  have hF : vecFourier (Fin n) K Φ 0 = 1 :=
    TruthMines.Core.NumberTheory.Automorphic.Global.vecFourier_standardVectorTest_zero n K
  have hScale := congrFun
    (TruthMines.Core.NumberTheory.Automorphic.Global.vecFourier_rowScaleRight
      (1 : Idele K) (Gn.tinv g⁻¹)
      (TruthMines.Core.NumberTheory.Automorphic.Global.standardVectorTest_mem_schwartzBruhat n K))
      (0 : V)
  have heq : (fun x => Φ (vectorEquiv n g x)) =
      (fun x => Φ (TruthMines.Core.NumberTheory.Automorphic.Global.rowScaleRight 1 (Gn.tinv g⁻¹) x)) := by
    funext x
    rw [vectorEquiv_eq_rowScaleRight]
  change vecFourier (Fin n) K (fun x => Φ
        (TruthMines.Core.NumberTheory.Automorphic.Global.rowScaleRight 1 (Gn.tinv g⁻¹) x)) 0 =
      (((Idele.moduleCharacter (1 : Idele K) ^ n * determinantModulus n K (Gn.tinv g⁻¹) : ℝ) : ℂ)⁻¹) *
        vecFourier (Fin n) K Φ
          (TruthMines.Core.NumberTheory.Automorphic.Global.rowScaleRight
            (1 : Idele K)⁻¹ (Gn.tinv (Gn.tinv g⁻¹)) 0) at hScale
  have hd : determinantModulus n K (Gn.tinv g⁻¹) = determinantModulus n K g := by
    rw [TruthMines.Core.NumberTheory.Automorphic.Global.determinantModulus_tinv,
      (determinantModulus n K).map_inv, inv_inv]
  rw [TruthMines.Core.NumberTheory.Automorphic.Global.rowScaleRight_zero,hF,map_one,
    one_pow,one_mul,hd,mul_one,← heq,vecFourier_zero_eq_integral] at hScale
  rw [vecFourier_zero_eq_integral] at hF
  exact map_vectorEquiv_of_normalized_test n g Φ hF hScale

/-- In particular the actual norm-one adelic matrix group preserves
the canonical additive vector Haar. -/
theorem map_vectorEquiv_normOne (g : normOneGL n K) :
    (dxVec (Fin n) K).map (vectorEquiv n g.val) = dxVec (Fin n) K := by
  have hg : determinantModulus n K g.val = 1 := g.property
  rw [map_vectorEquiv,hg,inv_one,ENNReal.ofReal_one,one_smul]

end

end TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange
