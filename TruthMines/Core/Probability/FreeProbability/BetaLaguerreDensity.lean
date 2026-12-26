/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.BetaLaguerreMatrix
public import TruthMines.Core.Probability.FreeProbability.BetaHermiteDensity
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! # Exact Cholesky transport to the beta-Hermite matrix law

The complete lower-bidiagonal Cholesky chart has Jacobian equal to the
product of the nonterminal squared diagonal factors. Independent
Gamma coordinates therefore give a positive-definite Jacobi matrix law
whose Radon–Nikodym density relative to beta-Hermite depends only on
the determinant and the first two trace powers.
-/

@[expose] public section
set_option autoImplicit false
open Matrix Finset
namespace TruthMines.Core.Probability.GaussianSpectral.Laguerre
noncomputable section
abbrev Coord (n : ℕ) := Fin (n+1)⊕Fin n

def transform {n : ℕ} (z : Coord n→ℝ) : Coord n→ℝ :=
  Sum.elim (fun i=>z (Sum.inl i)+Fin.cases 0 (fun j=>z (Sum.inr j)) i)
    (fun j=>z (Sum.inl j.castSucc)*z (Sum.inr j))

def derivative {n : ℕ} (z : Coord n→ℝ) : (Coord n→ℝ)→L[ℝ](Coord n→ℝ) :=
  ContinuousLinearMap.pi (Sum.elim
    (fun i=>ContinuousLinearMap.proj (Sum.inl i)+Fin.cases 0 (fun j=>ContinuousLinearMap.proj (Sum.inr j)) i)
    (fun j=>z (Sum.inr j) • ContinuousLinearMap.proj (Sum.inl j.castSucc)+
      z (Sum.inl j.castSucc) • ContinuousLinearMap.proj (Sum.inr j)))

theorem hasFDerivAt_transform {n : ℕ} (z : Coord n→ℝ) :
    HasFDerivAt transform (derivative z) z := by
  have H (i : Coord n) : HasFDerivAt (fun x : Coord n→ℝ=>x i)
      (ContinuousLinearMap.proj i) z :=
    (ContinuousLinearMap.proj i : (Coord n→ℝ)→L[ℝ]ℝ).hasFDerivAt
  change HasFDerivAt (fun x i=>transform x i) (derivative z) z
  unfold derivative
  apply hasFDerivAt_pi.mpr
  intro i
  cases i with
  | inl i =>
    refine Fin.cases ?_ (fun j=>?_) i
    · simpa [transform] using H (Sum.inl 0)
    · convert (H (Sum.inl j.succ)).add (H (Sum.inr j)) using 1 <;> rfl
  | inr j =>
    have h := (H (Sum.inl j.castSucc)).mul (H (Sum.inr j))
    convert h using 1 <;> simp [transform,add_comm] <;> funext v <;> rfl

def shiftBlock (n : ℕ) : Matrix (Fin (n+1)) (Fin n) ℝ :=
  fun i j=>if i=j.succ then 1 else 0
def couplingBlock {n : ℕ} (z : Coord n→ℝ) : Matrix (Fin n) (Fin (n+1)) ℝ :=
  fun i j=>if j=i.castSucc then z (Sum.inr i) else 0
def diagonalBlock {n : ℕ} (z : Coord n→ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i=>z (Sum.inl i.castSucc))

theorem derivative_mat {n : ℕ} (z : Coord n→ℝ) :
    (derivative z).det=
      (Matrix.fromBlocks (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
        (shiftBlock n) (couplingBlock z) (diagonalBlock z)).det := by
  classical
  change LinearMap.det (derivative z).toLinearMap=_
  rw [← LinearMap.det_toMatrix']
  congr 1
  ext i j : 1
  change derivative z (Pi.single j 1) i=_
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      refine Fin.cases ?_ (fun k=>?_) i <;>
        simp [derivative,Pi.single_apply,Matrix.fromBlocks,Matrix.one_apply,eq_comm]
    | inr j =>
      refine Fin.cases ?_ (fun k=>?_) i <;>
        simp [derivative,Pi.single_apply,Matrix.fromBlocks,shiftBlock,eq_comm]
  | inr i =>
    cases j with
    | inl j =>
      simp [derivative,Pi.single_apply,Matrix.fromBlocks,couplingBlock,eq_comm]

    | inr j =>
      simp [derivative,Pi.single_apply,Matrix.fromBlocks,diagonalBlock,Matrix.diagonal_apply,eq_comm]


theorem coupling_shift {n : ℕ} (z : Coord n→ℝ) (i j : Fin n) :
    (couplingBlock z*shiftBlock n) i j=if i.castSucc=j.succ then z (Sum.inr i) else 0 := by
  classical
  rw [Matrix.mul_apply]
  simp_rw [couplingBlock,shiftBlock,ite_mul,zero_mul]
  rw [Finset.sum_ite_eq',if_pos (Finset.mem_univ i.castSucc)]
  split <;> simp_all

theorem derivative_det {n : ℕ} (z : Coord n→ℝ) :
    (derivative z).det=∏ i : Fin n,z (Sum.inl i.castSucc) := by
  classical
  rw [derivative_mat,Matrix.det_fromBlocks_one₁₁]
  let A := diagonalBlock z-couplingBlock z*shiftBlock n
  have hA : A.IsLowerTriangular := by
    intro i j hij
    have hn : i.castSucc≠j.succ := by
      intro h
      have he := congrArg Fin.val h
      simp only [Fin.val_castSucc,Fin.val_succ] at he
      have hij' : i.val<j.val := hij
      omega
    have hij' : i<j := hij
    simp [A,diagonalBlock,Matrix.diagonal_apply,ne_of_lt hij',coupling_shift,hn]
  change A.det=_
  rw [Matrix.det_of_isLowerTriangular _ hA]
  apply Finset.prod_congr rfl
  intro i _
  have hn : i.castSucc≠i.succ := by
    intro h;have he:=congrArg Fin.val h
    simp at he
  simp [A,diagonalBlock,coupling_shift,hn]

open _root_.MeasureTheory _root_.MeasureTheory.Measure ProbabilityTheory Set Real
open scoped ENNReal NNReal
open TruthMines.Core.Probability.DirichletSimplex
open TruthMines.Core.Probability.GaussianSpectral
open TruthMines.Core.MeasureTheory.GaugeTheory

abbrev tCoord {n : ℕ} (z : Coord n→ℝ) : Fin (n+1)→ℝ := fun i=>z (Sum.inl i)
abbrev sCoord {n : ℕ} (z : Coord n→ℝ) : Fin n→ℝ := fun i=>z (Sum.inr i)

def positiveDomain (n : ℕ) : Set (Coord n→ℝ) := {z | ∀ i,0<z i}
def jacobiMap {n : ℕ} (z : Coord n→ℝ) := betaHermiteMatrix n (tCoord z) (sCoord z)
def positiveJacobi (n : ℕ) : Set (Coord n→ℝ) :=
  {z | (jacobiMap z).PosDef ∧ ∀ i,0<sCoord z i}

theorem continuous_split (n : ℕ) :
    Continuous (fun z : Coord n→ℝ=>(tCoord z,sCoord z)) := by
  apply Continuous.prodMk <;> apply continuous_pi <;> intro i <;> exact continuous_apply _

theorem continuous_jacobiMap (n : ℕ) : Continuous (jacobiMap (n:=n)) :=
  (continuous_betaHermiteMatrix n).comp (continuous_split n)

theorem measurableSet_posDef (n : ℕ) : MeasurableSet {A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ | A.PosDef} := by
  rw [show {A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ | A.PosDef}=
      {A | A.PosSemidef}∩{A | A.det≠0} by
    ext A;constructor
    · intro h;exact ⟨h.posSemidef,(h.posSemidef.posDef_iff_det_ne_zero).mp h⟩
    · rintro ⟨h,hd⟩;exact h.posDef_iff_det_ne_zero.mpr hd]
  exact Matrix.posSemidef_is_closed.measurableSet.inter
    ((measurableSet_singleton (0:ℝ)).preimage (show Continuous (Matrix.det : Matrix (Fin (n+1)) (Fin (n+1)) ℝ→ℝ) by fun_prop).measurable).compl

theorem measurableSet_positiveDomain (n : ℕ) : MeasurableSet (positiveDomain n) := by
  rw [show positiveDomain n=⋂ i : Coord n,{z | 0<z i} by ext z;simp [positiveDomain]]
  exact MeasurableSet.iInter fun i=>measurableSet_lt measurable_const (measurable_pi_apply i)

theorem measurableSet_positiveJacobi (n : ℕ) : MeasurableSet (positiveJacobi n) := by
  rw [show positiveJacobi n=jacobiMap ⁻¹' {A | A.PosDef}∩(⋂ i : Fin n,{z | 0<sCoord z i}) by
    ext z;simp [positiveJacobi]]
  exact ((measurableSet_posDef n).preimage (continuous_jacobiMap n).measurable).inter
    (MeasurableSet.iInter fun i=>measurableSet_lt measurable_const (measurable_pi_apply (Sum.inr i)))

theorem transform_t {n : ℕ} (z : Coord n→ℝ) : tCoord (transform z)=lagDiag (tCoord z) (sCoord z) := rfl
theorem transform_s {n : ℕ} (z : Coord n→ℝ) : sCoord (transform z)=lagOff (tCoord z) (sCoord z) := rfl

theorem transform_mem {n : ℕ} {z : Coord n→ℝ} (hz : z∈positiveDomain n) :
    transform z∈positiveJacobi n :=
  ⟨by rw [jacobiMap,transform_t,transform_s];exact lag_positive_definite (fun i=>hz (Sum.inl i)) (fun i=>hz (Sum.inr i)),
    fun i=>mul_pos (hz (Sum.inl i.castSucc)) (hz (Sum.inr i))⟩

theorem transform_image (n : ℕ) : transform '' positiveDomain n=positiveJacobi n := by
  ext z
  constructor
  · rintro ⟨y,hy,rfl⟩;exact transform_mem hy
  · intro hz
    obtain ⟨t,s,ht,hs,hd,hr⟩:=lag_image (tCoord z) (sCoord z) hz.2 hz.1
    refine ⟨Sum.elim t s,?_,?_⟩
    · intro i;cases i with | inl i=>exact ht i | inr i=>exact hs i
    · funext i;cases i with | inl i=>exact congrFun hd i | inr i=>exact congrFun hr i

theorem transform_injOn (n : ℕ) : InjOn transform (positiveDomain n) := by
  intro x hx y hy h
  obtain ⟨ht,hs⟩:=lag_injective (fun i=>hx (Sum.inl i)) (fun i=>hy (Sum.inl i))
    (congrArg tCoord h) (congrArg sCoord h)
  funext i;cases i with | inl i=>exact congrFun ht i | inr i=>exact congrFun hs i

theorem continuous_transform (n : ℕ) : Continuous (transform (n:=n)) :=
  continuous_iff_continuousAt.mpr fun x=>(hasFDerivAt_transform x).continuousAt

def diagShape {n : ℕ} (α a : ℝ) (i : Fin (n+1)) : ℝ := a-(i.val:ℝ)*α
def offShape {n : ℕ} (α : ℝ) (i : Fin n) : ℝ := ((n-i.val:ℕ):ℝ)*α
def lagShape {n : ℕ} (α a : ℝ) : Coord n→ℝ := Sum.elim (diagShape α a) (offShape α)

theorem diagShape_pos {n : ℕ} {α a : ℝ} (hα : 0<α) (ha : (n:ℝ)*α<a) (i : Fin (n+1)) :
    0<diagShape α a i := by
  have hi : (i.val:ℝ)≤n := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  unfold diagShape
  nlinarith

theorem offShape_pos {n : ℕ} {α : ℝ} (hα : 0<α) (i : Fin n) : 0<offShape α i :=
  mul_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt i.isLt)) hα

theorem lagShape_pos {n : ℕ} {α a : ℝ} (hα : 0<α) (ha : (n:ℝ)*α<a) (i : Coord n) :
    0<lagShape α a i := by
  cases i with | inl i=>exact diagShape_pos hα ha i | inr i=>exact offShape_pos hα i

def lagEntryPDF {n : ℕ} (α a : ℝ) (z : Coord n→ℝ) : ℝ≥0∞ :=
  ∏ i,gammaPDFPositive (lagShape α a i) (z i)

def hermiteEntryFactor {n : ℕ} (α : ℝ) : Coord n→ℝ→ℝ≥0∞ :=
  Sum.elim (fun _=>gaussianPDF 0 1) (fun i=>gammaPDFPositive (offShape α i))

def hermiteEntryPDF {n : ℕ} (α : ℝ) (z : Coord n→ℝ) : ℝ≥0∞ :=
  ∏ i,hermiteEntryFactor α i (z i)

theorem measurable_lagEntryPDF (n : ℕ) (α a : ℝ) : Measurable (lagEntryPDF (n:=n) α a) :=
  Finset.measurable_prod _ fun i _=>(measurable_gammaPDFPositive _).comp (measurable_pi_apply i)

theorem measurable_hermiteEntryPDF (n : ℕ) (α : ℝ) : Measurable (hermiteEntryPDF (n:=n) α) := by
  apply Finset.measurable_prod
  intro i _
  cases i with
  | inl i=>exact (measurable_gaussianPDF 0 1).comp (measurable_pi_apply (Sum.inl i))
  | inr i=>exact (measurable_gammaPDFPositive _).comp (measurable_pi_apply (Sum.inr i))

def lagEntryLaw (n : ℕ) (α a : ℝ) : Measure (Coord n→ℝ) :=
  Measure.pi (fun i=>gammaMeasure (lagShape α a i) 1)
def hermiteEntryLaw (n : ℕ) (α : ℝ) : Measure (Coord n→ℝ) :=
  Measure.pi (Sum.elim (fun _=>gaussianReal 0 1) (gammaSubdiagonal α n))

theorem lagEntryLaw_probability {n : ℕ} {α a : ℝ} (hα : 0<α) (ha : (n:ℝ)*α<a) :
    IsProbabilityMeasure (lagEntryLaw n α a) := by
  haveI (i : Coord n) : IsProbabilityMeasure (gammaMeasure (lagShape α a i) 1) :=
    isProbabilityMeasure_gammaMeasure (lagShape_pos hα ha i) zero_lt_one
  unfold lagEntryLaw
  infer_instance

theorem lagEntryLaw_density {n : ℕ} {α a : ℝ} (hα : 0<α) (ha : (n:ℝ)*α<a) :
    lagEntryLaw n α a=volume.withDensity (lagEntryPDF α a) := by
  let f : Coord n→ℝ→ℝ≥0∞ := fun i=>gammaPDFPositive (lagShape α a i)
  have hf (i : Coord n) : Measurable (f i) := measurable_gammaPDFPositive _
  have hσ (i : Coord n) : SigmaFinite ((volume:Measure ℝ).withDensity (f i)) := by
    rw [show (volume:Measure ℝ).withDensity (f i)=gammaMeasure (lagShape α a i) 1 from
      (gammaMeasure_positiveDensity _).symm]
    haveI:=isProbabilityMeasure_gammaMeasure (lagShape_pos hα ha i) zero_lt_one
    infer_instance
  change Measure.pi (fun i=>gammaMeasure (lagShape α a i) 1)=volume.withDensity (fun z=>∏ i,gammaPDFPositive (lagShape α a i) (z i))
  simpa only [f,← gammaMeasure_positiveDensity,volume_pi] using
    (@finite_pi_withDensity (Coord n) ℝ inferInstance inferInstance (volume:Measure ℝ) inferInstance f hf hσ)

theorem hermiteEntryLaw_density {n : ℕ} {α : ℝ} (hα : 0<α) :
    hermiteEntryLaw n α=volume.withDensity (hermiteEntryPDF α) := by
  let f:=hermiteEntryFactor (n:=n) α
  have hf (i : Coord n) : Measurable (f i) := by
    cases i with | inl i=>exact measurable_gaussianPDF 0 1 | inr i=>exact measurable_gammaPDFPositive _
  have he (i : Coord n) : (volume:Measure ℝ).withDensity (f i)=
      Sum.elim (fun _ : Fin (n+1)=>gaussianReal 0 1) (gammaSubdiagonal α n) i := by
    cases i with
    | inl i=>exact (gaussianReal_of_var_ne_zero (0:ℝ) (by norm_num : (1:ℝ≥0)≠0)).symm
    | inr i=>exact (gammaMeasure_positiveDensity _).symm
  have hσ (i : Coord n) : SigmaFinite ((volume:Measure ℝ).withDensity (f i)) := by
    rw [he]
    cases i with
    | inl i=>change SigmaFinite (gaussianReal 0 1);infer_instance
    | inr i=>
      haveI:=isProbabilityMeasure_gammaMeasure (offShape_pos hα i) zero_lt_one
      change SigmaFinite (gammaMeasure (offShape α i) 1);infer_instance
  change Measure.pi (fun i=>Sum.elim (fun _ : Fin (n+1)=>gaussianReal 0 1) (gammaSubdiagonal α n) i)=volume.withDensity (fun z=>∏ i,f i (z i))
  simpa only [he,volume_pi] using
    (@finite_pi_withDensity (Coord n) ℝ inferInstance inferInstance (volume:Measure ℝ) inferInstance f hf hσ)

theorem hermite_matrix_of_entries {n : ℕ} {α : ℝ} (hα : 0<α) :
    Measure.map jacobiMap (hermiteEntryLaw n α)=betaHermiteMatrixLaw α n := by
  let μ : Coord n→Measure ℝ:=Sum.elim (fun _=>gaussianReal 0 1) (gammaSubdiagonal α n)
  haveI (i : Coord n) : SigmaFinite (μ i) := by
    cases i with
    | inl i=>change SigmaFinite (gaussianReal 0 1);infer_instance
    | inr i=>
      haveI:=isProbabilityMeasure_gammaMeasure (offShape_pos hα i) zero_lt_one
      change SigmaFinite (gammaMeasure (offShape α i) 1);infer_instance
  have he:=measurePreserving_sumPiEquivProdPi μ
  rw [betaHermiteMatrixLaw_entries α hα n]
  change Measure.map ((fun p : (Fin (n+1)→ℝ)×(Fin n→ℝ)=>betaHermiteMatrix n p.1 p.2)∘
    (MeasurableEquiv.sumPiEquivProdPi (fun _=>ℝ))) (Measure.pi μ)=_
  rw [← Measure.map_map (continuous_betaHermiteMatrix n).measurable he.measurable,he.map_eq]
  rfl

theorem lagEntryPDF_zero {n : ℕ} {α a : ℝ} {z : Coord n→ℝ} (hz : z∉positiveDomain n) :
    lagEntryPDF α a z=0 := by
  obtain ⟨i,hi⟩ : ∃ i,¬0<z i := not_forall.mp hz
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [gammaPDFPositive,hi])

theorem hermiteEntryPDF_zero {n : ℕ} {α : ℝ} {z : Coord n→ℝ} {i : Fin n} (hi : ¬0<sCoord z i) :
    hermiteEntryPDF α z=0 :=
  Finset.prod_eq_zero (Finset.mem_univ (Sum.inr i)) (by simp [hermiteEntryFactor,gammaPDFPositive,hi])

def laguerrePower (n : ℕ) (α a : ℝ) := a-(n:ℝ)*α-1
def diagNormalizer (n : ℕ) (α a : ℝ) := ∏ i : Fin (n+1),Real.Gamma (diagShape α a i)
def offNormalizer (n : ℕ) (α : ℝ) := ∏ i : Fin n,Real.Gamma (offShape α i)
def normalNormalizer (n : ℕ) := (Real.sqrt (2*Real.pi))^(n+1)

theorem diagNormalizer_pos {n : ℕ} {α a : ℝ} (hα : 0<α) (ha : (n:ℝ)*α<a) :
    0<diagNormalizer n α a :=
  Finset.prod_pos fun i _=>Real.Gamma_pos_of_pos (diagShape_pos hα ha i)

theorem offNormalizer_pos {n : ℕ} {α : ℝ} (hα : 0<α) : 0<offNormalizer n α :=
  Finset.prod_pos fun i _=>Real.Gamma_pos_of_pos (offShape_pos hα i)

theorem normalNormalizer_pos (n : ℕ) : 0<normalNormalizer n := by unfold normalNormalizer;positivity

def matrixTilt {n : ℕ} (α a : ℝ) (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) : ℝ≥0∞ :=
  ({B : Matrix (Fin (n+1)) (Fin (n+1)) ℝ | B.PosDef}).indicator
    (fun B=>ENNReal.ofReal (normalNormalizer n/diagNormalizer n α a * B.det^(laguerrePower n α a) *
      Real.exp (-B.trace+(B^2).trace/2))) A

theorem measurable_matrixTilt {n : ℕ} (α a : ℝ) : Measurable (matrixTilt (n:=n) α a) := by
  unfold matrixTilt
  apply Measurable.indicator _ (measurableSet_posDef n)
  fun_prop

theorem gamma_product_formula {I : Type*} [Fintype I] (b x : I→ℝ)
    (hb : ∀ i,0<b i) (hx : ∀ i,0<x i) :
    (∏ i,gammaPDFPositive (b i) (x i))=
      ENNReal.ofReal ((∏ i,(x i)^(b i-1))*Real.exp (-∑ i,x i)/(∏ i,Real.Gamma (b i))) := by
  calc
    _=∏ i,ENNReal.ofReal ((x i)^(b i-1)*Real.exp (-x i)/Real.Gamma (b i)) :=
      Finset.prod_congr rfl fun i _=>gammaPDFPositive_of_pos _ (hx i)
    _=ENNReal.ofReal (∏ i,(x i)^(b i-1)*Real.exp (-x i)/Real.Gamma (b i)) :=
      (ENNReal.ofReal_prod_of_nonneg (fun i _=>div_nonneg
        (mul_nonneg (Real.rpow_nonneg (hx i).le _) (Real.exp_pos _).le) (Real.Gamma_pos_of_pos (hb i)).le)).symm
    _=_ := by
      congr 1
      rw [Finset.prod_div_distrib,Finset.prod_mul_distrib,← Real.exp_sum,Finset.sum_neg_distrib]

theorem gaussian_product_formula {n : ℕ} (d : Fin (n+1)→ℝ) :
    (∏ i,gaussianPDF 0 1 (d i))=
      ENNReal.ofReal (Real.exp (-hermiteEnergy d/2)/normalNormalizer n) := by
  simp_rw [gaussianPDF,gaussianPDFReal]
  rw [← ENNReal.ofReal_prod_of_nonneg (by intro i _;positivity)]
  congr 1
  simp only [NNReal.coe_one,mul_one,sub_zero]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,← Real.exp_sum,
    ← Finset.sum_div,Finset.sum_neg_distrib]
  simp [normalNormalizer,hermiteEnergy,div_eq_mul_inv,inv_pow,mul_comm]
  rw [← inv_pow]
  congr 1
  field_simp [(Real.sqrt_pos.2 Real.pi_pos).ne', (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<2)).ne']

theorem lag_powers {n : ℕ} (α a : ℝ) (t : Fin (n+1)→ℝ) (s : Fin n→ℝ)
    (ht : ∀ i,0<t i) (hs : ∀ i,0<s i) :
    (∏ i,(t i)^(diagShape α a i-1))*(∏ i,(s i)^(offShape α i-1))=
      (∏ i : Fin n,t i.castSucc)*((∏ i,t i)^(laguerrePower n α a))*
        (∏ i,(lagOff t s i)^(offShape α i-1)) := by
  have hp : (∏ i : Fin n,(t i.castSucc)^(diagShape α a i.castSucc-1))=
      (∏ i : Fin n,t i.castSucc)*(∏ i : Fin n,(t i.castSucc)^(laguerrePower n α a))*
        (∏ i : Fin n,(t i.castSucc)^(offShape α i-1)) := by
    rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    have hi : i.val≤n:=Nat.le_of_lt i.isLt
    have he : diagShape α a i.castSucc-1=1+laguerrePower n α a+(offShape α i-1) := by
      simp [diagShape,laguerrePower,offShape,Nat.cast_sub hi];ring
    rw [he,Real.rpow_add (ht _),Real.rpow_add (ht _),Real.rpow_one]
  have hlast : diagShape α a (Fin.last n)-1=laguerrePower n α a := by simp [diagShape,laguerrePower]
  have hoff : (∏ i,lagOff t s i^(offShape α i-1))=
      (∏ i : Fin n,(t i.castSucc)^(offShape α i-1))*(∏ i,(s i)^(offShape α i-1)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _=>Real.mul_rpow (ht i.castSucc).le (hs i).le
  rw [← Real.finsetProd_rpow _ _ (fun i _=>(ht i).le),hoff,
    Fin.prod_univ_castSucc (fun i=>(t i)^(diagShape α a i-1)),
    Fin.prod_univ_castSucc (fun i=>(t i)^(laguerrePower n α a)),hlast,hp]
  ring

theorem lagEntryPDF_formula {n : ℕ} {α a : ℝ} (hα : 0<α) (ha : (n:ℝ)*α<a)
    {z : Coord n→ℝ} (hz : z∈positiveDomain n) :
    lagEntryPDF α a z=ENNReal.ofReal
      ((∏ i,(tCoord z i)^(diagShape α a i-1))*(∏ i,(sCoord z i)^(offShape α i-1))*
        Real.exp (-(∑ i,tCoord z i)-∑ i,sCoord z i)/(diagNormalizer n α a*offNormalizer n α)) := by
  rw [lagEntryPDF,Fintype.prod_sum_type]
  change (∏ i,gammaPDFPositive (diagShape α a i) (tCoord z i))*
    (∏ i,gammaPDFPositive (offShape α i) (sCoord z i))=_
  rw [gamma_product_formula _ _ (diagShape_pos hα ha) (fun i=>hz (Sum.inl i)),
    gamma_product_formula _ _ (offShape_pos hα) (fun i=>hz (Sum.inr i))]
  change ENNReal.ofReal ((∏ i,(tCoord z i)^(diagShape α a i-1))*Real.exp (-∑ i,tCoord z i)/diagNormalizer n α a)*
    ENNReal.ofReal ((∏ i,(sCoord z i)^(offShape α i-1))*Real.exp (-∑ i,sCoord z i)/offNormalizer n α)=_
  rw [← ENNReal.ofReal_mul (div_nonneg (mul_nonneg
      (Finset.prod_nonneg fun i _=>Real.rpow_nonneg (hz (Sum.inl i)).le _) (Real.exp_pos _).le)
      (diagNormalizer_pos hα ha).le)]
  congr 1
  rw [show -(∑ i,tCoord z i)-∑ i,sCoord z i=-(∑ i,tCoord z i)+ -(∑ i,sCoord z i) by ring,Real.exp_add]
  unfold diagNormalizer offNormalizer
  ring

theorem hermiteEntryPDF_formula {n : ℕ} {α : ℝ} (hα : 0<α)
    {z : Coord n→ℝ} (hz : ∀ i,0<sCoord z i) :
    hermiteEntryPDF α z=ENNReal.ofReal
      ((∏ i,(sCoord z i)^(offShape α i-1))*
        Real.exp (-hermiteEnergy (tCoord z)/2-∑ i,sCoord z i)/
        (normalNormalizer n*offNormalizer n α)) := by
  rw [hermiteEntryPDF,Fintype.prod_sum_type]
  change (∏ i,gaussianPDF 0 1 (tCoord z i))*
    (∏ i,gammaPDFPositive (offShape α i) (sCoord z i))=_
  rw [gaussian_product_formula,gamma_product_formula _ _ (offShape_pos hα) hz,
    ← ENNReal.ofReal_mul (div_nonneg (Real.exp_pos _).le (normalNormalizer_pos n).le)]
  congr 1
  rw [show -hermiteEnergy (tCoord z)/2-∑ i,sCoord z i=
      -hermiteEnergy (tCoord z)/2+ -(∑ i,sCoord z i) by ring,Real.exp_add]
  unfold offNormalizer
  ring

/-- The exact density identity for the genuine positive Cholesky
Jacobian, compared to the already established beta-Hermite entry law. -/
theorem lag_density_transform {n : ℕ} {α a : ℝ} (hα : 0<α) (ha : (n:ℝ)*α<a)
    {z : Coord n→ℝ} (hz : z∈positiveDomain n) :
    lagEntryPDF α a z=ENNReal.ofReal |(derivative z).det| *
      (hermiteEntryPDF α (transform z)*matrixTilt α a (jacobiMap (transform z))) := by
  let t:=tCoord z
  let s:=sCoord z
  let d:=lagDiag t s
  let r:=lagOff t s
  have ht (i : Fin (n+1)) : 0<t i:=hz (Sum.inl i)
  have hs (i : Fin n) : 0<s i:=hz (Sum.inr i)
  have hr (i : Fin n) : 0<r i:=mul_pos (ht _) (hs _)
  have hpd := (transform_mem hz).1
  rw [lagEntryPDF_formula hα ha hz,derivative_det,abs_of_nonneg (Finset.prod_nonneg fun i _=>(ht i.castSucc).le),
    hermiteEntryPDF_formula hα (transform_mem hz).2,matrixTilt,Set.indicator_of_mem (show jacobiMap (transform z)∈{B | B.PosDef} from hpd)]
  simp only [jacobiMap,transform_t,transform_s]
  change ENNReal.ofReal ((∏ i,(t i)^(diagShape α a i-1))*(∏ i,(s i)^(offShape α i-1))*
      Real.exp (-(∑ i,t i)-∑ i,s i)/(diagNormalizer n α a*offNormalizer n α))=
    ENNReal.ofReal (∏ i : Fin n,t i.castSucc)*
      (ENNReal.ofReal ((∏ i,(r i)^(offShape α i-1))*Real.exp (-hermiteEnergy d/2-∑ i,r i)/
         (normalNormalizer n*offNormalizer n α))*
       ENNReal.ofReal (normalNormalizer n/diagNormalizer n α a*
         (betaHermiteMatrix n d r).det^(laguerrePower n α a)*
         Real.exp (-(betaHermiteMatrix n d r).trace+((betaHermiteMatrix n d r)^2).trace/2)))
  have hdet : (betaHermiteMatrix n d r).det=∏ i,t i := by
    rw [← betaLaguerreB_gram (fun i=>(ht i).le) (fun i=>(hs i).le),
      betaLaguerreB_gram_det (fun i=>(ht i).le)]
  have htr : (betaHermiteMatrix n d r).trace=(∑ i,t i)+∑ i,s i := by
    rw [hermiteMatrix_trace,lagDiag_sum]
  have htr2 : ((betaHermiteMatrix n d r)^2).trace=hermiteEnergy d+2*∑ i,r i :=
    hermiteMatrix_trace_sq d r (fun i=>(hr i).le)
  rw [hdet,htr,htr2,lag_powers α a t s ht hs,
    ← ENNReal.ofReal_mul (div_nonneg
      (mul_nonneg (Finset.prod_nonneg fun i _=>Real.rpow_nonneg (hr i).le _) (Real.exp_pos _).le)
      (mul_nonneg (normalNormalizer_pos n).le (offNormalizer_pos hα).le)),
    ← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _=>(ht i.castSucc).le)]
  congr 1
  have he : Real.exp (-(∑ i,t i)-∑ i,s i)=
      Real.exp (-hermiteEnergy d/2-∑ i,r i)*
      Real.exp (-((∑ i,t i)+∑ i,s i)+(hermiteEnergy d+2*∑ i,r i)/2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he]
  field_simp [(normalNormalizer_pos n).ne',(diagNormalizer_pos hα ha).ne',(offNormalizer_pos hα).ne']
  <;> ring

def gramMap {n : ℕ} (z : Coord n→ℝ) :=
  betaLaguerreB n (tCoord z) (sCoord z)*(betaLaguerreB n (tCoord z) (sCoord z))ᵀ

theorem continuous_gramMap (n : ℕ) : Continuous (gramMap (n:=n)) := by
  have h : Continuous (fun z : Coord n→ℝ=>betaLaguerreB n (tCoord z) (sCoord z)) :=
    (continuous_betaLaguerreB n).comp (continuous_split n)
  unfold gramMap
  fun_prop

def betaLaguerreMatrixLaw (α a : ℝ) (n : ℕ) : Measure (Matrix (Fin (n+1)) (Fin (n+1)) ℝ) :=
  Measure.map gramMap (lagEntryLaw n α a)

theorem betaLaguerreMatrixLaw_probability {n : ℕ} {α a : ℝ} (hα : 0<α) (ha : (n:ℝ)*α<a) :
    IsProbabilityMeasure (betaLaguerreMatrixLaw α a n) := by
  haveI := lagEntryLaw_probability hα ha
  exact (Measure.isProbabilityMeasure_map_iff (continuous_gramMap n).measurable.aemeasurable).2 inferInstance

theorem lagEntryLaw_ae_pos {n : ℕ} {α a : ℝ} (hα : 0<α) (ha : (n:ℝ)*α<a) :
    ∀ᵐ z ∂lagEntryLaw n α a,z∈positiveDomain n := by
  rw [lagEntryLaw_density hα ha,ae_iff,show {z : Coord n→ℝ | z∉positiveDomain n}=(positiveDomain n)ᶜ by rfl,
    withDensity_apply _ (measurableSet_positiveDomain n).compl]
  rw [setLIntegral_congr_fun (g:=fun _=>0) (measurableSet_positiveDomain n).compl]
  · simp
  · intro z hz;exact lagEntryPDF_zero hz

theorem gramMap_ae_jacobi {n : ℕ} {α a : ℝ} (hα : 0<α) (ha : (n:ℝ)*α<a) :
    gramMap (n:=n)=ᵐ[lagEntryLaw n α a] jacobiMap∘transform := by
  filter_upwards [lagEntryLaw_ae_pos hα ha] with z hz
  exact betaLaguerreB_gram (fun i=>(hz (Sum.inl i)).le) (fun i=>(hz (Sum.inr i)).le)

/-- The exact native matrix Radon–Nikodym tilt: only determinant and
the first two trace powers appear, with the positive-definite domain. -/
theorem betaLaguerreMatrixLaw_tilt {n : ℕ} {α a : ℝ} (hα : 0<α) (ha : (n:ℝ)*α<a) :
    betaLaguerreMatrixLaw α a n=(betaHermiteMatrixLaw α n).withDensity (matrixTilt α a) := by
  rw [betaLaguerreMatrixLaw,Measure.map_congr (gramMap_ae_jacobi hα ha),← hermite_matrix_of_entries hα]
  apply Measure.ext_of_lintegral
  intro f hf
  have hF : Measurable (fun z : Coord n→ℝ=>hermiteEntryPDF α z*
      (matrixTilt α a (jacobiMap z)*f (jacobiMap z))) :=
    (measurable_hermiteEntryPDF n α).mul (((measurable_matrixTilt α a).comp (continuous_jacobiMap n).measurable).mul
      (hf.comp (continuous_jacobiMap n).measurable))
  rw [lintegral_map hf ((continuous_jacobiMap n).comp (continuous_transform n)).measurable,
    lagEntryLaw_density hα ha]
  change (∫⁻ z : Coord n→ℝ,f (jacobiMap (transform z)) ∂(volume.withDensity (lagEntryPDF α a)))=_
  have h1 : Measurable (fun z : Coord n→ℝ=>f (jacobiMap (transform z))) :=
    hf.comp ((continuous_jacobiMap n).comp (continuous_transform n)).measurable
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_lagEntryPDF n α a) h1,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_matrixTilt α a) hf]
  have h2 : Measurable (fun A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ=>matrixTilt α a A*f A) :=
    (measurable_matrixTilt α a).mul hf
  change _=∫⁻ A,(fun A=>matrixTilt α a A*f A) A ∂Measure.map jacobiMap (hermiteEntryLaw n α)
  rw [lintegral_map h2 (continuous_jacobiMap n).measurable,hermiteEntryLaw_density hα]
  have h3 : Measurable (fun z : Coord n→ℝ=>matrixTilt α a (jacobiMap z)*f (jacobiMap z)) :=
    h2.comp (continuous_jacobiMap n).measurable
  change _=∫⁻ z,(fun z=>matrixTilt α a (jacobiMap z)*f (jacobiMap z)) z ∂volume.withDensity (hermiteEntryPDF α)
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_hermiteEntryPDF n α) h3]
  change (∫⁻ z,lagEntryPDF α a z*f (jacobiMap (transform z)))=
    ∫⁻ z,hermiteEntryPDF α z*(matrixTilt α a (jacobiMap z)*f (jacobiMap z))
  let F := fun z : Coord n→ℝ=>hermiteEntryPDF α z*(matrixTilt α a (jacobiMap z)*f (jacobiMap z))
  have hchange:=lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (volume:Measure (Coord n→ℝ)) (measurableSet_positiveDomain n)
    (fun z _=>(hasFDerivAt_transform z).hasFDerivWithinAt) (transform_injOn n) F
  rw [transform_image] at hchange
  change _=∫⁻ z,F z
  have hR : (∫⁻ z,F z)=∫⁻ z in positiveJacobi n,F z := by
    rw [← lintegral_indicator (measurableSet_positiveJacobi n)]
    apply lintegral_congr
    intro z
    by_cases hz : z∈positiveJacobi n
    · simp [hz]
    · rw [Set.indicator_of_notMem hz]
      by_cases hp : (jacobiMap z).PosDef
      · obtain ⟨i,hi⟩ : ∃ i,¬0<sCoord z i := by simpa [positiveJacobi,hp,not_forall] using hz
        simp [F,hermiteEntryPDF_zero hi]
      · simp [F,matrixTilt,hp]
  rw [hR,hchange,← lintegral_indicator (measurableSet_positiveDomain n)]
  apply lintegral_congr
  intro z
  by_cases hz : z∈positiveDomain n
  · rw [Set.indicator_of_mem hz,lag_density_transform hα ha hz]
    simp only [F]
    ac_rfl
  · simp [hz,lagEntryPDF_zero hz]


end
end TruthMines.Core.Probability.GaussianSpectral.Laguerre
