/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.RectangularGaussianFrame
public import TruthMines.Core.Probability.FreeProbability.JacobiEigenvalueLaw

/-! # The Haar projection / double Wishart ratio and exact Jacobi law -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Equiv Matrix MeasureTheory ProbabilityTheory Complex
open scoped BigOperators NNReal ENNReal ComplexOrder MatrixOrder
namespace TruthMines.Core.Probability.GaussianSpectral
open TruthMines.Core.Probability.ComplexGaussian
open TruthMines.Core.Probability.GaussianWick
open TruthMines.Core.Probability.GaussianWick.Wishart
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter
open TruthMines.Core.MeasureTheory.GaugeTheory.CompactGraph

def leadingColumns {N P Q : ℕ} (W : Matrix (Fin N) (Fin (P+Q)) ℂ) : Matrix (Fin N) (Fin P) ℂ :=
  fun i j=>W i (Fin.castAdd Q j)

def trailingColumns {N P Q : ℕ} (W : Matrix (Fin N) (Fin (P+Q)) ℂ) : Matrix (Fin N) (Fin Q) ℂ :=
  fun i j=>W i (Fin.natAdd P j)

private theorem leadingColumns_measurable (N P Q : ℕ) :
    Measurable (leadingColumns (N:=N) (P:=P) (Q:=Q)) := by
  refine Measurable.of_eval_matrix _ (fun i j=>?_)
  exact measurable_id.eval_matrix

private theorem trailingColumns_measurable (N P Q : ℕ) :
    Measurable (trailingColumns (N:=N) (P:=P) (Q:=Q)) := by
  refine Measurable.of_eval_matrix _ (fun i j=>?_)
  exact measurable_id.eval_matrix

def splitGram {N P Q : ℕ} (W : Matrix (Fin N) (Fin (P+Q)) ℂ) :
    Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ :=
  (rectGram (leadingColumns W),rectGram (trailingColumns W))

@[fun_prop] theorem splitGram_measurable (N P Q : ℕ) : Measurable (splitGram (N:=N) (P:=P) (Q:=Q)) :=
  ((rectGram_measurable N P).comp (leadingColumns_measurable N P Q)).prodMk
    ((rectGram_measurable N Q).comp (trailingColumns_measurable N P Q))

theorem rectGram_split {N P Q : ℕ} (W : Matrix (Fin N) (Fin (P+Q)) ℂ) :
    rectGram W=(splitGram W).1+(splitGram W).2 := by
  ext i j
  simp only [rectGram,splitGram,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.add_apply,
    leadingColumns,trailingColumns]
  exact Fin.sum_univ_add _

private def splitCoords (N P Q : ℕ) (z : Fin N×Fin (P+Q)→ℂ) :
    ((Fin N×Fin P)→ℂ)×((Fin N×Fin Q)→ℂ) :=
  (fun p=>z (p.1,Fin.castAdd Q p.2),fun p=>z (p.1,Fin.natAdd P p.2))

private theorem splitCoords_preserving (N P Q : ℕ) :
    MeasurePreserving (splitCoords N P Q) (iidComplexGaussian (Fin N×Fin (P+Q)))
      ((iidComplexGaussian (Fin N×Fin P)).prod (iidComplexGaussian (Fin N×Fin Q))) := by
  haveI : IsProbabilityMeasure (cGaussian 1) := cGaussian_probability zero_lt_one
  let e : Fin N×Fin (P+Q) ≃ (Fin N×Fin P)⊕(Fin N×Fin Q) :=
    (Equiv.prodCongr (Equiv.refl (Fin N)) finSumFinEquiv.symm).trans
      (Equiv.prodSumDistrib (Fin N) (Fin P) (Fin Q))
  let f := MeasurableEquiv.piCongrLeft (fun _ : (Fin N×Fin P)⊕(Fin N×Fin Q)=>ℂ) e
  let g := MeasurableEquiv.sumPiEquivProdPi (fun _ : (Fin N×Fin P)⊕(Fin N×Fin Q)=>ℂ)
  have hf : MeasurePreserving f (iidComplexGaussian (Fin N×Fin (P+Q)))
      (iidComplexGaussian ((Fin N×Fin P)⊕(Fin N×Fin Q))) :=
    measurePreserving_piCongrLeft (fun _=>cGaussian 1) e
  have hg : MeasurePreserving g (iidComplexGaussian ((Fin N×Fin P)⊕(Fin N×Fin Q)))
    ((iidComplexGaussian (Fin N×Fin P)).prod (iidComplexGaussian (Fin N×Fin Q))) :=
    measurePreserving_sumPiEquivProdPi (fun _=>cGaussian 1)
  have he : splitCoords N P Q=g∘f := by
    funext z
    apply Prod.ext
    · funext p
      change z (p.1,Fin.castAdd Q p.2)=f z (Sum.inl p)
      have he' : e (p.1,Fin.castAdd Q p.2)=Sum.inl p := by simp [e]
      rw [← he']
      exact (MeasurableEquiv.piCongrLeft_apply_apply e (β:=fun _=>ℂ) z (p.1,Fin.castAdd Q p.2)).symm
    · funext p
      change z (p.1,Fin.natAdd P p.2)=f z (Sum.inr p)
      have he' : e (p.1,Fin.natAdd P p.2)=Sum.inr p := by simp [e]
      rw [← he']
      exact (MeasurableEquiv.piCongrLeft_apply_apply e (β:=fun _=>ℂ) z (p.1,Fin.natAdd P p.2)).symm
  rw [he]
  exact hg.comp hf

theorem rectangularGaussianLaw_splitGram (N P Q : ℕ) :
    Measure.map splitGram (rectangularGaussianLaw N (P+Q)) =
      (standardWishartLaw N P).prod (standardWishartLaw N Q) := by
  have hP : Measurable (standardWishart N P) := (rectGram_measurable N P).comp (rectangularMatrix_measurable N P)
  have hQ : Measurable (standardWishart N Q) := (rectGram_measurable N Q).comp (rectangularMatrix_measurable N Q)
  unfold rectangularGaussianLaw standardWishartLaw
  rw [Measure.map_map (splitGram_measurable N P Q) (rectangularMatrix_measurable N (P+Q))]
  have he : (splitGram (N:=N) (P:=P) (Q:=Q))∘rectangularMatrix N (P+Q) =
      Prod.map (standardWishart N P) (standardWishart N Q)∘splitCoords N P Q := rfl
  rw [he,← Measure.map_map (hP.prodMap hQ) (splitCoords_preserving N P Q).measurable,
    (splitCoords_preserving N P Q).map_eq,← Measure.map_prod_map _ _ hP hQ]

def coordinateProjection (P Q : ℕ) : Matrix (Fin (P+Q)) (Fin (P+Q)) ℂ :=
  Matrix.diagonal (fun i=>if i.val<P then 1 else 0)

theorem coordinateProjection_hermitian (P Q : ℕ) : (coordinateProjection P Q).IsHermitian := by
  unfold coordinateProjection
  rw [Matrix.IsHermitian,Matrix.diagonal_conjTranspose]
  congr 1
  funext i
  split_ifs with h
  · simp [h]
  · simp [h,le_of_not_gt h]

theorem coordinateProjection_idempotent (P Q : ℕ) :
    coordinateProjection P Q*coordinateProjection P Q=coordinateProjection P Q := by
  unfold coordinateProjection
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  split_ifs <;> simp

theorem coordinateProjection_rank (P Q : ℕ) : (coordinateProjection P Q).rank=P := by
  classical
  unfold coordinateProjection
  rw [Matrix.rank_diagonal]
  let e : {i : Fin (P+Q) // (if i.val<P then (1:ℂ) else 0)≠0} ≃ Fin P :=
    { toFun := fun i=>⟨i.val.val,by simpa using i.prop⟩
      invFun := fun i=>⟨Fin.castAdd Q i,by simp [i.isLt]⟩
      left_inv := by intro i; rfl
      right_inv := by intro i; rfl }
  simpa using Fintype.card_congr e

theorem leadingGram_eq_compression {N P Q : ℕ} (W : Matrix (Fin N) (Fin (P+Q)) ℂ) :
    rectGram (leadingColumns (P:=P) (Q:=Q) W) = W*coordinateProjection P Q*Wᴴ := by
  ext i j
  change (∑ k : Fin P,W i (Fin.castAdd Q k)*star (W j (Fin.castAdd Q k))) =
    ∑ k : Fin (P+Q),(W*coordinateProjection P Q) i k*star (W j k)
  unfold coordinateProjection
  simp_rw [Matrix.mul_diagonal]
  rw [Fin.sum_univ_add]
  have he (k : Fin Q) : ¬(Fin.natAdd P k).val<P := by simp
  simp [Fin.val_castAdd,Fin.val_natAdd,Fin.isLt,he]

theorem normalizedRectFrame_leadingGram {N P Q : ℕ}
    (W : Matrix (Fin N) (Fin (P+Q)) ℂ) :
    rectGram (leadingColumns (P:=P) (Q:=Q) (normalizedRectFrame W))=(betaCollect (splitGram W)).2 := by
  let S:=rectGram W
  let C:=CFC.sqrt S
  have hC : C.IsHermitian := (CFC.sqrt_nonneg S).posSemidef.1
  have hh : C⁻¹.IsHermitian := hC.inv
  have hl : leadingColumns (P:=P) (Q:=Q) (normalizedRectFrame W)=C⁻¹*leadingColumns W := rfl
  rw [hl,rectGram,Matrix.conjTranspose_mul,hh.eq]
  change (C⁻¹*leadingColumns W)*((leadingColumns (P:=P) (Q:=Q) W)ᴴ*C⁻¹)=_
  have he : C⁻¹=(CFC.sqrt ((splitGram W).1+(splitGram W).2))⁻¹ := by
    change _=(CFC.sqrt _)⁻¹
    rw [← rectGram_split W]
  rw [he]
  unfold betaCollect splitGram rectGram
  simp [Matrix.mul_assoc]


/-- The compression of an independent uniformly rotated rank-P
projection by a fixed orthonormal row frame. -/
def haarProjectionCompression {N P Q : ℕ} (E : Matrix (Fin N) (Fin (P+Q)) ℂ) (u : UN (P+Q)) :
    Matrix (Fin N) (Fin N) ℂ :=
  (E*u.val)*coordinateProjection P Q*(E*u.val)ᴴ

theorem haarProjectionCompression_measurable {N P Q : ℕ}
    (E : Matrix (Fin N) (Fin (P+Q)) ℂ) :
    Measurable (haarProjectionCompression (P:=P) (Q:=Q) E) := by
  have hE : Continuous (fun u : UN (P+Q)=>E*u.val) :=
    continuous_const.matrix_mul continuous_subtype_val
  exact ((hE.matrix_mul continuous_const).matrix_mul hE.matrix_conjTranspose).measurable

/-- Collins' exact Haar-projection / double-Wishart distribution theorem,
valid also for singular Wishart inputs (P or Q smaller than N).
Every fixed orthogonal N-dimensional corner is represented by the
arbitrary orthonormal row frame E. -/
theorem haarProjectionCompression_wishart_ratio {N P Q : ℕ} [NeZero N] [NeZero (P+Q)]
    (h : N≤P+Q) (E : Matrix (Fin N) (Fin (P+Q)) ℂ) (hE : E*Eᴴ=1) :
    Measure.map (haarProjectionCompression E) (unHaar (P+Q)) =
      Measure.map (fun p=> (betaCollect p).2)
        ((standardWishartLaw N P).prod (standardWishartLaw N Q)) := by
  let L : Matrix (Fin N) (Fin (P+Q)) ℂ→Matrix (Fin N) (Fin N) ℂ :=
    fun W=>rectGram (leadingColumns W)
  have hL : Measurable L := (rectGram_measurable N P).comp (leadingColumns_measurable N P Q)
  have hEmeas : Measurable (fun u : UN (P+Q)=>E*u.val) :=
    (continuous_const.matrix_mul continuous_subtype_val).measurable
  have hcomp : haarProjectionCompression E=L∘(fun u : UN (P+Q)=>E*u.val) := by
    funext u
    exact (leadingGram_eq_compression (E*u.val)).symm
  have hr : Measurable (fun p : Matrix (Fin N) (Fin N) ℂ×Matrix (Fin N) (Fin N) ℂ=>(betaCollect p).2) :=
    measurable_snd.comp (betaCollect_measurable N)
  rw [hcomp,← Measure.map_map hL hEmeas,rectangularFrameLaw_fixed_frame h E hE,rectangularFrameLaw,
    Measure.map_map hL (normalizedRectFrame_measurable N (P+Q))]
  have he : L∘(normalizedRectFrame (N:=N) (M:=P+Q))=(fun p=>(betaCollect p).2)∘(splitGram (N:=N) (P:=P) (Q:=Q)) :=
    funext normalizedRectFrame_leadingGram
  rw [he,← Measure.map_map hr (splitGram_measurable N P Q),rectangularGaussianLaw_splitGram]

theorem haarProjectionCompression_betaLaw {N P Q : ℕ} [NeZero N] [NeZero (P+Q)]
    (hp : N≤P) (hq : N≤Q) (E : Matrix (Fin N) (Fin (P+Q)) ℂ) (hE : E*Eᴴ=1) :
    Measure.map (haarProjectionCompression E) (unHaar (P+Q)) =
      betaMatrixLaw (((P-N:ℕ):ℝ)+1) (((Q-N:ℕ):ℝ)+1) N := by
  have h : N≤P+Q := by omega
  rw [haarProjectionCompression_wishart_ratio h E hE]
  have heP := standardWishartLaw_gammaMatrixLaw (P-N) N
  have heQ := standardWishartLaw_gammaMatrixLaw (Q-N) N
  rw [Nat.sub_add_cancel hp] at heP
  rw [Nat.sub_add_cancel hq] at heQ
  rw [heP,heQ]
  let a : ℝ := ((P-N:ℕ):ℝ)+1
  let b : ℝ := ((Q-N:ℕ):ℝ)+1
  have ha : 0<a := by unfold a; positivity
  have hb : 0<b := by unfold b; positivity
  have hN : (1:ℝ)≤N := by exact_mod_cast (NeZero.pos N)
  haveI := gammaMatrixLaw_probability (a+b+(N:ℝ)-1) (by linarith) N
  haveI := betaMatrixLaw_probability a b ha hb N
  change Measure.map (Prod.snd∘betaCollect) ((gammaMatrixLaw a N).prod (gammaMatrixLaw b N)) = _
  rw [← Measure.map_map measurable_snd (betaCollect_measurable N), matrixBetaGamma_collect_probability a b ha hb,
    Measure.map_snd_prod,measure_univ,one_smul]


theorem haarProjectionCompression_jacobi_spectral_law {N P Q : ℕ} [NeZero N] [NeZero (P+Q)]
    (hp : N≤P) (hq : N≤Q) (E : Matrix (Fin N) (Fin (P+Q)) ℂ) (hE : E*Eᴴ=1) :
    Measure.map spectralValues (Measure.map (haarProjectionCompression E) (unHaar (P+Q))) =
      Measure.map eigenvalueValues (jacobiEigenvalueLaw (((P-N:ℕ):ℝ)+1) (((Q-N:ℕ):ℝ)+1) N) := by
  rw [haarProjectionCompression_betaLaw hp hq E hE,betaMatrixLaw_spectral_law _ _ (by positivity) (by positivity)]

/-- Haar orbit of the canonical rank-P orthogonal projection. -/
def haarProjectionOrbit (P Q : ℕ) [NeZero (P+Q)] : Measure (Matrix (Fin (P+Q)) (Fin (P+Q)) ℂ) :=
  Measure.map (fun u : UN (P+Q)=>u.val*coordinateProjection P Q*u.valᴴ) (unHaar (P+Q))

theorem rotatedCoordinateProjection_properties (P Q : ℕ) (u : UN (P+Q)) :
    let A:=u.val*coordinateProjection P Q*u.valᴴ
    A.IsHermitian ∧ A*A=A ∧ A.rank=P := by
  dsimp
  have hu : u.valᴴ*u.val=1 := Matrix.UnitaryGroup.star_mul_self u
  have hd : IsUnit u.val.det := (Matrix.isUnit_iff_isUnit_det _).mp Unitary.isUnit_coe
  have hds : IsUnit u.valᴴ.det := by rw [Matrix.det_conjTranspose]; exact hd.star
  refine ⟨Matrix.isHermitian_mul_mul_conjTranspose _ (coordinateProjection_hermitian P Q),?_,?_⟩
  · calc
      _ = u.val*coordinateProjection P Q*(u.valᴴ*u.val)*coordinateProjection P Q*u.valᴴ := by noncomm_ring
      _ = _ := by rw [hu,Matrix.mul_one,Matrix.mul_assoc u.val,coordinateProjection_idempotent]
  · rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hds,Matrix.rank_mul_eq_right_of_isUnit_det _ _ hd,
      coordinateProjection_rank]

theorem haarProjectionOrbit_compression {N P Q : ℕ} [NeZero (P+Q)]
    (E : Matrix (Fin N) (Fin (P+Q)) ℂ) :
    Measure.map (fun A=>E*A*Eᴴ) (haarProjectionOrbit P Q)=Measure.map (haarProjectionCompression E) (unHaar (P+Q)) := by
  have h1 : Measurable (fun A : Matrix (Fin (P+Q)) (Fin (P+Q)) ℂ=>E*A*Eᴴ) :=
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).measurable
  have h2 : Measurable (fun u : UN (P+Q)=>u.val*coordinateProjection P Q*u.valᴴ) :=
    ((continuous_subtype_val.matrix_mul continuous_const).matrix_mul continuous_subtype_val.matrix_conjTranspose).measurable
  unfold haarProjectionOrbit
  rw [Measure.map_map h1 h2]
  congr 1
  funext u
  unfold haarProjectionCompression
  simp only [Function.comp_apply,Matrix.conjTranspose_mul]
  simp [Matrix.mul_assoc]


/-- Sum stability of all finite rectangular Wisharts, including
singular and zero-column inputs. -/
theorem independentWishart_sum_law (N P Q : ℕ) :
    Measure.map (fun p : Matrix (Fin N) (Fin N) ℂ×Matrix (Fin N) (Fin N) ℂ=>p.1+p.2)
      ((standardWishartLaw N P).prod (standardWishartLaw N Q))=standardWishartLaw N (P+Q) := by
  rw [← rectangularGaussianLaw_splitGram N P Q,
    Measure.map_map (by fun_prop) (splitGram_measurable N P Q)]
  have he : (fun p : Matrix (Fin N) (Fin N) ℂ×Matrix (Fin N) (Fin N) ℂ=>p.1+p.2)∘
      (splitGram (N:=N) (P:=P) (Q:=Q))=rectGram := funext fun W=>(rectGram_split W).symm
  rw [he,rectangularGaussianLaw_gram]

theorem independentWishart_ae_sum_posDef (N P Q : ℕ) [NeZero N] (h : N≤P+Q) :
    ∀ᵐ p ∂(standardWishartLaw N P).prod (standardWishartLaw N Q),(p.1+p.2).PosDef := by
  have he := standardWishartLaw_gammaMatrixLaw (P+Q-N) N
  rw [Nat.sub_add_cancel h] at he
  have hp : MeasurePreserving (fun p : Matrix (Fin N) (Fin N) ℂ×Matrix (Fin N) (Fin N) ℂ=>p.1+p.2)
      ((standardWishartLaw N P).prod (standardWishartLaw N Q)) (standardWishartLaw N (P+Q)) :=
    ⟨by fun_prop,independentWishart_sum_law N P Q⟩
  exact hp.quasiMeasurePreserving.ae (by rw [he]; exact gammaMatrixLaw_ae_posDef _ (by positivity) N)

end TruthMines.Core.Probability.GaussianSpectral
