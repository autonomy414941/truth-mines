/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.HermitianCongruence
public import TruthMines.Core.Probability.FreeProbability.HermitianGamma
public import TruthMines.Core.Probability.FreeProbability.WishartRectangularLaw
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Measurable

/-! # The Gaussian polar row frame and its exact Haar-Stiefel law -/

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

def rectangularGaussianLaw (N M : ℕ) : Measure (Matrix (Fin N) (Fin M) ℂ) :=
  Measure.map (rectangularMatrix N M) (iidComplexGaussian (Fin N×Fin M))

private def flattenMatrix (N M : ℕ) (W : Matrix (Fin N) (Fin M) ℂ) : Fin N×Fin M→ℂ :=
  fun p=>W p.1 p.2

private theorem flattenMatrix_measurable (N M : ℕ) : Measurable (flattenMatrix N M) := by
  unfold flattenMatrix
  fun_prop

theorem rectangularMatrix_measurable (N M : ℕ) : Measurable (rectangularMatrix N M) := by
  unfold rectangularMatrix
  fun_prop

theorem rectangularGaussianLaw_rows (N M : ℕ) :
    rectangularGaussianLaw N M=Measure.pi (fun _ : Fin N=>iidComplexGaussian (Fin M)) := by
  haveI : IsProbabilityMeasure (cGaussian 1) := cGaussian_probability zero_lt_one
  let μ : Measure (Matrix (Fin N) (Fin M) ℂ) := Measure.pi (fun _ : Fin N=>iidComplexGaussian (Fin M))
  have h : Measure.map (flattenMatrix N M) μ=iidComplexGaussian (Fin N×Fin M) := by
    unfold iidComplexGaussian
    symm
    apply Measure.pi_eq
    intro s hs
    rw [Measure.map_apply (flattenMatrix_measurable N M) (MeasurableSet.univ_pi hs)]
    have he : (flattenMatrix N M) ⁻¹' (Set.univ.pi s)=Set.univ.pi (fun i=>Set.univ.pi (fun j=>s (i,j))) := by
      ext W
      change (flattenMatrix N M W ∈ Set.univ.pi s) ↔ (fun i j=>W i j)∈Set.univ.pi (fun i=>Set.univ.pi (fun j=>s (i,j)))
      simp only [Set.mem_univ_pi,flattenMatrix]
      exact ⟨fun h i j=>h (i,j),fun h p=>h p.1 p.2⟩
    rw [he]
    change Measure.pi (fun _ : Fin N=>iidComplexGaussian (Fin M)) _=_
    rw [Measure.pi_pi]
    simp_rw [iidComplexGaussian,Measure.pi_pi]
    exact (Fintype.prod_prod_type (fun p : Fin N×Fin M=>(cGaussian 1) (s p))).symm
  unfold rectangularGaussianLaw
  rw [← h,Measure.map_map (rectangularMatrix_measurable N M) (flattenMatrix_measurable N M)]
  change Measure.map ((rectangularMatrix N M)∘(flattenMatrix N M)) μ=μ
  rw [show (rectangularMatrix N M)∘(flattenMatrix N M)=id by rfl,Measure.map_id]

theorem rectangularGaussianLaw_map_right_unitary (N M : ℕ) (u : UN M) :
    Measure.map (fun W=>W*u.val) (rectangularGaussianLaw N M)=rectangularGaussianLaw N M := by
  rw [rectangularGaussianLaw_rows]
  let f : (Fin M→ℂ)→(Fin M→ℂ) := fun z=>(Matrix.UnitaryGroup.transpose u).val *ᵥ z
  have hf : Measurable f := by unfold f Matrix.mulVec dotProduct; fun_prop
  have hmap : Measure.map f (iidComplexGaussian (Fin M))=iidComplexGaussian (Fin M) :=
    iidComplexGaussian_unitary (Matrix.UnitaryGroup.transpose u)
  haveI : SigmaFinite (Measure.map f (iidComplexGaussian (Fin M))) := by rw [hmap]; infer_instance
  have he : (fun W : Matrix (Fin N) (Fin M) ℂ=>W*u.val) = (fun W i=>f (W i)) := by
    funext W i j
    simp [f,Matrix.UnitaryGroup.transpose,Matrix.mul_apply,Matrix.mulVec,dotProduct,mul_comm]
  rw [he]
  change Measure.map (fun (W:Fin N→Fin M→ℂ) i=>f (W i)) (Measure.pi (fun _ : Fin N=>iidComplexGaussian (Fin M))) = _
  rw [Measure.pi_map_pi (fun _=>hf.aemeasurable)]
  simp_rw [hmap]

def firstRows {N M : ℕ} (h : N≤M) (U : Matrix (Fin M) (Fin M) ℂ) :
    Matrix (Fin N) (Fin M) ℂ := fun i j=>U (Fin.castLE h i) j

theorem firstRows_mul {N M : ℕ} (h : N≤M) (A B : Matrix (Fin M) (Fin M) ℂ) :
    firstRows h (A*B)=firstRows h A*B := by
  rfl

theorem firstRows_unitary {N M : ℕ} (h : N≤M) (u : UN M) :
    firstRows h u.val*(firstRows h u.val)ᴴ=1 := by
  ext i j
  have hh : u.val*u.valᴴ=1 := Unitary.mul_star_self_of_mem u.prop
  have he := congrArg (fun A : Matrix (Fin M) (Fin M) ℂ=>A (Fin.castLE h i) (Fin.castLE h j)) hh
  simpa [firstRows,Matrix.mul_apply,Matrix.one_apply] using he

theorem exists_firstRows_unitary {N M : ℕ} (h : N≤M) (Q : Matrix (Fin N) (Fin M) ℂ)
    (hQ : Q*Qᴴ=1) : ∃ u : UN M, firstRows h u.val=Q := by
  classical
  let E:=EuclideanSpace ℂ (Fin M)
  let s : Set (Fin M):={i | i.val<N}
  let v : Fin M→E := fun i=>if hi : i.val<N then WithLp.toLp 2 (fun j=>star (Q ⟨i.val,hi⟩ j)) else 0
  have hv : Orthonormal ℂ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro i j
    let a : Fin N := ⟨i.val.val,i.prop⟩
    let b : Fin N := ⟨j.val.val,j.prop⟩
    have ha : i.val.val<N := i.prop
    have hb : j.val.val<N := j.prop
    have hab : a=b ↔ i=j := by
      constructor
      · intro hh; apply Subtype.ext; apply Fin.ext; exact congrArg (fun k : Fin N=>k.val) hh
      · intro hh; subst j; rfl
    have hq := congrFun (congrFun hQ a) b
    change (∑ k,Q a k*star (Q b k))=(1:Matrix (Fin N) (Fin N) ℂ) a b at hq
    change inner ℂ (v i.val) (v j.val) = _
    rw [show v i.val=WithLp.toLp 2 (fun k=>star (Q a k)) by simp [v,ha,a],
      show v j.val=WithLp.toLp 2 (fun k=>star (Q b k)) by simp [v,hb,b],EuclideanSpace.inner_toLp_toLp]
    simpa [dotProduct,mul_comm,Matrix.one_apply,hab] using hq
  obtain ⟨b,hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp [E])
  let U : Matrix (Fin M) (Fin M) ℂ := fun i j=>star (b i j)
  have hUeq : U=b.toBasis.toMatrix (EuclideanSpace.basisFun (Fin M) ℂ) := by
    ext i j
    rw [Module.Basis.toMatrix_apply]
    change star (b i j)=(b.repr (EuclideanSpace.basisFun (Fin M) ℂ j)) i
    rw [b.repr_apply_apply,EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_right]
    simp
  have hU : U∈Matrix.unitaryGroup (Fin M) ℂ := by
    rw [hUeq]
    exact b.toMatrix_orthonormalBasis_mem_unitary (EuclideanSpace.basisFun (Fin M) ℂ)
  refine ⟨⟨U,hU⟩,?_⟩
  ext i j
  have hi : (Fin.castLE h i)∈s := i.isLt
  change star (b (Fin.castLE h i) j)=Q i j
  rw [hb _ hi]
  simp [v,i.isLt]

theorem rectangularGaussianLaw_probability (N M : ℕ) : IsProbabilityMeasure (rectangularGaussianLaw N M) := by
  unfold rectangularGaussianLaw
  exact (Measure.isProbabilityMeasure_map_iff (rectangularMatrix_measurable N M).aemeasurable).mpr inferInstance

def rectGram {N M : ℕ} (W : Matrix (Fin N) (Fin M) ℂ) : Matrix (Fin N) (Fin N) ℂ := W*Wᴴ

theorem rectGram_measurable (N M : ℕ) : Measurable (rectGram (N:=N) (M:=M)) := by
  have hI : Continuous (id : Matrix (Fin N) (Fin M) ℂ→Matrix (Fin N) (Fin M) ℂ) := continuous_id
  exact (hI.matrix_mul hI.matrix_conjTranspose).measurable

theorem rectangularGaussianLaw_gram (N M : ℕ) :
    Measure.map rectGram (rectangularGaussianLaw N M)=standardWishartLaw N M := by
  unfold rectangularGaussianLaw standardWishartLaw
  rw [Measure.map_map (rectGram_measurable N M) (rectangularMatrix_measurable N M)]
  rfl

theorem rectangularGaussianLaw_ae_gram_posDef (N M : ℕ) [NeZero N] (h : N≤M) :
    ∀ᵐ W ∂rectangularGaussianLaw N M,(rectGram W).PosDef := by
  have he := standardWishartLaw_gammaMatrixLaw (M-N) N
  rw [Nat.sub_add_cancel h] at he
  have hp : MeasurePreserving rectGram (rectangularGaussianLaw N M) (standardWishartLaw N M) :=
    ⟨rectGram_measurable N M,rectangularGaussianLaw_gram N M⟩
  exact hp.quasiMeasurePreserving.ae (by rw [he]; exact gammaMatrixLaw_ae_posDef _ (by positivity) N)

def normalizedRectFrame {N M : ℕ} (W : Matrix (Fin N) (Fin M) ℂ) : Matrix (Fin N) (Fin M) ℂ :=
  (CFC.sqrt (rectGram W))⁻¹*W

open scoped Matrix.Norms.L2Operator in
@[fun_prop] theorem normalizedRectFrame_measurable (N M : ℕ) [NeZero N] :
    Measurable (normalizedRectFrame (N:=N) (M:=M)) := by
  unfold normalizedRectFrame
  have hs : Measurable (CFC.sqrt : Matrix (Fin N) (Fin N) ℂ→Matrix (Fin N) (Fin N) ℂ) := CFC.measurable_sqrt
  have hi := matrix_inv_measurable N
  have hC := hi.comp (hs.comp (rectGram_measurable N M))
  refine Measurable.of_eval_matrix _ (fun i j=>?_)
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ (fun k _=> (hC.eval_matrix (i:=i) (j:=k)).mul
    ((measurable_id : Measurable (id : Matrix (Fin N) (Fin M) ℂ→Matrix (Fin N) (Fin M) ℂ)).eval_matrix (i:=k) (j:=j)))

theorem normalizedRectFrame_orthonormal {N M : ℕ} (W : Matrix (Fin N) (Fin M) ℂ)
    (hW : (rectGram W).PosDef) :
    normalizedRectFrame W*(normalizedRectFrame W)ᴴ=1 := by
  let S:=rectGram W
  let C:=CFC.sqrt S
  have hC : C.PosDef := matrix_sqrt_posDef S hW
  have hi : C⁻¹.IsHermitian := hC.1.inv
  have hd : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det _).mp hC.isUnit
  change (C⁻¹ * W)*(C⁻¹*W)ᴴ=1
  rw [Matrix.conjTranspose_mul,hi.eq]
  calc
    _ = C⁻¹*S*C⁻¹ := by unfold S rectGram; simp [Matrix.mul_assoc]
    _ = C⁻¹*(C*C)*C⁻¹ := by rw [CFC.sqrt_mul_sqrt_self S hW.posSemidef.nonneg]
    _ = (C⁻¹*C)*(C*C⁻¹) := by simp [Matrix.mul_assoc]
    _ = _ := by rw [Matrix.nonsing_inv_mul _ hd,Matrix.mul_nonsing_inv _ hd,one_mul]

theorem normalizedRectFrame_right_unitary {N M : ℕ} (W : Matrix (Fin N) (Fin M) ℂ) (u : UN M) :
    normalizedRectFrame (W*u.val)=normalizedRectFrame W*u.val := by
  have he : rectGram (W*u.val)=rectGram W := by
    unfold rectGram
    rw [Matrix.conjTranspose_mul]
    change (W*u.val)*(u.valᴴ*Wᴴ)=W*Wᴴ
    have hu : u.val*u.valᴴ=1 := Unitary.mul_star_self_of_mem u.prop
    calc
      _ = (W*(u.val*u.valᴴ))*Wᴴ := by simp [Matrix.mul_assoc]
      _ = _ := by rw [hu,Matrix.mul_one]
  unfold normalizedRectFrame
  rw [he,Matrix.mul_assoc]

def rectangularFrameLaw (N M : ℕ) : Measure (Matrix (Fin N) (Fin M) ℂ) :=
  Measure.map normalizedRectFrame (rectangularGaussianLaw N M)

theorem rectangularFrameLaw_probability (N M : ℕ) [NeZero N] :
    IsProbabilityMeasure (rectangularFrameLaw N M) := by
  unfold rectangularFrameLaw
  haveI := rectangularGaussianLaw_probability N M
  exact (Measure.isProbabilityMeasure_map_iff (normalizedRectFrame_measurable N M).aemeasurable).mpr inferInstance

theorem rectangularFrameLaw_ae_orthonormal (N M : ℕ) [NeZero N] (h : N≤M) :
    ∀ᵐ Q ∂rectangularFrameLaw N M,Q*Qᴴ=1 := by
  have hp : MeasurePreserving normalizedRectFrame (rectangularGaussianLaw N M) (rectangularFrameLaw N M) :=
    ⟨normalizedRectFrame_measurable N M,rfl⟩
  rw [rectangularFrameLaw,ae_map_iff (normalizedRectFrame_measurable N M).aemeasurable
    (show MeasurableSet {Q : Matrix (Fin N) (Fin M) ℂ | Q*Qᴴ=1} from
      (isClosed_eq (by fun_prop) continuous_const).measurableSet)]
  filter_upwards [rectangularGaussianLaw_ae_gram_posDef N M h] with W hW
  exact normalizedRectFrame_orthonormal W hW

theorem rectangularFrameLaw_map_right_unitary (N M : ℕ) [NeZero N] (u : UN M) :
    Measure.map (fun Q=>Q*u.val) (rectangularFrameLaw N M)=rectangularFrameLaw N M := by
  unfold rectangularFrameLaw
  have hm : Measurable (fun W : Matrix (Fin N) (Fin M) ℂ=>W*u.val) :=
    (continuous_id.matrix_mul continuous_const).measurable
  rw [Measure.map_map hm (normalizedRectFrame_measurable N M)]
  have he : (fun Q : Matrix (Fin N) (Fin M) ℂ=>Q*u.val)∘(normalizedRectFrame (N:=N) (M:=M)) =
      (normalizedRectFrame (N:=N) (M:=M))∘(fun W : Matrix (Fin N) (Fin M) ℂ=>W*u.val) := by
    funext W
    exact (normalizedRectFrame_right_unitary W u).symm
  change Measure.map ((fun Q : Matrix (Fin N) (Fin M) ℂ=>Q*u.val)∘(normalizedRectFrame (N:=N) (M:=M))) _=_
  rw [he,← Measure.map_map (normalizedRectFrame_measurable N M) hm,
    rectangularGaussianLaw_map_right_unitary N M u]


theorem firstRows_measurable {N M : ℕ} (h : N≤M) :
    Measurable (fun u : UN M=>firstRows h u.val) := by
  refine Measurable.of_eval_matrix _ (fun i j=>?_)
  exact (continuous_subtype_val.measurable : Measurable (fun u : UN M=>u.val)).eval_matrix

/-- The Gaussian polar row frame has the canonical Haar-Stiefel law.
No measurable choice of the unitary completion is needed: one may
average over Haar for each individual orthonormal row frame. -/
theorem rectangularFrameLaw_haar {N M : ℕ} [NeZero N] [NeZero M] (h : N≤M) :
    rectangularFrameLaw N M=Measure.map (fun u : UN M=>firstRows h u.val) (unHaar M) := by
  let μ:=rectangularFrameLaw N M
  haveI : IsProbabilityMeasure μ := rectangularFrameLaw_probability N M
  apply Measure.ext_of_lintegral
  intro F hF
  change (∫⁻ Q,F Q ∂μ)=_
  have hrow (u : UN M) : (∫⁻ Q,F (Q*u.val) ∂μ)=∫⁻ Q,F Q ∂μ := by
    have hm : Measurable (fun Q : Matrix (Fin N) (Fin M) ℂ=>Q*u.val) :=
      (continuous_id.matrix_mul continuous_const).measurable
    rw [← lintegral_map hF hm,rectangularFrameLaw_map_right_unitary N M u]
  have hpair : Measurable (fun p : Matrix (Fin N) (Fin M) ℂ×UN M=>F (p.1*p.2.val)) := by
    apply hF.comp
    exact (continuous_fst.matrix_mul (continuous_subtype_val.comp continuous_snd)).measurable
  calc
    _ = ∫⁻ u : UN M,∫⁻ Q,F (Q*u.val) ∂μ ∂unHaar M := by
      simp_rw [hrow]
      rw [lintegral_const,measure_univ,mul_one]
    _ = ∫⁻ Q,∫⁻ u : UN M,F (Q*u.val) ∂unHaar M ∂μ := (lintegral_lintegral_swap hpair.aemeasurable).symm
    _ = ∫⁻ u : UN M,F (firstRows h u.val) ∂unHaar M := by
      have he : ∀ᵐ Q ∂μ,(∫⁻ u : UN M,F (Q*u.val) ∂unHaar M)=
           ∫⁻ u : UN M,F (firstRows h u.val) ∂unHaar M := by
        filter_upwards [rectangularFrameLaw_ae_orthonormal N M h] with Q hQ
        obtain ⟨v,hv⟩ := exists_firstRows_unitary h Q hQ
        rw [← hv]
        change (∫⁻ u : UN M,F (firstRows h (v*u).val) ∂unHaar M)=_
        exact lintegral_mul_left_eq_self (fun u : UN M=>F (firstRows h u.val)) v
      rw [lintegral_congr_ae he,lintegral_const,measure_univ,mul_one]
    _ = _ := (lintegral_map hF (firstRows_measurable h)).symm

theorem rectangularFrameLaw_fixed_frame {N M : ℕ} [NeZero N] [NeZero M] (h : N≤M)
    (E : Matrix (Fin N) (Fin M) ℂ) (hE : E*Eᴴ=1) :
    Measure.map (fun u : UN M=>E*u.val) (unHaar M)=rectangularFrameLaw N M := by
  obtain ⟨v,hv⟩ := exists_firstRows_unitary h E hE
  rw [rectangularFrameLaw_haar h,← hv]
  have he : (fun u : UN M=>firstRows h v.val*u.val) =
      (fun u : UN M=>firstRows h u.val)∘(v*·) := by rfl
  rw [he,← Measure.map_map (firstRows_measurable h) (by fun_prop),map_mul_left_eq_self]

end TruthMines.Core.Probability.GaussianSpectral
