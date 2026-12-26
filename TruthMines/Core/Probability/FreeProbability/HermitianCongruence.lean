/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.HermitianWeyl
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Exact Hermitian volume congruence and affine change of variables -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Equiv Matrix MeasureTheory ProbabilityTheory Complex
open scoped BigOperators NNReal ENNReal ComplexOrder MatrixOrder
namespace TruthMines.Core.Probability.GaussianSpectral
open TruthMines.Core.Probability.ComplexGaussian
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter
open TruthMines.Core.MeasureTheory.GaugeTheory.CompactGraph

private theorem pi_volume_map_scale {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    (d : ι → ℝ) (hd : ∀ i, 0 < d i) :
    Measure.map (fun (x : ι → E) i => d i • x i) volume =
      ENNReal.ofReal ((∏ i, (d i)^Module.finrank ℝ E)⁻¹) • volume := by
  let k := Module.finrank ℝ E
  have hmap (i : ι) : Measure.map (fun x : E => d i • x) volume =
      ENNReal.ofReal ((d i ^ k)⁻¹) • volume := by
    rw [Measure.map_addHaar_smul _ (hd i).ne',abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (hd i).le _))]
  haveI (i : ι) : SigmaFinite (Measure.map (fun x : E => d i • x) volume) := by
    rw [hmap]
    change SigmaFinite ((Real.toNNReal ((d i ^ k)⁻¹)) • (volume : Measure E))
    infer_instance
  rw [volume_pi,Measure.pi_map_pi (fun i => (measurable_const_smul (d i)).aemeasurable)]
  simp_rw [hmap]
  haveI (i : ι) : SigmaFinite (ENNReal.ofReal ((d i ^ k)⁻¹) • (volume : Measure E)) := by
    change SigmaFinite ((Real.toNNReal ((d i ^ k)⁻¹)) • (volume : Measure E))
    infer_instance
  refine Measure.pi_eq (fun s hs => ?_)
  rw [Measure.smul_apply,Measure.pi_pi]
  simp only [Measure.smul_apply,smul_eq_mul,prod_mul_distrib,← prod_inv_distrib]
  congr 1
  exact ENNReal.ofReal_prod_of_nonneg (fun i _ => inv_nonneg.mpr (pow_nonneg (hd i).le _))

variable {N : ℕ}

private theorem coord_add (N : ℕ) (p q : HermitianCoords N) :
    hermitianFromCoords N (p+q) = hermitianFromCoords N p + hermitianFromCoords N q := by
  ext i j
  by_cases h:i=j
  · simp [hermitianFromCoords,h]
  · by_cases h':i<j
    · simp [hermitianFromCoords,h,h']
    · simp [hermitianFromCoords,h,h',map_add]

theorem hermitianVolume_map_add_right (H : Matrix (Fin N) (Fin N) ℂ) (hH : H.IsHermitian) :
    Measure.map (fun X => X+H) (hermitianVolume N) = hermitianVolume N := by
  let p := hermitianToCoords N H
  have hp : hermitianFromCoords N p = H := hermitianCoords_right_inv N H hH
  have hc : Measurable (hermitianFromCoords N) := (continuous_hermitianFromCoords N).measurable
  unfold hermitianVolume
  rw [Measure.map_map (by fun_prop) hc]
  have he : (fun X => X+H) ∘ hermitianFromCoords N = hermitianFromCoords N ∘ (fun q => q+p) := by
    funext q
    simp [Function.comp_apply,coord_add,hp]
  haveI : Measure.IsAddRightInvariant (volume : Measure (HermitianCoords N)) := by
    change Measure.IsAddRightInvariant ((volume : Measure (Fin N→ℝ)).prod (volume : Measure (HermitianUpper N→ℂ)))
    rw [volume_pi,volume_pi]
    infer_instance
  rw [he,← Measure.map_map hc (by fun_prop),map_add_right_eq_self (volume : Measure (HermitianCoords N)) p]

theorem hermitianVolume_map_unitary [NeZero N] (v : UN N) :
    Measure.map (fun H => v.val*H*v.valᴴ) (hermitianVolume N) = hermitianVolume N := by
  haveI : SigmaFinite (spectralVolume N) := by unfold spectralVolume; infer_instance
  let f : (Fin N→ℝ)×UN N → Matrix (Fin N) (Fin N) ℂ := fun p => orbitalDiagonal p.1 p.2
  let g : (Fin N→ℝ)×UN N → (Fin N→ℝ)×UN N := Prod.map id (v*·)
  have hf : Measurable f := (continuous_orbitalDiagonal N).measurable
  have hg : Measurable g := by unfold g; fun_prop
  rw [hermitianVolume_orbitalVolume,Measure.map_smul _ (by fun_prop),orbitalVolume]
  change _ • Measure.map (fun H => v.val*H*v.valᴴ) (Measure.map f _) = _ • Measure.map f _
  rw [Measure.map_map (by fun_prop) hf]
  have hcomp : (fun H => v.val*H*v.valᴴ) ∘ f = f ∘ g := by
    funext p
    simp [f,g,orbitalDiagonal,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  rw [hcomp,← Measure.map_map hf hg]
  have hprod : Measure.map g ((spectralVolume N).prod (unHaar N)) =
      (spectralVolume N).prod (unHaar N) := by
    change Measure.map (Prod.map id (v*·)) _ = _
    rw [← Measure.map_prod_map _ _ measurable_id (by fun_prop),Measure.map_id,map_mul_left_eq_self]
  rw [hprod]

private def diagonalScale (d : Fin N → ℝ) (p : HermitianCoords N) : HermitianCoords N :=
  (fun i => d i^2 * p.1 i, fun q => ((d q.val.1*d q.val.2):ℝ) • p.2 q)

private theorem continuous_diagonalScale (d : Fin N → ℝ) : Continuous (diagonalScale d) := by
  unfold diagonalScale
  fun_prop

private theorem diag_congr_coords (d : Fin N → ℝ) (p : HermitianCoords N) :
    realDiagonal d * hermitianFromCoords N p * realDiagonal d =
     hermitianFromCoords N (diagonalScale d p) := by
  ext i j
  simp only [realDiagonal,Matrix.mul_diagonal,Matrix.diagonal_mul,diagonalScale]
  by_cases h:i=j
  · subst j
    simp [hermitianFromCoords,pow_two,Complex.ofReal_mul]
    ring
  · by_cases h':i<j
    · simp [hermitianFromCoords,h,h',Complex.real_smul,Complex.ofReal_mul]
      ring
    · simp [hermitianFromCoords,h,h',Complex.real_smul,Complex.ofReal_mul,map_mul]
      ring

private theorem diagonalScale_volume (d : Fin N→ℝ) (hd : ∀ i,0<d i) :
    Measure.map (diagonalScale d) volume =
      ENNReal.ofReal (((∏ i,d i)^(2*N))⁻¹) • (volume : Measure (HermitianCoords N)) := by
  let f : (Fin N→ℝ)→(Fin N→ℝ) := fun p i => d i^2 • p i
  let g : (HermitianUpper N→ℂ)→(HermitianUpper N→ℂ) := fun p q => (d q.val.1*d q.val.2) • p q
  change Measure.map (Prod.map f g) (volume.prod volume) = _ • (volume.prod volume)
  rw [← Measure.map_prod_map _ _ (by unfold f; fun_prop) (by unfold g; fun_prop)]
  rw [show Measure.map f volume=ENNReal.ofReal ((∏ i,d i^2)⁻¹) • volume by
    simpa [f,Module.finrank_self] using (pi_volume_map_scale (E:=ℝ) (fun i=>d i^2) (by intro i; exact pow_pos (hd i) _))]
  rw [show Measure.map g volume=ENNReal.ofReal ((∏ q : HermitianUpper N,(d q.val.1*d q.val.2)^2)⁻¹) • volume by
    simpa [g,Complex.finrank_real_complex] using (pi_volume_map_scale (E:=ℂ) (fun q : HermitianUpper N=>d q.val.1*d q.val.2) (by intro q; exact mul_pos (hd q.val.1) (hd q.val.2)))]
  rw [Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,← ENNReal.ofReal_mul (by positivity),← mul_inv,hermitianDiagonalScalingProduct]

theorem hermitianVolume_map_diag (d : Fin N→ℝ) (hd : ∀ i,0<d i) :
    Measure.map (fun H => realDiagonal d * H * realDiagonal d) (hermitianVolume N) =
      ENNReal.ofReal (((∏ i,d i)^(2*N))⁻¹) • hermitianVolume N := by
  have hc : Measurable (hermitianFromCoords N) := (continuous_hermitianFromCoords N).measurable
  unfold hermitianVolume
  rw [Measure.map_map (by fun_prop) hc]
  have he : (fun H => realDiagonal d*H*realDiagonal d) ∘ hermitianFromCoords N =
      hermitianFromCoords N ∘ diagonalScale d := funext (diag_congr_coords d)
  rw [he,← Measure.map_map hc (continuous_diagonalScale d).measurable,diagonalScale_volume d hd,
    Measure.map_smul _ hc.aemeasurable]


theorem hermitianVolume_map_congruence [NeZero N] (C : Matrix (Fin N) (Fin N) ℂ) (hC : C.PosDef) :
    Measure.map (fun H => C*H*C) (hermitianVolume N) =
      ENNReal.ofReal ((C.det.re^(2*N))⁻¹) • hermitianVolume N := by
  let v : UN N := hC.1.eigenvectorUnitary
  let d : Fin N→ℝ := hC.1.eigenvalues
  have hd : ∀ i,0<d i := hC.eigenvalues_pos
  have hc : C=v.val*realDiagonal d*v.valᴴ := by
    rw [hC.1.spectral_theorem,Unitary.conjStarAlgAut_apply]
    rfl
  let f : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ := fun H=>v.valᴴ*H*v.val
  let g : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ := fun H=>realDiagonal d*H*realDiagonal d
  let h : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ := fun H=>v.val*H*v.valᴴ
  have hmf : Measurable f := by unfold f; fun_prop
  have hmg : Measurable g := by unfold g; fun_prop
  have hmh : Measurable h := by unfold h; fun_prop
  have he : (fun H=>C*H*C)=h∘g∘f := by
    funext H
    simp only [f,g,h,Function.comp_apply]
    rw [hc]
    noncomm_ring
  have hf : Measure.map f (hermitianVolume N) = hermitianVolume N := by
    have := hermitianVolume_map_unitary (star v)
    simpa [f,Matrix.star_eq_conjTranspose] using this
  have hv := hermitianVolume_map_unitary v
  change Measure.map h (hermitianVolume N)=hermitianVolume N at hv
  rw [he,← Measure.map_map hmh (hmg.comp hmf),← Measure.map_map hmg hmf,hf,
    hermitianVolume_map_diag d hd,Measure.map_smul _ hmh.aemeasurable,hv]
  have hdet : C.det.re=∏ i,d i := by
    rw [hC.1.det_eq_prod_eigenvalues]
    change (∏ i,(d i:ℂ)).re=∏ i,d i
    rw [← Complex.ofReal_prod]
    rfl
  rw [hdet]

theorem matrix_sqrt_posDef (S : Matrix (Fin N) (Fin N) ℂ) (hS : S.PosDef) :
    (CFC.sqrt S).PosDef := by
  have hs : 0≤S := hS.posSemidef.nonneg
  have hp := (CFC.sqrt_nonneg S).posSemidef
  refine hp.posDef_iff_det_ne_zero.mpr ?_
  intro hz
  have h := congrArg Matrix.det (CFC.sqrt_mul_sqrt_self S hs)
  rw [Matrix.det_mul,hz,zero_mul] at h
  exact (ne_of_gt hS.det_pos) h.symm

theorem hermitianVolume_map_sqrt_congruence [NeZero N]
    (S : Matrix (Fin N) (Fin N) ℂ) (hS : S.PosDef) :
    Measure.map (fun H=>CFC.sqrt S*H*CFC.sqrt S) (hermitianVolume N) =
      ENNReal.ofReal ((S.det.re^N)⁻¹) • hermitianVolume N := by
  let C := CFC.sqrt S
  have hC := matrix_sqrt_posDef S hS
  rw [hermitianVolume_map_congruence _ hC]
  have h : C.det*C.det=S.det := by rw [← Matrix.det_mul,CFC.sqrt_mul_sqrt_self _ hS.posSemidef.nonneg]
  have hre : C.det.re^2=S.det.re := by
    have hz : C.det.im=0 := (Complex.pos_iff.mp hC.det_pos).2.symm
    have h' := congrArg Complex.re h
    change (C.det*C.det).re=S.det.re at h'
    rw [Complex.mul_re,hz,zero_mul,sub_zero] at h'
    simpa [pow_two] using h'
  change ENNReal.ofReal ((C.det.re^(2*N))⁻¹) • hermitianVolume N = _
  rw [pow_mul,hre]


theorem hermitianVolume_pair_shear (F : Matrix (Fin N) (Fin N) ℂ×Matrix (Fin N) (Fin N) ℂ→ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ p, F p ∂(hermitianVolume N).prod (hermitianVolume N)) =
     ∫⁻ S,∫⁻ X,F (X,S-X) ∂hermitianVolume N ∂hermitianVolume N := by
  haveI := hermitianVolume_sigmaFinite N
  rw [lintegral_prod _ hF.aemeasurable]
  calc
    _ = ∫⁻ X,∫⁻ S,F (X,S-X) ∂hermitianVolume N ∂hermitianVolume N := by
      apply lintegral_congr_ae
      filter_upwards [hermitianVolume_ae_hermitian N] with X hx
      have he : Measure.map (fun S : Matrix (Fin N) (Fin N) ℂ=>S-X) (hermitianVolume N)=hermitianVolume N := by
        simpa [sub_eq_add_neg] using hermitianVolume_map_add_right (-X) hx.neg
      have hm : Measurable (fun Y : Matrix (Fin N) (Fin N) ℂ=>F (X,Y)) := by fun_prop
      rw [← lintegral_map hm (show Measurable (fun S : Matrix (Fin N) (Fin N) ℂ=>S-X) by fun_prop),he]
    _ = _ := lintegral_lintegral_swap (by fun_prop)

theorem hermitianVolume_sqrt_congruence_lintegral [NeZero N] (S : Matrix (Fin N) (Fin N) ℂ)
    (hS : S.PosDef) (F : Matrix (Fin N) (Fin N) ℂ→ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ X,F X ∂hermitianVolume N) =
      ENNReal.ofReal (S.det.re^N)*∫⁻ Z,F (CFC.sqrt S*Z*CFC.sqrt S) ∂hermitianVolume N := by
  have hp : 0<S.det.re^N := pow_pos (Complex.pos_iff.mp hS.det_pos).1 _
  rw [← lintegral_map hF (show Measurable (fun Z : Matrix (Fin N) (Fin N) ℂ=>CFC.sqrt S*Z*CFC.sqrt S) by fun_prop),
    hermitianVolume_map_sqrt_congruence S hS,lintegral_smul_measure,smul_eq_mul,
    ENNReal.ofReal_inv_of_pos hp,← mul_assoc,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top,one_mul]
/-- The ordinary nonsingular matrix inverse is Borel measurable on all square complex matrices. -/
theorem matrix_inv_measurable (N : ℕ) : Measurable (Inv.inv : Matrix (Fin N) (Fin N) ℂ→Matrix (Fin N) (Fin N) ℂ) := by
  have hAdj : Measurable (Matrix.adjugate : Matrix (Fin N) (Fin N) ℂ→Matrix (Fin N) (Fin N) ℂ) := by
    refine Measurable.of_eval_matrix _ (fun i j=>?_ )
    simp_rw [Matrix.adjugate_apply]
    have hR : Measurable (fun M : Matrix (Fin N) (Fin N) ℂ=>M.updateRow j (Pi.single i 1)) := by
      refine Measurable.of_eval_matrix _ (fun r k=>?_ )
      by_cases hr : r=j
      · subst r
        simp only [Matrix.updateRow_self]
        exact measurable_const
      · simp only [Matrix.updateRow_ne hr]
        fun_prop
    exact (show Measurable (Matrix.det : Matrix (Fin N) (Fin N) ℂ→ℂ) by fun_prop).comp hR
  have he : (Inv.inv : Matrix (Fin N) (Fin N) ℂ→Matrix (Fin N) (Fin N) ℂ) = fun M=>M.det⁻¹ • M.adjugate := by
    funext M
    rw [Matrix.inv_def,Ring.inverse_eq_inv]
  rw [he]
  fun_prop

end TruthMines.Core.Probability.GaussianSpectral
