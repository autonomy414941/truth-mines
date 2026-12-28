/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.HermitianCayleyCauchy
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import TruthMines.Core.Probability.FreeProbability.GaussianQuadraticCharacter

/-! # Real Hua–Pickrell laws on complex Hermitian matrices

The Hermitian Lebesgue measure here is the existing coordinate measure:
one real coordinate per diagonal entry and one complex coordinate per
strict upper-triangular entry. For real parameter s > -1/2 the rank-n
Hua–Pickrell law has density proportional to det(1 + H²)^(-(s+n)).
Bordering by a complex column and a real diagonal entry proves the exact
integral, Gamma normalizer, and all principal-corner consistency.

Reference: A. Borodin and G. Olshanski, *Infinite random matrices and
ergodic measures*, Comm. Math. Phys. 223 (2001), 87–123, Proposition 3.1
and formula (3.1), restricted to the real parameter. The complex-parameter
phase factors are not part of these statements.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open MeasureTheory MeasureTheory.Measure Real Complex Set Finset Matrix
open scoped ENNReal Real NNReal
namespace TruthMines.Core.Probability.GaussianSpectral

theorem gamma_lintegral_scale (q b : ℝ) (hq : 0<q) (hb : 0<b) :
    (∫⁻ t in Ioi (0:ℝ),ENNReal.ofReal (t^(q-1)*Real.exp (-b*t)))=
      ENNReal.ofReal (b^(-q)*Real.Gamma q) := by
  have h := _root_.integral_rpow_mul_exp_neg_mul_rpow (p:=1) (q:=q-1) (b:=b) (by norm_num) (by linarith) hb
  simp only [Real.rpow_one,sub_add_cancel,div_one,one_div_one,mul_one] at h
  have hi : IntegrableOn (fun t : ℝ=>t^(q-1)*Real.exp (-b*t)) (Ioi 0) := by
    apply Integrable.of_integral_ne_zero
    rw [h]
    positivity
  have hn : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioi 0),0≤t^(q-1)*Real.exp (-b*t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_nonneg _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn,h]

/-- Mellin integration of a known Gaussian-type Laplace integral. -/
theorem radial_rpow_lintegral_of_laplace {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (S : X→ℝ) (hS : Measurable S) (hSn : ∀ x,0≤S x) (d c q : ℝ) (hd : 0≤d) (hc : 0<c)
    (hq : d<q)
    (hLap : ∀ t>0,(∫⁻ x,ENNReal.ofReal (Real.exp (-t*S x)) ∂μ)=ENNReal.ofReal (c*t^(-d))) :
    (∫⁻ x,ENNReal.ofReal ((1+S x)^(-q)) ∂μ)=ENNReal.ofReal (c*Real.Gamma (q-d)/Real.Gamma q) := by
  have hq0 : 0<q := hd.trans_lt hq
  have hg := Real.Gamma_pos_of_pos hq0
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  let F : X×ℝ→ℝ≥0∞ := fun p=>ENNReal.ofReal (p.2^(q-1)*Real.exp (-p.2*(1+S p.1)))
  have hF : Measurable F := by
    unfold F
    fun_prop
  have h1 (x : X) : (∫⁻ t,F (x,t) ∂ν)=ENNReal.ofReal (Real.Gamma q)*ENNReal.ofReal ((1+S x)^(-q)) := by
    dsimp [ν,F]
    have hb : 0<1+S x := by linarith [hSn x]
    simp_rw [show ∀ t : ℝ,-t*(1+S x)=-(1+S x)*t from fun t=>by ring]
    rw [gamma_lintegral_scale q (1+S x) hq0 hb,← ENNReal.ofReal_mul hg.le,mul_comm]
  have h2 (t : ℝ) (ht : 0<t) : (∫⁻ x,F (x,t) ∂μ)=
      ENNReal.ofReal c*ENNReal.ofReal (t^(q-d-1)*Real.exp (-t)) := by
    have he (x : X) : F (x,t)=ENNReal.ofReal (t^(q-1)*Real.exp (-t))*
       ENNReal.ofReal (Real.exp (-t*S x)) := by
      dsimp [F]
      rw [← ENNReal.ofReal_mul (by positivity),mul_assoc,← Real.exp_add]
      congr 2
      ring
    simp_rw [he]
    rw [lintegral_const_mul'' _ (by fun_prop),hLap t ht,← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul hc.le]
    congr 1
    rw [show t^(q-1)*Real.exp (-t)*(c*t^(-d))=c*(t^(q-1)*t^(-d))*Real.exp (-t) by ring,
      ← Real.rpow_add ht,show q-1+ -d=q-d-1 by ring]
    ring
  have hswap := lintegral_lintegral_swap (μ:=μ) (ν:=ν) (f:=fun x t=>F (x,t)) hF.aemeasurable
  have e1 : (∫⁻ x,∫⁻ t,F (x,t) ∂ν ∂μ)=ENNReal.ofReal (Real.Gamma q)*
      (∫⁻ x,ENNReal.ofReal ((1+S x)^(-q)) ∂μ) := by
    simp_rw [h1]
    rw [lintegral_const_mul'' _ (by fun_prop)]
  have e2 : (∫⁻ t,∫⁻ x,F (x,t) ∂μ ∂ν)=ENNReal.ofReal c*ENNReal.ofReal (Real.Gamma (q-d)) := by
    calc
      _=∫⁻ t,ENNReal.ofReal c*ENNReal.ofReal (t^(q-d-1)*Real.exp (-t)) ∂ν := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact h2 t ht
      _=_ := by
        rw [lintegral_const_mul'' _ (by fun_prop)]
        change _*(∫⁻ t in Ioi (0:ℝ),ENNReal.ofReal (t^(q-d-1)*Real.exp (-t)))=_
        have hh := gamma_lintegral_scale (q-d) 1 (sub_pos.mpr hq) (by norm_num)
        simpa using congrArg (fun a : ℝ≥0∞=>ENNReal.ofReal c*a) hh
  rw [e1,e2] at hswap
  rw [← ENNReal.ofReal_mul hc.le] at hswap
  have hh := congrArg (fun a : ℝ≥0∞=>(ENNReal.ofReal (Real.Gamma q))⁻¹*a) hswap
  rw [← mul_assoc,ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr hg) ENNReal.ofReal_ne_top,one_mul,
    mul_comm,← div_eq_mul_inv,← ENNReal.ofReal_div_of_pos hg] at hh
  exact hh


private theorem real_gaussian_lintegral (t : ℝ) (ht : 0<t) :
    (∫⁻ x : ℝ,ENNReal.ofReal (Real.exp (-t*x^2)))=
      ENNReal.ofReal (Real.sqrt Real.pi*t^(-(1/2:ℝ))) := by
  have hi : Integrable (fun x : ℝ=>Real.exp (-t*x^2)) := by
    apply Integrable.of_integral_ne_zero
    rw [integral_gaussian]
    positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun x=>Real.exp_nonneg _),
    integral_gaussian,Real.sqrt_eq_rpow,Real.div_rpow Real.pi_pos.le ht.le,Real.rpow_neg ht.le,← Real.sqrt_eq_rpow,
    div_eq_mul_inv]

/-- Full real Student/Cauchy radial normalization for all q>1/2. -/
theorem real_cauchy_power_lintegral (q : ℝ) (hq : (1/2:ℝ)<q) :
    (∫⁻ x : ℝ,ENNReal.ofReal ((1+x^2)^(-q)))=
      ENNReal.ofReal (Real.sqrt Real.pi*Real.Gamma (q-1/2)/Real.Gamma q) := by
  exact radial_rpow_lintegral_of_laplace volume (fun x : ℝ=>x^2) (by fun_prop)
    (fun _=>sq_nonneg _) (1/2) (Real.sqrt Real.pi) q (by norm_num) (by positivity) hq real_gaussian_lintegral

private theorem complex_gaussian_exp_integral (t : ℝ) (ht : 0<t) :
    (∫ z : ℂ,Real.exp (-t*‖z‖^2))=Real.pi/t := by
  have h := Complex.integral_rpow_mul_exp_neg_mul_rpow (p:=2) (q:=0) (b:=t) (by norm_num) (by norm_num) ht
  simp only [Real.rpow_zero,one_mul,Real.rpow_two,zero_add,show -(2:ℝ)/2= -1 by norm_num,
    show (2:ℝ)/2=1 by norm_num,Real.rpow_neg_one,Real.Gamma_one,mul_one] at h
  rw [show (2:ℝ)*Real.pi/2=Real.pi by ring] at h
  simpa [div_eq_mul_inv] using h

private theorem complex_vectorGaussian_integral (n : ℕ) (t : ℝ) (ht : 0<t) :
    (∫ z : Fin n→ℂ,Real.exp (-t*∑ i,‖z i‖^2))=(Real.pi/t)^n := by
  simp_rw [mul_sum,Real.exp_sum]
  rw [integral_fintype_prod_volume_eq_pow (fun z : ℂ=>Real.exp (-t*‖z‖^2)),Fintype.card_fin,complex_gaussian_exp_integral t ht]

private theorem complex_vectorGaussian_lintegral (n : ℕ) (t : ℝ) (ht : 0<t) :
    (∫⁻ z : Fin n→ℂ,ENNReal.ofReal (Real.exp (-t*∑ i,‖z i‖^2)))=
      ENNReal.ofReal (Real.pi^n*t^(-(n:ℝ))) := by
  have hi : Integrable (fun z : Fin n→ℂ=>Real.exp (-t*∑ i,‖z i‖^2)) := by
    apply Integrable.of_integral_ne_zero
    rw [complex_vectorGaussian_integral n t ht]
    positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun _=>Real.exp_nonneg _),
    complex_vectorGaussian_integral n t ht,div_pow,Real.rpow_neg ht.le,Real.rpow_natCast,div_eq_mul_inv]

/-- The actual complex radial integral in arbitrary finite rank, all q>n. -/
theorem complex_vector_cauchy_power_lintegral (n : ℕ) (q : ℝ) (hq : (n:ℝ)<q) :
    (∫⁻ z : Fin n→ℂ,ENNReal.ofReal ((1+∑ i,‖z i‖^2)^(-q)))=
      ENNReal.ofReal (Real.pi^n*Real.Gamma (q-n)/Real.Gamma q) := by
  exact radial_rpow_lintegral_of_laplace volume (fun z : Fin n→ℂ=>∑ i,‖z i‖^2)
    (by fun_prop) (fun _=>Finset.sum_nonneg fun _ _=>sq_nonneg _) n (Real.pi^n) q
    (by positivity) (by positivity) hq (complex_vectorGaussian_lintegral n)


/-- Split the actual upper-triangular coordinate set into those already
in the principal corner and the new off-diagonal column. -/
def hermitianUpperLastEquiv (n : ℕ) : HermitianUpper n ⊕ Fin n ≃ HermitianUpper (n+1) where
  toFun p:=match p with
    | Sum.inl p=>⟨(p.val.1.castSucc,p.val.2.castSucc),by simpa using p.prop⟩
    | Sum.inr i=>⟨(i.castSucc,Fin.last n),by simp⟩
  invFun p:=if h : p.val.2.val<n then
      Sum.inl ⟨(⟨p.val.1.val,lt_trans p.prop h⟩,⟨p.val.2.val,h⟩),p.prop⟩
    else Sum.inr ⟨p.val.1.val,by have hp:=p.prop; have h2:=p.val.2.isLt; omega⟩
  left_inv p:=by
    cases p with
    | inl p =>
      simp only [Fin.val_castSucc, dif_pos p.val.2.isLt]
    | inr i => simp
  right_inv p:=by
    by_cases h:p.val.2.val<n
    · simp only [dif_pos h]
      apply Subtype.ext
      ext <;> rfl
    · simp only [dif_neg h]
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · apply Fin.ext
        have hp:=p.val.2.isLt
        simp
        omega

def upperBlockSplit (n : ℕ) : (HermitianUpper (n+1)→ℂ) ≃ᵐ ((HermitianUpper n→ℂ)×(Fin n→ℂ)) :=
  (MeasurableEquiv.piCongrLeft (fun _ : HermitianUpper n ⊕ Fin n=>ℂ) (hermitianUpperLastEquiv n).symm).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : HermitianUpper n ⊕ Fin n=>ℂ))

theorem upperBlockSplit_measurePreserving (n : ℕ) :
    MeasurePreserving (upperBlockSplit n) volume volume := by
  exact (volume_measurePreserving_sumPiEquivProdPi (fun _ : HermitianUpper n ⊕ Fin n=>ℂ)).comp
    (volume_measurePreserving_piCongrLeft (fun _ : HermitianUpper n ⊕ Fin n=>ℂ) (hermitianUpperLastEquiv n).symm)

abbrev HermitianIncrement (n : ℕ) := (Fin n→ℂ)×ℝ

def hermitianBlockSplit (n : ℕ) :
    HermitianCoords (n+1) ≃ᵐ ((HermitianCoords n)×HermitianIncrement n) := by
  let D := Fin n→ℝ
  let U := HermitianUpper n→ℂ
  let B := Fin n→ℂ
  let d := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1)=>ℝ) (Fin.last n)
  let a := d.prodCongr (upperBlockSplit n)
  let r : ((ℝ×D)×(U×B)) ≃ᵐ (ℝ×(D×(U×B))) := MeasurableEquiv.prodAssoc
  let r₂ : (ℝ×(D×(U×B))) ≃ᵐ ((D×(U×B))×ℝ) := MeasurableEquiv.prodComm
  let r₃ : ((D×U)×B) ≃ᵐ (D×(U×B)) := MeasurableEquiv.prodAssoc
  let r₄ := r₃.symm.prodCongr (MeasurableEquiv.refl ℝ)
  let r₅ : (((D×U)×B)×ℝ) ≃ᵐ ((D×U)×(B×ℝ)) := MeasurableEquiv.prodAssoc
  exact a.trans (r.trans (r₂.trans (r₄.trans r₅)))

theorem hermitianBlockSplit_measurePreserving (n : ℕ) :
    MeasurePreserving (hermitianBlockSplit n) volume volume := by
  unfold hermitianBlockSplit
  dsimp only
  have ha := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1)=>ℝ) (Fin.last n)).prod
    (upperBlockSplit_measurePreserving n)
  have h₁ := measurePreserving_prodAssoc (volume : Measure ℝ) (volume : Measure (Fin n→ℝ))
    (volume : Measure ((HermitianUpper n→ℂ)×(Fin n→ℂ)))
  have h₂ : MeasurePreserving Prod.swap
      (volume : Measure (ℝ×((Fin n→ℝ)×((HermitianUpper n→ℂ)×(Fin n→ℂ)))))
      (volume : Measure (((Fin n→ℝ)×((HermitianUpper n→ℂ)×(Fin n→ℂ)))×ℝ)) := measurePreserving_swap
  have h₃ := (measurePreserving_prodAssoc (volume : Measure (Fin n→ℝ))
    (volume : Measure (HermitianUpper n→ℂ)) (volume : Measure (Fin n→ℂ))).symm
  have h₄ := h₃.prod (MeasurePreserving.id (volume : Measure ℝ))
  have h₅ := measurePreserving_prodAssoc (volume : Measure (HermitianCoords n))
    (volume : Measure (Fin n→ℂ)) (volume : Measure ℝ)
  exact h₅.comp (h₄.comp (h₂.comp (h₁.comp ha)))


theorem hermitianBlockSplit_diag (n : ℕ) (p : HermitianCoords (n+1)) (i : Fin n) :
    (hermitianBlockSplit n p).1.1 i=p.1 i.castSucc := by
  change p.1 ((Fin.last n).succAbove i)=p.1 i.castSucc
  simp

theorem hermitianBlockSplit_upper (n : ℕ) (p : HermitianCoords (n+1)) (i j : Fin n) (h : i<j) :
    (hermitianBlockSplit n p).1.2 ⟨(i,j),h⟩=p.2 ⟨(i.castSucc,j.castSucc),by simpa using h⟩ := by
  change (MeasurableEquiv.piCongrLeft (fun _ : HermitianUpper n ⊕ Fin n=>ℂ) (hermitianUpperLastEquiv n).symm p.2) (Sum.inl ⟨(i,j),h⟩)=_
  have he := MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _ : HermitianUpper n ⊕ Fin n=>ℂ)
    (hermitianUpperLastEquiv n).symm p.2 (hermitianUpperLastEquiv n (Sum.inl ⟨(i,j),h⟩))
  rw [← show (hermitianUpperLastEquiv n) (Sum.inl ⟨(i,j),h⟩)=⟨(i.castSucc,j.castSucc),by simpa using h⟩ by rfl]
  simpa only [Equiv.symm_apply_apply] using he

theorem hermitianBlockSplit_vector (n : ℕ) (p : HermitianCoords (n+1)) (i : Fin n) :
    (hermitianBlockSplit n p).2.1 i=p.2 ⟨(i.castSucc,Fin.last n),by simp⟩ := by
  change (MeasurableEquiv.piCongrLeft (fun _ : HermitianUpper n ⊕ Fin n=>ℂ) (hermitianUpperLastEquiv n).symm p.2) (Sum.inr i)=_
  have he := MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _ : HermitianUpper n ⊕ Fin n=>ℂ)
    (hermitianUpperLastEquiv n).symm p.2 (hermitianUpperLastEquiv n (Sum.inr i))
  rw [← show (hermitianUpperLastEquiv n) (Sum.inr i)=⟨(i.castSucc,Fin.last n),by simp⟩ by rfl]
  simpa only [Equiv.symm_apply_apply] using he

theorem hermitianBlockSplit_last (n : ℕ) (p : HermitianCoords (n+1)) :
    (hermitianBlockSplit n p).2.2=p.1 (Fin.last n) := rfl

/-- Actual block enlargement of a Hermitian matrix, adjoining a complex
column and a real diagonal entry. -/
def hermitianAppend {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (v : Fin n→ℂ) (c : ℝ) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  fun i j=>Fin.lastCases (Fin.lastCases (c:ℂ) (fun k=>star (v k)) j)
    (fun k=>Fin.lastCases (v k) (fun l=>A k l) j) i

@[simp] theorem hermitianAppend_castSucc {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (v : Fin n→ℂ) (c : ℝ)
    (i j : Fin n) : hermitianAppend A v c i.castSucc j.castSucc=A i j := by
  simp [hermitianAppend]

@[simp] theorem hermitianAppend_column {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (v : Fin n→ℂ) (c : ℝ)
    (i : Fin n) : hermitianAppend A v c i.castSucc (Fin.last n)=v i := by simp [hermitianAppend]

@[simp] theorem hermitianAppend_row {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (v : Fin n→ℂ) (c : ℝ)
    (j : Fin n) : hermitianAppend A v c (Fin.last n) j.castSucc=star (v j) := by simp [hermitianAppend]

@[simp] theorem hermitianAppend_last {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (v : Fin n→ℂ) (c : ℝ) :
    hermitianAppend A v c (Fin.last n) (Fin.last n)=(c:ℂ) := by simp [hermitianAppend]

theorem hermitianAppend_hermitian {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
    (v : Fin n→ℂ) (c : ℝ) : (hermitianAppend A v c).IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply]
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> simp
  exact congrFun (congrFun hA _ ) _

theorem continuous_hermitianAppend (n : ℕ) :
    Continuous (fun p : Matrix (Fin n) (Fin n) ℂ×HermitianIncrement n=>hermitianAppend p.1 p.2.1 p.2.2) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> simp <;> fun_prop

theorem hermitianFromCoords_blockSplit (n : ℕ) (p : HermitianCoords (n+1)) :
    hermitianFromCoords (n+1) p=hermitianAppend (hermitianFromCoords n (hermitianBlockSplit n p).1)
      (hermitianBlockSplit n p).2.1 (hermitianBlockSplit n p).2.2 := by
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases
  · simp [hermitianBlockSplit_last]
  · rw [hermitianAppend_row,hermitianFromCoords_lower _ _ _ _ (by simp),hermitianBlockSplit_vector]
  · rw [hermitianAppend_column,hermitianFromCoords_upper _ _ _ _ (by simp),hermitianBlockSplit_vector]
  · rename_i i j
    rw [hermitianAppend_castSucc]
    rcases lt_trichotomy i j with h|rfl|h
    · rw [hermitianFromCoords_upper _ _ _ _ (by simpa using h),hermitianFromCoords_upper _ _ _ _ h,
        hermitianBlockSplit_upper]
    · simp [hermitianBlockSplit_diag]
    · rw [hermitianFromCoords_lower _ _ _ _ (by simpa using h),hermitianFromCoords_lower _ _ _ _ h,
        hermitianBlockSplit_upper]

/-- Native Hermitian Lebesgue volume splits exactly into the principal
Hermitian corner, independent complex column and real diagonal volumes. -/
theorem hermitianVolume_block (n : ℕ) :
    hermitianVolume (n+1)=Measure.map (fun p : Matrix (Fin n) (Fin n) ℂ×HermitianIncrement n=>
      hermitianAppend p.1 p.2.1 p.2.2) ((hermitianVolume n).prod volume) := by
  let g : HermitianCoords n×HermitianIncrement n→Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
    fun p=>hermitianAppend (hermitianFromCoords n p.1) p.2.1 p.2.2
  have hg : Measurable g := (continuous_hermitianAppend n).measurable.comp
    ((continuous_hermitianFromCoords n).measurable.prodMap measurable_id)
  have hp : (hermitianFromCoords (n+1))=g ∘ hermitianBlockSplit n :=
    funext (hermitianFromCoords_blockSplit n)
  rw [hermitianVolume,hp,← Measure.map_map hg (hermitianBlockSplit_measurePreserving n).measurable,
    (hermitianBlockSplit_measurePreserving n).map_eq]
  have he := Measure.map_prod_map (volume : Measure (HermitianCoords n)) (volume : Measure (HermitianIncrement n))
    (continuous_hermitianFromCoords n).measurable measurable_id
  rw [Measure.map_id] at he
  rw [hermitianVolume,he,Measure.map_map (continuous_hermitianAppend n).measurable
    ((continuous_hermitianFromCoords n).measurable.prodMap measurable_id)]
  rfl


open TruthMines.Core.Probability.ComplexGaussian
open TruthMines.Core.Probability.GaussianWick
open TruthMines.Core.MeasureTheory.GaugeTheory

private def iidCWeight {n : ℕ} (z : Fin n→ℂ) : ℝ≥0∞ :=
  ∏ i,ENNReal.ofReal (gaussianDensity 1 (z i))

private theorem iidCWeight_positive {n : ℕ} (z : Fin n→ℂ) : iidCWeight z≠0 := by
  unfold iidCWeight
  exact Finset.prod_ne_zero_iff.mpr (fun i _=>ENNReal.ofReal_ne_zero_iff.mpr (by unfold gaussianDensity; positivity))

private theorem iidCWeight_ne_top {n : ℕ} (z : Fin n→ℂ) : iidCWeight z≠∞ := by
  unfold iidCWeight
  exact ENNReal.prod_ne_top (by simp)

private theorem iidCWeight_measurable {n : ℕ} : Measurable (iidCWeight (n:=n)) := by
  unfold iidCWeight
  exact Finset.measurable_prod _ (fun i _=>(ENNReal.measurable_ofReal.comp
    (continuous_gaussianDensity 1).measurable).comp (measurable_pi_apply i))

private theorem iidComplexGaussian_weighted (n : ℕ) :
    iidComplexGaussian (Fin n)=(volume : Measure (Fin n→ℂ)).withDensity iidCWeight := by
  let f : Fin n→ℂ→ℝ≥0∞:=fun _ z=>ENNReal.ofReal (gaussianDensity 1 z)
  have hf (i : Fin n) : Measurable (f i):=ENNReal.measurable_ofReal.comp (continuous_gaussianDensity 1).measurable
  have hs (i : Fin n) : SigmaFinite ((volume : Measure ℂ).withDensity (f i)) := by
    change SigmaFinite (cGaussian 1)
    haveI := cGaussian_probability zero_lt_one
    infer_instance
  change iidComplexGaussian (Fin n)=(volume : Measure (Fin n→ℂ)).withDensity
    (fun z=>∏ i,ENNReal.ofReal (gaussianDensity 1 (z i)))
  simpa only [f,iidComplexGaussian,cGaussian,volume_pi]
    using (@finite_pi_withDensity (Fin n) ℂ inferInstance inferInstance volume inferInstance f hf hs)

private theorem iidCWeight_radial {n : ℕ} (z : Fin n→ℂ) :
    iidCWeight z=ENNReal.ofReal (Real.pi⁻¹^n*Real.exp (-∑ i,‖z i‖^2)) := by
  unfold iidCWeight
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _=>gaussianDensity_nonneg zero_lt_one _)]
  congr 1
  simp only [gaussianDensity,mul_one,div_one,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    ← Real.exp_sum,← Finset.sum_neg_distrib]

theorem complexVectorVolume_unitary {n : ℕ} (u : UN n) :
    MeasurePreserving (fun z : Fin n→ℂ=>u.val *ᵥ z) volume volume := by
  let T : (Fin n→ℂ)→(Fin n→ℂ) := fun z=>u.val *ᵥ z
  have hm : Measurable T := by
    unfold T Matrix.mulVec dotProduct
    fun_prop
  let μ := iidComplexGaussian (Fin n)
  have hp : MeasurePreserving T μ μ := ⟨hm,iidComplexGaussian_unitary u⟩
  have hnorm (z : Fin n→ℂ) : (∑ i,‖T z i‖^2)=∑ i,‖z i‖^2 := by
    simp_rw [← Complex.normSq_eq_norm_sq]
    have he := vectorNorm_row_unitary (Matrix.UnitaryGroup.transpose u) z
    simpa [T,Matrix.vecMul_transpose] using he
  have hw : (fun z=> (iidCWeight (T z))⁻¹)=(fun z=>(iidCWeight z)⁻¹) := by
    funext z
    rw [iidCWeight_radial,iidCWeight_radial,hnorm]
  have hi : Measurable (fun z : Fin n→ℂ=>(iidCWeight z)⁻¹) := measurable_inv.comp iidCWeight_measurable
  have hVol : μ.withDensity (fun z=>(iidCWeight z)⁻¹)=volume := by
    rw [show μ=iidComplexGaussian (Fin n) by rfl,iidComplexGaussian_weighted,
      ← withDensity_mul _ iidCWeight_measurable hi]
    have he : (iidCWeight (n:=n))*(fun z=>(iidCWeight z)⁻¹)=1 := by
      funext z
      exact ENNReal.mul_inv_cancel (iidCWeight_positive z) (iidCWeight_ne_top z)
    rw [he,withDensity_one]
  have h := (measurePreserving_withDensity_pullback hp hi).map_eq
  change Measure.map T (μ.withDensity (fun z=>(iidCWeight (T z))⁻¹))=μ.withDensity (fun z=>(iidCWeight z)⁻¹) at h
  rw [hw,hVol] at h
  exact ⟨hm,h⟩


private theorem scalarComplexVolume_scale (d : ℝ) (hd : 0<d) :
    Measure.map (fun z : ℂ=>d • z) volume=ENNReal.ofReal ((d^2)⁻¹) • (volume : Measure ℂ) := by
  rw [map_addHaar_smul volume hd.ne',Complex.finrank_real_complex,abs_of_nonneg (by positivity)]

theorem complexVectorVolume_scale {n : ℕ} (d : Fin n→ℝ) (hd : ∀ i,0<d i) :
    Measure.map (fun z : Fin n→ℂ=>fun i=>d i • z i) volume=
      ENNReal.ofReal ((∏ i,(d i)^2)⁻¹) • (volume : Measure (Fin n→ℂ)) := by
  let c : Fin n→ℝ≥0∞:=fun i=>ENNReal.ofReal (((d i)^2)⁻¹)
  have hk (i : Fin n) : MeasurePreserving (fun z : ℂ=>d i • z) volume (c i • volume) :=
    ⟨by fun_prop,scalarComplexVolume_scale (d i) (hd i)⟩
  haveI (i : Fin n) : SigmaFinite (c i • (volume : Measure ℂ)) := by
    refine ⟨⟨{
      set := spanningSets (volume : Measure ℂ)
      set_mem := fun _=>Set.mem_univ _
      finite := fun j=>?_
      spanning := iUnion_spanningSets _ }⟩⟩
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_spanningSets_lt_top _ _)
  have h := measurePreserving_pi (fun _=>volume) (fun i=>c i • volume) hk
  rw [volume_pi,h.map_eq]
  have he : Measure.pi (fun i : Fin n=>c i • (volume : Measure ℂ))=
      (∏ i,c i) • Measure.pi (fun _ : Fin n=>(volume : Measure ℂ)) := by
    apply Measure.pi_eq
    intro s hs
    rw [Measure.smul_apply,Measure.pi_pi]
    simp only [Measure.smul_apply,smul_eq_mul,Finset.prod_mul_distrib]
  rw [he,← ENNReal.ofReal_prod_of_nonneg (fun i _=>inv_nonneg.mpr (sq_nonneg (d i))),
    Finset.prod_inv_distrib]


private theorem det_one_add_sq_eq_normSq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) :
    (1+A*A).det.re=Complex.normSq ((1+I • A).det) := by
  have hstar : (1+I • A)ᴴ=1-I • A := by
    rw [Matrix.conjTranspose_add,Matrix.conjTranspose_one,Matrix.conjTranspose_smul,hA.eq]
    simp [Complex.star_def,sub_eq_add_neg,neg_smul]
  have hI : (I • A)*(I • A)=-(A*A) := by
    rw [smul_mul_assoc,mul_smul_comm,smul_smul,Complex.I_mul_I,neg_one_smul]
  have hmul : (1+I • A)*(1-I • A)=1+A*A := by
    rw [add_mul,one_mul,mul_sub,mul_one,hI]
    abel
  rw [← hmul,← hstar,Matrix.det_mul,Matrix.det_conjTranspose,Complex.mul_re,Complex.star_def,
    Complex.conj_re,Complex.conj_im,Complex.normSq_apply]
  ring

/-- The scalar Cayley denominator is nonzero on the real line. -/
theorem scalar_one_add_I_ne_zero (a : ℝ) : 1+I*(a:ℂ)≠0 := by
  intro h
  have he := congrArg Complex.re h
  simp at he

private theorem det_append_diagonal_plus {n : ℕ} (a : Fin n→ℝ) (v : Fin n→ℂ) (c : ℝ) :
    (1+I • hermitianAppend (realDiagonal a) v c).det =
      (∏ i : Fin n,(1+I*(a i:ℂ)))*(1+I*c+∑ i : Fin n,(Complex.normSq (v i):ℂ)/(1+I*(a i:ℂ))) := by
  let A : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun i=>1+I*(a i:ℂ))
  let B : Matrix (Fin n) (Fin 1) ℂ := fun i _=>I*v i
  let C : Matrix (Fin 1) (Fin n) ℂ := fun _ j=>I*star (v j)
  let D : Matrix (Fin 1) (Fin 1) ℂ := fun _ _=>1+I*c
  have hA : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (by
    rw [show A=Matrix.diagonal (fun i=>1+I*(a i:ℂ)) by rfl,Matrix.det_diagonal]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _=>scalar_one_add_I_ne_zero (a i)))
  letI : Invertible A := hA.nonempty_invertible.some
  have hAI : A⁻¹=Matrix.diagonal (fun i=>(1+I*(a i:ℂ))⁻¹) := by
    apply Matrix.inv_eq_right_inv
    dsimp [A]
    rw [Matrix.diagonal_mul_diagonal,← Matrix.diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (scalar_one_add_I_ne_zero _)
  have hB : (1+I • hermitianAppend (realDiagonal a) v c).submatrix
      (finSumFinEquiv (m:=n) (n:=1)) finSumFinEquiv=Matrix.fromBlocks A B C D := by
    ext i j
    rcases i with i|i <;> rcases j with j|j
    · simp [Matrix.submatrix,finSumFinEquiv_apply_left,A,realDiagonal,Matrix.one_apply,Matrix.diagonal,
        show ∀ i : Fin n,Fin.castAdd 1 i=i.castSucc from fun _=>rfl]
      split <;> simp_all
    · fin_cases j
      simp [Matrix.submatrix,finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,B,Matrix.one_apply,
        show ∀ i : Fin n,Fin.castAdd 1 i=i.castSucc from fun _=>rfl,
        show Fin.natAdd n (0:Fin 1)=Fin.last n by rfl]
      rfl
    · fin_cases i
      simp [Matrix.submatrix,finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,C,Matrix.one_apply,
        show ∀ j : Fin n,Fin.castAdd 1 j=j.castSucc from fun _=>rfl,
        show Fin.natAdd n (0:Fin 1)=Fin.last n by rfl]
      rfl
    · fin_cases i; fin_cases j
      simp [Matrix.submatrix,finSumFinEquiv_apply_right,D,show Fin.natAdd n (0:Fin 1)=Fin.last n by rfl]
      rfl
  rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv, hB, Matrix.det_fromBlocks₁₁,Matrix.invOf_eq_nonsing_inv,hAI,
    show A=Matrix.diagonal (fun i=>1+I*(a i:ℂ)) by rfl,Matrix.det_diagonal,Matrix.det_fin_one]
  congr 1
  change 1+I*c-(C*Matrix.diagonal (fun i=>(1+I*(a i:ℂ))⁻¹)*B) 0 0=_
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]
  have he : (∑ x,(C 0 x*(1+I*(a x:ℂ))⁻¹)*B x 0)=
      -∑ x,(Complex.normSq (v x):ℂ)/(1+I*(a x:ℂ)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change (I*star (v i)*(1+I*(a i:ℂ))⁻¹)*(I*v i)=-((Complex.normSq (v i):ℂ)/(1+I*(a i:ℂ)))
    have hc : star (v i)*v i=(Complex.normSq (v i):ℂ) := by
      rw [mul_comm,Complex.star_def,Complex.mul_conj]
    calc
      _=I*I*(star (v i)*v i)*(1+I*(a i:ℂ))⁻¹ := by ring
      _=_ := by rw [Complex.I_mul_I,hc]; ring
  rw [he,sub_neg_eq_add]


/-- Squared complex norm of the scalar Cayley denominator. -/
theorem scalar_one_add_I_normSq (a : ℝ) : Complex.normSq (1+I*(a:ℂ))=1+a^2 := by
  simp [Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  ring

private theorem schur_real_term (a r : ℝ) : (((r:ℂ)/(1+I*(a:ℂ))).re)=r/(1+a^2) := by
  rw [Complex.div_re,scalar_one_add_I_normSq]
  simp [Complex.mul_re,Complex.mul_im]

private theorem schur_imag_term (a r : ℝ) : (((r:ℂ)/(1+I*(a:ℂ))).im)= -(r*a)/(1+a^2) := by
  rw [Complex.div_im,scalar_one_add_I_normSq]
  simp [Complex.mul_re,Complex.mul_im,neg_div]

private theorem realDiagonal_det_one_sq {n : ℕ} (a : Fin n→ℝ) :
    (1+realDiagonal a*realDiagonal a).det.re=∏ i : Fin n,(1+(a i)^2) := by
  have he : 1+realDiagonal a*realDiagonal a=realDiagonal (fun i=>1+(a i)^2) := by
    unfold realDiagonal
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h:i=j
    · subst j; simp [pow_two]
    · simp [Matrix.one_apply,h]
  rw [he,realDiagonal,Matrix.det_diagonal,← Complex.ofReal_prod,Complex.ofReal_re]

def schurBlockRadial {n : ℕ} (a : Fin n→ℝ) (v : Fin n→ℂ) : ℝ :=
  1+∑ i,Complex.normSq (v i)/(1+(a i)^2)

def schurBlockShift {n : ℕ} (a : Fin n→ℝ) (v : Fin n→ℂ) : ℝ :=
  ∑ i,Complex.normSq (v i)*a i/(1+(a i)^2)

theorem schurBlockRadial_pos {n : ℕ} (a : Fin n→ℝ) (v : Fin n→ℂ) :
    0<schurBlockRadial a v := by
  unfold schurBlockRadial
  have hn : 0≤∑ i,Complex.normSq (v i)/(1+(a i)^2) :=
    Finset.sum_nonneg fun _ _=>div_nonneg (Complex.normSq_nonneg _) (by positivity)
  linarith

/-- Exact Schur complement in native Hermitian coordinates, diagonal
corner form. -/
theorem det_append_diagonal_sq {n : ℕ} (a : Fin n→ℝ) (v : Fin n→ℂ) (c : ℝ) :
    (1+hermitianAppend (realDiagonal a) v c*hermitianAppend (realDiagonal a) v c).det.re =
      (∏ i : Fin n,(1+(a i)^2))*((schurBlockRadial a v)^2+(c-schurBlockShift a v)^2) := by
  rw [det_one_add_sq_eq_normSq (hermitianAppend_hermitian (by
    unfold realDiagonal
    rw [Matrix.isHermitian_diagonal_iff]
    intro i
    change star (a i:ℂ)=(a i:ℂ)
    simp) v c),det_append_diagonal_plus,Complex.normSq_mul, map_prod]
  simp_rw [scalar_one_add_I_normSq]
  congr 1
  unfold schurBlockRadial schurBlockShift
  rw [Complex.normSq_apply]
  simp only [Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im,Complex.mul_re,Complex.mul_im,
    Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,one_mul,zero_add,
    add_zero,sub_zero,zero_sub,Complex.re_sum,Complex.im_sum,schur_real_term,schur_imag_term,neg_div]
  rw [Finset.sum_neg_distrib]
  ring


def scalarCauchyPowerConstant (q : ℝ) : ℝ :=
  Real.sqrt Real.pi*Real.Gamma (q-1/2)/Real.Gamma q

def vectorCauchyPowerConstant (n : ℕ) (q : ℝ) : ℝ :=
  Real.pi^n*Real.Gamma (q-n)/Real.Gamma q

private theorem scalarCauchyPowerConstant_pos (q : ℝ) (hq : (1/2:ℝ)<q) :
    0<scalarCauchyPowerConstant q := by
  unfold scalarCauchyPowerConstant
  exact div_pos (mul_pos (by positivity) (Real.Gamma_pos_of_pos (by linarith)))
    (Real.Gamma_pos_of_pos (by linarith))

private theorem vectorCauchyPowerConstant_pos (n : ℕ) (q : ℝ) (hq : (n:ℝ)<q) :
    0<vectorCauchyPowerConstant n q := by
  unfold vectorCauchyPowerConstant
  exact div_pos (mul_pos (by positivity) (Real.Gamma_pos_of_pos (by linarith)))
    (Real.Gamma_pos_of_pos (by have := Nat.cast_nonneg (α:=ℝ) n; linarith))

theorem realAffineVolume_map (a r : ℝ) (hr : 0<r) :
    Measure.map (fun t : ℝ=>a+r*t) volume=ENNReal.ofReal r⁻¹ • (volume : Measure ℝ) := by
  rw [show (fun t : ℝ=>a+r*t)=(fun t : ℝ=>a+t) ∘ (fun t : ℝ=>r*t) by rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop),Real.map_volume_mul_left hr.ne',
    abs_of_nonneg (inv_nonneg.mpr hr.le),Measure.map_smul _ (by fun_prop),
    (measurePreserving_add_left volume a).map_eq]

theorem scalarSchur_cauchy_lintegral (B r a q : ℝ) (hB : 0<B) (hr : 0<r) (hq : (1/2:ℝ)<q) :
    (∫⁻ c : ℝ,ENNReal.ofReal ((B*(r^2+(c-a)^2))^(-q)))=
      ENNReal.ofReal (B^(-q)*r^(1-2*q)*scalarCauchyPowerConstant q) := by
  let f : ℝ→ℝ≥0∞:=fun c=>ENNReal.ofReal ((B*(r^2+(c-a)^2))^(-q))
  have hf : Measurable f := by unfold f; fun_prop
  have hm : Measurable (fun t : ℝ=>a+r*t) := by fun_prop
  have he := lintegral_map (μ:=(volume : Measure ℝ)) hf hm
  rw [realAffineVolume_map a r hr,lintegral_smul_measure] at he
  have hF (t : ℝ) : f (a+r*t)=ENNReal.ofReal (B^(-q)*r^(-2*q))*
      ENNReal.ofReal ((1+t^2)^(-q)) := by
    dsimp [f]
    rw [show B*(r^2+(a+r*t-a)^2)=B*(r^2*(1+t^2)) by ring,
      Real.mul_rpow hB.le (by positivity),Real.mul_rpow (sq_nonneg _) (by positivity),
      ← Real.rpow_natCast r 2,← Real.rpow_mul hr.le]
    norm_num only [Nat.cast_ofNat]
    rw [show (2:ℝ)*(-q)=-2*q by ring,← ENNReal.ofReal_mul (by positivity),mul_assoc]
  simp_rw [hF] at he
  rw [lintegral_const_mul'' _ (by fun_prop),real_cauchy_power_lintegral q hq,
    ← ENNReal.ofReal_mul (by positivity)] at he
  change ENNReal.ofReal r⁻¹*(∫⁻ c : ℝ, f c)=
    ENNReal.ofReal (B^(-q)*r^(-2*q)*scalarCauchyPowerConstant q) at he
  have h := congrArg (fun t : ℝ≥0∞=>ENNReal.ofReal r*t) he
  rw [← mul_assoc,← ENNReal.ofReal_mul hr.le,mul_inv_cancel₀ hr.ne',ENNReal.ofReal_one,one_mul,
    ← ENNReal.ofReal_mul hr.le] at h
  change (∫⁻ c : ℝ,f c)=_
  rw [h]
  congr 1
  have hp : r*r^(-2*q)=r^(1-2*q) := by
    calc
      _=r^(1:ℝ)*r^(-2*q) := by rw [Real.rpow_one]
      _=_ := by rw [← Real.rpow_add hr,show (1:ℝ)+ -2*q=1-2*q by ring]
  rw [← hp]
  ring

private theorem vectorScale_lintegral {n : ℕ} (d : Fin n→ℝ) (hd : ∀ i,0<d i)
    (f : (Fin n→ℂ)→ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z,f z ∂volume)=ENNReal.ofReal (∏ i,(d i)^2)*
      ∫⁻ y : Fin n→ℂ,f (fun i=>d i • y i) ∂volume := by
  have hm : Measurable (fun y : Fin n→ℂ=>fun i=>d i • y i) := by fun_prop
  rw [← lintegral_map hf hm,complexVectorVolume_scale d hd,lintegral_smul_measure,smul_eq_mul,← mul_assoc,
    ← ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _=>sq_nonneg _),
    mul_inv_cancel₀ (Finset.prod_pos (fun i _=>sq_pos_of_pos (hd i))).ne',ENNReal.ofReal_one,one_mul]



private def cornerUnitaryBlock {n : ℕ} (u : UN n) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  hermitianAppend u.val 0 1

private theorem cornerUnitaryBlock_mul_star {n : ℕ} (u : UN n) :
    cornerUnitaryBlock u*(cornerUnitaryBlock u)ᴴ=1 := by
  have hu : u.val*u.valᴴ=1 := Unitary.mul_star_self_of_mem u.prop
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases
  · simp [cornerUnitaryBlock,Matrix.mul_apply,Fin.sum_univ_castSucc,Matrix.conjTranspose_apply]
  · simp [cornerUnitaryBlock,Matrix.mul_apply,Fin.sum_univ_castSucc,Matrix.conjTranspose_apply,Matrix.one_apply,Ne.symm (Fin.castSucc_ne_last _)]
  · simp [cornerUnitaryBlock,Matrix.mul_apply,Fin.sum_univ_castSucc,Matrix.conjTranspose_apply,Matrix.one_apply]
  · rename_i i j
    simp only [cornerUnitaryBlock,Matrix.mul_apply,Fin.sum_univ_castSucc,Matrix.conjTranspose_apply,
      hermitianAppend_castSucc,hermitianAppend_column,hermitianAppend_row,Pi.zero_apply,star_zero,
      mul_zero,add_zero,Matrix.one_apply,Fin.castSucc_inj]
    have h := congrFun (congrFun hu i) j
    simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply] using h

private theorem cornerUnitaryBlock_star_mul {n : ℕ} (u : UN n) :
    (cornerUnitaryBlock u)ᴴ*cornerUnitaryBlock u=1 := by
  exact mul_eq_one_comm.mp (cornerUnitaryBlock_mul_star u)

private theorem hermitianAppend_rotate {n : ℕ} (a : Fin n→ℝ) (u : UN n) (v : Fin n→ℂ) (c : ℝ) :
    hermitianAppend (orbitalDiagonal a u) (u.val*ᵥv) c =
      cornerUnitaryBlock u*hermitianAppend (realDiagonal a) v c*(cornerUnitaryBlock u)ᴴ := by
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases
  · simp [cornerUnitaryBlock,Matrix.mul_apply,Fin.sum_univ_castSucc,Matrix.conjTranspose_apply]
  · simp [cornerUnitaryBlock,Matrix.mul_apply,Fin.sum_univ_castSucc,Matrix.conjTranspose_apply,
      Matrix.mulVec,dotProduct,star_sum,star_mul,mul_comm]
  · simp [cornerUnitaryBlock,Matrix.mul_apply,Fin.sum_univ_castSucc,Matrix.conjTranspose_apply,
      Matrix.mulVec,dotProduct]
  · simp [cornerUnitaryBlock,Matrix.mul_apply,Fin.sum_univ_castSucc,Matrix.conjTranspose_apply,orbitalDiagonal]

theorem det_append_orbital {n : ℕ} (a : Fin n→ℝ) (u : UN n) (v : Fin n→ℂ) (c : ℝ) :
    (1+hermitianAppend (orbitalDiagonal a u) (u.val*ᵥv) c*
       hermitianAppend (orbitalDiagonal a u) (u.val*ᵥv) c).det.re=
    (1+hermitianAppend (realDiagonal a) v c*hermitianAppend (realDiagonal a) v c).det.re := by
  let W:=cornerUnitaryBlock u
  let H:=hermitianAppend (realDiagonal a) v c
  have hu : W*Wᴴ=1 := cornerUnitaryBlock_mul_star u
  have hv : Wᴴ*W=1 := cornerUnitaryBlock_star_mul u
  have hd : W.det*Wᴴ.det=1 := by rw [← Matrix.det_mul,hu,Matrix.det_one]
  rw [hermitianAppend_rotate]
  change (1+(W*H*Wᴴ)*(W*H*Wᴴ)).det.re=(1+H*H).det.re
  have he : 1+(W*H*Wᴴ)*(W*H*Wᴴ)=W*(1+H*H)*Wᴴ := by
    calc
      _=1+W*H*(Wᴴ*W)*H*Wᴴ := by noncomm_ring
      _=W*1*Wᴴ+W*H*H*Wᴴ := by rw [hv,mul_one,mul_one,hu]
      _=_ := by noncomm_ring
  rw [he,Matrix.det_mul,Matrix.det_mul,mul_comm W.det,mul_assoc,hd,mul_one]


/-- The native Hermitian determinant weight with real power q. -/
def huaWeight {n : ℕ} (q : ℝ) (H : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  (1+H*H).det.re^(-q)

theorem huaWeight_measurable {n : ℕ} (q : ℝ) : Measurable (huaWeight (n:=n) q) := by
  unfold huaWeight
  fun_prop

/-- Exact mass of a new complex column and real diagonal conditional on the principal corner. -/
def huaCornerFactor (n : ℕ) (q : ℝ) : ℝ :=
  scalarCauchyPowerConstant q*vectorCauchyPowerConstant n (2*q-1)

private theorem huaCornerFactor_pos (n : ℕ) (q : ℝ) (hq : (1/2:ℝ)<q) (hn : (n:ℝ)<2*q-1) :
    0<huaCornerFactor n q :=
  mul_pos (scalarCauchyPowerConstant_pos q hq) (vectorCauchyPowerConstant_pos n (2*q-1) hn)

/-- Exact conditional column and diagonal integral for a diagonal principal
corner, without any finite or restricted parameter approximation. -/
theorem huaBlockIntegral_diagonal {n : ℕ} (a : Fin n→ℝ) (q : ℝ)
    (hq : (1/2:ℝ)<q) (hn : (n:ℝ)<2*q-1) :
    (∫⁻ v : Fin n→ℂ,∫⁻ c : ℝ,ENNReal.ofReal (huaWeight q (hermitianAppend (realDiagonal a) v c)))=
      ENNReal.ofReal (huaWeight (q-1) (realDiagonal a)*huaCornerFactor n q) := by
  let B : ℝ := ∏ i : Fin n,(1+(a i)^2)
  let d : Fin n→ℝ := fun i=>Real.sqrt (1+(a i)^2)
  have hB : 0<B := Finset.prod_pos fun _ _=>by positivity
  have hd (i : Fin n) : 0<d i := by unfold d; positivity
  have hprod : (∏ i,(d i)^2)=B := by
    unfold d B
    apply Finset.prod_congr rfl
    intro i _
    exact Real.sq_sqrt (by positivity)
  have hr (v : Fin n→ℂ) : schurBlockRadial a (fun i=>d i • v i)=1+∑ i,‖v i‖^2 := by
    unfold schurBlockRadial
    congr 1
    apply sum_congr rfl
    intro i _
    change Complex.normSq (d i • v i)/(1+(a i)^2)=‖v i‖^2
    rw [Complex.real_smul,Complex.normSq_mul,Complex.normSq_ofReal,← pow_two,show (d i)^2=1+(a i)^2 by
      unfold d; exact Real.sq_sqrt (by positivity),
      mul_comm (1+(a i)^2),mul_div_cancel_right₀ _ (by positivity : 1+(a i)^2≠0),Complex.normSq_eq_norm_sq]
  have hinner (v : Fin n→ℂ) :
      (∫⁻ c : ℝ,ENNReal.ofReal (huaWeight q (hermitianAppend (realDiagonal a) v c)))=
        ENNReal.ofReal (B^(-q)*(schurBlockRadial a v)^(1-2*q)*scalarCauchyPowerConstant q) := by
    simp_rw [huaWeight,det_append_diagonal_sq]
    exact scalarSchur_cauchy_lintegral B _ _ q hB (schurBlockRadial_pos a v) hq
  simp_rw [hinner]
  rw [vectorScale_lintegral d hd (fun v=>ENNReal.ofReal
    (B^(-q)*(schurBlockRadial a v)^(1-2*q)*scalarCauchyPowerConstant q)) (by unfold schurBlockRadial; fun_prop),
    hprod]
  simp_rw [hr,show 1-2*q= -(2*q-1) by ring]
  have he (v : Fin n→ℂ) : ENNReal.ofReal (B^(-q)*(1+∑ i,‖v i‖^2)^(-(2*q-1))*scalarCauchyPowerConstant q)=
      ENNReal.ofReal (B^(-q)*scalarCauchyPowerConstant q)*ENNReal.ofReal ((1+∑ i,‖v i‖^2)^(-(2*q-1))) := by
    rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hB.le _) (scalarCauchyPowerConstant_pos q hq).le)]
    congr 1
    ring
  simp_rw [he]
  have hmeas : Measurable (fun y : Fin n→ℂ=>ENNReal.ofReal ((1+∑ i,‖y i‖^2)^(-(2*q-1)))) := by fun_prop
  rw [lintegral_const_mul'' _ hmeas.aemeasurable,complex_vector_cauchy_power_lintegral n (2*q-1) hn]
  change ENNReal.ofReal B*(ENNReal.ofReal (B^(-q)*scalarCauchyPowerConstant q)*
    ENNReal.ofReal (vectorCauchyPowerConstant n (2*q-1)))=_
  rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hB.le _) (scalarCauchyPowerConstant_pos q hq).le),
    ← ENNReal.ofReal_mul hB.le]
  congr 1
  unfold huaWeight huaCornerFactor
  rw [realDiagonal_det_one_sq]
  change B*(B^(-q)*scalarCauchyPowerConstant q*vectorCauchyPowerConstant n (2*q-1))=
    B^(-(q-1))*(scalarCauchyPowerConstant q*vectorCauchyPowerConstant n (2*q-1))
  have hpow : B*B^(-q)=B^(-(q-1)) := by
    conv_lhs => arg 1; rw [← Real.rpow_one B]
    rw [← Real.rpow_add hB,show (1:ℝ)+ -q= -(q-1) by ring]
  rw [← hpow]
  ring

private theorem det_one_sq_orbital {n : ℕ} (a : Fin n→ℝ) (u : UN n) :
    (1+orbitalDiagonal a u*orbitalDiagonal a u).det.re=
      (1+realDiagonal a*realDiagonal a).det.re := by
  rw [orbitalDiagonal_sq,realDiagonal_det_one_sq]
  have hu : u.val*u.valᴴ=1 := Unitary.mul_star_self_of_mem u.prop
  have he : 1+orbitalDiagonal (fun i=>(a i)^2) u=orbitalDiagonal (fun i=>1+(a i)^2) u := by
    unfold orbitalDiagonal
    rw [show realDiagonal (fun i : Fin n=>1+(a i)^2)=1+realDiagonal (fun i=>(a i)^2) by
      ext i j
      by_cases h : i=j
      · subst j; simp [realDiagonal]
      · simp [realDiagonal,h]]
    calc
      _=u.val*1*u.valᴴ+u.val*realDiagonal (fun i=>(a i)^2)*u.valᴴ := by rw [mul_one,hu]
      _=_ := by noncomm_ring
  rw [he,det_orbitalDiagonal,Complex.ofReal_re]

theorem huaBlockIntegral_orbital {n : ℕ} (a : Fin n→ℝ) (u : UN n) (q : ℝ)
    (hq : (1/2:ℝ)<q) (hn : (n:ℝ)<2*q-1) :
    (∫⁻ v : Fin n→ℂ,∫⁻ c : ℝ,ENNReal.ofReal (huaWeight q (hermitianAppend (orbitalDiagonal a u) v c)))=
      ENNReal.ofReal (huaWeight (q-1) (orbitalDiagonal a u)*huaCornerFactor n q) := by
  let f : (Fin n→ℂ)→ℝ≥0∞ := fun v=>∫⁻ c : ℝ,ENNReal.ofReal (huaWeight q (hermitianAppend (orbitalDiagonal a u) v c))
  have hf : Measurable f := by
    have hm : Measurable (fun p : (Fin n→ℂ)×ℝ=>ENNReal.ofReal (huaWeight q (hermitianAppend (orbitalDiagonal a u) p.1 p.2))) :=
      ENNReal.measurable_ofReal.comp ((huaWeight_measurable q).comp
        ((continuous_hermitianAppend n).measurable.comp (measurable_const.prodMk measurable_id)))
    exact hm.lintegral_prod_right
  change (∫⁻ v,f v)=_
  have hp := complexVectorVolume_unitary u
  rw [← hp.map_eq,lintegral_map hf hp.measurable]
  dsimp [f]
  simp_rw [huaWeight,det_append_orbital]
  have h := huaBlockIntegral_diagonal a q hq hn
  simp only [huaWeight] at h
  rw [h,det_one_sq_orbital]



/-- The exact conditional Hua–Pickrell integral at every actual Hermitian
principal corner. -/
theorem huaBlockIntegral {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) (q : ℝ)
    (hq : (1/2:ℝ)<q) (hn : (n:ℝ)<2*q-1) :
    (∫⁻ v : Fin n→ℂ,∫⁻ c : ℝ,ENNReal.ofReal (huaWeight q (hermitianAppend A v c)))=
      ENNReal.ofReal (huaWeight (q-1) A*huaCornerFactor n q) := by
  let u : UN n := hA.eigenvectorUnitary
  let a : Fin n→ℝ := hA.eigenvalues
  have he : A=orbitalDiagonal a u := by
    unfold orbitalDiagonal
    rw [hA.spectral_theorem,Unitary.conjStarAlgAut_apply]
    rfl
  rw [he]
  exact huaBlockIntegral_orbital a u q hq hn

private theorem det_one_sq_hermitian_pos {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) :
    0<(1+A*A).det.re := by
  let u : UN n := hA.eigenvectorUnitary
  let a : Fin n→ℝ := hA.eigenvalues
  have he : A=orbitalDiagonal a u := by
    unfold orbitalDiagonal
    rw [hA.spectral_theorem,Unitary.conjStarAlgAut_apply]
    rfl
  rw [he,det_one_sq_orbital,realDiagonal_det_one_sq]
  exact Finset.prod_pos fun i _=>by positivity

private theorem huaWeight_pos_of_hermitian {n : ℕ} (q : ℝ) (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) : 0<huaWeight q A :=
  Real.rpow_pos_of_pos (det_one_sq_hermitian_pos A hA) _

/-- Product of exact one-column normalizers; each factor admits its
explicit Gamma expression and has positive finite mass. -/
def huaNormalizer (s : ℝ) : ℕ→ℝ
  | 0=>1
  | n+1=>huaNormalizer s n*huaCornerFactor n (s+(n:ℝ)+1)

theorem huaNormalizer_pos (s : ℝ) (hs : -(1/2:ℝ)<s) (n : ℕ) : 0<huaNormalizer s n := by
  induction n with
  | zero => simp [huaNormalizer]
  | succ n ih =>
    rw [huaNormalizer]
    exact mul_pos ih (huaCornerFactor_pos n (s+n+1) (by have h : 0≤(n:ℝ):=Nat.cast_nonneg _; linarith)
      (by have h : 0≤(n:ℝ):=Nat.cast_nonneg _; linarith))

private theorem hermitianVolume_zero_univ : hermitianVolume 0 Set.univ=1 := by
  have : IsEmpty (HermitianUpper 0) := ⟨fun p=>Fin.elim0 p.val.1⟩
  rw [hermitianVolume,Measure.map_apply (continuous_hermitianFromCoords 0).measurable MeasurableSet.univ,preimage_univ]
  change ((volume : Measure (Fin 0→ℝ)).prod (volume : Measure (HermitianUpper 0→ℂ))) Set.univ=1
  rw [← Set.univ_prod_univ,Measure.prod_prod,volume_pi,Measure.pi_univ,volume_pi,Measure.pi_univ]
  simp

private theorem huaBlockIntegral_prod {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (q : ℝ) (hq : (1/2:ℝ)<q) (hn : (n:ℝ)<2*q-1) :
    (∫⁻ w : HermitianIncrement n, ENNReal.ofReal (huaWeight q (hermitianAppend A w.1 w.2)) ∂volume)=
      ENNReal.ofReal (huaWeight (q-1) A*huaCornerFactor n q) := by
  let f : Matrix (Fin (n+1)) (Fin (n+1)) ℂ→ℝ≥0∞ := fun H=>ENNReal.ofReal (huaWeight q H)
  have hf : Measurable f := ENNReal.measurable_ofReal.comp (huaWeight_measurable _)
  let g : Matrix (Fin n) (Fin n) ℂ×HermitianIncrement n→Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
    fun p=>hermitianAppend p.1 p.2.1 p.2.2
  have hg : Measurable g := (continuous_hermitianAppend n).measurable
  have hm : Measurable (fun w : HermitianIncrement n=>f (g (A,w))) :=
    hf.comp (hg.comp (measurable_const.prodMk measurable_id))
  change (∫⁻ w : HermitianIncrement n,f (g (A,w)) ∂((volume : Measure (Fin n→ℂ)).prod
    (volume : Measure ℝ)))=_
  rw [lintegral_prod _ hm.aemeasurable]
  exact huaBlockIntegral A hA q hq hn

set_option maxHeartbeats 500000 in
theorem huaWeight_lintegral (s : ℝ) (hs : -(1/2:ℝ)<s) (n : ℕ) :
    (∫⁻ H,ENNReal.ofReal (huaWeight (s+n) H) ∂hermitianVolume n)=ENNReal.ofReal (huaNormalizer s n) := by
  induction n with
  | zero =>
    have he (H : Matrix (Fin 0) (Fin 0) ℂ) : huaWeight (s+(0:ℕ)) H=1 := by simp [huaWeight]
    simp only [he,ENNReal.ofReal_one,huaNormalizer,lintegral_const,hermitianVolume_zero_univ,mul_one]
  | succ n ih =>
    have hme : Measurable (fun H : Matrix (Fin (n+1)) (Fin (n+1)) ℂ =>
        ENNReal.ofReal (huaWeight (s+(n+1:ℕ)) H)) :=
      ENNReal.measurable_ofReal.comp (huaWeight_measurable _)
    rw [hermitianVolume_block,lintegral_map hme (continuous_hermitianAppend n).measurable]
    have hm : Measurable (fun p : Matrix (Fin n) (Fin n) ℂ×HermitianIncrement n=>
        ENNReal.ofReal (huaWeight (s+(n+1:ℕ)) (hermitianAppend p.1 p.2.1 p.2.2))) :=
      ENNReal.measurable_ofReal.comp ((huaWeight_measurable _).comp (continuous_hermitianAppend n).measurable)
    rw [lintegral_prod _ hm.aemeasurable]
    have he : (∫⁻ A,∫⁻ w : HermitianIncrement n,
        ENNReal.ofReal (huaWeight (s+(n+1:ℕ)) (hermitianAppend A w.1 w.2))
        ∂volume ∂hermitianVolume n)=
        ∫⁻ A,ENNReal.ofReal (huaWeight (s+n) A*huaCornerFactor n (s+n+1)) ∂hermitianVolume n := by
      apply lintegral_congr_ae
      filter_upwards [hermitianVolume_ae_hermitian n] with A hA
      have hn : 0≤(n:ℝ):=Nat.cast_nonneg _
      have h := huaBlockIntegral_prod A hA (s+n+1) (by linarith) (by linarith)
      rw [show s+(n:ℝ)+1-1=s+n by ring] at h
      rw [Nat.cast_add,Nat.cast_one,← add_assoc]
      exact h
    rw [he]
    have hn : 0≤(n:ℝ):=Nat.cast_nonneg _
    have hc := huaCornerFactor_pos n (s+n+1) (by linarith) (by linarith)
    have hf (A : Matrix (Fin n) (Fin n) ℂ) :
        ENNReal.ofReal (huaWeight (s+n) A*huaCornerFactor n (s+n+1))=
          ENNReal.ofReal (huaCornerFactor n (s+n+1))*ENNReal.ofReal (huaWeight (s+n) A) := by
      rw [mul_comm,ENNReal.ofReal_mul hc.le]
    simp_rw [hf]
    have hmeas : Measurable (fun A : Matrix (Fin n) (Fin n) ℂ=>ENNReal.ofReal (huaWeight (s+n) A)) :=
      ENNReal.measurable_ofReal.comp (huaWeight_measurable _)
    rw [lintegral_const_mul'' _ hmeas.aemeasurable,ih,← ENNReal.ofReal_mul hc.le,huaNormalizer,mul_comm]

def huaPickrellUnnormalized (s : ℝ) (n : ℕ) : Measure (Matrix (Fin n) (Fin n) ℂ) :=
  (hermitianVolume n).withDensity (fun H=>ENNReal.ofReal (huaWeight (s+n) H))

def huaPickrellLaw (s : ℝ) (n : ℕ) : Measure (Matrix (Fin n) (Fin n) ℂ) :=
  ENNReal.ofReal ((huaNormalizer s n)⁻¹) • huaPickrellUnnormalized s n

theorem huaPickrellLaw_probability (s : ℝ) (hs : -(1/2:ℝ)<s) (n : ℕ) :
    IsProbabilityMeasure (huaPickrellLaw s n) := by
  refine ⟨?_⟩
  rw [huaPickrellLaw,Measure.smul_apply,huaPickrellUnnormalized,withDensity_apply _ MeasurableSet.univ,
    setLIntegral_univ,huaWeight_lintegral s hs n,smul_eq_mul,← ENNReal.ofReal_mul (inv_nonneg.mpr (huaNormalizer_pos s hs n).le),
    inv_mul_cancel₀ (huaNormalizer_pos s hs n).ne',ENNReal.ofReal_one]


def principalCorner {n : ℕ} (H : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) :
    Matrix (Fin n) (Fin n) ℂ := H.submatrix Fin.castSucc Fin.castSucc

theorem measurable_principalCorner (n : ℕ) : Measurable (principalCorner (n:=n)) := by
  unfold principalCorner Matrix.submatrix
  fun_prop

@[simp] theorem principalCorner_append {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (v : Fin n→ℂ) (c : ℝ) :
    principalCorner (hermitianAppend A v c)=A := by
  ext i j
  exact hermitianAppend_castSucc A v c i j

/-- The actual unnormalized pushforward, which holds as a measure equality
on every Borel set of the smaller Hermitian space. -/
theorem huaPickrellUnnormalized_corner (s : ℝ) (hs : -(1/2:ℝ)<s) (n : ℕ) :
    Measure.map (principalCorner (n:=n)) (huaPickrellUnnormalized s (n+1))=
      ENNReal.ofReal (huaCornerFactor n (s+n+1)) • huaPickrellUnnormalized s n := by
  classical
  let F : Matrix (Fin (n+1)) (Fin (n+1)) ℂ→ℝ≥0∞ := fun H=>ENNReal.ofReal (huaWeight (s+(n+1:ℕ)) H)
  have hF : Measurable F := ENNReal.measurable_ofReal.comp (huaWeight_measurable _)
  let g : Matrix (Fin n) (Fin n) ℂ×HermitianIncrement n→Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
    fun p=>hermitianAppend p.1 p.2.1 p.2.2
  have hg : Measurable g := (continuous_hermitianAppend n).measurable
  have hn : 0≤(n:ℝ):=Nat.cast_nonneg _
  have hc := huaCornerFactor_pos n (s+n+1) (by linarith) (by linarith)
  ext S hS
  have hpre : MeasurableSet ((principalCorner (n:=n))⁻¹' S) := (measurable_principalCorner n) hS
  rw [Measure.map_apply (measurable_principalCorner n) hS,huaPickrellUnnormalized,withDensity_apply _ hpre]
  change (∫⁻ H in (principalCorner (n:=n))⁻¹' S,F H ∂hermitianVolume (n+1))=_
  rw [← lintegral_indicator hpre,hermitianVolume_block,lintegral_map (hF.indicator hpre) hg]
  have hmeas : Measurable (fun p : Matrix (Fin n) (Fin n) ℂ×HermitianIncrement n=>
      ((principalCorner (n:=n))⁻¹' S).indicator F (g p)) :=
    (hF.indicator hpre).comp hg
  rw [lintegral_prod _ hmeas.aemeasurable]
  have he (A : Matrix (Fin n) (Fin n) ℂ) (w : HermitianIncrement n) :
      ((principalCorner (n:=n))⁻¹' S).indicator F (g (A,w))=
        if A∈S then F (hermitianAppend A w.1 w.2) else 0 := by
    simp [g,Set.indicator_apply,principalCorner_append]
  simp_rw [he]
  have hav : (∫⁻ A,∫⁻ w : HermitianIncrement n,if A∈S then F (hermitianAppend A w.1 w.2) else 0
      ∂volume ∂hermitianVolume n)=
        ∫⁻ A,S.indicator (fun A=>ENNReal.ofReal (huaWeight (s+n) A*huaCornerFactor n (s+n+1))) A
          ∂hermitianVolume n := by
    apply lintegral_congr_ae
    filter_upwards [hermitianVolume_ae_hermitian n] with A hA
    by_cases ha:A∈S
    · simp only [if_pos ha,Set.indicator_of_mem ha]
      unfold F
      have he := huaBlockIntegral_prod A hA (s+n+1) (by linarith) (by linarith)
      rw [show s+(n:ℝ)+1-1=s+n by ring] at he
      rw [Nat.cast_add,Nat.cast_one,← add_assoc]
      exact he
    · simp [ha,Set.indicator_of_notMem]
  rw [hav,lintegral_indicator hS,Measure.smul_apply,huaPickrellUnnormalized,withDensity_apply _ hS,smul_eq_mul]
  have hf (A : Matrix (Fin n) (Fin n) ℂ) :
      ENNReal.ofReal (huaWeight (s+n) A*huaCornerFactor n (s+n+1))=
        ENNReal.ofReal (huaCornerFactor n (s+n+1))*ENNReal.ofReal (huaWeight (s+n) A) := by
    rw [mul_comm,ENNReal.ofReal_mul hc.le]
  simp_rw [hf]
  have hm : Measurable (fun A : Matrix (Fin n) (Fin n) ℂ=>ENNReal.ofReal (huaWeight (s+n) A)) :=
    ENNReal.measurable_ofReal.comp (huaWeight_measurable _)
  rw [lintegral_const_mul'' _ hm.aemeasurable]

/-- Full real-parameter projective consistency of the normalized finite
Hua–Pickrell matrix laws. -/
theorem huaPickrellLaw_corner (s : ℝ) (hs : -(1/2:ℝ)<s) (n : ℕ) :
    Measure.map (principalCorner (n:=n)) (huaPickrellLaw s (n+1))=huaPickrellLaw s n := by
  have hn : 0≤(n:ℝ):=Nat.cast_nonneg _
  have hc := huaCornerFactor_pos n (s+n+1) (by linarith) (by linarith)
  have hZ := huaNormalizer_pos s hs n
  rw [huaPickrellLaw,Measure.map_smul _ (measurable_principalCorner n).aemeasurable,
    huaPickrellUnnormalized_corner s hs n,smul_smul,huaPickrellLaw,huaNormalizer]
  have he : ENNReal.ofReal ((huaNormalizer s n*huaCornerFactor n (s+n+1))⁻¹)*
      ENNReal.ofReal (huaCornerFactor n (s+n+1))=ENNReal.ofReal ((huaNormalizer s n)⁻¹) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp [hZ.ne',hc.ne']
  change (ENNReal.ofReal ((huaNormalizer s n*huaCornerFactor n (s+n+1))⁻¹)*
    ENNReal.ofReal (huaCornerFactor n (s+n+1))) • huaPickrellUnnormalized s n=_
  rw [he]

def principalCornerTo {m n : ℕ} (h : m≤n) (H : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin m) (Fin m) ℂ := H.submatrix (Fin.castLE h) (Fin.castLE h)

theorem measurable_principalCornerTo {m n : ℕ} (h : m≤n) : Measurable (principalCornerTo h) := by
  unfold principalCornerTo Matrix.submatrix
  fun_prop

theorem huaPickrellLaw_all_corners (s : ℝ) (hs : -(1/2:ℝ)<s) (m n : ℕ) (h : m≤n) :
    Measure.map (principalCornerTo h) (huaPickrellLaw s n)=huaPickrellLaw s m := by
  induction n generalizing m with
  | zero =>
    have hm : m=0 := by omega
    subst m
    rw [show principalCornerTo h=id by funext H; ext i j; rfl,Measure.map_id]
  | succ n ih =>
    by_cases hm : m=n+1
    · subst m
      rw [show principalCornerTo h=id by funext H; ext i j; rfl,Measure.map_id]
    · have hn : m≤n := by omega
      have he : principalCornerTo h=principalCornerTo hn ∘ principalCorner (n:=n) := by
        funext H
        ext i j
        rfl
      rw [he,← Measure.map_map (measurable_principalCornerTo hn) (measurable_principalCorner n),
        huaPickrellLaw_corner s hs n,ih m hn]


theorem huaCornerFactor_eq_gamma (n : ℕ) (q : ℝ) (hq : (1/2:ℝ)<q) (hn : (n:ℝ)<2*q-1) :
    huaCornerFactor n q=Real.pi^(n+1)*Real.Gamma (2*q-1-n)/
      ((2:ℝ)^(2*q-2)*(Real.Gamma q)^2) := by
  have hq0 : 0<q := by linarith
  have hq1 : 0<2*q-1 := by linarith
  have hG : Real.Gamma q≠0 := (Real.Gamma_pos_of_pos hq0).ne'
  have hG' : Real.Gamma (2*q-1)≠0 := (Real.Gamma_pos_of_pos hq1).ne'
  have hd := Real.Gamma_mul_Gamma_add_half_of_pos (s:=q-1/2) (by linarith : 0<q-1/2)
  rw [show q-1/2+1/2=q by ring,show 2*(q-1/2)=2*q-1 by ring,
    show 1-(2*q-1)=2-2*q by ring] at hd
  have he : (2:ℝ)^(2-2*q)*(2:ℝ)^(2*q-2)=1 := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ)<2),show 2-2*q+(2*q-2)=0 by ring,Real.rpow_zero]
  have hf : Real.sqrt Real.pi*Real.Gamma (q-1/2)*(2:ℝ)^(2*q-2)*Real.Gamma q=
      Real.pi*Real.Gamma (2*q-1) := by
    calc
      _=(Real.Gamma (q-1/2)*Real.Gamma q)*(2:ℝ)^(2*q-2)*Real.sqrt Real.pi := by ring
      _=Real.Gamma (2*q-1)*((2:ℝ)^(2-2*q)*(2:ℝ)^(2*q-2))*(Real.sqrt Real.pi)^2 := by rw [hd]; ring
      _=_ := by rw [he,Real.sq_sqrt Real.pi_pos.le,mul_one,mul_comm]
  unfold huaCornerFactor scalarCauchyPowerConstant vectorCauchyPowerConstant
  rw [show (Real.pi^(n+1))=Real.pi^n*Real.pi by rw [pow_succ]]
  apply (eq_div_iff (by positivity : (2:ℝ)^(2*q-2)*(Real.Gamma q)^2≠0)).2
  calc
    _=(Real.sqrt Real.pi*Real.Gamma (q-1/2)*(2:ℝ)^(2*q-2)*Real.Gamma q)*
        (Real.pi^n*Real.Gamma (2*q-1-n)/Real.Gamma (2*q-1)) := by
      field_simp [hG]
    _=_ := by rw [hf]; field_simp [hG']

theorem huaNormalizer_eq_gamma_product (s : ℝ) (hs : -(1/2:ℝ)<s) (n : ℕ) :
    huaNormalizer s n=∏ i : Fin n,
      Real.pi^(i.val+1)*Real.Gamma (2*s+(i.val:ℝ)+1)/
        ((2:ℝ)^(2*s+2*(i.val:ℝ))*(Real.Gamma (s+(i.val:ℝ)+1))^2) := by
  induction n with
  | zero => simp [huaNormalizer]
  | succ n ih =>
    have hn : 0≤(n:ℝ):=Nat.cast_nonneg _
    rw [huaNormalizer,ih,Fin.prod_univ_castSucc,huaCornerFactor_eq_gamma n (s+n+1) (by linarith) (by linarith)]
    simp only [Fin.val_castSucc,Fin.val_last]
    congr 2 <;> ring_nf



/-- The zero-parameter law is precisely the existing Haar-unitary Cayley
Cauchy law, rather than a second normalization convention. -/
theorem huaPickrellLaw_zero_eq_cauchy (n : ℕ) [NeZero n] :
    huaPickrellLaw 0 n=cauchyMatrixLaw n := by
  have hs : -(1/2:ℝ)<0 := by norm_num
  have hZ := huaNormalizer_pos 0 hs n
  have hc : 0≤cauchySpectralConstant n/hermitianWeylFactor n :=
    by rw [cauchyMatrixDensity_constant]; positivity
  have hw : (fun H : Matrix (Fin n) (Fin n) ℂ=>ENNReal.ofReal (cauchyMatrixWeight H))
      =ᵐ[hermitianVolume n] (fun H=>ENNReal.ofReal (huaWeight (0+n) H)) := by
    filter_upwards [hermitianVolume_ae_hermitian n] with H hH
    rw [cauchyMatrixWeight,huaWeight,zero_add,Real.rpow_neg (det_one_sq_hermitian_pos H hH).le,
      Real.rpow_natCast,inv_pow]
  have hd : (hermitianVolume n).withDensity (fun H=>ENNReal.ofReal (cauchyMatrixWeight H))=
      huaPickrellUnnormalized 0 n :=
    withDensity_congr_ae hw
  have hu : huaPickrellUnnormalized 0 n univ=ENNReal.ofReal (huaNormalizer 0 n) := by
    rw [huaPickrellUnnormalized,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,huaWeight_lintegral 0 hs]
  have hp := (cauchyMatrixLaw_probability (N:=n)).measure_univ
  rw [cauchyMatrixLaw,hd,Measure.smul_apply,hu,smul_eq_mul,← ENNReal.ofReal_mul hc] at hp
  have hR := congrArg ENNReal.toReal hp
  rw [ENNReal.toReal_ofReal (mul_nonneg hc hZ.le),ENNReal.toReal_one] at hR
  have he : cauchySpectralConstant n/hermitianWeylFactor n=(huaNormalizer 0 n)⁻¹ := by
    rw [← one_div]
    exact (eq_div_iff hZ.ne').2 hR
  rw [huaPickrellLaw,cauchyMatrixLaw,hd,he]

end TruthMines.Core.Probability.GaussianSpectral
