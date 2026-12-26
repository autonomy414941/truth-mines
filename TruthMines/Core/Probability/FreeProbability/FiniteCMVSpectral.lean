/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.FiniteCMVInverse
public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten.UnitaryCommutant

/-! # Recovery of finite CMV spectral data

Cyclicity and the unitary spectral theorem give distinct circle nodes and
strictly positive endpoint weights. The original Verblunsky coefficients
are recovered from the actual atomic measure.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Polynomial Finset Complex Real Matrix
open scoped Matrix
namespace TruthMines.Core.Probability.GaussianSpectral.FiniteOPUC

private def spectralDiagonal {n : ℕ} (z : Fin n→ℂ) (hz : ∀ i,‖z i‖=1) :
    Matrix.unitaryGroup (Fin n) ℂ :=
  ⟨Matrix.diagonal z,TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten.diagonal_unitary z hz⟩

private theorem spectralDiagonal_pow {n : ℕ} (z : Fin n→ℂ) (hz : ∀ i,‖z i‖=1) (k : ℕ) :
    (spectralDiagonal z hz ^ k).val=Matrix.diagonal (fun i=>z i^k) := by
  induction k with
  | zero=>simp [spectralDiagonal,← Matrix.diagonal_one]
  | succ k ih =>
    rw [pow_succ]
    change (spectralDiagonal z hz ^ k).val*Matrix.diagonal z=_
    rw [ih,Matrix.diagonal_mul_diagonal]
    congr 1

private theorem spectralDiagonal_zpow {n : ℕ} (z : Fin n→ℂ) (hz : ∀ i,‖z i‖=1) (k : ℤ) :
    (spectralDiagonal z hz ^ k).val=Matrix.diagonal (fun i=>z i^k) := by
  cases k with
  | ofNat k =>
    simp only [Int.ofNat_eq_natCast,zpow_natCast]
    exact spectralDiagonal_pow z hz k
  | negSucc k =>
    rw [show Int.negSucc k= -((k+1:ℕ):ℤ) by omega,_root_.zpow_neg,zpow_natCast]
    change ((spectralDiagonal z hz ^ (k+1)).val)ᴴ=_
    rw [spectralDiagonal_pow,Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    change star (z i^(k+1))=_
    rw [star_pow]
    have hzi : z i≠0 := by intro h;simpa [h] using hz i
    have hs : star (z i)=(z i)⁻¹ := by
      rw [← one_div];apply (eq_div_iff hzi).2
      rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,hz i]
      norm_num
    rw [hs,inv_pow,_root_.zpow_neg,zpow_natCast]

/-- Coordinates of the distinguished first vector in the actual unitary eigenbasis. -/
def endpointVector {n : ℕ} (W : Matrix.unitaryGroup (Fin (n+1)) ℂ) : Fin (n+1)→ℂ :=
  W.valᴴ*ᵥPi.single 0 1

theorem endpointVector_entry {n : ℕ} (W : Matrix.unitaryGroup (Fin (n+1)) ℂ)
    (i : Fin (n+1)) : endpointVector W i=star (W.val 0 i) := by
  simp [endpointVector,Matrix.mulVec_single_one,Matrix.col_apply,Matrix.conjTranspose_apply]

theorem cyclic_spectral_coordinates {n : ℕ} (α : Fin (n+1)→ℂ) (ha : AdmissibleCMV α)
    (W : Matrix.unitaryGroup (Fin (n+1)) ℂ) (z : Fin (n+1)→ℂ) (hz : ∀ i,‖z i‖=1)
    (hC : cmvMatrix α=W.val*Matrix.diagonal z*W.valᴴ) (j : Fin (n+1)) :
    W.valᴴ*ᵥcyclicVector α ha j=fun i=>z i^(laurentExponent j.val)*endpointVector W i := by
  have hU : cmvUnitary α ha=W*spectralDiagonal z hz*W⁻¹ := by
    apply Subtype.ext
    exact hC
  rw [cyclicVector,hU,conj_zpow]
  change W.valᴴ*ᵥ((W.val*(spectralDiagonal z hz ^ laurentExponent j.val).val*W.valᴴ)*ᵥPi.single 0 1)=_
  have hw : W.valᴴ*W.val=1 := Matrix.mem_unitaryGroup_iff'.mp W.prop
  rw [Matrix.mulVec_mulVec,← Matrix.mul_assoc,← Matrix.mul_assoc,
    hw,one_mul,← Matrix.mulVec_mulVec,spectralDiagonal_zpow]
  funext i
  rw [Matrix.mulVec_diagonal]
  rfl

theorem cyclic_spectral_matrix_entry {n : ℕ} (α : Fin (n+1)→ℂ) (ha : AdmissibleCMV α)
    (W : Matrix.unitaryGroup (Fin (n+1)) ℂ) (z : Fin (n+1)→ℂ) (hz : ∀ i,‖z i‖=1)
    (hC : cmvMatrix α=W.val*Matrix.diagonal z*W.valᴴ) (i j : Fin (n+1)) :
    (W.valᴴ*cyclicMatrix α ha) i j=z i^(laurentExponent j.val)*endpointVector W i := by
  exact congrFun (cyclic_spectral_coordinates α ha W z hz hC j) i

private theorem det_unitary_adjoint_ne_zero {n : ℕ} (W : Matrix.unitaryGroup (Fin n) ℂ) :
    W.valᴴ.det≠0 := by
  have h := congrArg Matrix.det (Matrix.mem_unitaryGroup_iff'.mp W.prop)
  rw [Matrix.det_mul,Matrix.det_one] at h
  change W.valᴴ.det*W.val.det=1 at h
  intro he
  rw [he,zero_mul] at h
  norm_num at h

theorem endpointVector_nonzero {n : ℕ} (α : Fin (n+1)→ℂ) (ha : AdmissibleCMV α)
    (W : Matrix.unitaryGroup (Fin (n+1)) ℂ) (z : Fin (n+1)→ℂ) (hz : ∀ i,‖z i‖=1)
    (hC : cmvMatrix α=W.val*Matrix.diagonal z*W.valᴴ) (i : Fin (n+1)) :
    endpointVector W i≠0 := by
  have hdet : (W.valᴴ*cyclicMatrix α ha).det≠0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero (det_unitary_adjoint_ne_zero W) (cyclicMatrix_det_ne_zero α ha)
  intro he
  exact hdet (Matrix.det_eq_zero_of_row_eq_zero i fun j=>by
    rw [cyclic_spectral_matrix_entry α ha W z hz hC i j,he,mul_zero])

theorem cmv_spectrum_injective {n : ℕ} (α : Fin (n+1)→ℂ) (ha : AdmissibleCMV α)
    (W : Matrix.unitaryGroup (Fin (n+1)) ℂ) (z : Fin (n+1)→ℂ) (hz : ∀ i,‖z i‖=1)
    (hC : cmvMatrix α=W.val*Matrix.diagonal z*W.valᴴ) : Function.Injective z := by
  let T := Matrix.diagonal (fun i=>(endpointVector W i)⁻¹)*(W.valᴴ*cyclicMatrix α ha)
  have hdet : T.det≠0 := by
    unfold T
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _=>inv_ne_zero
      (endpointVector_nonzero α ha W z hz hC i)))
      (mul_ne_zero (det_unitary_adjoint_ne_zero W) (cyclicMatrix_det_ne_zero α ha))
  have he (i j : Fin (n+1)) : T i j=z i^(laurentExponent j.val) := by
    unfold T
    rw [Matrix.diagonal_mul,cyclic_spectral_matrix_entry α ha W z hz hC]
    rw [← mul_left_comm (z i^(laurentExponent j.val)),
      inv_mul_cancel₀ (endpointVector_nonzero α ha W z hz hC i),mul_one]
  intro i j hij
  by_contra hne
  exact hdet (Matrix.det_zero_of_row_eq hne (by
    funext k;change T i k=T j k;rw [he,he,hij]))

theorem endpoint_weights_sum {n : ℕ} (W : Matrix.unitaryGroup (Fin (n+1)) ℂ) :
    ∑ i,Complex.normSq (endpointVector W i)=1 := by
  have h := congrArg (fun A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ=>A 0 0)
    (Matrix.mem_unitaryGroup_iff.mp W.prop)
  change (∑ k,W.val 0 k*star (W.val 0 k))=1 at h
  simp only [Complex.star_def,Complex.mul_conj,← Complex.ofReal_sum] at h
  simp_rw [endpointVector_entry,Complex.star_def,Complex.normSq_conj]
  exact_mod_cast h

/-- The finite CMV spectrum consists of distinct unit-circle nodes,
with genuine strictly positive normalized endpoint spectral masses. -/
theorem cmv_spectral_data {n : ℕ} (α : Fin (n+1)→ℂ) (ha : AdmissibleCMV α) :
    ∃ (d : CircleData (n+1)) (W : Matrix.unitaryGroup (Fin (n+1)) ℂ),
      cmvMatrix α=W.val*Matrix.diagonal d.z*W.valᴴ ∧
        ∀ i,d.w i=Complex.normSq (endpointVector W i) := by
  obtain ⟨W,z,hz,hU⟩ := TruthMines.Core.LinearAlgebra.unitary_spectral_diagonalization (cmvUnitary α ha)
  have hC : cmvMatrix α=W.val*Matrix.diagonal z*W.valᴴ := hU
  let d : CircleData (n+1) := {
    z := z
    w := fun i=>Complex.normSq (endpointVector W i)
    distinct := cmv_spectrum_injective α ha W z hz hC
    unit := fun i=>by rw [Complex.normSq_eq_norm_sq,hz i];norm_num
    weight_pos := fun i=>Complex.normSq_pos.mpr (endpointVector_nonzero α ha W z hz hC i)
    normed := endpoint_weights_sum W }
  exact ⟨d,W,hC,fun i=>rfl⟩


/-- Inverse index for the canonical alternating Laurent exponents. -/
def laurentRank (e : ℤ) : ℕ :=
  if e≤0 then Int.toNat (-2*e) else Int.toNat (2*e-1)

theorem laurentExponent_rank (e : ℤ) : laurentExponent (laurentRank e)=e := by
  unfold laurentRank laurentExponent
  by_cases he : e≤0
  · rw [if_pos he]
    have hc : ((Int.toNat (-2*e):ℕ):ℤ)= -2*e := Int.toNat_of_nonneg (by omega)
    have hm : Int.toNat (-2*e)%2=0 := by omega
    rw [if_pos hm]
    omega
  · rw [if_neg he]
    have hc : ((Int.toNat (2*e-1):ℕ):ℤ)=2*e-1 := Int.toNat_of_nonneg (by omega)
    have hm : Int.toNat (2*e-1)%2≠0 := by omega
    rw [if_neg hm]
    omega

private theorem rank_le_degree (j m : ℕ) (hm : m≤j) :
    laurentRank ((m:ℤ)-((j/2:ℕ):ℤ))≤j := by
  unfold laurentRank
  split_ifs with h
  · omega
  · omega

private def leadIndex (j : ℕ) : ℕ := if j%2=0 then 0 else j

private theorem leadIndex_le (j : ℕ) : leadIndex j≤j := by unfold leadIndex;split_ifs <;> omega

private theorem rank_leadIndex (j : ℕ) :
    laurentRank ((leadIndex j:ℤ)-((j/2:ℕ):ℤ))=j := by
  unfold leadIndex laurentRank
  split_ifs <;> omega

private theorem rank_eq_degree (j m : ℕ)
    (h : laurentRank ((m:ℤ)-((j/2:ℕ):ℤ))=j) : m=leadIndex j := by
  have he := laurentExponent_rank ((m:ℤ)-((j/2:ℕ):ℤ))
  rw [h] at he
  unfold laurentExponent leadIndex at *
  split_ifs at he ⊢ <;> omega

private def rankIndex {n : ℕ} (j : Fin n) (m : Fin (j.val+1)) : Fin n :=
  ⟨laurentRank ((m.val:ℤ)-((j.val/2:ℕ):ℤ)),
    (rank_le_degree _ _ (Nat.le_of_lt_succ m.isLt)).trans_lt j.isLt⟩

private theorem rankIndex_le {n : ℕ} (j : Fin n) (m : Fin (j.val+1)) :
    (rankIndex j m).val≤j.val := rank_le_degree _ _ (Nat.le_of_lt_succ m.isLt)

private theorem rankIndex_exp {n : ℕ} (j : Fin n) (m : Fin (j.val+1)) :
    laurentExponent (rankIndex j m).val=(m.val:ℤ)-((j.val/2:ℕ):ℤ) :=
  laurentExponent_rank _

private def leadingIndex {n : ℕ} (j : Fin n) : Fin (j.val+1) :=
  ⟨leadIndex j.val,Nat.lt_succ_of_le (leadIndex_le _)⟩

private theorem rankIndex_leading {n : ℕ} (j : Fin n) : rankIndex j (leadingIndex j)=j :=
  Fin.ext (rank_leadIndex _)

private theorem rankIndex_not_leading {n : ℕ} (j : Fin n) (m : Fin (j.val+1))
    (hm : m≠leadingIndex j) : (rankIndex j m).val<j.val := by
  refine lt_of_le_of_ne (rankIndex_le j m) ?_
  intro h
  exact hm (Fin.ext (rank_eq_degree j.val m.val h))

private theorem chiPoly_leading_coeff {n : ℕ} (d : CircleData n) (j : Fin n) :
    (chiPoly d j).coeff (leadingIndex j).val=1 := by
  unfold chiPoly leadingIndex leadIndex
  split_ifs with hj
  · exact starReverse_coeff_zero _ (circleOP_spec d j.castSucc).1
  · change (circleOP d j.castSucc).coeff j.castSucc.val=1
    rw [← (circleOP_spec d j.castSucc).2.1]
    exact (circleOP_spec d j.castSucc).1

private theorem chi_eval_expansion {n : ℕ} (d : CircleData n) (j t : Fin n) :
    chi d j t=∑ m : Fin (j.val+1),
      ((chiPoly d j).coeff m.val/(opScale d j:ℂ))*d.z t^(laurentExponent (rankIndex j m).val) := by
  unfold chi shiftedEval
  have he := Polynomial.eval_eq_sum_range' (p:=chiPoly d j)
    (n:=j.val+1) (Nat.lt_succ_of_le (chiPoly_degree d j)) (d.z t)
  rw [he,← Fin.sum_univ_eq_sum_range,Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro m _
  rw [rankIndex_exp,_root_.zpow_sub₀ (circle_nonzero d t),zpow_natCast,zpow_natCast,_root_.zpow_neg,zpow_natCast]
  ring

private theorem cyclicVector_spectral_sum {n : ℕ} (α : Fin (n+1)→ℂ) (ha : AdmissibleCMV α)
    (W : Matrix.unitaryGroup (Fin (n+1)) ℂ) (z : Fin (n+1)→ℂ) (hz : ∀ i,‖z i‖=1)
    (hC : cmvMatrix α=W.val*Matrix.diagonal z*W.valᴴ) (j i : Fin (n+1)) :
    cyclicVector α ha j i=
      ∑ k,W.val i k*(z k^(laurentExponent j.val)*endpointVector W k) := by
  have h := congrArg (fun v : Fin (n+1)→ℂ=>W.val*ᵥv)
    (cyclic_spectral_coordinates α ha W z hz hC j)
  have hw : W.val*W.valᴴ=1 := Matrix.mem_unitaryGroup_iff.mp W.prop
  rw [Matrix.mulVec_mulVec,hw,Matrix.one_mulVec] at h
  exact congrFun h i

/-- Spectral eigenvector phase chosen to make the endpoint coordinate
equal to the positive square root of its mass. -/
def endpointPhase {n : ℕ} (d : CircleData (n+1)) (W : Matrix.unitaryGroup (Fin (n+1)) ℂ)
    (i : Fin (n+1)) : ℂ := endpointVector W i/(Real.sqrt (d.w i):ℂ)

private theorem endpointPhase_mul_sqrt {n : ℕ} (d : CircleData (n+1))
    (W : Matrix.unitaryGroup (Fin (n+1)) ℂ) (i : Fin (n+1)) :
    endpointPhase d W i*(Real.sqrt (d.w i):ℂ)=endpointVector W i := by
  unfold endpointPhase
  exact div_mul_cancel₀ _ (by exact_mod_cast (Real.sqrt_pos.2 (d.weight_pos i)).ne')

private theorem endpointPhase_norm {n : ℕ} (d : CircleData (n+1))
    (W : Matrix.unitaryGroup (Fin (n+1)) ℂ)
    (hw : ∀ i,d.w i=Complex.normSq (endpointVector W i)) (i : Fin (n+1)) :
    ‖endpointPhase d W i‖=1 := by
  unfold endpointPhase
  rw [norm_div,show ‖(Real.sqrt (d.w i):ℂ)‖=Real.sqrt (d.w i) by
    rw [Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)],
    hw i,← Complex.norm_def]
  exact div_self (by rw [Complex.norm_def,← hw i];exact (Real.sqrt_pos.2 (d.weight_pos i)).ne')

/-- Native change of basis from the recovered spectral coordinates to
the original CMV coordinates. -/
def recoveredTransform {n : ℕ} (d : CircleData (n+1)) (W : Matrix.unitaryGroup (Fin (n+1)) ℂ) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  W.val*Matrix.diagonal (endpointPhase d W)*chiMatrix d

theorem recoveredTransform_apply {n : ℕ} (d : CircleData (n+1))
    (W : Matrix.unitaryGroup (Fin (n+1)) ℂ) (i j : Fin (n+1)) :
    recoveredTransform d W i j=∑ k,W.val i k*endpointVector W k*chi d j k := by
  unfold recoveredTransform
  rw [Matrix.mul_assoc,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.diagonal_mul]
  change W.val i k*(endpointPhase d W k*((Real.sqrt (d.w k):ℂ)*chi d j k))=_
  rw [← mul_assoc (endpointPhase d W k),endpointPhase_mul_sqrt]
  ring

private theorem recoveredTransform_expansion {n : ℕ} (α : Fin (n+1)→ℂ) (ha : AdmissibleCMV α)
    (d : CircleData (n+1)) (W : Matrix.unitaryGroup (Fin (n+1)) ℂ)
    (hC : cmvMatrix α=W.val*Matrix.diagonal d.z*W.valᴴ) (i j : Fin (n+1)) :
    recoveredTransform d W i j=∑ m : Fin (j.val+1),
      ((chiPoly d j).coeff m.val/(opScale d j:ℂ))*cyclicVector α ha (rankIndex j m) i := by
  have hz (k : Fin (n+1)) : ‖d.z k‖=1 := by rw [Complex.norm_def,d.unit,Real.sqrt_one]
  rw [recoveredTransform_apply]
  simp_rw [chi_eval_expansion d j]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  rw [cyclicVector_spectral_sum α ha W d.z hz hC (rankIndex j m),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem recoveredTransform_upper {n : ℕ} (α : Fin (n+1)→ℂ) (ha : AdmissibleCMV α)
    (d : CircleData (n+1)) (W : Matrix.unitaryGroup (Fin (n+1)) ℂ)
    (hC : cmvMatrix α=W.val*Matrix.diagonal d.z*W.valᴴ) :
    (recoveredTransform d W).IsUpperTriangular := by
  intro i j hij
  rw [recoveredTransform_expansion α ha d W hC]
  apply Finset.sum_eq_zero
  intro m _
  rw [(cyclicVector_triangular_positive α ha (rankIndex j m)).1 i ((rankIndex_le j m).trans_lt hij),mul_zero]

theorem recoveredTransform_positive_diagonal {n : ℕ} (α : Fin (n+1)→ℂ)
    (ha : AdmissibleCMV α) (d : CircleData (n+1)) (W : Matrix.unitaryGroup (Fin (n+1)) ℂ)
    (hC : cmvMatrix α=W.val*Matrix.diagonal d.z*W.valᴴ) (j : Fin (n+1)) :
    ∃ r : ℝ,0<r∧recoveredTransform d W j j=(r:ℂ) := by
  rw [recoveredTransform_expansion α ha d W hC,Finset.sum_eq_single (leadingIndex j)]
  · rw [rankIndex_leading,chiPoly_leading_coeff]
    obtain ⟨r,hr,hrv⟩ := (cyclicVector_triangular_positive α ha j).2
    refine ⟨r/opScale d j,div_pos hr (opScale_pos d j),?_⟩
    rw [hrv]
    push_cast;ring
  · intro m _ hm
    rw [(cyclicVector_triangular_positive α ha (rankIndex j m)).1 j (rankIndex_not_leading j m hm),mul_zero]
  · simp

theorem recoveredTransform_unitary {n : ℕ} (d : CircleData (n+1))
    (W : Matrix.unitaryGroup (Fin (n+1)) ℂ)
    (hw : ∀ i,d.w i=Complex.normSq (endpointVector W i)) :
    recoveredTransform d W∈Matrix.unitaryGroup (Fin (n+1)) ℂ := by
  unfold recoveredTransform
  exact (Matrix.unitaryGroup (Fin (n+1)) ℂ).mul_mem
    ((Matrix.unitaryGroup (Fin (n+1)) ℂ).mul_mem W.prop
      (TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten.diagonal_unitary _ (endpointPhase_norm d W hw)))
    (Matrix.mem_unitaryGroup_iff'.mpr (chiMatrix_gram d))

private theorem unitary_upper_positive_eq_one {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ)
    (hU : T∈Matrix.unitaryGroup (Fin n) ℂ) (htri : T.IsUpperTriangular)
    (hpos : ∀ j,∃ r : ℝ,0<r∧T j j=(r:ℂ)) : T=1 := by
  have hgram := Matrix.mem_unitaryGroup_iff'.mp hU
  change Tᴴ*T=1 at hgram
  have h (m : ℕ) : ∀ j : Fin n,j.val=m→∀ i : Fin n,T i j=(1:Matrix (Fin n) (Fin n) ℂ) i j := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro j hj
      have hoff (i : Fin n) (hne : i≠j) : T i j=0 := by
        rcases lt_or_gt_of_ne hne with hi|hi
        · have hprev := ih i.val (by rw [← hj];exact hi) i rfl
          have he := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ=>A i j) hgram
          rw [Matrix.mul_apply,Matrix.one_apply_ne hne] at he
          simp only [Matrix.conjTranspose_apply] at he
          rw [Finset.sum_eq_single i] at he
          · simpa [hprev,Matrix.one_apply_eq] using he
          · intro k _ hk
            rw [hprev k,Matrix.one_apply_ne hk,star_zero,zero_mul]
          · simp
        · exact htri hi
      intro i
      by_cases hij : i=j
      · subst i
        obtain ⟨r,hr,hjr⟩ := hpos j
        have he := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ=>A j j) hgram
        rw [Matrix.mul_apply,Matrix.one_apply_eq,Finset.sum_eq_single j] at he
        · simp only [Matrix.conjTranspose_apply,hjr,Complex.star_def,Complex.conj_ofReal] at he
          have hr2 : r*r=1 := by exact_mod_cast he
          have hr1 : r=1 := by nlinarith
          rw [hjr,hr1,Complex.ofReal_one,Matrix.one_apply_eq]
        · intro i _ hne
          simp [Matrix.conjTranspose_apply,hoff i hne]
        · simp
      · rw [hoff _ hij,Matrix.one_apply_ne hij]
  ext i j
  exact h j.val j rfl i

theorem recoveredTransform_eq_one {n : ℕ} (α : Fin (n+1)→ℂ) (ha : AdmissibleCMV α)
    (d : CircleData (n+1)) (W : Matrix.unitaryGroup (Fin (n+1)) ℂ)
    (hC : cmvMatrix α=W.val*Matrix.diagonal d.z*W.valᴴ)
    (hw : ∀ i,d.w i=Complex.normSq (endpointVector W i)) : recoveredTransform d W=1 :=
  unitary_upper_positive_eq_one _ (recoveredTransform_unitary d W hw)
    (recoveredTransform_upper α ha d W hC) (recoveredTransform_positive_diagonal α ha d W hC)

/-- The actual spectral basis with positive endpoint phase intertwines
the original diagonalized unitary with the native CMV matrix. -/
theorem recoveredTransform_intertwines {n : ℕ} (d : CircleData (n+1))
    (W : Matrix.unitaryGroup (Fin (n+1)) ℂ) :
    (W.val*Matrix.diagonal d.z*W.valᴴ)*recoveredTransform d W=
      recoveredTransform d W*cmvMatrix (verblunsky d) := by
  let D := Matrix.diagonal d.z
  let P := Matrix.diagonal (endpointPhase d W)
  let B := chiMatrix d
  have hcmv : Bᴴ*D*B=cmvMatrix (verblunsky d) := cmv_diagonalization d
  have hB : B∈Matrix.unitaryGroup (Fin (n+1)) ℂ := Matrix.mem_unitaryGroup_iff'.mpr (chiMatrix_gram d)
  have hBB : B*Bᴴ=1 := Matrix.mem_unitaryGroup_iff.mp hB
  have hWW : W.valᴴ*W.val=1 := Matrix.mem_unitaryGroup_iff'.mp W.prop
  have hDB : D*B=B*cmvMatrix (verblunsky d) := by
    calc
      _=(B*Bᴴ)*(D*B) := by rw [hBB,one_mul]
      _=B*(Bᴴ*D*B) := by simp [Matrix.mul_assoc]
      _=_ := by rw [hcmv]
  have hDP : D*P=P*D := by
    unfold D P
    rw [Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
    congr 1;funext i;exact mul_comm _ _
  change (W.val*D*W.valᴴ)*(W.val*P*B)=(W.val*P*B)*cmvMatrix (verblunsky d)
  calc
    _=W.val*D*(W.valᴴ*(W.val*(P*B))) := by simp [Matrix.mul_assoc]
    _=W.val*D*(P*B) := by rw [← Matrix.mul_assoc W.valᴴ W.val (P*B),hWW,one_mul]
    _=W.val*(D*P)*B := by simp [Matrix.mul_assoc]
    _=W.val*(P*D)*B := by rw [hDP]
    _=W.val*P*(D*B) := by simp [Matrix.mul_assoc]
    _=_ := by rw [hDB];simp [Matrix.mul_assoc]

/-- The inverse finite Verblunsky theorem: every admissible complex
coefficient sequence is recovered exactly from its genuine CMV
spectral measure with strictly positive endpoint masses. -/
theorem finite_verblunsky_inverse {n : ℕ} (α : Fin (n+1)→ℂ) (ha : AdmissibleCMV α) :
    ∃ (d : CircleData (n+1)) (W : Matrix.unitaryGroup (Fin (n+1)) ℂ),
      cmvMatrix α=W.val*Matrix.diagonal d.z*W.valᴴ ∧
      (∀ i,d.w i=Complex.normSq (endpointVector W i)) ∧ verblunsky d=α := by
  obtain ⟨d,W,hC,hw⟩ := cmv_spectral_data α ha
  refine ⟨d,W,hC,hw,?_⟩
  have he := recoveredTransform_intertwines d W
  rw [← hC,recoveredTransform_eq_one α ha d W hC hw,mul_one,one_mul] at he
  exact (cmvMatrix_parameters_injective ha (verblunsky_admissible d) he).symm


end TruthMines.Core.Probability.GaussianSpectral.FiniteOPUC
