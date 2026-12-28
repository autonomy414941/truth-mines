/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeIKFrameWave5

@[expose] public noncomputable section

open Finset Function Matrix
open scoped BigOperators
namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity

private lemma abs_sub_pair5 (a b : ℝ) : |a-b| ≤ |a|+|b| := by
  simpa only [sub_eq_add_neg,abs_neg] using abs_add_le a (-b)

private lemma abs_seven5 {a b c d e f g A B C D E F G : ℝ}
    (ha : |a| ≤ A) (hb : |b| ≤ B) (hc : |c| ≤ C)
    (hd : |d| ≤ D) (he : |e| ≤ E) (hf : |f| ≤ F) (hg : |g| ≤ G) :
    |a+b-c-d-e-f-g| ≤ A+B+C+D+E+F+G := by
  have h0 := (abs_add_le a b).trans (add_le_add ha hb)
  have h1 := (abs_sub_pair5 (a+b) c).trans (add_le_add h0 hc)
  have h2 := (abs_sub_pair5 (a+b-c) d).trans (add_le_add h1 hd)
  have h3 := (abs_sub_pair5 (a+b-c-d) e).trans (add_le_add h2 he)
  have h4 := (abs_sub_pair5 (a+b-c-d-e) f).trans (add_le_add h3 hf)
  exact (abs_sub_pair5 (a+b-c-d-e-f) g).trans (add_le_add h4 hg)

private lemma matrix_mul_abs5 (A B : Matrix (Fin 5) (Fin 5) ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hA : ∀ i j, |A i j| ≤ a) (hB : ∀ i j, |B i j| ≤ b)
    (i j : Fin 5) : |(A*B) i j| ≤ 5*a*b := by
  rw [Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin 5, a*b := Finset.sum_le_sum fun l _ => by
      rw [abs_mul]
      exact mul_le_mul (hA _ _) (hB _ _) (abs_nonneg _) ha
    _ = _ := by simp [mul_assoc]

private lemma ikFrameTrace_abs5
    (G : Matrix (Fin 5) (Fin 5) ℝ) (T : IKTensor5 5)
    {a b : ℝ} (ha : 0 ≤ a) (hG : ∀ p q, |G p q| ≤ a)
    (hT : ∀ k i, |T k i| ≤ b) (k : Fin 5) (i : Fin 3 → Fin 5) :
    |ikFrameTrace5 G T k i| ≤ 25*a*b := by
  unfold ikFrameTrace5
  have hinner (p : Fin 5) :
      |∑ q : Fin 5, G q p*T k (Fin.cons q (Fin.cons p i))| ≤ 5*a*b := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin 5, a*b := Finset.sum_le_sum fun q _ => by
        rw [abs_mul]
        exact mul_le_mul (hG _ _) (hT _ _) (abs_nonneg _) ha
      _ = _ := by simp [mul_assoc]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin 5, 5*a*b := Finset.sum_le_sum fun p _ => hinner p
    _ = _ := by simp; ring

private lemma ikFrameHalf_abs5 {n : ℕ} {T : IKTensor5 n} {D : ℝ}
    (hD : 0 ≤ D) (hT : ∀ k i, |T k i| ≤ D) (k : Fin 5) (i : Fin n → Fin 5) :
    |(1/2:ℝ)*T k i| ≤ D := by
  rw [abs_mul]
  norm_num
  have h := mul_le_mul_of_nonneg_left (hT k i) (show 0 ≤ (1/2:ℝ) by norm_num)
  linarith

theorem ikFrameMetricCorrection_abs5 (d : IKFrameWaveData5)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hG : ∀ p q, |d.invMetric p q| ≤ C) (hB : ∀ k i, |d.B k i| ≤ D)
    (p q : Fin 5) : |ikFrameMetricCorrection5 d p q| ≤ 10*D*C := by
  have hB' (p q : Fin 5) : |ikFrameBMatrix5 d.B p q| ≤ D := hB p ![q]
  have hBt (p q : Fin 5) : |(ikFrameBMatrix5 d.B).transpose p q| ≤ D := hB' q p
  have h1 := matrix_mul_abs5 (ikFrameBMatrix5 d.B) d.invMetric hD hB' hG p q
  have h2 := matrix_mul_abs5 d.invMetric (ikFrameBMatrix5 d.B).transpose hC hG hBt p q
  unfold ikFrameMetricCorrection5
  rw [Matrix.add_apply]
  exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

theorem ikFrameGammaEffective_abs5 (d : IKFrameWaveData5) {D : ℝ} (hD : 0 ≤ D)
    (hdB : ∀ k i, |d.dB k i| ≤ D) (hP : ∀ k i, |d.P k i| ≤ D)
    (k : Fin 5) (i : Fin 2 → Fin 5) :
    |ikFrameGammaEffective5 d k i| ≤ 2*D := by
  unfold ikFrameGammaEffective5
  exact (abs_add_le _ _).trans ((add_le_add (hdB k i)
    (ikFrameHalf_abs5 hD hP k ![i 1,i 0])).trans_eq (by ring))

theorem ikFrameCurvatureEffective_abs5 (d : IKFrameWaveData5) {C D : ℝ}
    (hC : 1 ≤ C) (hD : 0 ≤ D)
    (hR : ∀ k i, |d.R k i| ≤ C)
    (hB : ∀ k i, |d.B k i| ≤ D) (hW : ∀ k i, |d.W k i| ≤ D)
    (k : Fin 5) (i : Fin 3 → Fin 5) :
    |ikFrameCurvatureEffective5 d k i| ≤ 21*C*D := by
  have hC0 : 0 ≤ C := by linarith
  have h := ikFrameEndo3_5_abs_le d.B d.R k i hD hC0 hB hR
  unfold ikFrameCurvatureEffective5
  refine (abs_sub_pair5 _ _).trans ((add_le_add (hW k i) h).trans ?_)
  have hCD := mul_le_mul_of_nonneg_right hC hD
  linarith only [hCD]

theorem ikFrameWaveLeading_abs5 (d : IKFrameWaveData5) {C : ℝ}
    (hC : 1 ≤ C) (hR : ∀ k i, |d.R k i| ≤ C) (hddR : ∀ k i, |d.ddR k i| ≤ C)
    (k : Fin 5) (i : Fin 5 → Fin 5) :
    |ikFrameWaveLeading5 d k i| ≤ 41*C^2 := by
  have hC0 : 0 ≤ C := by linarith
  have h := ikFramePenrose5_abs_le d.R d.R k i hC0 hC0 hR hR
  unfold ikFrameWaveLeading5
  refine (abs_add_le _ _).trans ((add_le_add (hddR k i) h).trans ?_)
  have hCC := mul_le_mul_of_nonneg_right hC hC0
  linarith only [hCC]

theorem ikFrameWaveTrailing_abs5 (d : IKFrameWaveData5) {C D : ℝ}
    (hC : 1 ≤ C) (hD : 0 ≤ D)
    (hR : ∀ k i, |d.R k i| ≤ C) (hdR : ∀ k i, |d.dR k i| ≤ C)
    (hddR : ∀ k i, |d.ddR k i| ≤ C)
    (hB : ∀ k i, |d.B k i| ≤ D) (hdB : ∀ k i, |d.dB k i| ≤ D)
    (hP : ∀ k i, |d.P k i| ≤ D) (hdP : ∀ k i, |d.dP k i| ≤ D)
    (hW : ∀ k i, |d.W k i| ≤ D) (k : Fin 5) (i : Fin 5 → Fin 5) :
    |ikFrameWaveTrailing5 d k i| ≤ 2000*C^2*D := by
  have hC0 : 0 ≤ C := by linarith
  have hΓ := ikFrameGammaEffective_abs5 d hD hdB hP
  have hE := ikFrameCurvatureEffective_abs5 d hC hD hR hB hW
  have hΓ0 : 0 ≤ 2*D := by positivity
  have hE0 : 0 ≤ 21*C*D := by positivity
  let t0 := ikFrameDBDR5 d.dB d.dR k i
  let t1 := ikFrameBDDR5 d.B d.ddR k i
  let t2 := ikFrameGammaDR5 (ikFrameGammaEffective5 d) d.dR k i
  let t3 := ikFrameDPR5 (fun r j => (1/2:ℝ)*d.dP r j) d.R k i
  let t4 := ikFramePDR5 (fun r j => (1/2:ℝ)*d.P r j) d.dR k i
  let t5 := ikFramePenrose5 (ikFrameCurvatureEffective5 d) d.R k i
  let t6 := ikFramePenrose5 d.R (ikFrameCurvatureEffective5 d) k i
  have h0 : |t0| ≤ 20*D*C := ikFrameDBDR5_abs_le d.dB d.dR k i hD hC0 hdB hdR
  have h1 : |t1| ≤ 20*D*C := ikFrameBDDR5_abs_le d.B d.ddR k i hD hC0 hB hddR
  have h2 : |t2| ≤ 25*(2*D)*C :=
    ikFrameGammaDR5_abs_le (ikFrameGammaEffective5 d) d.dR k i hΓ0 hC0 hΓ hdR
  have h3 : |t3| ≤ 20*D*C :=
    ikFrameDPR5_abs_le (fun r j => (1/2:ℝ)*d.dP r j) d.R k i
      hD hC0 (ikFrameHalf_abs5 hD hdP) hR
  have h4 : |t4| ≤ 20*D*C :=
    ikFramePDR5_abs_le (fun r j => (1/2:ℝ)*d.P r j) d.dR k i
      hD hC0 (ikFrameHalf_abs5 hD hP) hdR
  have h5 : |t5| ≤ 40*(21*C*D)*C :=
    ikFramePenrose5_abs_le (ikFrameCurvatureEffective5 d) d.R k i hE0 hC0 hE hR
  have h6 : |t6| ≤ 40*C*(21*C*D) :=
    ikFramePenrose5_abs_le d.R (ikFrameCurvatureEffective5 d) k i hC0 hE0 hR hE
  change |t0+t1-t2-t3-t4-t5-t6| ≤ _
  refine (abs_seven5 h0 h1 h2 h3 h4 h5 h6).trans ?_
  have hCC : C ≤ C^2 := by nlinarith [mul_le_mul_of_nonneg_right hC hC0]
  have hCD := mul_le_mul_of_nonneg_right hCC hD
  have hn : 0 ≤ C^2*D := by positivity
  linarith only [hCD,hn]

/-- Uniform algebraic estimate of the entire framed wave RHS. Any common
bound on the five genuine deformation fields can be used for D, whereas
C controls the four actual background coefficient tensors. The independent
scale C is at least one, so the estimate does not hide inverse frame growth. -/
theorem ikFrameWaveRHS_abs_le5 (d : IKFrameWaveData5) {C D : ℝ}
    (hC : 1 ≤ C) (hD : 0 ≤ D)
    (hG : ∀ p q, |d.invMetric p q| ≤ C) (hR : ∀ k i, |d.R k i| ≤ C)
    (hdR : ∀ k i, |d.dR k i| ≤ C) (hddR : ∀ k i, |d.ddR k i| ≤ C)
    (hB : ∀ k i, |d.B k i| ≤ D) (hdB : ∀ k i, |d.dB k i| ≤ D)
    (hP : ∀ k i, |d.P k i| ≤ D) (hdP : ∀ k i, |d.dP k i| ≤ D)
    (hW : ∀ k i, |d.W k i| ≤ D) (k : Fin 5) (i : Fin 3 → Fin 5) :
    |ikFrameWaveRHS5 d k i| ≤ 100000*C^3*D := by
  have hC0 : 0 ≤ C := by linarith
  have hCorr := ikFrameMetricCorrection_abs5 d hC0 hD hG hB
  have hL := ikFrameWaveLeading_abs5 d hC hR hddR
  have hT := ikFrameWaveTrailing_abs5 d hC hD hR hdR hddR hB hdB hP hdP hW
  have hDC : 0 ≤ 10*D*C := by positivity
  have h1 := ikFrameTrace_abs5 (ikFrameMetricCorrection5 d) (ikFrameWaveLeading5 d) hDC hCorr hL k i
  have h2 := ikFrameTrace_abs5 d.invMetric (ikFrameWaveTrailing5 d) hC0 hG hT k i
  unfold ikFrameWaveRHS5
  refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
  have hn : 0 ≤ C^3*D := by positivity
  linarith only [hn]

/-- Genuine finite Frobenius energy in all mixed tensor slots. -/
def ikFrameTensorEnergy5 {n : ℕ} (T : IKTensor5 n) : ℝ :=
  ∑ k : Fin 5, ∑ i : Fin n → Fin 5, (T k i)^2

def ikFrameDeformationEnergy5 (d : IKFrameWaveData5) : ℝ :=
  ikFrameTensorEnergy5 d.B + ikFrameTensorEnergy5 d.dB +
    ikFrameTensorEnergy5 d.P + ikFrameTensorEnergy5 d.dP + ikFrameTensorEnergy5 d.W

private lemma ikFrameTensorEnergy_nonneg5 {n : ℕ} (T : IKTensor5 n) :
    0 ≤ ikFrameTensorEnergy5 T :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma ikFrameTensor_component_le_sqrt5 {n : ℕ} (T : IKTensor5 n)
    {E : ℝ} (hE : ikFrameTensorEnergy5 T ≤ E) (k : Fin 5) (i : Fin n → Fin 5) :
    |T k i| ≤ Real.sqrt E := by
  have hE0 : 0 ≤ E := (ikFrameTensorEnergy_nonneg5 T).trans hE
  have h1 : (T k i)^2 ≤ ∑ j : Fin n → Fin 5, (T k j)^2 :=
    Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have h2 : (∑ j : Fin n → Fin 5, (T k j)^2) ≤ ikFrameTensorEnergy5 T :=
    Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ k)
  apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg E)).mp
  rw [sq_abs,Real.sq_sqrt hE0]
  exact h1.trans (h2.trans hE)

/-- Direct Frobenius control, uniformly with respect to the invertible
frame as long as its actual transformed background coefficients are bounded. -/
theorem ikFrameWaveRHS_energy_le5 (d : IKFrameWaveData5) {C : ℝ}
    (hC : 1 ≤ C)
    (hG : ∀ p q, |d.invMetric p q| ≤ C) (hR : ∀ k i, |d.R k i| ≤ C)
    (hdR : ∀ k i, |d.dR k i| ≤ C) (hddR : ∀ k i, |d.ddR k i| ≤ C) :
    ikFrameTensorEnergy5 (ikFrameWaveRHS5 d) ≤
      625*(100000:ℝ)^2*C^6*ikFrameDeformationEnergy5 d := by
  let E := ikFrameDeformationEnergy5 d
  have hnB := ikFrameTensorEnergy_nonneg5 d.B
  have hndB := ikFrameTensorEnergy_nonneg5 d.dB
  have hnP := ikFrameTensorEnergy_nonneg5 d.P
  have hndP := ikFrameTensorEnergy_nonneg5 d.dP
  have hnW := ikFrameTensorEnergy_nonneg5 d.W
  have hE : 0 ≤ E := by unfold E ikFrameDeformationEnergy5; linarith only [hnB,hndB,hnP,hndP,hnW]
  have hB : ikFrameTensorEnergy5 d.B ≤ E := by unfold E ikFrameDeformationEnergy5; linarith only [hnB,hndB,hnP,hndP,hnW]
  have hdB : ikFrameTensorEnergy5 d.dB ≤ E := by unfold E ikFrameDeformationEnergy5; linarith only [hnB,hndB,hnP,hndP,hnW]
  have hP : ikFrameTensorEnergy5 d.P ≤ E := by unfold E ikFrameDeformationEnergy5; linarith only [hnB,hndB,hnP,hndP,hnW]
  have hdP : ikFrameTensorEnergy5 d.dP ≤ E := by unfold E ikFrameDeformationEnergy5; linarith only [hnB,hndB,hnP,hndP,hnW]
  have hW : ikFrameTensorEnergy5 d.W ≤ E := by unfold E ikFrameDeformationEnergy5; linarith only [hnB,hndB,hnP,hndP,hnW]
  have hC0 : 0 ≤ C := by linarith
  have hbound (k : Fin 5) (i : Fin 3 → Fin 5) :
      |ikFrameWaveRHS5 d k i| ≤ 100000*C^3*Real.sqrt E :=
    ikFrameWaveRHS_abs_le5 d hC (Real.sqrt_nonneg E) hG hR hdR hddR
      (ikFrameTensor_component_le_sqrt5 d.B hB)
      (ikFrameTensor_component_le_sqrt5 d.dB hdB)
      (ikFrameTensor_component_le_sqrt5 d.P hP)
      (ikFrameTensor_component_le_sqrt5 d.dP hdP)
      (ikFrameTensor_component_le_sqrt5 d.W hW) k i
  have hsq (k : Fin 5) (i : Fin 3 → Fin 5) :
      (ikFrameWaveRHS5 d k i)^2 ≤ (100000*C^3*Real.sqrt E)^2 := by
    have hn : 0 ≤ 100000*C^3*Real.sqrt E := by positivity
    have ht := (sq_le_sq₀ (abs_nonneg _) hn).mpr (hbound k i)
    simpa only [sq_abs] using ht
  unfold ikFrameTensorEnergy5
  calc
    _ ≤ ∑ _ : Fin 5, ∑ _ : Fin 3 → Fin 5, (100000*C^3*Real.sqrt E)^2 :=
      Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun i _ => hsq k i
    _ = 625*(100000*C^3*Real.sqrt E)^2 := by
      simp
      ring
    _ = _ := by
      rw [mul_pow,mul_pow,Real.sq_sqrt hE]
      unfold E
      ring

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
