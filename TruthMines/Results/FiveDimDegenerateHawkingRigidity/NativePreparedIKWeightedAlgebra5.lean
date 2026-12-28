/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativePreparedIKWeightedWave5

@[expose] public noncomputable section

open Finset Function Set
open scoped BigOperators InnerProductSpace Real

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity

lemma nativeNorm_smul_sq5 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a : ℝ) (u : E) :
    ‖a • u‖^2=a^2*‖u‖^2 := by rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]

lemma nativeNorm_add_sq_le5 {E : Type*} [NormedAddCommGroup E] (u v : E) :
    ‖u+v‖^2≤2*(‖u‖^2+‖v‖^2) := by
  have h:=pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2
  nlinarith only [h,sq_nonneg (‖u‖-‖v‖)]

lemma nativeNorm_add_three_sq_le5 {E : Type*} [NormedAddCommGroup E] (u v w : E) :
    ‖u+v+w‖^2≤4*(‖u‖^2+‖v‖^2+‖w‖^2) := by
  nlinarith only [nativeNorm_add_sq_le5 (u+v) w,nativeNorm_add_sq_le5 u v,sq_nonneg ‖w‖]

lemma nativeNorm_sub_three_sq_le5 {E : Type*} [NormedAddCommGroup E] (u v w : E) :
    ‖u+v-w‖^2≤4*(‖u‖^2+‖v‖^2+‖w‖^2) := by
  simpa only [sub_eq_add_neg,norm_neg] using nativeNorm_add_three_sq_le5 u v (-w)

lemma nativeNorm_sum_sq_le5 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] (c : ι→ℝ) (z : ι→E) {K : ℝ}
    (hK : 0≤K) (hc : ∀ i,|c i|≤K) :
    ‖∑ i,c i • z i‖^2≤(Fintype.card ι:ℝ)^2*K^2*(∑ i,‖z i‖^2) := by
  let S:=∑ i,‖z i‖^2
  have hS:0≤S:=Finset.sum_nonneg fun _ _=>sq_nonneg _
  have hz (i : ι): ‖z i‖≤Real.sqrt S:=by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg S)).mp
    rw [Real.sq_sqrt hS]
    exact Finset.single_le_sum (fun j _=>sq_nonneg ‖z j‖) (Finset.mem_univ i)
  have hnorm : ‖∑ i,c i • z i‖≤(Fintype.card ι:ℝ)*K*Real.sqrt S:=by
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_smul,Real.norm_eq_abs]
    calc
      _≤∑ _ : ι,K*Real.sqrt S:=Finset.sum_le_sum fun i _=>mul_le_mul (hc i) (hz i) (norm_nonneg _) hK
      _=_:=by simp; ring
  have hh := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [mul_pow,mul_pow,Real.sq_sqrt hS] at hh
  exact hh

/-- Pointwise scalar-to-vector energy comparison after simultaneous
phase weighting and cutoff. The differentiated cutoff enters only
through the explicit nonnegative transition energy. -/
lemma nativeWeightedJet_energy_le5 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u v : E) (z z' : Fin 5→E) (A χ χ₁ l : ℝ) (n : Fin 5→ℝ)
    {K R : ℝ} (hK : 1≤K) (hl : 1≤l) (hR : 0≤R)
    (hn : ∀ i,|n i|≤K)
    (hv : v=(A*χ) • u)
    (hz : ∀ i,(A*χ) • z i=z' i+(l*n i) • v-(A*χ₁*n i) • u)
    (hcut : (A*χ₁)^2*‖u‖^2≤R) :
    (A*χ)^2*(‖u‖^2+∑ i,‖z i‖^2)≤(1+20*K^2)*((∑ i,‖z' i‖^2)+l^2*‖v‖^2+R) := by
  have hQ:‖v‖^2≤l^2*‖v‖^2:=by nlinarith only [mul_nonneg (show 0≤l^2-1 by nlinarith) (sq_nonneg ‖v‖)]
  have hK2:1≤K^2:=by nlinarith
  have hn2 (i : Fin 5):n i^2≤K^2:=by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hn i) 2
  have hzi (i : Fin 5) :
      (A*χ)^2*‖z i‖^2≤4*(‖z' i‖^2+K^2*(l^2*‖v‖^2)+K^2*R) := by
    have h:=nativeNorm_sub_three_sq_le5 (z' i) ((l*n i) • v) ((A*χ₁*n i) • u)
    rw [←hz i,nativeNorm_smul_sq5,nativeNorm_smul_sq5,nativeNorm_smul_sq5,mul_pow,mul_pow] at h
    have h1:=mul_le_mul_of_nonneg_right (hn2 i) (show 0≤l^2*‖v‖^2 by positivity)
    have h2:=mul_le_mul_of_nonneg_right (hn2 i) (show 0≤(A*χ₁)^2*‖u‖^2 by positivity)
    have h3:=mul_le_mul_of_nonneg_left hcut (sq_nonneg K)
    nlinarith only [h,h1,h2,h3]
  have hs : (A*χ)^2*(∑ i,‖z i‖^2)≤
      4*((∑ i,‖z' i‖^2)+5*K^2*(l^2*‖v‖^2)+5*K^2*R) := by
    rw [Finset.mul_sum]
    calc
      _≤∑ i : Fin 5,4*(‖z' i‖^2+K^2*(l^2*‖v‖^2)+K^2*R):=Finset.sum_le_sum fun i _=>hzi i
      _=_:=by rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib]; simp; ring
  have hu : (A*χ)^2*‖u‖^2=‖v‖^2:=by rw [hv,nativeNorm_smul_sq5]
  rw [mul_add,hu]
  have hsum:0≤∑ i,‖z' i‖^2:=Finset.sum_nonneg fun _ _=>sq_nonneg _
  nlinarith only [hQ,hs,mul_nonneg (show 0≤20*K^2-3 by linarith) hsum,
    mul_nonneg (show (0:ℝ)≤1 by norm_num) (mul_nonneg (sq_nonneg l) (sq_nonneg ‖v‖)),hR]

lemma nativeWeightedWave_parts_le5 {E : Type*} [NormedAddCommGroup E]
    (u v w : E) {K L R S : ℝ} (hR : R≤S)
    (hu : ‖u‖^2≤K*L*S) (hv : ‖v‖^2≤100*K^2*R) (hw : ‖w‖^2≤2*K^2*R) :
    ‖u+v+w‖^2≤4*(K*L+102*K^2)*S := by
  have ht:=nativeNorm_add_three_sq_le5 u v w
  have hb:=mul_le_mul_of_nonneg_left hR (show 0≤102*K^2 by positivity)
  have h := add_le_add (add_le_add hu hv) hw
  nlinarith only [ht,h,hb]

lemma nativeWeightedSource_constant_le5 {K L : ℝ} (hK : 1≤K) (hL : 1≤L) :
    let C:=4*(K*L+102*K^2)+2*(K*L+1)+2*(K+1)+1
    1≤C ∧ 4*(K*L+102*K^2)≤C ∧ 2*(K*L+1)≤C ∧ 2*(K+1)≤C := by
  intro C
  have h1 : 0≤4*(K*L+102*K^2):=by positivity
  have h2 : 0≤2*(K*L+1):=by positivity
  have h3 : 0≤2*(K+1):=by positivity
  unfold C
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

lemma nativeWeightedTransportParts_le5 {p a b K L S R : ℝ}
    (h : p≤2*(a+b)) (ha : a≤K*L*S) (hb : b≤R) (hR : R≤S) :
    p≤2*(K*L+1)*S := by linarith

lemma nativeWeightedBParts_le5 {p a b K Y R : ℝ} (hK : 0≤K) (hY : 0≤Y) (hR : 0≤R)
    (h : p≤2*(a+b)) (ha : a≤K*Y) (hb : b≤R) : p≤2*(K+1)*(Y+R) := by
  nlinarith only [h,ha,hb,mul_nonneg hK hR,hY]

end TruthMines.Results.FiveDimDegenerateHawkingRigidity

