/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicLogCarlemanPotential
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.HorizonSubsonicUniformBoundChart

/-!
# Quantitative pointwise energy comparisons and lower-order absorption

All estimates are in the actual scaled frame. The skew radial
derivative controls the ordinary radial component together with
the genuine angular and generator energies.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

lemma scaled_linear_square_bound {ι:Type*} [Fintype ι] {b v:ι→ℝ} {C:ℝ}
    (hC:0≤C) (hb:∀ i,|b i|≤C) :
    (∑ i:ι,b i*v i)^2≤(Fintype.card ι:ℝ)*C^2*(∑ i:ι,(v i)^2) := by
  have hs:∑ i:ι,(b i)^2≤(Fintype.card ι:ℝ)*C^2 := by
    calc
      _≤∑ _ :ι,C^2:=Finset.sum_le_sum fun i _=>by
        simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (b i)) hC).2 (hb i)
      _=_:=by simp
  exact (sum_mul_sq_le_sq_mul_sq (univ:Finset ι) b v).trans
    (mul_le_mul_of_nonneg_right hs (Finset.sum_nonneg fun i _=>sq_nonneg _))

/-- Completing the square in the radial direction does not lose
the ordinary scaled radial derivative. -/
theorem scaled_radial_energy_bound {b v:E} {D G q u a C c₀:ℝ}
    (hC:1≤C) (hc:0<c₀) (ha:1≤a)
    (hb:∀ i,|b i|≤C) (hq:|q|≤C) (hB:b 1=0)
    (hG: c₀*(∑ i:Fin 3,(v (angularIndex i))^2)≤G)
    (hD:D=v 1+(∑ i:I,b i*v i)+q*u) :
    let A:=max 1 c₀⁻¹
    let B:=2+3+15*C^2+3*C^2
    (∑ i:I,(v i)^2)+a^2*u^2≤B*A*(D^2+(v 0)^2+G+a^2*u^2) := by
  intro A B
  let w:E:=fun i=>if i=1 then 0 else v i
  have hsum:(∑ i:I,b i*v i)=∑ i:I,b i*w i := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi:i=1
    · subst i;simp [hB]
    · simp [w,hi]
  have hNorm:∑ i:I,(w i)^2=(v 0)^2+∑ i:Fin 3,(v (angularIndex i))^2 := by
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
    simp [w,angularIndex]
    apply Finset.sum_congr rfl
    intro a _
    have ha : a.succ.succ ≠ (1:I) := by fin_cases a <;> decide
    simp [ha]
  have hW:=scaled_linear_square_bound (show 0≤C by linarith) hb (v:=w)
  rw [hNorm,←hsum] at hW
  norm_num [I] at hW
  have hq2:(q*u)^2≤C^2*u^2 := by
    have h: q^2≤C^2 := by simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg q) (by linarith)).2 hq
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right h (sq_nonneg u)
  have hr:(v 1)^2≤3*(D^2+(∑ i:I,b i*v i)^2+(q*u)^2) := by
    have h1:v 1=D-(∑ i:I,b i*v i)-q*u:=by linarith only [hD]
    rw [h1]
    nlinarith [sq_nonneg (D+(∑ i:I,b i*v i)),sq_nonneg (D+q*u),
      sq_nonneg ((∑ i:I,b i*v i)-q*u)]
  have hA1:1≤A:=le_max_left _ _
  have hA2:c₀⁻¹≤A:=le_max_right _ _
  have hGp:0≤G:=le_trans (mul_nonneg hc.le (Finset.sum_nonneg fun _ _=>sq_nonneg _)) hG
  have hAng:∑ i:Fin 3,(v (angularIndex i))^2≤A*G := by
    calc
      _≤c₀⁻¹*G:=by
        have hh:=mul_le_mul_of_nonneg_left hG (inv_nonneg.mpr hc.le)
        rwa [←mul_assoc,inv_mul_cancel₀ hc.ne',one_mul] at hh
      _≤_:=mul_le_mul_of_nonneg_right hA2 hGp
  have hUs:u^2≤a^2*u^2 :=
    le_mul_of_one_le_left (sq_nonneg _) (by nlinarith : 1≤a^2)
  have hsum':(∑ i:I,(v i)^2)=(v 0)^2+(v 1)^2+∑ i:Fin 3,(v (angularIndex i))^2 := by
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
    change v 0 ^ 2 + (v 1 ^ 2 + ∑ i:Fin 3,(v (angularIndex i))^2) = _
    ring
  rw [hsum']
  have hR:(v 1)^2≤3*D^2+15*C^2*((v 0)^2+∑ i:Fin 3,(v (angularIndex i))^2)+3*C^2*u^2 :=
    by linarith only [hr,hW,hq2]
  have h1:(v 0)^2≤A*(v 0)^2:=le_mul_of_one_le_left (sq_nonneg _) hA1
  have h2:D^2≤A*D^2:=le_mul_of_one_le_left (sq_nonneg _) hA1
  have h3:a^2*u^2≤A*(a^2*u^2):=le_mul_of_one_le_left (by positivity) hA1
  have hsumA:(v 0)^2+∑ i:Fin 3,(v (angularIndex i))^2≤A*(D^2+(v 0)^2+G+a^2*u^2):=by
    nlinarith only [h1,hAng,show 0≤A*D^2 by positivity,show 0≤A*(a^2*u^2) by positivity]
  have hU:u^2≤A*(D^2+(v 0)^2+G+a^2*u^2):=by
    nlinarith only [hUs,h3,show 0≤A*D^2 by positivity,show 0≤A*(v 0)^2 by positivity,
      mul_nonneg (by positivity:A≥0) hGp]
  have hnotU:D^2≤A*(D^2+(v 0)^2+G+a^2*u^2):=by
    nlinarith only [h2,show 0≤A*(v 0)^2 by positivity,show 0≤A*(a^2*u^2) by positivity,
      mul_nonneg (by positivity:A≥0) hGp]
  have hUa:a^2*u^2≤A*(D^2+(v 0)^2+G+a^2*u^2):=by
    nlinarith only [h3,show 0≤A*D^2 by positivity,show 0≤A*(v 0)^2 by positivity,
      mul_nonneg (by positivity:A≥0) hGp]
  have hp15:=mul_le_mul_of_nonneg_left hsumA (show 0≤15*C^2 by positivity)
  have hp3:=mul_le_mul_of_nonneg_left hU (show 0≤3*C^2 by positivity)
  dsimp only [B]
  nlinarith only [hR,hsumA,hnotU,hUa,hp15,hp3]

/-- Uniformly bounded first-order coefficients and scalar potential
stay lower order after the true radial-phase conjugation. -/
theorem scaled_firstOrder_conjugated_bound {b v:E} {q a u C:ℝ}
    (hC:0≤C) (ha:1≤a) (hb:∀ i,|b i|≤C) (hq:|q|≤C) :
    ((∑ i:I,b i*(v i-(if i=1 then a*u else 0)))+q*u)^2≤
      22*C^2*((∑ i:I,(v i)^2)+a^2*u^2) := by
  let w:E:=fun i=>v i-(if i=1 then a*u else 0)
  have hV:∑ i:I,(w i)^2≤2*((∑ i:I,(v i)^2)+a^2*u^2) := by
    have h(i:I):(w i)^2≤2*((v i)^2+(if i=1 then a*u else 0)^2) := by
      unfold w
      nlinarith [sq_nonneg (v i+(if i=1 then a*u else 0))]
    have hs:=Finset.sum_le_sum (s:=univ) (fun i _=>h i)
    rw [←Finset.mul_sum,Finset.sum_add_distrib] at hs
    simpa only [ite_pow,zero_pow (by norm_num : (2:ℕ)≠0),Finset.sum_ite_eq',Finset.mem_univ,ite_true,mul_pow] using hs
  have hB:=scaled_linear_square_bound hC hb (v:=w)
  norm_num [I] at hB
  have hh:=mul_le_mul_of_nonneg_left hV (show 0≤5*C^2 by positivity)
  have hq2:(q*u)^2≤C^2*(a^2*u^2) := by
    have hq' : q^2≤C^2:=by simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg q) hC).2 hq
    have hu:u^2≤a^2*u^2:=le_mul_of_one_le_left (sq_nonneg _) (by nlinarith : 1≤a^2)
    rw [mul_pow]
    exact mul_le_mul hq' hu (sq_nonneg _) (sq_nonneg _)
  change ((∑ i:I,b i*w i)+q*u)^2≤_
  have hsum:((∑ i:I,b i*w i)+q*u)^2≤
      2*((∑ i:I,b i*w i)^2+(q*u)^2):=by nlinarith [sq_nonneg ((∑ i:I,b i*w i)-q*u)]
  calc
    _≤2*((5*C^2)*(2*((∑ i:I,(v i)^2)+a^2*u^2))+C^2*(a^2*u^2)) :=
      hsum.trans (mul_le_mul_of_nonneg_left (add_le_add (hB.trans hh) hq2) (by norm_num))
    _≤_ := by
      have hnonneg : 0≤C^2*(∑ i:I,(v i)^2) := mul_nonneg (sq_nonneg C) (Finset.sum_nonneg fun _ _=>sq_nonneg _)
      nlinarith only [hnonneg]

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
