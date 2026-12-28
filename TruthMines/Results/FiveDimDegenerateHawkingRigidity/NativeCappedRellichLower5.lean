/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeBundleRellichIdentity5

@[expose] public noncomputable section

open scoped InnerProductSpace Real

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity

/-- Coercive lower bound for the exact metric-corrected Rellich
interior. The inner cap is treated by a separate angular inequality;
no positive mass term is asserted there. The coefficient perturbation
must be genuinely small on the entire signed collar. -/
theorem nativeCappedRellichLower5 {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {b δ e C ε : ℝ} (hb : 0<b) (hbδ : b<δ) (hδ : δ<1/2)
    (hC : 0≤C) (hε : 0<ε) :
    ∃ η>0,∃ lam₀>0,∀ (u w : E) (F z comm : ι→E)
      (H j dH lam σ dmetric : ℝ),
      |H-1|≤η→|j|≤η→|dH|≤η→lam₀≤lam→0≤σ→σ≤1→
      e*(∑ i,‖z i‖^2)-C*‖u‖^2≤
        (1/2:ℝ)*dmetric+(j/2+b)*(∑ i,⟪F i,z i⟫_ℝ)-∑ i,⟪F i,comm i⟫_ℝ→
      e*(∑ i,‖z i‖^2)+lam*‖w‖^2+
        (if σ=1 then ((δ-b)/2)*lam^2*‖u‖^2 else -2*lam^2*‖u‖^2)-
        ε*lam^2*‖u‖^2≤
      nativeBundleRellichInterior4 u w F z comm b lam H (-δ*σ*lam) j
        (2*lam*(-δ*σ*lam)*H^2+lam^2*dH) dmetric := by
  let gap:=δ-b
  let η:=min (1/2) (gap/8)
  let lam₀:=max 1 ((C+4)/ε)
  have hg:0<gap:=sub_pos.mpr hbδ
  have hη : 0<η:=lt_min (by norm_num) (by positivity)
  have hη1 : η≤1/2:=min_le_left _ _
  have hη2 : η≤gap/8:=min_le_right _ _
  have hlam0 : 0<lam₀:=zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨η,hη,lam₀,hlam0,?_⟩
  intro u w F z comm H j dH lam σ dmetric hH hj hdH hlam hσ hσ1 hfirst
  have hlam1 : 1≤lam:=(le_max_left _ _).trans hlam
  have hlampos : 0<lam:=zero_lt_one.trans_le hlam1
  have hHa := abs_le.mp hH
  have hja := abs_le.mp hj
  have hdHa := abs_le.mp hdH
  have hH0 : 0≤H:=by linarith
  have hH2 : H≤3/2:=by linarith
  have hδσ : 0≤δ*σ:=mul_nonneg (hb.trans hbδ).le hσ
  have hδσ' : δ*σ≤1/2:=(mul_le_of_le_one_right (hb.trans hbδ).le hσ1).trans hδ.le
  have hsq : |H^2-1|≤(5/2)*η := by
    rw [show H^2-1=(H-1)*(H+1) from by ring,abs_mul,abs_of_nonneg (by linarith : 0≤H+1)]
    exact (mul_le_mul hH (by linarith : H+1≤5/2) (by linarith) hη.le).trans (by ring_nf; exact le_rfl)
  have hcross : |(-δ*σ*lam)*H+lam*j-2*b*lam|≤3*lam := by
    rw [show (-δ*σ*lam)*H+lam*j-2*b*lam=lam*(-(δ*σ*H)+j-2*b) from by ring,abs_mul,abs_of_pos hlampos]
    rw [mul_comm (3:ℝ) lam]
    apply mul_le_mul_of_nonneg_left _ hlampos.le
    have h₁:=abs_add_le (-(δ*σ*H)) j
    have h₂:=abs_add_le (-(δ*σ*H)+j) (-(2*b))
    rw [abs_neg,abs_of_nonneg (mul_nonneg hδσ hH0)] at h₁
    rw [abs_neg,abs_of_nonneg (by positivity : 0≤2*b)] at h₂
    have h3:=mul_le_mul hδσ' hH2 hH0 (by norm_num : 0≤(1/2:ℝ))
    have hb' : b<1/2:=hbδ.trans hδ
    rw [sub_eq_add_neg]
    linarith
  have hcrossLower : -lam*‖w‖^2-3*lam*‖u‖^2≤
      ((-δ*σ*lam)*H+lam*j-2*b*lam)*⟪u,w⟫_ℝ := by
    have hI:=abs_real_inner_le_norm u w
    have hprod:=mul_le_mul hcross hI (abs_nonneg _) (by positivity : 0≤3*lam)
    rw [←abs_mul] at hprod
    have hneg:= (abs_le.mp (le_refl |((-δ*σ*lam)*H+lam*j-2*b*lam)*⟪u,w⟫_ℝ|)).1
    have hsq := mul_nonneg hlampos.le (sq_nonneg (‖w‖-(3/2:ℝ)*‖u‖))
    nlinarith only [hprod,hneg,hsq,mul_nonneg hlampos.le (sq_nonneg ‖u‖)]
  let K:=δ*σ*H^2-b*H-(dH+j*H)/2
  have hK : δ*σ-b-4*η≤K := by
    have hHm:= (abs_le.mp hsq).1
    have h₁:=mul_le_mul_of_nonneg_left hHm hδσ
    -- Bound the coefficient perturbation using H ∈ [1/2,3/2].
    have h3: b*(H-1)≤(1/2)*η :=
      mul_le_mul_of_nonneg_left hHa.2 hb.le |>.trans (mul_le_mul_of_nonneg_right (hbδ.trans hδ).le hη.le)
    have h4 : j*H≤(3/2)*η := by
      have h:=mul_le_mul hja.2 hH2 hH0 hη.le
      linarith
    unfold K
    have h5 : δ*σ*((5/2)*η)≤(5/4)*η := by
      have h:=mul_le_mul_of_nonneg_right hδσ' (show 0≤(5/2)*η by positivity)
      nlinarith only [h]
    nlinarith only [h₁,h3,h4,hdHa.2,h5,hη.le]
  have hKout : σ=1→gap/2≤K := by
    intro h
    rw [h,mul_one] at hK
    unfold gap at hη2 ⊢
    linarith
  have hKin : -2≤K := by
    have hb' : b<1/2:=hbδ.trans hδ
    have hgap : gap<1/2:=by unfold gap; linarith
    linarith [hδσ,hη2]
  have hmag : C+4*lam≤ε*lam^2 := by
    have h := (le_max_right (1:ℝ) ((C+4)/ε)).trans hlam
    have h': C+4≤ε*lam := by rw [mul_comm ε lam]; exact (div_le_iff₀ hε).mp h
    have hmul:=mul_le_mul_of_nonneg_right h' hlampos.le
    nlinarith only [hmul,mul_nonneg hC (sub_nonneg.mpr hlam1)]
  have hzero : -((2*lam*(-δ*σ*lam)*H^2+lam^2*dH+j*lam^2*H)/2+
      b*(lam^2*H+(-δ*σ*lam)*H+lam*j))=lam^2*K+b*δ*σ*lam*H-b*lam*j := by
    unfold K
    ring
  have hlow : (if σ=1 then gap/2 else -2)≤K := by
    split
    · rename_i h
      exact hKout h
    · exact hKin
  have hzero' : (if σ=1 then gap/2 else -2)*lam^2-lam≤
      lam^2*K+b*δ*σ*lam*H-b*lam*j := by
    have h₁:=mul_le_mul_of_nonneg_right hlow (sq_nonneg lam)
    have h₂:=mul_nonneg (mul_nonneg (mul_nonneg hb.le hδσ) hlampos.le) hH0
    have h₃ : b*lam*j≤lam := by
      have h': b*j≤1:=by
        have h:=mul_le_mul_of_nonneg_left hja.2 hb.le
        have h2:=mul_le_mul (hbδ.trans hδ).le hη1 hη.le (by norm_num : 0≤(1/2:ℝ))
        nlinarith only [h,h2]
      have h:=mul_le_mul_of_nonneg_right h' hlampos.le
      nlinarith only [h]
    nlinarith only [h₁,h₂,h₃]
  have hU:=sq_nonneg ‖u‖
  have h0:=mul_le_mul_of_nonneg_right hzero' hU
  have hmag':=(mul_le_mul_of_nonneg_right hmag hU)
  unfold nativeBundleRellichInterior4
  rw [real_inner_self_eq_norm_sq w,real_inner_self_eq_norm_sq u]
  have hz := congrArg (fun x : ℝ=>x*‖u‖^2) hzero
  unfold gap at h0
  by_cases hs:σ=1 <;> simp only [hs,ite_true,ite_false] at h0 hcrossLower hz ⊢ <;>
    nlinarith only [hfirst,hcrossLower,h0,hmag',hz]

end TruthMines.Results.FiveDimDegenerateHawkingRigidity

