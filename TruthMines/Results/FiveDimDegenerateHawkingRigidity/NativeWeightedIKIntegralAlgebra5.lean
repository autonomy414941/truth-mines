/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.CappedBundleEnergyAlgebra5
public import Mathlib.Analysis.InnerProductSpace.Basic

@[expose] public noncomputable section

open scoped Real InnerProductSpace

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity

/-- The signed Rellich pairing is controlled by the multiplier
energy and the true wave residual without losing the large-rate
factor in the undifferentiated field. -/
lemma nativeRellich_pairing_bound5 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P w v : E) {b l L : ℝ} (hb : 0≤b) (hb' : b≤1) (hL : 0<L) (hl : L≤l) :
    ⟪P,w-b • v⟫_ℝ≤l*‖w‖^2/2+(‖P‖^2+l^2*‖v‖^2)/L := by
  have hl0:0<l:=hL.trans_le hl
  have h1: ⟪P,w⟫_ℝ≤l*‖w‖^2/2+‖P‖^2/(2*l):=by
    have hi:=real_inner_le_norm P w
    -- Use Young's inequality after clearing the positive denominator.
    have he:‖P‖*‖w‖≤l*‖w‖^2/2+‖P‖^2/(2*l):=by
      calc
        _≤(l^2*‖w‖^2+‖P‖^2)/(2*l):=(le_div_iff₀ (by positivity)).mpr (by nlinarith [sq_nonneg (‖P‖-l*‖w‖)])
        _=_:=by field_simp [hl0.ne']
    exact hi.trans he
  have h2 : -b*⟪P,v⟫_ℝ≤(‖P‖^2+l^2*‖v‖^2)/(2*l):=by
    have h := abs_real_inner_le_norm P v
    have h' := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans h) hb
    have h'' : b*(‖P‖*‖v‖)≤‖P‖*‖v‖:=mul_le_of_le_one_left (by positivity) hb'
    refine (by nlinarith only [h',h''] : -b*⟪P,v⟫_ℝ≤‖P‖*‖v‖).trans ?_
    exact (le_div_iff₀ (by positivity)).mpr (by nlinarith [sq_nonneg (‖P‖-l*‖v‖)])
  rw [inner_sub_right,real_inner_smul_right]
  have h3 : ‖P‖^2/(2*l)+(‖P‖^2+l^2*‖v‖^2)/(2*l)≤(‖P‖^2+l^2*‖v‖^2)/L:=by
    calc
      _≤(‖P‖^2+l^2*‖v‖^2)/l:=by
        have h:=div_le_div_of_nonneg_right (show ‖P‖^2+(‖P‖^2+l^2*‖v‖^2)≤2*(‖P‖^2+l^2*‖v‖^2) by nlinarith [show 0≤l^2*‖v‖^2 by positivity]) (show 0≤2*l by positivity)
        rw [add_div] at h
        exact h.trans_eq (by field_simp [hl0.ne'])
      _≤_:=div_le_div_of_nonneg_left (by positivity) hL hl
  linarith only [h1,h2,h3]

/-- Final scalar elimination for the true integrated estimates.
The rate floor depends only on the actual coefficient bounds and
the fixed coercivity; all cutoff-annulus errors are retained. -/
theorem nativeWeightedIK_integral_absorb5 {c Cmean Csrc : ℝ}
    (hc : 0<c) (hm : 0≤Cmean) (hsrc : 1≤Csrc) :
    ∃ ε>0,∃ L≥1,∃ C≥0,∀ {E J Qc Qo Y T B R P Pnorm : ℝ},
      0≤E→0≤J→0≤Qc→0≤Qo→0≤Y→0≤T→0≤B→0≤R→0≤Pnorm→
      c*(E+Qo)+J≤P+2*Qc+ε*(Qc+Qo)→
      Qc≤ε*(E+Qc+Qo)+Cmean*B→
      Pnorm≤Csrc*(E+Qc+Qo+Y+R)→
      T≤Csrc*(E+Qc+Qo+Y+R)→
      B≤Csrc*(Y+R)→
      L^2*Y≤T→
      P≤J/2+(Pnorm+Qc+Qo)/L→
      E+Qc+Qo+J+T≤C*R := by
  obtain ⟨ε,hε,C₀,hC₀,habs⟩:=capped_bundle_energy_absorption5 (c:=c) (Ccap:=2)
    (Cmean:=Cmean) (Ctransport:=2*Csrc) hc (by norm_num) hm (by positivity)
  let L:=1+2*Csrc+(2*Csrc^2+Csrc+1)/ε
  have hL:1≤L:=by unfold L; linarith [show 0≤(2*Csrc^2+Csrc+1)/ε by positivity]
  have hL0:0<L:=lt_of_lt_of_le zero_lt_one hL
  have hL1:2*Csrc≤L:=by unfold L; linarith [show 0≤(2*Csrc^2+Csrc+1)/ε by positivity]
  have hL2:2*Csrc≤L^2:=hL1.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hL) hL0.le])
  have hLe:L*ε≥2*Csrc^2+Csrc+1:=by
    have he:(2*Csrc^2+Csrc+1)≤L*ε:=by
      unfold L
      rw [add_mul,div_mul_cancel₀ _ hε.ne']
      linarith [mul_pos (show 0<1+2*Csrc by linarith) hε]
    exact he
  have hLε:2*Csrc^2≤ε*L^2:=by
    have ha:ε*L≤ε*L^2:=mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg (sub_nonneg.mpr hL) hL0.le]) hε.le
    nlinarith only [hLe,ha,hsrc]
  have hLε':Csrc+1≤ε*L:=by nlinarith only [hLe,sq_nonneg Csrc]
  let M:=1+Csrc/ε
  have hM:1≤M:=by unfold M; linarith [div_nonneg (show 0≤Csrc by linarith) hε.le]
  have hMε:ε*M=ε+Csrc:=by unfold M; field_simp [hε.ne']
  refine ⟨ε,hε,L,hL,C₀*M,by positivity,?_⟩
  intro E J Qc Qo Y T B R P Pnorm hE hJ hQc hQo hY hT hB hR hPnorm hLow hCap hPsrc hTsrc hBsrc hYsrc hPair
  let S:=E+Qc+Qo
  have hS:0≤S:=by unfold S; positivity
  have hTsrc' : T≤Csrc*(S+Y+R):=hTsrc
  have hPsrc' : Pnorm≤Csrc*(S+Y+R):=hPsrc
  have hhalf:Csrc*Y≤T/2:=by
    nlinarith only [hYsrc,mul_le_mul_of_nonneg_right hL2 hY]
  have hT' : T≤2*Csrc*(S+R):=by nlinarith only [hTsrc',hhalf]
  have hT'' : T≤2*Csrc*(S+M*R):=
    hT'.trans (mul_le_mul_of_nonneg_left (by nlinarith only [mul_le_mul_of_nonneg_right hM hR]) (by positivity))
  have hBsmall : B≤ε*(S+M*R):=by
    have hCY : Csrc*Y≤ε*(S+R):=by
      have h1:=mul_le_mul_of_nonneg_left hYsrc (show 0≤Csrc by linarith)
      have h2:=mul_le_mul_of_nonneg_left hT' (show 0≤Csrc by linarith)
      have h3:=mul_le_mul_of_nonneg_right hLε (add_nonneg hS hR)
      have h4 : L^2*(Csrc*Y)≤L^2*(ε*(S+R)):=by nlinarith only [h1,h2,h3]
      by_contra h
      exact (not_lt_of_ge h4) (mul_lt_mul_of_pos_left (lt_of_not_ge h) (by positivity))
    calc
      _≤Csrc*(Y+R):=hBsrc
      _≤ε*(S+R)+Csrc*R:=by linarith [hCY]
      _=_:=by rw [show ε*(S+M*R)=ε*S+(ε*M)*R by ring,hMε]; ring
  have hYT:Y≤T:=by
    have hLsq:1≤L^2:=by nlinarith [mul_nonneg (sub_nonneg.mpr hL) hL0.le]
    exact (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hLsq hY : Y≤L^2*Y).trans hYsrc
  have hPair' : P≤J/2+ε*(S+T+M*R):=by
    have hRHS : Pnorm+Qc+Qo≤(Csrc+1)*(S+T+M*R):=by
      have hQ:Qc+Qo≤S:=by unfold S; linarith
      have hM':R≤M*R:=by simpa only [one_mul] using mul_le_mul_of_nonneg_right hM hR
      have hsrc':Pnorm≤Csrc*(S+T+M*R):=hPsrc'.trans (mul_le_mul_of_nonneg_left (by linarith [hYT,hM']) (by linarith))
      nlinarith only [hQ,hT,mul_nonneg (show 0≤M by linarith) hR,hsrc']
    have hLHS:(Pnorm+Qc+Qo)/L≤ε*(S+T+M*R):=(div_le_iff₀ hL0).mpr (hRHS.trans
      (by
        have h:=mul_le_mul_of_nonneg_right hLε' (show 0≤S+T+M*R by positivity)
        nlinarith only [h]))
    linarith only [hPair,hLHS]
  have h := habs hE hJ hQc hQo hT hB (show 0≤M*R by positivity) hLow hCap hT'' hBsmall hPair'
  exact h.trans_eq (by ring)

end TruthMines.Results.FiveDimDegenerateHawkingRigidity

