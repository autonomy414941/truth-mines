/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.MetricCorrectedMultiplier5

@[expose] public noncomputable section

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity

/-- Quantitative algebraic closure of the coupled wave, cap, and
transport energy inequalities. The cap control deliberately includes
the modified-curvature zero mode; the twice-transported deformation
controls it with a small factor. This lemma is only the final
absorption step, not a substitute for deriving the differential and
integral estimates. -/
theorem capped_bundle_energy_absorption5
    {c Ccap Cmean Ctransport : ℝ} (hc : 0<c) (hcap : 0≤Ccap)
    (hm : 0≤Cmean) (ht : 0≤Ctransport) :
    ∃ ε>0,∃ C≥0,∀ {E J Qc Qo T B R P : ℝ},
      0≤E→0≤J→0≤Qc→0≤Qo→0≤T→0≤B→0≤R→
      c*(E+Qo)+J≤P+Ccap*Qc+ε*(Qc+Qo)→
      Qc≤ε*(E+Qc+Qo)+Cmean*B→
      T≤Ctransport*(E+Qc+Qo+R)→
      B≤ε*(E+Qc+Qo+R)→
      P≤J/2+ε*(E+Qc+Qo+T+R)→
      E+Qc+Qo+J+T≤C*R := by
  let K := (Ccap+c)*(1+Cmean)+Ctransport+2
  have hK : 0<K := by unfold K; positivity
  let ε := c/(2*K)
  have hε : 0<ε := div_pos hc (by positivity)
  have hεK : ε*K=c/2 := by unfold ε; field_simp [hK.ne']
  let H := ε*((Ccap+c)*Cmean+Ctransport+1)
  have hH : 0≤H := by unfold H; positivity
  let C := (1+Ctransport)*(2*H/c)+2*H+Ctransport
  have hC : 0≤C := by unfold C; positivity
  refine ⟨ε,hε,C,hC,?_⟩
  intro E J Qc Qo T B R P hE hJ hQc hQo hT hB hR hLow hCap hTrans hBsmall hPair
  let Q := Qc+Qo
  let S := E+Qc+Qo
  have hS : 0≤S := by unfold S; positivity
  change Qc≤ε*S+Cmean*B at hCap
  change T≤Ctransport*(S+R) at hTrans
  change B≤ε*(S+R) at hBsmall
  change P≤J/2+ε*(S+T+R) at hPair
  have hEc : c*S+J≤P+(Ccap+c)*Qc+ε*Q := by
    unfold S Q
    linarith
  have hsum : c*S+J≤J/2+ε*(S+T+R)+(Ccap+c)*(ε*S+Cmean*B)+ε*Q := by
    have h₁ := mul_le_mul_of_nonneg_left hCap (by positivity : 0≤Ccap+c)
    nlinarith only [hEc,h₁,hPair]
  have hBQ : (Ccap+c)*(ε*S+Cmean*B)≤
      (Ccap+c)*(ε*S+Cmean*(ε*(S+R))) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h := mul_le_mul_of_nonneg_left hBsmall hm
    linarith
  have hTQ : ε*(S+T+R)≤ε*(S+Ctransport*(S+R)+R) := by
    apply mul_le_mul_of_nonneg_left _ hε.le
    linarith
  have hQS : ε*Q≤ε*S := mul_le_mul_of_nonneg_left (by unfold S; linarith) hε.le
  have hAll : c*S+J≤J/2+ε*K*S+H*R := by
    calc
      _ ≤ J/2+ε*(S+T+R)+(Ccap+c)*(ε*S+Cmean*B)+ε*Q := hsum
      _ ≤ J/2+ε*(S+Ctransport*(S+R)+R)+(Ccap+c)*(ε*S+Cmean*(ε*(S+R)))+ε*S :=
        by linarith [hTQ,hBQ,hQS]
      _ = _ := by unfold K H; ring
  rw [hεK] at hAll
  have hSbd : S≤(2*H/c)*R := by
    rw [show (2*H/c)*R=(2*H*R)/c by ring]
    apply (le_div_iff₀ hc).mpr
    nlinarith only [hAll,hJ]
  have hJbd : J≤2*H*R := by nlinarith only [hAll,mul_nonneg hc.le hS]
  have hTbd : T≤Ctransport*((2*H/c)*R+R) :=
    hTrans.trans (mul_le_mul_of_nonneg_left (by linarith [hSbd]) ht)
  change S+J+T≤C*R
  calc
    _ ≤ (2*H/c)*R+2*H*R+Ctransport*((2*H/c)*R+R) :=
      add_le_add (add_le_add hSbd hJbd) hTbd
    _ = _ := by unfold C; ring

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
