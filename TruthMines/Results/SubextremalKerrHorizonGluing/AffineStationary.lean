module

public import TruthMines.Results.SubextremalKerrHorizonGluing.CombinedNormalGauge
public import TruthMines.Results.SubextremalKerrHorizonGluing.KerrReferenceFlow

/-!
# The polynomial affine stationary horizon jet

The outgoing affine parameter is V = exp(κ(v−1)). The stationary jet
through transverse order two extends regularly through V = 0. Normal
angular jets have their correct powers of V; the shift coefficients
have the additional generator Jacobian. The second normal lapse is left
as a cut coefficient to be fixed by its own vacuum transport equation.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Matrix
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing

open TruthMines.BlackHoleUniqueness Pulse

def affineTime (κ : ℝ) (V : ℝ) := 1+Real.log V/κ
def killingTime (κ : ℝ) (v : ℝ) := Real.exp (κ*(v-1))

lemma hasDerivAt_affineTime {κ V : ℝ} (hV : 0<V) :
    HasDerivAt (affineTime κ) (1/(κ*V)) V := by
  have h := ((Real.hasDerivAt_log hV.ne').div_const κ).const_add 1
  unfold affineTime
  convert h using 1 <;> ring

lemma hasDerivAt_killingTime (κ v : ℝ) :
    HasDerivAt (killingTime κ) (κ*killingTime κ v) v := by
  unfold killingTime
  have h := Real.hasDerivAt_exp (κ*(v-1))
  simpa [mul_comm,Function.comp_def] using h.comp v ((hasDerivAt_id v).sub_const 1 |>.const_mul κ)

lemma killing_affine {κ V : ℝ} (hκ : κ≠0) (hV : 0<V) :
    killingTime κ (affineTime κ V)=V := by
  unfold killingTime affineTime
  rw [show κ*(1+Real.log V/κ-1)=Real.log V by field_simp; ring,Real.exp_log hV]

lemma affine_killing {κ : ℝ} (hκ : κ≠0) (v : ℝ) :
    affineTime κ (killingTime κ v)=v := by
  unfold affineTime killingTime
  rw [Real.log_exp]
  field_simp
  ring

def affineCut (z : Vec4) : Vec4 := mkVec4 0 1 (z 2) (z 3)

def affineStationary (κ : ℝ) (J : DoubleNullJetData4) (W : Vec4→ℝ) : DoubleNullJetData4 where
  Ω₀ z := J.Ω₀ (affineCut z)/Real.sqrt κ
  g22 z := J.g22 (affineCut z)
  g23 z := J.g23 (affineCut z)
  g33 z := J.g33 (affineCut z)
  b12 z := J.b12 (affineCut z)/κ
  b13 z := J.b13 (affineCut z)/κ
  k22 z := z 1*J.k22 (affineCut z)
  k23 z := z 1*J.k23 (affineCut z)
  k33 z := z 1*J.k33 (affineCut z)
  w1 z := z 1*J.w1 (affineCut z)
  b22 z := z 1*J.b22 (affineCut z)/κ
  b23 z := z 1*J.b23 (affineCut z)/κ
  h22 z := (z 1)^2*J.h22 (affineCut z)
  h23 z := (z 1)^2*J.h23 (affineCut z)
  h33 z := (z 1)^2*J.h33 (affineCut z)
  w2 z := (z 1)^2*W (affineCut z)

lemma affineCut_smooth {n : WithTop ℕ∞} : ContDiff ℝ n affineCut := by
  have h : affineCut=(fun z=>basisVec4 1+z 2•basisVec4 2+z 3•basisVec4 3) := by
    funext z; ext i; fin_cases i <;> simp [affineCut,basisVec4_apply]
  rw [h]
  exact ((contDiff_const.add ((coordCLM4 2).contDiff.smul contDiff_const)).add
    ((coordCLM4 3).contDiff.smul contDiff_const))

lemma affineCut_mem {lo hi : ℝ} {z : Vec4} (h : z∈cylH4 lo hi) :
    affineCut z∈cylH4 0 2 := by
  exact ⟨by norm_num [affineCut],by simpa [affineCut] using h.2⟩

lemma affineStationary_cd {κ lo hi : ℝ} {J : DoubleNullJetData4} {W : Vec4→ℝ} {r : ℕ}
    (hJ : JetDataContDiffOn4 r 0 2 J) (hW : ContDiffOn ℝ (r:WithTop ℕ∞) W (cylH4 0 2)) :
    JetDataContDiffOn4 r lo hi (affineStationary κ J W) := by
  have h (f : Vec4→ℝ) (hf : ContDiffOn ℝ (r:WithTop ℕ∞) f (cylH4 0 2)) :
      ContDiffOn ℝ (r:WithTop ℕ∞) (fun z=>f (affineCut z)) (cylH4 lo hi) :=
    hf.comp affineCut_smooth.contDiffOn (fun _ hz=>affineCut_mem hz)
  have ht : ContDiffOn ℝ (r:WithTop ℕ∞) (fun z:Vec4=>z 1) (cylH4 lo hi) :=
    (coordCLM4 1).contDiff.contDiffOn
  refine ⟨(h _ hJ.hΩ₀).div_const _,h _ hJ.hg22,h _ hJ.hg23,h _ hJ.hg33,
    (h _ hJ.hb12).div_const _,(h _ hJ.hb13).div_const _,
    ht.mul (h _ hJ.hk22),ht.mul (h _ hJ.hk23),ht.mul (h _ hJ.hk33),ht.mul (h _ hJ.hw1),
    (ht.mul (h _ hJ.hb22)).div_const _,(ht.mul (h _ hJ.hb23)).div_const _,
    (ht.pow 2).mul (h _ hJ.hh22),(ht.pow 2).mul (h _ hJ.hh23),(ht.pow 2).mul (h _ hJ.hh33),
    (ht.pow 2).mul (h _ hW),contDiffOn_const,contDiffOn_const,contDiffOn_const⟩

lemma affineStationary_proj (κ : ℝ) (J : DoubleNullJetData4) (W : Vec4→ℝ) (S : Set Vec4) :
    JetDataProjInvOn4 S (affineStationary κ J W) := by
  intro z hz
  have h : affineCut (projH4 z)=affineCut z := by
    ext i; fin_cases i <;> simp [affineCut]
  simp [affineStationary,h]

theorem affineStationary_boost {μ : ℝ} (hμ : 0<μ) (κ : ℝ) (J : DoubleNullJetData4) (W : Vec4→ℝ) :
    gaugeJet μ (fun V=>V/μ) (affineStationary κ J W)=affineStationary κ J W := by
  have hD (v : ℝ) : deriv (fun V : ℝ=>V/μ) v=1/μ := by
    simpa using ((hasDerivAt_id v).div_const μ).deriv
  have hC (z : Vec4) : affineCut (generatorChange (fun V=>V/μ) z)=affineCut z := by
    ext i; fin_cases i <;> simp [affineCut]
  have hs : Real.sqrt (1/μ)*Real.sqrt μ=1 := by
    rw [← Real.sqrt_mul (by positivity),div_mul_cancel₀ _ hμ.ne',Real.sqrt_one]
  apply doubleNullJetData4_ext_fields <;> funext z <;>
    simp only [gaugeJet,generatorJet,scaleUJetData4,affineStationary,hD,hC,
      generatorChange_one,mul_zero]
  · rw [← mul_assoc,hs,one_mul]
  all_goals by_cases hκ : κ=0
  all_goals (try simp [hκ]) <;> field_simp [hμ.ne',hκ] <;> ring

lemma affineStationary_metric_boost {μ : ℝ} (hμ : 0<μ) (κ : ℝ) (J : DoubleNullJetData4)
    (W : Vec4→ℝ) (z : Vec4) :
    pullbackSym2_4 (normalGauge μ (fun V=>V/μ)) (jetDoubleNullMetric4 (affineStationary κ J W)) z=
      jetDoubleNullMetric4 (affineStationary κ J W) z := by
  have h : HasDerivAt (fun V:ℝ=>V/μ) (1/μ) (z 1) := by
    simpa using ((hasDerivAt_id (z 1)).div_const μ)
  rw [pullback_gaugeJet _ _ hμ.le h.differentiableAt (by rw [h.deriv]; positivity),
    affineStationary_boost hμ]

end TruthMines.SubextremalKerrHorizonGluing
