module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ConstantMetricScale

/-!
# Physical radius scaling and the central torsion moment

Constant positive scaling of all metric lengths preserves the actual
vacuum jet. The normalized torsion used by central control is likewise
unchanged: both lowered shift and squared lapse acquire the same factor.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Matrix
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing
open TruthMines.BlackHoleUniqueness Collar Optics Polarization Pulse

def lengthScaleJet (σ : ℝ) (J : DoubleNullJetData4) : DoubleNullJetData4 :=
  {J with
    Ω₀ := fun z=>σ*J.Ω₀ z
    g22 := fun z=>σ^2*J.g22 z
    g23 := fun z=>σ^2*J.g23 z
    g33 := fun z=>σ^2*J.g33 z
    k22 := fun z=>σ^2*J.k22 z
    k23 := fun z=>σ^2*J.k23 z
    k33 := fun z=>σ^2*J.k33 z
    h22 := fun z=>σ^2*J.h22 z
    h23 := fun z=>σ^2*J.h23 z
    h33 := fun z=>σ^2*J.h33 z
  }

lemma lengthScaleJet_comp (σ τ : ℝ) (J : DoubleNullJetData4) :
    lengthScaleJet σ (lengthScaleJet τ J)=lengthScaleJet (σ*τ) J := by
  apply doubleNullJetData4_ext_fields <;> funext z <;> simp [lengthScaleJet] <;> ring

lemma lengthScaleJet_one (J : DoubleNullJetData4) : lengthScaleJet 1 J=J := by
  apply doubleNullJetData4_ext_fields <;> funext z <;> simp [lengthScaleJet]

lemma lengthScaleJet_stage0 (σ : ℝ) (J : DoubleNullJetData4) :
    (lengthScaleJet σ J).toStage0=lengthScaleJet σ J.toStage0 := by
  apply doubleNullJetData4_ext_fields <;> funext z <;> simp [lengthScaleJet,DoubleNullJetData4.toStage0]

theorem lengthScaleJet_metric (σ : ℝ) (J : DoubleNullJetData4) :
    jetDoubleNullMetric4 (lengthScaleJet σ J)=metricScale (σ^2) (jetDoubleNullMetric4 J) := by
  have he (z : Vec4) : jetOmega4 (lengthScaleJet σ J) z=σ*jetOmega4 J z := by
    simp [jetOmega4,lengthScaleJet,mul_assoc]
  have h22 (z : Vec4) : jetGamma22 (lengthScaleJet σ J) z=σ^2*jetGamma22 J z := by
    simp [jetGamma22,lengthScaleJet]; ring
  have h23 (z : Vec4) : jetGamma23 (lengthScaleJet σ J) z=σ^2*jetGamma23 J z := by
    simp [jetGamma23,lengthScaleJet]; ring
  have h33 (z : Vec4) : jetGamma33 (lengthScaleJet σ J) z=σ^2*jetGamma33 J z := by
    simp [jetGamma33,lengthScaleJet]; ring
  have hb2 (z : Vec4) : jetBeta2 (lengthScaleJet σ J) z=jetBeta2 J z := rfl
  have hb3 (z : Vec4) : jetBeta3 (lengthScaleJet σ J) z=jetBeta3 J z := rfl
  funext z; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jetDoubleNullMetric4,doubleNullMetric4,metricScale,he,h22,h23,h33,hb2,hb3,smul_eq_mul] <;> ring

lemma lengthScaleJet_cd {r : ℕ} {lo hi σ : ℝ} {J : DoubleNullJetData4}
    (hc : JetDataContDiffOn4 r lo hi J) : JetDataContDiffOn4 r lo hi (lengthScaleJet σ J) :=
  ⟨contDiffOn_const.mul hc.hΩ₀,contDiffOn_const.mul hc.hg22,contDiffOn_const.mul hc.hg23,
    contDiffOn_const.mul hc.hg33,hc.hb12,hc.hb13,contDiffOn_const.mul hc.hk22,
    contDiffOn_const.mul hc.hk23,contDiffOn_const.mul hc.hk33,hc.hw1,hc.hb22,hc.hb23,
    contDiffOn_const.mul hc.hh22,contDiffOn_const.mul hc.hh23,contDiffOn_const.mul hc.hh33,
    hc.hw2,hc.hb32,hc.hb33,hc.htau3⟩

lemma lengthScaleJet_proj {S : Set Vec4} {J : DoubleNullJetData4} (h : JetDataProjInvOn4 S J)
    (σ : ℝ) : JetDataProjInvOn4 S (lengthScaleJet σ J) := by
  intro z hz
  obtain ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s⟩ := h z hz
  simp [lengthScaleJet,a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]

lemma lengthScaleJet_det (σ : ℝ) (J : DoubleNullJetData4) (z : Vec4) :
    (lengthScaleJet σ J).g22 z*(lengthScaleJet σ J).g33 z-
      ((lengthScaleJet σ J).g23 z)^2=σ^4*(J.g22 z*J.g33 z-(J.g23 z)^2) := by
  simp [lengthScaleJet]; ring

theorem Collar.Einstein.lengthScale {P : Patch} {r : ℕ} {J : DoubleNullJetData4}
    (h : Einstein P r J) (hr : 3≤r) {σ : ℝ} (hσ : 0<σ) :
    Einstein P r (lengthScaleJet σ J) := by
  refine ⟨lengthScaleJet_cd h.cd,lengthScaleJet_proj h.proj σ,?_,?_,?_,?_,?_⟩
  · intro z hz; exact mul_pos hσ (h.lapse z hz)
  · intro z hz; exact mul_pos (sq_pos_of_pos hσ) (h.xx z hz)
  · intro z hz; rw [lengthScaleJet_det]; exact mul_pos (pow_pos hσ _) (h.det z hz)
  · intro z hz hz0 i j
    rw [lengthScaleJet_metric]
    have hz' := mem_jetDoubleNullDomain4_of_zero hz hz0 (h.xx z hz) (h.det z hz)
    rw [ricci4_metricScale (pow_ne_zero 2 hσ.ne') (isOpen_jetDoubleNullDomain4 h.cd)
      (fun a b=>((contDiffOn_jetDoubleNullMetric4 h.cd a b).of_le
        (by norm_cast; omega)).mono fun _ hw=>hw.1)
      (fun w hw=>isUnit_iff_ne_zero.mpr (det_jetDoubleNullMetric4_ne_zero h.lapse hw)) hz']
    exact h.ricci z hz hz0 i j
  · intro z hz hz0 a i j
    rw [lengthScaleJet_metric]
    have hz' := mem_jetDoubleNullDomain4_of_zero hz hz0 (h.xx z hz) (h.det z hz)
    rw [covDerivRicci4_metricScale (pow_ne_zero 2 hσ.ne') (isOpen_jetDoubleNullDomain4 h.cd)
      (fun a b=>((contDiffOn_jetDoubleNullMetric4 h.cd a b).of_le
        (by norm_cast; omega)).mono fun _ hw=>hw.1)
      (fun w hw=>isUnit_iff_ne_zero.mpr (det_jetDoubleNullMetric4_ne_zero h.lapse hw)) hz']
    exact h.cov z hz hz0 a i j

lemma lengthScaleJet_logD {U : Set Vec4} {J : DoubleNullJetData4} {σ : ℝ}
    (hA : (opticalBase J).Chart U) (hσ : 0<σ) {z : Vec4} (hz : z∈U) (i : Fin 4) :
    (opticalBase (lengthScaleJet σ J)).logD i z=(opticalBase J).logD i z := by
  have hQ : (opticalBase (lengthScaleJet σ J)).q=fun z=>σ^2*(opticalBase J).q z := by
    funext z; simp [Base.q,opticalBase,lengthScaleJet]; ring
  rw [Base.logD,Base.logD,hQ,pderiv4_const_mul
    ((hA.cq.contDiffAt (hA.op.mem_nhds hz)).differentiableAt (by norm_num))]
  field_simp [hσ.ne',hA.nz hz]

lemma normalized_torsion_lengthScale {U : Set Vec4} {J : DoubleNullJetData4} {σ : ℝ}
    (hA : (opticalBase J).Chart U) (hσ : 0<σ) {z : Vec4} (hz : z∈U) :
    torsionPair (lengthScaleJet σ J) z=torsionPair J z := by
  apply Prod.ext
  · simp only [torsionPair,Base.torsion]
    rw [lengthScaleJet_logD hA hσ hz 2]
    simp only [stage1P2,opticalBase,lengthScaleJet]
    field_simp [hσ.ne',(hA.pos z hz).ne'] <;> ring
  · simp only [torsionPair,Base.torsion]
    rw [lengthScaleJet_logD hA hσ hz 3]
    simp only [stage1P3,opticalBase,lengthScaleJet]
    field_simp [hσ.ne',(hA.pos z hz).ne'] <;> ring

end TruthMines.SubextremalKerrHorizonGluing
