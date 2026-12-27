module

public import TruthMines.Results.SubextremalKerrHorizonGluing.NormalCutTrace

/-!
# Independent algebraic reconstruction of the missing normal component

The actual cubic double-null jet obeys the normal trace identity
using its zeroth, first and second angular coefficients. In vacuum,
the missing yy-entry is determined pointwise by the free entries and
the incoming lower data, without any transport or inverse assumption.
-/
@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics

open TruthMines.BlackHoleUniqueness

def fullJetBase (J : DoubleNullJetData4) : Base :=
  ⟨jetOmega4 J,jetGamma22 J,jetGamma23 J,jetGamma33 J⟩

theorem normalJetTrace {a b : ℝ} {J : DoubleNullJetData4}
    (hJ : JetDataContDiffOn4 2 a b J)
    (hΩ : ∀ z∈cylH4 a b,0<J.Ω₀ z)
    (hl : ∀ z∈cylH4 a b,0<J.g22 z)
    (hd : ∀ z∈cylH4 a b,0<J.g22 z*J.g33 z-(J.g23 z)^2)
    {z : Vec4} (hz : z∈cylH4 a b) (hz0 : z 0=0) :
    ricci4 (jetDoubleNullMetric4 J) z 0 0 =
      -(1/2)*tracePair (J.g22 z) (J.g23 z) (J.g33 z) (J.h22 z) (J.h23 z) (J.h33 z)+
      J.w1 z*tracePair (J.g22 z) (J.g23 z) (J.g33 z) (J.k22 z) (J.k23 z) (J.k33 z)+
      (1/4)*squarePair (J.g22 z) (J.g23 z) (J.g33 z) (J.k22 z) (J.k23 z) (J.k33 z) := by
  let A := fullJetBase J
  let U := jetDoubleNullDomain4 a b J
  have hzU : z∈U := mem_jetDoubleNullDomain4_of_zero hz hz0 (hl z hz) (hd z hz)
  have hΩU (p : Vec4) (hp : p∈U) : A.Ω p≠0 :=
    (mul_pos (hΩ _ (projH4_mem_cylH4.mpr hp.1)) (Real.exp_pos _)).ne'
  have hdU (p : Vec4) (hp : p∈U) : A.det p≠0 := hp.2.2.ne'
  have hRic := Base.normalRicci (A:=A) (isOpen_jetDoubleNullDomain4 hJ) hΩU hdU
    (jetBeta2 J) (jetBeta3 J) hzU
  have hL : ContDiffOn ℝ 2 A.l (cylH4 a b) := contDiffOn_jetDoubleNullMetric4 hJ 2 2
  have hM : ContDiffOn ℝ 2 A.m (cylH4 a b) := contDiffOn_jetDoubleNullMetric4 hJ 2 3
  have hN : ContDiffOn ℝ 2 A.n (cylH4 a b) := contDiffOn_jetDoubleNullMetric4 hJ 3 3
  have hcalc := Base.normalAlgebra (hL.contDiffAt ((isOpen_cylH4 _ _).mem_nhds hz))
    (hM.contDiffAt ((isOpen_cylH4 _ _).mem_nhds hz)) (hN.contDiffAt ((isOpen_cylH4 _ _).mem_nhds hz)) (hdU z hzU)
  have hc (t : ℝ) : (z+t•basisVec4 0) 0=t := by
    simp [PiLp.add_apply,PiLp.smul_apply,basisVec4_apply,hz0]
  obtain ⟨L,L₁,L₂⟩ := normalPolynomial hz hL (J.g22 z) (J.k22 z) (J.h22 z) ((1/12:ℝ)*J.tau3 z*J.g22 z)
    (fun t=>by simp only [A,fullJetBase,jetGamma22,projH4_add_smul_basis0,projH4_eq_self hz0,hc]; ring)
  obtain ⟨M,M₁,M₂⟩ := normalPolynomial hz hM (J.g23 z) (J.k23 z) (J.h23 z) ((1/12:ℝ)*J.tau3 z*J.g23 z)
    (fun t=>by simp only [A,fullJetBase,jetGamma23,projH4_add_smul_basis0,projH4_eq_self hz0,hc]; ring)
  obtain ⟨N,N₁,N₂⟩ := normalPolynomial hz hN (J.g33 z) (J.k33 z) (J.h33 z) ((1/12:ℝ)*J.tau3 z*J.g33 z)
    (fun t=>by simp only [A,fullJetBase,jetGamma33,projH4_add_smul_basis0,projH4_eq_self hz0,hc]; ring)
  have hOC : ContDiffOn ℝ 2 A.Ω (cylH4 a b) := by
    have hu : ContDiffOn ℝ 2 (fun w : Vec4=>w 0) (cylH4 a b) := contDiffOn_coord4 0 _
    exact (contDiffOn_comp_projH4 hJ.hΩ₀).mul
      (((hu.mul (contDiffOn_comp_projH4 hJ.hw1)).add
        ((contDiffOn_const.mul (hu.pow 2)).mul (contDiffOn_comp_projH4 hJ.hw2))).exp)
  have ho := (hOC.contDiffAt ((isOpen_cylH4 _ _).mem_nhds hz)).differentiableAt (by norm_num)
  have hO : A.Ω z=J.Ω₀ z := by simp [A,fullJetBase,jetOmega4,hz0,projH4_eq_self hz0]
  have hO₁ : pderiv4 0 A.Ω z=J.Ω₀ z*J.w1 z := by
    apply pderiv4_eq_of_hasDerivAt ho
    have he : (fun t : ℝ=>A.Ω (z+t•basisVec4 0))=
        fun t=>J.Ω₀ z*Real.exp (t*J.w1 z+(1/2:ℝ)*t^2*J.w2 z) := by
      funext t
      simp only [A,fullJetBase,jetOmega4,projH4_add_smul_basis0,projH4_eq_self hz0,hc]
    rw [he]
    have h := (hasDerivAt_id (0:ℝ)).mul_const (J.w1 z)
    have k := ((hasDerivAt_pow 2 (0:ℝ)).const_mul (1/2:ℝ)).mul_const (J.w2 z)
    simpa using (h.fun_add k).exp.const_mul (J.Ω₀ z)
  have hq : pderiv4 0 A.q z/A.q z=2*J.w1 z := by
    have he : A.q=fun w=> -2*(A.Ω w*A.Ω w) := by funext w; unfold Base.q; ring
    rw [he,pderiv4_const_mul (ho.fun_mul ho),pderiv4_mul ho ho,hO₁,hO]
    dsimp only
    rw [hO]
    field_simp [(hΩ z hz).ne']
    ring
  change ricci4 (jetDoubleNullMetric4 J) z 0 0=_
  rw [show ricci4 (jetDoubleNullMetric4 J) z 0 0 =
     -pderiv4 0 (A.xx 0) z-pderiv4 0 (A.yy 0) z+
     (pderiv4 0 A.q z/A.q z)*(A.xx 0 z+A.yy 0 z)-
     (A.xx 0 z)^2-2*A.xy 0 z*A.yx 0 z-(A.yy 0 z)^2 from hRic,hcalc,
    L,M,N,L₁,M₁,N₁,L₂,M₂,N₂,hq]
  ring

def normalH33 (J : DoubleNullJetData4) (z : Vec4) :=
  (2*(J.g22 z*J.g33 z-(J.g23 z)^2)*
    (J.w1 z*tracePair (J.g22 z) (J.g23 z) (J.g33 z) (J.k22 z) (J.k23 z) (J.k33 z)+
      (1/4)*squarePair (J.g22 z) (J.g23 z) (J.g33 z) (J.k22 z) (J.k23 z) (J.k33 z))-
    J.g33 z*J.h22 z+2*J.g23 z*J.h23 z)/J.g22 z

theorem normalH33_eq {a b : ℝ} {J : DoubleNullJetData4}
    (hJ : JetDataContDiffOn4 2 a b J)
    (hΩ : ∀ z∈cylH4 a b,0<J.Ω₀ z)
    (hl : ∀ z∈cylH4 a b,0<J.g22 z)
    (hd : ∀ z∈cylH4 a b,0<J.g22 z*J.g33 z-(J.g23 z)^2)
    {z : Vec4} (hz : z∈cylH4 a b) (hz0 : z 0=0)
    (hr : ricci4 (jetDoubleNullMetric4 J) z 0 0=0) :
    J.h33 z=normalH33 J z := by
  rw [normalJetTrace hJ hΩ hl hd hz hz0] at hr
  rw [normalH33,eq_div_iff (hl z hz).ne']
  let T := J.w1 z*tracePair (J.g22 z) (J.g23 z) (J.g33 z) (J.k22 z) (J.k23 z) (J.k33 z)
  let Q := (1/4)*squarePair (J.g22 z) (J.g23 z) (J.g33 z) (J.k22 z) (J.k23 z) (J.k33 z)
  change J.h33 z*J.g22 z=2*(J.g22 z*J.g33 z-(J.g23 z)^2)*(T+Q)-
    J.g33 z*J.h22 z+2*J.g23 z*J.h23 z
  change -(1/2)*tracePair (J.g22 z) (J.g23 z) (J.g33 z) (J.h22 z) (J.h23 z) (J.h33 z)+T+Q=0 at hr
  unfold tracePair at hr
  have ht : (J.g33 z*J.h22 z-2*J.g23 z*J.h23 z+J.g22 z*J.h33 z)/
      (J.g22 z*J.g33 z-(J.g23 z)^2)=2*(T+Q) := by linarith only [hr]
  have he := (div_eq_iff (hd z hz).ne').mp ht
  linear_combination he

end TruthMines.SubextremalKerrHorizonGluing.Optics
