module

public import TruthMines.Results.SubextremalKerrHorizonGluing.AffineStationary
public import TruthMines.Results.SubextremalKerrHorizonGluing.DiagonalNormalCovariance
public import TruthMines.Results.SubextremalKerrHorizonGluing.PhysicalMetricScale
public import TruthMines.Results.SubextremalKerrHorizonGluing.TerminalTensor

/-! Smooth orientation-preserving generator and normal coordinate changes of the genuine vacuum jet. -/

@[expose] public section
noncomputable section

open Filter Set Topology Matrix
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar

open Superposition Optics Polarization Correction Pulse TruthMines.BlackHoleUniqueness

variable {P Q : Patch} {r : ℕ} {J : DoubleNullJetData4}

theorem Einstein.smoothGauge (h : Einstein P r J) (hr : 3≤r) {f : ℝ→ℝ} {μ : ℝ}
    (hμ : 0<μ) (hfs : ContDiff ℝ ∞ f) (hd' : ContDiff ℝ ∞ (deriv f))
    (hd : ∀ t : ℝ,0<deriv f t) (hf : MapsTo f (Ioo Q.lo Q.hi) (Ioo P.lo P.hi)) :
    Einstein Q r (gaugeJet μ f J) := by
  let K:=gaugeJet μ f J
  let Φ:=normalGauge μ f
  let V:=jetDoubleNullDomain4 P.lo P.hi J
  let U:=jetDoubleNullDomain4 Q.lo Q.hi K ∩ Φ⁻¹' V
  let d (z : Vec4) : Fin 4→ℝ := ![μ,deriv f (z 1),1,1]
  have hds : ContDiff ℝ ∞ (fun t=>Real.sqrt (deriv f t)) := hd'.sqrt (fun t=>(hd t).ne')
  have hgen : ContDiff ℝ ∞ (generatorChange f) := by
    rw [generatorChange_basis]
    exact ((((coordCLM4 0).contDiff.smul contDiff_const).add
      ((hfs.comp (coordCLM4 1).contDiff).smul contDiff_const)).add
      ((coordCLM4 2).contDiff.smul contDiff_const)).add ((coordCLM4 3).contDiff.smul contDiff_const)
  have hgm : MapsTo (generatorChange f) (cylH4 Q.lo Q.hi) (cylH4 P.lo P.hi) :=
    fun z hz=>⟨by simpa [generatorChange] using hf hz.1,by simpa using hz.2⟩
  have hcd' := contDiffOn_scaleUJetData4 μ h.cd
  have hcoef : ContDiffOn ℝ (r:WithTop ℕ∞) (fun z:Vec4=>deriv f (z 1)) (cylH4 Q.lo Q.hi) :=
    ((hd'.comp (coordCLM4 1).contDiff).of_le (by simp)).contDiffOn
  have hcoef' : ContDiffOn ℝ (r:WithTop ℕ∞) (fun z:Vec4=>Real.sqrt (deriv f (z 1))) (cylH4 Q.lo Q.hi) :=
    ((hds.comp (coordCLM4 1).contDiff).of_le (by simp)).contDiffOn
  have hfc {A : Vec4→ℝ} (hA : ContDiffOn ℝ (r:WithTop ℕ∞) A (cylH4 P.lo P.hi)) :
      ContDiffOn ℝ (r:WithTop ℕ∞) (A∘generatorChange f) (cylH4 Q.lo Q.hi) :=
    hA.comp (hgen.of_le (by simp)).contDiffOn hgm
  have hcd : JetDataContDiffOn4 r Q.lo Q.hi K :=
    ⟨hcoef'.mul (hfc hcd'.hΩ₀),hfc hcd'.hg22,hfc hcd'.hg23,hfc hcd'.hg33,
      hcoef.mul (hfc hcd'.hb12),hcoef.mul (hfc hcd'.hb13),
      hfc hcd'.hk22,hfc hcd'.hk23,hfc hcd'.hk33,hfc hcd'.hw1,
      hcoef.mul (hfc hcd'.hb22),hcoef.mul (hfc hcd'.hb23),
      hfc hcd'.hh22,hfc hcd'.hh23,hfc hcd'.hh33,hfc hcd'.hw2,
      hcoef.mul (hfc hcd'.hb32),hcoef.mul (hfc hcd'.hb33),hfc hcd'.htau3⟩
  have hProj : JetDataProjInvOn4 (cylH4 Q.lo Q.hi) K := by
    intro z hz
    obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18⟩ := projInvOn_scaleUJetData4 μ h.proj (generatorChange f z) (hgm hz)
    simp only [K,gaugeJet,generatorJet,generatorChange_proj,projH4_one]
    exact ⟨by rw [e0],e1,e2,e3,by rw [e4],by rw [e5],e6,e7,e8,e9,by rw [e10],by rw [e11],e12,e13,e14,e15,
      by rw [e16],by rw [e17],e18⟩
  have hΩ (z : Vec4) (hz : z∈cylH4 Q.lo Q.hi) : 0<K.Ω₀ z :=
    mul_pos (Real.sqrt_pos.mpr (hd _)) (mul_pos (Real.sqrt_pos.mpr hμ) (h.lapse _ (hgm hz)))
  have hL (z : Vec4) (hz : z∈cylH4 Q.lo Q.hi) : 0<K.g22 z := h.xx _ (hgm hz)
  have hD (z : Vec4) (hz : z∈cylH4 Q.lo Q.hi) : 0<K.g22 z*K.g33 z-(K.g23 z)^2 := h.det _ (hgm hz)
  have hΦs : ContDiff ℝ ∞ Φ := (contDiff_uDilation4 μ).comp hgen
  have hΦcd : ContDiffOn ℝ 3 Φ U := (hΦs.of_le (by simp)).contDiffOn
  have hV := isOpen_jetDoubleNullDomain4 h.cd
  have hU : IsOpen U := (isOpen_jetDoubleNullDomain4 hcd).inter (hV.preimage hΦs.continuous)
  have hmap : MapsTo Φ U V := fun _ hw=>hw.2
  have hDg (w : Vec4) (_ : w∈U) : jacobianMat4 Φ w=Matrix.diagonal (d w) :=
    jacobian_normalGauge (hfs.differentiable (by simp) _)
  have hJ' (w : Vec4) (_ : w∈U) : IsUnit (jacobianMat4 Φ w).det := by
    rw [det_normalGauge (hfs.differentiable (by simp) _)]
    exact isUnit_iff_ne_zero.mpr (mul_pos hμ (hd _)).ne'
  have hPull : EqOn (jetDoubleNullMetric4 K) (pullbackSym2_4 Φ (jetDoubleNullMetric4 J)) U :=
    fun w _=>(pullback_gaugeJet J w hμ.le (hfs.differentiable (by simp) _) (hd _).le).symm
  have hg (i j : Fin 4) : ContDiffOn ℝ 3 (fun w=>jetDoubleNullMetric4 J w i j) V :=
    (contDiffOn_jetDoubleNullMetric4 (h.cd.of_le hr) i j).mono fun _ hw=>hw.1
  have hh (i j : Fin 4) : ContDiffOn ℝ 3 (fun w=>jetDoubleNullMetric4 K w i j) U :=
    (contDiffOn_jetDoubleNullMetric4 (hcd.of_le hr) i j).mono fun _ hw=>hw.1.1
  have hsym (z : Vec4) (_ : z∈V) : (jetDoubleNullMetric4 J z).IsSymm := isSymm_doubleNullMetric4 _ _ _ _ _ _ _
  have hG (z : Vec4) (hz : z∈V) : IsUnit (jetDoubleNullMetric4 J z).det :=
    isUnit_iff_ne_zero.mpr (det_jetDoubleNullMetric4_ne_zero h.lapse hz)
  have hH (z : Vec4) (hz : z∈U) : IsUnit (jetDoubleNullMetric4 K z).det :=
    isUnit_iff_ne_zero.mpr (det_jetDoubleNullMetric4_ne_zero hΩ hz.1)
  have hzU (z : Vec4) (hz : z∈cylH4 Q.lo Q.hi) (h0 : z 0=0) : z∈U := by
    refine ⟨mem_jetDoubleNullDomain4_of_zero hz h0 (hL z hz) (hD z hz),?_⟩
    have hΦz : Φ z=generatorChange f z := uDilation4_at_zero μ (by simp [generatorChange,h0])
    change Φ z∈V
    rw [hΦz]
    exact mem_jetDoubleNullDomain4_of_zero (hgm hz) (by simp [generatorChange,h0]) (h.xx _ (hgm hz)) (h.det _ (hgm hz))
  have hRic (z : Vec4) (hz : z∈cylH4 Q.lo Q.hi) (h0 : z 0=0) (i j : Fin 4) :
      ricci4 (jetDoubleNullMetric4 K) z i j=0 := by
    rw [ricci_diagonal_pullback hU hV hmap hΦcd (fun a b=>(hg a b).of_le (by norm_num))
      hsym hG hPull d hDg hJ' (hzU z hz h0) i j]
    have hΦz : Φ z=generatorChange f z := uDilation4_at_zero μ (by simp [generatorChange,h0])
    rw [hΦz,h.ricci _ (hgm hz) (by simp [generatorChange,h0]),mul_zero]
  refine ⟨hcd,hProj,hΩ,hL,hD,hRic,?_⟩
  intro z hz h0 a i j
  have hZ := covDerivRicci4_tangential_zero_on_H (isOpen_cylH4 _ _) hRic hz h0
  by_cases ha : a=0
  · subst a
    rw [hZ.1,normal_ricci_diagonal_pullback hU hV hmap hΦcd hg hh hsym hG hH
      hPull d μ hDg hJ' (hzU z hz h0) (normalGauge_line μ f z) (normalGauge_weights_line μ f z) i j]
    have hΦz : Φ z=generatorChange f z := uDilation4_at_zero μ (by simp [generatorChange,h0])
    rw [hΦz,h.normal _ (hgm hz) (by simp [generatorChange,h0]),mul_zero]
  · exact hZ.2 a ha i j

end TruthMines.SubextremalKerrHorizonGluing.Collar

namespace TruthMines.SubextremalKerrHorizonGluing.Correction

open Superposition Collar Optics Polarization Pulse TruthMines.BlackHoleUniqueness

theorem Compatible.scaleU {J : Bool→DoubleNullJetData4} {l u : ℝ}
    (h : Compatible l u J) (μ : ℝ) :
    Compatible l u (fun c=>scaleUJetData4 μ (J c)) := by
  constructor
  · intro c z hz
    obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18⟩:=h.turn c z hz
    simp only [halfTurnJetData4] at a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18
    simp [scaleUJetData4,halfTurnJetData4,a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18]
  · intro z hz
    obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18⟩:=h.stereo z hz
    simp only [stereoPullbackJetData4,stereoPullVec2,stereoPullVec3,stereoPullSym22,stereoPullSym23,stereoPullSym33]
      at a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18
    simp only [scaleUJetData4,stereoPullbackJetData4,stereoPullVec2,stereoPullVec3,stereoPullSym22,stereoPullSym23,stereoPullSym33]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [a0]
    · rw [a1]
    · rw [a2]
    · rw [a3]
    · rw [a4]; ring
    · rw [a5]; ring
    · rw [a6]; ring
    · rw [a7]; ring
    · rw [a8]; ring
    · rw [a9]
    · rw [a10]; ring
    · rw [a11]; ring
    · rw [a12]; ring
    · rw [a13]; ring
    · rw [a14]; ring
    · rw [a15]
    · rw [a16]; ring
    · rw [a17]; ring
    · rw [a18]

theorem Compatible.lengthScale {J : Bool→DoubleNullJetData4} {l u : ℝ}
    (h : Compatible l u J) (σ : ℝ) :
    Compatible l u (fun c=>lengthScaleJet σ (J c)) := by
  constructor
  · intro c z hz
    obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18⟩:=h.turn c z hz
    simp only [halfTurnJetData4] at a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18
    simp [lengthScaleJet,halfTurnJetData4,a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18]
  · intro z hz
    obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18⟩:=h.stereo z hz
    simp only [stereoPullbackJetData4,stereoPullVec2,stereoPullVec3,stereoPullSym22,stereoPullSym23,stereoPullSym33]
      at a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18
    simp only [lengthScaleJet,stereoPullbackJetData4,stereoPullVec2,stereoPullVec3,stereoPullSym22,stereoPullSym23,stereoPullSym33]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [a0]
    · rw [a1]; ring
    · rw [a2]; ring
    · rw [a3]; ring
    · rw [a4]
    · rw [a5]
    · rw [a6]; ring
    · rw [a7]; ring
    · rw [a8]; ring
    · rw [a9]
    · rw [a10]
    · rw [a11]
    · rw [a12]; ring
    · rw [a13]; ring
    · rw [a14]; ring
    · rw [a15]
    · rw [a16]
    · rw [a17]
    · rw [a18]

end TruthMines.SubextremalKerrHorizonGluing.Correction
