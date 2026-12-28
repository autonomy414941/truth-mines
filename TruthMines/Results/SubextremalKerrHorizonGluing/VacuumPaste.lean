module
public import TruthMines.Results.SubextremalKerrHorizonGluing.SmoothGauge

/-! Paste complete vacuum jets that agree on a genuine open overlap. -/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar

open TruthMines.BlackHoleUniqueness Correction

def spliceField (m : ℝ) (F G : Vec4→ℝ) (z : Vec4) : ℝ := if z 1<m then F z else G z

def spliceJet (m : ℝ) (J K : DoubleNullJetData4) : DoubleNullJetData4 where
  Ω₀ := spliceField m J.Ω₀ K.Ω₀
  g22 := spliceField m J.g22 K.g22
  g23 := spliceField m J.g23 K.g23
  g33 := spliceField m J.g33 K.g33
  b12 := spliceField m J.b12 K.b12
  b13 := spliceField m J.b13 K.b13
  k22 := spliceField m J.k22 K.k22
  k23 := spliceField m J.k23 K.k23
  k33 := spliceField m J.k33 K.k33
  w1 := spliceField m J.w1 K.w1
  b22 := spliceField m J.b22 K.b22
  b23 := spliceField m J.b23 K.b23
  h22 := spliceField m J.h22 K.h22
  h23 := spliceField m J.h23 K.h23
  h33 := spliceField m J.h33 K.h33
  w2 := spliceField m J.w2 K.w2
  b32 := spliceField m J.b32 K.b32
  b33 := spliceField m J.b33 K.b33
  tau3 := spliceField m J.tau3 K.tau3

lemma splice_eq_left {l m u δ : ℝ} {J K : DoubleNullJetData4} (hδ : 0<δ)
    (h : JetDataEqOn4 (cylH4 (m-δ) (m+δ)) J K) :
    JetDataEqOn4 (cylH4 l (m+δ)) (spliceJet m J K) J := by
  intro z hz
  by_cases ht : z 1<m
  · simp [spliceJet,spliceField,ht]
  · have hz' : z∈cylH4 (m-δ) (m+δ) := ⟨⟨by linarith [le_of_not_gt ht],hz.1.2⟩,hz.2⟩
    obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18⟩:=h z hz'
    simp [spliceJet,spliceField,ht,←e0,←e1,←e2,←e3,←e4,←e5,←e6,←e7,←e8,←e9,←e10,←e11,←e12,←e13,←e14,←e15,←e16,←e17,←e18]

lemma splice_eq_right {m u δ : ℝ} {J K : DoubleNullJetData4} (hδ : 0<δ)
    (h : JetDataEqOn4 (cylH4 (m-δ) (m+δ)) J K) :
    JetDataEqOn4 (cylH4 (m-δ) u) (spliceJet m J K) K := by
  intro z hz
  by_cases ht : z 1<m
  · have hz' : z∈cylH4 (m-δ) (m+δ) := ⟨⟨hz.1.1,by linarith⟩,hz.2⟩
    obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18⟩:=h z hz'
    simp [spliceJet,spliceField,ht,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18]
  · simp [spliceJet,spliceField,ht]

lemma spliceField_cd {l m u δ : ℝ} {F G : Vec4→ℝ} {r : WithTop ℕ∞} (hδ : 0<δ)
    (hF : ContDiffOn ℝ r F (cylH4 l (m+δ))) (hG : ContDiffOn ℝ r G (cylH4 (m-δ) u))
    (h : EqOn F G (cylH4 (m-δ) (m+δ))) :
    ContDiffOn ℝ r (spliceField m F G) (cylH4 l u) := by
  intro z hz
  by_cases ht : z 1<m
  · have hz' : z∈cylH4 l (m+δ):=⟨⟨hz.1.1,by linarith⟩,hz.2⟩
    apply ((hF.contDiffAt ((isOpen_cylH4 _ _).mem_nhds hz')).congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [(isOpen_cylH4 _ _).mem_nhds hz'] with w hw
    by_cases hh : w 1<m
    · simp [spliceField,hh]
    · have hw' : w∈cylH4 (m-δ) (m+δ):=⟨⟨by linarith [le_of_not_gt hh],hw.1.2⟩,hw.2⟩
      simp [spliceField,hh,h hw']
  · have hz' : z∈cylH4 (m-δ) u:=⟨⟨by linarith [le_of_not_gt ht],hz.1.2⟩,hz.2⟩
    apply ((hG.contDiffAt ((isOpen_cylH4 _ _).mem_nhds hz')).congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [(isOpen_cylH4 _ _).mem_nhds hz'] with w hw
    by_cases hh : w 1<m
    · have hw' : w∈cylH4 (m-δ) (m+δ):=⟨⟨hw.1.1,by linarith⟩,hw.2⟩
      simp [spliceField,hh,h hw']
    · simp [spliceField,hh]

theorem Einstein.splice {c : Bool} {l m u δ : ℝ} {r : ℕ} {J K : DoubleNullJetData4}
    (hδ : 0<δ)
    (hJ : Einstein ⟨c,l,m+δ⟩ r J) (hK : Einstein ⟨c,m-δ,u⟩ r K)
    (h : JetDataEqOn4 (cylH4 (m-δ) (m+δ)) J K) :
    Einstein ⟨c,l,u⟩ r (spliceJet m J K) := by
  let L:=spliceJet m J K
  have hL := splice_eq_left (l:=l) (u:=u) hδ h
  have hR := splice_eq_right (u:=u) hδ h
  have hcover (z : Vec4) (hz : z∈cylH4 l u) :
      z∈cylH4 l (m+δ) ∨ z∈cylH4 (m-δ) u := by
    by_cases ht : z 1<m
    · exact Or.inl ⟨⟨hz.1.1,by linarith⟩,hz.2⟩
    · exact Or.inr ⟨⟨by linarith [le_of_not_gt ht],hz.1.2⟩,hz.2⟩
  have hcd : JetDataContDiffOn4 r l u L :=
    ⟨spliceField_cd hδ hJ.cd.hΩ₀ hK.cd.hΩ₀ (fun z hz=>(h z hz).1),
      spliceField_cd hδ hJ.cd.hg22 hK.cd.hg22 (fun z hz=>(h z hz).2.1),
      spliceField_cd hδ hJ.cd.hg23 hK.cd.hg23 (fun z hz=>(h z hz).2.2.1),
      spliceField_cd hδ hJ.cd.hg33 hK.cd.hg33 (fun z hz=>(h z hz).2.2.2.1),
      spliceField_cd hδ hJ.cd.hb12 hK.cd.hb12 (fun z hz=>(h z hz).2.2.2.2.1),
      spliceField_cd hδ hJ.cd.hb13 hK.cd.hb13 (fun z hz=>(h z hz).2.2.2.2.2.1),
      spliceField_cd hδ hJ.cd.hk22 hK.cd.hk22 (fun z hz=>(h z hz).2.2.2.2.2.2.1),
      spliceField_cd hδ hJ.cd.hk23 hK.cd.hk23 (fun z hz=>(h z hz).2.2.2.2.2.2.2.1),
      spliceField_cd hδ hJ.cd.hk33 hK.cd.hk33 (fun z hz=>(h z hz).2.2.2.2.2.2.2.2.1),
      spliceField_cd hδ hJ.cd.hw1 hK.cd.hw1 (fun z hz=>(h z hz).2.2.2.2.2.2.2.2.2.1),
      spliceField_cd hδ hJ.cd.hb22 hK.cd.hb22 (fun z hz=>(h z hz).2.2.2.2.2.2.2.2.2.2.1),
      spliceField_cd hδ hJ.cd.hb23 hK.cd.hb23 (fun z hz=>(h z hz).2.2.2.2.2.2.2.2.2.2.2.1),
      spliceField_cd hδ hJ.cd.hh22 hK.cd.hh22 (fun z hz=>(h z hz).2.2.2.2.2.2.2.2.2.2.2.2.1),
      spliceField_cd hδ hJ.cd.hh23 hK.cd.hh23 (fun z hz=>(h z hz).2.2.2.2.2.2.2.2.2.2.2.2.2.1),
      spliceField_cd hδ hJ.cd.hh33 hK.cd.hh33 (fun z hz=>(h z hz).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
      spliceField_cd hδ hJ.cd.hw2 hK.cd.hw2 (fun z hz=>(h z hz).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
      spliceField_cd hδ hJ.cd.hb32 hK.cd.hb32 (fun z hz=>(h z hz).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
      spliceField_cd hδ hJ.cd.hb33 hK.cd.hb33 (fun z hz=>(h z hz).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
      spliceField_cd hδ hJ.cd.htau3 hK.cd.htau3 (fun z hz=>(h z hz).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)⟩
  have hp : JetDataProjInvOn4 (cylH4 l u) L := by
    intro z hz
    by_cases ht : z 1<m
    · have hz' : z∈cylH4 l (m+δ):=⟨⟨hz.1.1,by linarith⟩,hz.2⟩
      simpa [L,spliceJet,spliceField,projH4_one,ht] using hJ.proj z hz'
    · have hz' : z∈cylH4 (m-δ) u:=⟨⟨by linarith [le_of_not_gt ht],hz.1.2⟩,hz.2⟩
      simpa [L,spliceJet,spliceField,projH4_one,ht] using hK.proj z hz'
  have h₀ (z : Vec4) (hz : z∈cylH4 l u) :
      0<L.Ω₀ z ∧ 0<L.g22 z ∧ 0<L.g22 z*L.g33 z-L.g23 z^2 := by
    by_cases ht : z 1<m
    · have hz' : z∈cylH4 l (m+δ):=⟨⟨hz.1.1,by linarith⟩,hz.2⟩
      simpa [L,spliceJet,spliceField,ht] using And.intro (hJ.lapse z hz') (And.intro (hJ.xx z hz') (hJ.det z hz'))
    · have hz' : z∈cylH4 (m-δ) u:=⟨⟨by linarith [le_of_not_gt ht],hz.1.2⟩,hz.2⟩
      simpa [L,spliceJet,spliceField,ht] using And.intro (hK.lapse z hz') (And.intro (hK.xx z hz') (hK.det z hz'))
  have hmL := (ricci4_and_pderiv4_eq_on_open (isOpen_cylH4 l (m+δ))
    (jetDoubleNullMetric4_eq_on_of_jetDataEqOn4 (fun _ hz=>projH4_mem_cylH4.mpr hz) hL))
  have hmR := (ricci4_and_pderiv4_eq_on_open (isOpen_cylH4 (m-δ) u)
    (jetDoubleNullMetric4_eq_on_of_jetDataEqOn4 (fun _ hz=>projH4_mem_cylH4.mpr hz) hR))
  have hRic (z : Vec4) (hz : z∈cylH4 l u) (hz0 : z 0=0) (i j : Fin 4) :
      ricci4 (jetDoubleNullMetric4 L) z i j=0 := by
    rcases hcover z hz with hh|hh
    · exact (hmL.1 z hh i j).trans (hJ.ricci z hh hz0 i j)
    · exact (hmR.1 z hh i j).trans (hK.ricci z hh hz0 i j)
  have hN (z : Vec4) (hz : z∈cylH4 l u) (hz0 : z 0=0) (i j : Fin 4) :
      pderiv4 0 (fun w=>ricci4 (jetDoubleNullMetric4 L) w i j) z=0 := by
    rcases hcover z hz with hh|hh
    · exact (hmL.2 z hh 0 i j).trans (hJ.normal z hh hz0 i j)
    · exact (hmR.2 z hh 0 i j).trans (hK.normal z hh hz0 i j)
  refine ⟨hcd,hp,fun z hz=>(h₀ z hz).1,fun z hz=>(h₀ z hz).2.1,fun z hz=>(h₀ z hz).2.2,hRic,?_⟩
  intro z hz hz0 i j k
  have hZ := covDerivRicci4_tangential_zero_on_H (isOpen_cylH4 _ _) hRic hz hz0
  by_cases hi : i=0
  · subst i
    rw [hZ.1]
    exact hN z hz hz0 j k
  · exact hZ.2 i hi j k

end TruthMines.SubextremalKerrHorizonGluing.Collar

namespace TruthMines.SubextremalKerrHorizonGluing.Correction

open TruthMines.BlackHoleUniqueness Collar

theorem Compatible.splice {l m u δ : ℝ} {J K : Bool→DoubleNullJetData4} (hδ : 0<δ)
    (hJ : Compatible l (m+δ) J) (hK : Compatible (m-δ) u K) :
    Compatible l u (fun c=>spliceJet m (J c) (K c)) := by
  constructor
  · intro c z hz
    have hT : halfTurnPolar4 z 1=z 1:=by simp [halfTurnPolar4]
    by_cases ht : z 1<m
    · simpa [spliceJet,spliceField,halfTurnJetData4,hT,ht] using hJ.turn c z ⟨⟨hz.1.1,by linarith⟩,hz.2⟩
    · simpa [spliceJet,spliceField,halfTurnJetData4,hT,ht] using hK.turn c z ⟨⟨by linarith [le_of_not_gt ht],hz.1.2⟩,hz.2⟩
  · intro z hz
    have hT : stereoTransition4 z 1=z 1:=by simp [stereoTransition4]
    by_cases ht : z 1<m
    · simpa [spliceJet,spliceField,stereoPullbackJetData4,stereoPullVec2,stereoPullVec3,stereoPullSym22,
        stereoPullSym23,stereoPullSym33,hT,ht] using hJ.stereo z ⟨⟨⟨hz.1.1.1,by linarith⟩,hz.1.2⟩,hz.2⟩
    · simpa [spliceJet,spliceField,stereoPullbackJetData4,stereoPullVec2,stereoPullVec3,stereoPullSym22,
        stereoPullSym23,stereoPullSym33,hT,ht] using hK.stereo z ⟨⟨⟨by linarith [le_of_not_gt ht],hz.1.1.2⟩,hz.1.2⟩,hz.2⟩

end TruthMines.SubextremalKerrHorizonGluing.Correction
