module

public import TruthMines.Results.SubextremalKerrHorizonGluing.SmoothChartRep
public import TruthMines.Results.SubextremalKerrHorizonGluing.RicciCovariance

/-!
# Sobolev representatives for the exact transverse collar jets

The native chart jet transforms to the other chart by the actual
time-independent stereographic pullback, including the inverse
Jacobian for contravariant shift components.
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar

open Superposition TruthMines.BlackHoleUniqueness

def jetComponent (J : DoubleNullJetData4) : Fin 19→Vec4→ℝ :=
  ![J.Ω₀,J.g22,J.g23,J.g33,J.b12,J.b13,J.k22,J.k23,J.k33,J.w1,J.b22,J.b23,J.h22,J.h23,J.h33,J.w2,J.b32,J.b33,J.tau3]

lemma jetComponent_cd {r : ℕ} {a b : ℝ} {J : DoubleNullJetData4}
    (h : JetDataContDiffOn4 r a b J) (i : Fin 19) :
    ContDiffOn ℝ (r:WithTop ℕ∞) (jetComponent J i) (cylH4 a b) := by
  fin_cases i
  · exact h.hΩ₀
  · exact h.hg22
  · exact h.hg23
  · exact h.hg33
  · exact h.hb12
  · exact h.hb13
  · exact h.hk22
  · exact h.hk23
  · exact h.hk33
  · exact h.hw1
  · exact h.hb22
  · exact h.hb23
  · exact h.hh22
  · exact h.hh23
  · exact h.hh33
  · exact h.hw2
  · exact h.hb32
  · exact h.hb33
  · exact h.htau3

lemma jetComponent_eq {U : Set Vec4} {J K : DoubleNullJetData4}
    (h : JetDataEqOn4 U J K) {z : Vec4} (hz : z∈U) (i : Fin 19) :
    jetComponent J i z=jetComponent K i z := by
  fin_cases i
  · exact (h z hz).1
  · exact (h z hz).2.1
  · exact (h z hz).2.2.1
  · exact (h z hz).2.2.2.1
  · exact (h z hz).2.2.2.2.1
  · exact (h z hz).2.2.2.2.2.1
  · exact (h z hz).2.2.2.2.2.2.1
  · exact (h z hz).2.2.2.2.2.2.2.1
  · exact (h z hz).2.2.2.2.2.2.2.2.1
  · exact (h z hz).2.2.2.2.2.2.2.2.2.1
  · exact (h z hz).2.2.2.2.2.2.2.2.2.2.1
  · exact (h z hz).2.2.2.2.2.2.2.2.2.2.2.1
  · exact (h z hz).2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (h z hz).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (h z hz).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (h z hz).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (h z hz).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (h z hz).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (h z hz).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem stereoChartComponent_smooth {v_lo v_hi : ℝ}
    {J_S : DoubleNullJetData4} (hJ_S : ∀ i,ContDiffOn ℝ ∞ (jetComponent J_S i) (cylH4 v_lo v_hi))
    (i : Fin 19) :
    ContDiffOn ℝ ∞ (jetComponent (stereoPullbackJetData4 J_S) i) (outerCylinder v_lo v_hi) := by
  let Ua := outerCylinder v_lo v_hi
  have hρ_ne : ∀ z ∈ Ua, (z 2) ^ 2 + (z 3) ^ 2 ≠ 0 :=
    fun z hz=>ne_of_gt (by have hh:=hz.2; change 1/4<(z 2)^2+(z 3)^2 at hh; linarith)
  have hρ2_ne : ∀ z ∈ Ua, ((z 2) ^ 2 + (z 3) ^ 2) ^ 2 ≠ 0 :=
    fun z hz => pow_ne_zero 2 (hρ_ne z hz)
  have hS_cd : ContDiffOn ℝ (∞ : WithTop ℕ∞) stereoTransition4 Ua :=
    contDiffOn_stereoTransition4.mono fun z hz => hρ_ne z hz
  have hS_maps : MapsTo stereoTransition4 Ua (cylH4 v_lo v_hi) :=
    by
      intro z hz
      have h := stereoTransition4_sq_sum (hρ_ne z hz)
      refine ⟨by simpa [stereoTransition4] using hz.1,?_⟩
      rw [h,div_lt_iff₀ (by have hh:=hz.2; change 1/4<(z 2)^2+(z 3)^2 at hh; linarith)]
      have hh:=hz.2
      change 1/4<(z 2)^2+(z 3)^2 at hh
      linarith
  have hc2 := contDiffOn_coord4 (n := (∞ : WithTop ℕ∞)) 2 Ua
  have hc3 := contDiffOn_coord4 (n := (∞ : WithTop ℕ∞)) 3 Ua
  have hρ_sq := ((hc2.pow 2).add (hc3.pow 2)).pow 2
  have hm22 : ContDiffOn ℝ (∞ : WithTop ℕ∞) stereoJac22 Ua :=
    ((hc3.pow 2).sub (hc2.pow 2)).div hρ_sq hρ2_ne
  have hm23 : ContDiffOn ℝ (∞ : WithTop ℕ∞) stereoJac23 Ua :=
    (((contDiffOn_const (c := (-2 : ℝ))).mul hc2).mul hc3).div hρ_sq hρ2_ne
  have hm33 : ContDiffOn ℝ (∞ : WithTop ℕ∞) stereoJac33 Ua :=
    ((hc2.pow 2).sub (hc3.pow 2)).div hρ_sq hρ2_ne
  have hn22 : ContDiffOn ℝ (∞ : WithTop ℕ∞) stereoInvJac22 Ua :=
    (hc3.pow 2).sub (hc2.pow 2)
  have hn23 : ContDiffOn ℝ (∞ : WithTop ℕ∞) stereoInvJac23 Ua :=
    ((contDiffOn_const (c := (-2 : ℝ))).mul hc2).mul hc3
  have hn33 : ContDiffOn ℝ (∞ : WithTop ℕ∞) stereoInvJac33 Ua :=
    (hc2.pow 2).sub (hc3.pow 2)
  have hvec : ∀ {v2 v3 : Vec4 → ℝ},
      ContDiffOn ℝ (∞ : WithTop ℕ∞) v2 (cylH4 v_lo v_hi) →
      ContDiffOn ℝ (∞ : WithTop ℕ∞) v3 (cylH4 v_lo v_hi) →
      ContDiffOn ℝ (∞ : WithTop ℕ∞) (stereoPullVec2 v2 v3) Ua ∧
      ContDiffOn ℝ (∞ : WithTop ℕ∞) (stereoPullVec3 v2 v3) Ua := by
    intro v2 v3 hv2 hv3
    have hs2 := hv2.comp hS_cd hS_maps
    have hs3 := hv3.comp hS_cd hS_maps
    exact ⟨(hn22.mul hs2).add (hn23.mul hs3), (hn23.mul hs2).add (hn33.mul hs3)⟩
  have hsym : ∀ {t22 t23 t33 : Vec4 → ℝ},
      ContDiffOn ℝ (∞ : WithTop ℕ∞) t22 (cylH4 v_lo v_hi) →
      ContDiffOn ℝ (∞ : WithTop ℕ∞) t23 (cylH4 v_lo v_hi) →
      ContDiffOn ℝ (∞ : WithTop ℕ∞) t33 (cylH4 v_lo v_hi) →
      ContDiffOn ℝ (∞ : WithTop ℕ∞) (stereoPullSym22 t22 t23 t33) Ua ∧
      ContDiffOn ℝ (∞ : WithTop ℕ∞) (stereoPullSym23 t22 t23 t33) Ua ∧
      ContDiffOn ℝ (∞ : WithTop ℕ∞) (stereoPullSym33 t22 t23 t33) Ua := by
    intro t22 t23 t33 ht22 ht23 ht33
    have hs22 := ht22.comp hS_cd hS_maps
    have hs23 := ht23.comp hS_cd hS_maps
    have hs33 := ht33.comp hS_cd hS_maps
    refine ⟨(((hm22.pow 2).mul hs22).add
              ((((contDiffOn_const (c := (2 : ℝ))).mul hm22).mul hm23).mul hs23)).add
              ((hm23.pow 2).mul hs33),
            (((hm22.mul hm23).mul hs22).add
              (((hm22.mul hm33).add (hm23.pow 2)).mul hs23)).add
              ((hm23.mul hm33).mul hs33),
            (((hm23.pow 2).mul hs22).add
              ((((contDiffOn_const (c := (2 : ℝ))).mul hm23).mul hm33).mul hs23)).add
              ((hm33.pow 2).mul hs33)⟩
  obtain ⟨hg22,hg23,hg33⟩ := hsym (hJ_S 1) (hJ_S 2) (hJ_S 3)
  obtain ⟨hb12,hb13⟩ := hvec (hJ_S 4) (hJ_S 5)
  obtain ⟨hk22,hk23,hk33⟩ := hsym (hJ_S 6) (hJ_S 7) (hJ_S 8)
  obtain ⟨hb22,hb23⟩ := hvec (hJ_S 10) (hJ_S 11)
  obtain ⟨hh22,hh23,hh33⟩ := hsym (hJ_S 12) (hJ_S 13) (hJ_S 14)
  obtain ⟨hb32,hb33⟩ := hvec (hJ_S 16) (hJ_S 17)
  fin_cases i
  · exact (hJ_S 0).comp hS_cd hS_maps
  · exact hg22
  · exact hg23
  · exact hg33
  · exact hb12
  · exact hb13
  · exact hk22
  · exact hk23
  · exact hk33
  · exact (hJ_S 9).comp hS_cd hS_maps
  · exact hb22
  · exact hb23
  · exact hh22
  · exact hh23
  · exact hh33
  · exact (hJ_S 15).comp hS_cd hS_maps
  · exact hb32
  · exact hb33
  · exact (hJ_S 18).comp hS_cd hS_maps

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {P : Patch} {s : ℕ}

theorem jetComponent_rep {l u a δ : ℝ} (hδ : 0<δ)
    (hl : l<a-2*δ) (hu : a+2*δ<u) (hP₁ : a-δ≤P.lo) (hP₂ : P.hi≤a+δ)
    {J : Bool→DoubleNullJetData4}
    (hJ : ∀ c r,JetDataContDiffOn4 r l u (J c))
    (hcompat : ∀ c,JetDataEqOn4 (annulusCylH4 l u (1/4)) (J c) (stereoPullbackJetData4 (J (!c))))
    (hfix : ∀ c,JetDataProjInvOn4 (cylH4 l u) (J c)) (i : Fin 19) :
    Rep (X:=X) P s (fun _=>jetComponent (J P.chart) i) := by
  have hcd (c : Bool) (j : Fin 19) : ContDiffOn ℝ ∞ (jetComponent (J c) j) (cylH4 l u) := by
    rw [contDiffOn_infty]
    exact fun r=>jetComponent_cd (hJ c r) j
  apply Rep.of_twoLocalCharts (X:=X) (P:=P) (s:=s) hδ hl hu hP₁ hP₂ (hcd P.chart i)
    (stereoChartComponent_smooth (hcd (!P.chart)) i)
  · exact fun z hz=>jetComponent_eq (hcompat P.chart) hz i
  · intro z hz
    have h := hfix P.chart z hz
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2.1
    · exact h.2.2.2.2.1
    · exact h.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end TruthMines.SubextremalKerrHorizonGluing.Collar

