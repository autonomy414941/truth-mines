module

public import TruthMines.Results.SubextremalKerrHorizonGluing.BLNativeGeometry
public import TruthMines.Results.SubextremalKerrHorizonGluing.NormalJetTrace

/-!
# The missing normal trace component under stereographic pullback

The two free second transverse angular components are precisely the
prescribed cut data. The third is forced by the normal vacuum Ricci
equation. Matrix trace and square-trace invariance under congruence
give the full tensor covariance needed when representing the incoming
sphere's transverse fields.
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics

open TruthMines.BlackHoleUniqueness

def symCong22 (a b l m n : ℝ) := a^2*l+2*a*b*m+b^2*n
def symCong23 (a b c l m n : ℝ) := a*b*l+(a*c+b^2)*m+b*c*n
def symCong33 (b c l m n : ℝ) := b^2*l+2*b*c*m+c^2*n

lemma symCong_det (a b c l m n : ℝ) :
    symCong22 a b l m n*symCong33 b c l m n-(symCong23 a b c l m n)^2=
      (a*c-b^2)^2*(l*n-m^2) := by unfold symCong22 symCong23 symCong33; ring

lemma symCong_trace (a b c l m n x y w : ℝ) (hJ : a*c-b^2≠0) (hd : l*n-m^2≠0) :
    tracePair (symCong22 a b l m n) (symCong23 a b c l m n) (symCong33 b c l m n)
      (symCong22 a b x y w) (symCong23 a b c x y w) (symCong33 b c x y w)=tracePair l m n x y w := by
  unfold tracePair
  rw [symCong_det]
  field_simp [hJ,hd]
  unfold symCong22 symCong23 symCong33
  ring

lemma squarePair_trace_det (l m n x y w : ℝ) (hd : l*n-m^2≠0) :
    squarePair l m n x y w=(tracePair l m n x y w)^2-2*(x*w-y^2)/(l*n-m^2) := by
  unfold squarePair tracePair
  field_simp [hd]
  ring

lemma symCong_square (a b c l m n x y w : ℝ) (hJ : a*c-b^2≠0) (hd : l*n-m^2≠0) :
    squarePair (symCong22 a b l m n) (symCong23 a b c l m n) (symCong33 b c l m n)
      (symCong22 a b x y w) (symCong23 a b c x y w) (symCong33 b c x y w)=squarePair l m n x y w := by
  rw [squarePair_trace_det _ _ _ _ _ _ (by rw [symCong_det]; exact mul_ne_zero (pow_ne_zero _ hJ) hd),
    squarePair_trace_det _ _ _ _ _ _ hd,symCong_trace _ _ _ _ _ _ _ _ _ hJ hd,symCong_det,symCong_det]
  field_simp [hJ,hd]

lemma stereoJac_det_ne {z : Vec4} (hz : (z 2)^2+(z 3)^2≠0) :
    stereoJac22 z*stereoJac33 z-(stereoJac23 z)^2≠0 := by
  have he : stereoJac22 z*stereoJac33 z-(stereoJac23 z)^2= -((z 2)^2+(z 3)^2)⁻¹^2 := by
    unfold stereoJac22 stereoJac23 stereoJac33
    field_simp [hz]
    ring
  rw [he]
  exact neg_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero hz))

lemma stereo_tracePair (J : DoubleNullJetData4) {z : Vec4} (hz : (z 2)^2+(z 3)^2≠0)
    (hd : J.g22 (stereoTransition4 z)*J.g33 (stereoTransition4 z)-(J.g23 (stereoTransition4 z))^2≠0)
    (l m n : Vec4 → ℝ) :
    tracePair (stereoPullSym22 J.g22 J.g23 J.g33 z)
      (stereoPullSym23 J.g22 J.g23 J.g33 z) (stereoPullSym33 J.g22 J.g23 J.g33 z)
      (stereoPullSym22 l m n z) (stereoPullSym23 l m n z) (stereoPullSym33 l m n z)=
      tracePair (J.g22 (stereoTransition4 z)) (J.g23 (stereoTransition4 z))
        (J.g33 (stereoTransition4 z)) (l (stereoTransition4 z)) (m (stereoTransition4 z)) (n (stereoTransition4 z)) :=
  symCong_trace _ _ _ _ _ _ _ _ _ (stereoJac_det_ne hz) hd

lemma stereo_squarePair (J : DoubleNullJetData4) {z : Vec4} (hz : (z 2)^2+(z 3)^2≠0)
    (hd : J.g22 (stereoTransition4 z)*J.g33 (stereoTransition4 z)-(J.g23 (stereoTransition4 z))^2≠0)
    (l m n : Vec4 → ℝ) :
    squarePair (stereoPullSym22 J.g22 J.g23 J.g33 z)
      (stereoPullSym23 J.g22 J.g23 J.g33 z) (stereoPullSym33 J.g22 J.g23 J.g33 z)
      (stereoPullSym22 l m n z) (stereoPullSym23 l m n z) (stereoPullSym33 l m n z)=
      squarePair (J.g22 (stereoTransition4 z)) (J.g23 (stereoTransition4 z))
        (J.g33 (stereoTransition4 z)) (l (stereoTransition4 z)) (m (stereoTransition4 z)) (n (stereoTransition4 z)) :=
  symCong_square _ _ _ _ _ _ _ _ _ (stereoJac_det_ne hz) hd

theorem nativeZeroJet_stereo_h33 {a l u κ : ℝ}
    {U : Bool → Set Vec4} {g : Bool → Sym2Field4} {Φ : Bool → Vec4 → Vec4}
    (hS : ∀ c,OutgoingNullSliceData4 l u a κ (U c) (g c) (Φ c))
    {z : Vec4} (hz : z∈annulusCylH4 l u (1/4)) (h0 : z 0=0)
    (letJ : let A:=nativeZeroJet (hS true); let B:=stereoPullbackJetData4 (nativeZeroJet (hS false));
      A.g22 z=B.g22 z ∧ A.g23 z=B.g23 z ∧ A.g33 z=B.g33 z ∧
      A.k22 z=B.k22 z ∧ A.k23 z=B.k23 z ∧ A.k33 z=B.k33 z ∧
      A.w1 z=B.w1 z ∧ A.h22 z=B.h22 z ∧ A.h23 z=B.h23 z) :
    (nativeZeroJet (hS true)).h33 z=(stereoPullbackJetData4 (nativeZeroJet (hS false))).h33 z := by
  let A:=nativeZeroJet (hS true)
  let J:=nativeZeroJet (hS false)
  let B:=stereoPullbackJetData4 J
  let w:=stereoTransition4 z
  have hw : w∈cylH4 l u := (stereoTransition4_mem_cylH4_of_annulus hz).1
  have hw0 : w 0=0 := by simp [w,stereoTransition4,h0]
  have hn : (z 2)^2+(z 3)^2≠0 := by linarith [hz.2]
  have hdJ := (nativeZeroJet_det_pos (hS false) hw).ne'
  have hdA := (nativeZeroJet_det_pos (hS true) hz.1).ne'
  have hpA := nativeZeroJet_xx_pos (hS true) hz.1
  have hN := normalJetTrace (nativeZeroJet_cd (hS true) 2) (fun z _=>nativeZeroJet_lapse_pos (hS true) z)
    (fun _ hz=>nativeZeroJet_xx_pos (hS true) hz) (fun _ hz=>nativeZeroJet_det_pos (hS true) hz) hz.1 h0
  have hS' := normalJetTrace (nativeZeroJet_cd (hS false) 2) (fun z _=>nativeZeroJet_lapse_pos (hS false) z)
    (fun _ hz=>nativeZeroJet_xx_pos (hS false) hz) (fun _ hz=>nativeZeroJet_det_pos (hS false) hz) hw hw0
  have hR := doubleNullCubicCollarJet4_ricci_zero_on_H (hS true) (w1_init:=fun _=>0) (w2_init:=fun _=>0)
    contDiffOn_const contDiffOn_const hz.1 h0 0 0
  have hR' := doubleNullCubicCollarJet4_ricci_zero_on_H (hS false) (w1_init:=fun _=>0) (w2_init:=fun _=>0)
    contDiffOn_const contDiffOn_const hw hw0 0 0
  change ricci4 (jetDoubleNullMetric4 A) z 0 0=0 at hR
  change ricci4 (jetDoubleNullMetric4 J) w 0 0=0 at hR'
  rw [hR] at hN
  rw [hR'] at hS'
  have hH : tracePair (B.g22 z) (B.g23 z) (B.g33 z) (B.h22 z) (B.h23 z) (B.h33 z)=
      tracePair (J.g22 w) (J.g23 w) (J.g33 w) (J.h22 w) (J.h23 w) (J.h33 w) :=
    stereo_tracePair J hn hdJ J.h22 J.h23 J.h33
  have hK : tracePair (B.g22 z) (B.g23 z) (B.g33 z) (B.k22 z) (B.k23 z) (B.k33 z)=
      tracePair (J.g22 w) (J.g23 w) (J.g33 w) (J.k22 w) (J.k23 w) (J.k33 w) :=
    stereo_tracePair J hn hdJ J.k22 J.k23 J.k33
  have hQ : squarePair (B.g22 z) (B.g23 z) (B.g33 z) (B.k22 z) (B.k23 z) (B.k33 z)=
      squarePair (J.g22 w) (J.g23 w) (J.g33 w) (J.k22 w) (J.k23 w) (J.k33 w) :=
    stereo_squarePair J hn hdJ J.k22 J.k23 J.k33
  change 0=-(1/2)*tracePair (A.g22 z) (A.g23 z) (A.g33 z) (A.h22 z) (A.h23 z) (A.h33 z)+
    A.w1 z*tracePair (A.g22 z) (A.g23 z) (A.g33 z) (A.k22 z) (A.k23 z) (A.k33 z)+
    (1/4)*squarePair (A.g22 z) (A.g23 z) (A.g33 z) (A.k22 z) (A.k23 z) (A.k33 z) at hN
  change 0=-(1/2)*tracePair (J.g22 w) (J.g23 w) (J.g33 w) (J.h22 w) (J.h23 w) (J.h33 w)+
    B.w1 z*tracePair (J.g22 w) (J.g23 w) (J.g33 w) (J.k22 w) (J.k23 w) (J.k33 w)+
    (1/4)*squarePair (J.g22 w) (J.g23 w) (J.g33 w) (J.k22 w) (J.k23 w) (J.k33 w) at hS'
  rw [← hH,← hK,← hQ] at hS'
  obtain ⟨e1,e2,e3,e4,e5,e6,e7,e8,e9⟩ := letJ
  rw [← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9] at hS'
  have he : tracePair (A.g22 z) (A.g23 z) (A.g33 z) (A.h22 z) (A.h23 z) (A.h33 z)=
      tracePair (A.g22 z) (A.g23 z) (A.g33 z) (A.h22 z) (A.h23 z) (B.h33 z) := by linarith only [hN,hS']
  unfold tracePair at he
  change A.g22 z*A.g33 z-(A.g23 z)^2≠0 at hdA
  have hdA' : A.g33 z*A.g22 z-(A.g23 z)^2≠0 := by simpa only [mul_comm (A.g33 z)] using hdA
  field_simp [hdA,hdA'] at he
  change 0<A.g22 z at hpA
  change A.h33 z=B.h33 z
  exact mul_left_cancel₀ hpA.ne' (by linarith only [he])

end TruthMines.SubextremalKerrHorizonGluing.Optics

