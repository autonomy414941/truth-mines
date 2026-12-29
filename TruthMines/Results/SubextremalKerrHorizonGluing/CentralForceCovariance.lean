module

public import TruthMines.Results.SubextremalKerrHorizonGluing.CentralWindowMoments

/-!
# Stereographic covariance of the actual central torsion force

The native two-chart angular shape and scalar lapse have exactly
the metric pullback relation. Ricci covariance therefore gives
the true covector transformation of the torsion forcing.
-/

@[expose] public section
noncomputable section

open Filter Set Topology MeasureTheory Matrix Finset
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics

open Superposition Collar Rotation Correction Pulse TruthMines.BlackHoleUniqueness

namespace Base

lemma Chart.mono {A : Base} {U V : Set Vec4} (hA : A.Chart U) (hV : IsOpen V) (h : V⊆U) :
    A.Chart V :=
  ⟨hV,hA.cd.mono h,hA.cl.mono h,hA.cm.mono h,hA.cn.mono h,
    fun z hz=>hA.pos z (h hz),fun z hz=>hA.area z (h hz),fun z hz=>hA.fix z (h hz)⟩

lemma Chart.det_ne {A : Base} {U : Set Vec4} (hA : A.Chart U)
    {z : Vec4} (hz : z∈U) (hl : 0<A.l z) :
    (A.metric z).det≠0 :=
  (isLorentzianMatrix4_doubleNullMetric4 (β2:=fun _=>0) (β3:=fun _=>0)
    (hA.pos z hz).ne' hl (hA.area z hz)).det_neg.ne

end Base

namespace Polarization

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {s n : ℕ}

namespace WindowPack

variable (pack : WindowPack X s n)

lemma lapse_stereo (a : X→ℝ) (C : Bool→Data X) (c : Bool) (x : X) {z : Vec4}
    (hp : normSq2 (angle z)≠0)
    (hC : ∀ p,normSq2 p≠0→C (!c) x (stereoTransition2 p)=C c x p) :
    pack.lapse a C (!c) x (stereoTransition4 z)=pack.lapse a C c x z := by
  unfold lapse
  rw [angle_stereo,hC _ hp]
  congr 2
  unfold rayIntegral
  simp only [stereoTransition4,mkVec4_one,mkVec4_two,mkVec4_three]
  apply intervalIntegral.integral_congr
  intro t _
  have he := pack.expense_stereo c x (z:=mkVec4 0 t (z 2) (z 3)) (by simpa [angle] using hp)
  simpa [stereoTransition4] using he

lemma metricField_stereo (c : Bool) (x : X) {z : Vec4} (hp : normSq2 (angle z)≠0) :
    pack.metricField c x z=pullAngular (angle z) (pack.metricField (!c) x (stereoTransition4 z)) := by
  unfold metricField
  rw [pack.shape_stereo c x hp,pullAngular_smul]
  simp [density,stereoTransition4]

lemma base_metric_stereo (a : X→ℝ) (C : Bool→Data X) (c : Bool) (x : X) {z : Vec4}
    (hp : normSq2 (angle z)≠0)
    (hC : ∀ p,normSq2 p≠0→C (!c) x (stereoTransition2 p)=C c x p) :
    (pack.centralBase a C c x).metric z=
      pullbackSym2_4 stereoTransition4 (pack.centralBase a C (!c) x).metric z := by
  let A := pack.centralBase a C c x
  let B := pack.centralBase a C (!c) x
  have hq : A.q z=B.q (stereoTransition4 z) := by
    change -2*(pack.lapse a C c x z)^2= -2*(pack.lapse a C (!c) x (stereoTransition4 z))^2
    rw [pack.lapse_stereo a C c x hp hC]
  have hM := pack.metricField_stereo c x hp
  have h₀ : A.l z=(pullAngular (angle z) (pack.metricField (!c) x (stereoTransition4 z))) 0 := congrFun hM 0
  have h₁ : A.m z=(pullAngular (angle z) (pack.metricField (!c) x (stereoTransition4 z))) 1 := congrFun hM 1
  have h₂ : A.n z=(pullAngular (angle z) (pack.metricField (!c) x (stereoTransition4 z))) 2 := congrFun hM 2
  have hj := jacobianMat4_stereoTransition4 (z:=z) (by simpa [normSq2,angle] using hp)
  change A.metric z=pullbackSym2_4 stereoTransition4 B.metric z
  rw [Base.metric_eq A,pullbackSym2_4,Base.metric_eq B,hj,hq,h₀,h₁,h₂]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_four,pullAngular,angle,normSq2,
      stereoJac2D11,stereoJac2D12,B,centralBase] <;> ring

theorem force_stereo {a : X→ℝ} {C : Bool→Data X} {lo hi : ℝ} (c : Bool) (x : X)
    (ha : (pack.centralBase a C c x).Chart (cylH4 lo hi))
    (hb : (pack.centralBase a C (!c) x).Chart (cylH4 lo hi))
    (hta : ∀ z∈cylH4 lo hi,(pack.centralBase a C c x).tr 1 z=1)
    (htb : ∀ z∈cylH4 lo hi,(pack.centralBase a C (!c) x).tr 1 z=1)
    (hC : ∀ p,normSq2 p≠0→C (!c) x (stereoTransition2 p)=C c x p)
    {z : Vec4} (hz : z∈annulusCylH4 lo hi (1/4)) :
    let p := angle z
    let w := stereoTransition4 z
    pack.instantForce a C c x 2 z=
      stereoJac2D11 p*pack.instantForce a C (!c) x 2 w+
        stereoJac2D12 p*pack.instantForce a C (!c) x 3 w ∧
    pack.instantForce a C c x 3 z=
      stereoJac2D12 p*pack.instantForce a C (!c) x 2 w-
        stereoJac2D11 p*pack.instantForce a C (!c) x 3 w := by
  dsimp only
  let V := annulusCylH4 lo hi (1/4)
  let A := pack.centralBase a C c x
  let B := pack.centralBase a C (!c) x
  have hρ (w : Vec4) (hw : w∈V) : (w 2)^2+(w 3)^2≠0 := ne_of_gt (by linarith [hw.2])
  have hρ' (w : Vec4) (hw : w∈V) : normSq2 (angle w)≠0 := by simpa [normSq2,angle] using hρ w hw
  have hA := ha.mono (isOpen_annulusCylH4 _ _ _) (fun _ hw=>hw.1 : V⊆cylH4 lo hi)
  have hmaps : MapsTo stereoTransition4 V (cylH4 lo hi) := fun _ hw=>(stereoTransition4_mem_cylH4_of_annulus hw).1
  have hcd : ContDiffOn ℝ 3 stereoTransition4 V := contDiffOn_stereoTransition4.mono hρ
  have hΩ : EqOn A.Ω (fun w=>B.Ω (stereoTransition4 w)) V := fun w hw=>
    (pack.lapse_stereo a C c x (hρ' w hw) hC).symm
  have hM : EqOn A.metric (pullbackSym2_4 stereoTransition4 B.metric) V := fun w hw=>
    pack.base_metric_stereo a C c x (hρ' w hw) hC
  have hcol (w : Vec4) (hw : w∈V) (j : Fin 4) :
      jacobianMat4 stereoTransition4 w j 1=if j=1 then 1 else 0 := by
    rw [jacobianMat4_stereoTransition4 (hρ w hw)]
    fin_cases j <;> simp
  have ht : A.tr 1 z=B.tr 1 (stereoTransition4 z) := (hta z hz.1).trans (htb _ (hmaps hz)).symm
  have hJ : IsUnit (jacobianMat4 stereoTransition4 z).det := by
    rw [det_jacobianMat4_stereoTransition4 (hρ z hz),isUnit_iff_ne_zero]
    exact div_ne_zero (by norm_num) (pow_ne_zero _ (hρ z hz))
  have hG : IsUnit (B.metric (stereoTransition4 z)).det :=
    isUnit_iff_ne_zero.mpr (hb.det_ne (hmaps hz) (pack.metricField_pos (!c) x _))
  have hd : density z=density (stereoTransition4 z) := by simp [density,stereoTransition4]
  have hx := hA.force_pullback hb hmaps hcd hΩ hM hcol ht hJ hG hz hd 2
  have hy := hA.force_pullback hb hmaps hcd hΩ hM hcol ht hJ hG hz hd 3
  rw [jacobianMat4_stereoTransition4 (hρ z hz),Fin.sum_univ_four] at hx hy
  unfold instantForce
  simp [stereoJac2D11,stereoJac2D12,angle,normSq2] at hx hy ⊢
  constructor
  · rw [hx]
    ring
  · rw [hy]
    ring

end WindowPack
end Polarization
end TruthMines.SubextremalKerrHorizonGluing.Optics
