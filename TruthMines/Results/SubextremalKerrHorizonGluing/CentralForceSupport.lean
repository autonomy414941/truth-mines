module

public import TruthMines.Results.SubextremalKerrHorizonGluing.CentralForceCovariance

/-!
# Regularity and support of the actual torsion forcing

The force is continuous on the regular null chart and vanishes
where the metric and lapse rate have the round quiet germ.
In particular it vanishes off the separated time windows and
in a window whose opposite chart is outside its angular support.
-/

@[expose] public section
noncomputable section

open Filter Set Topology MeasureTheory Matrix
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics

open Superposition Collar Rotation Correction Pulse TruthMines.BlackHoleUniqueness

namespace Base

lemma Chart.logD_C1 {A : Base} {U : Set Vec4} (h : A.Chart U) (i : Fin 4) :
    ContDiffOn ℝ 1 (A.logD i) U := by
  have hd : ContDiffOn ℝ (((1:ℕ):ℕ∞):WithTop ℕ∞) (pderiv4 i A.q) U :=
    contDiffOn_pderiv4_of_open 1 i h.op h.cq
  unfold logD
  exact hd.div (contDiffOn_const.mul (h.cq.of_le (by norm_num))) (fun z hz=>mul_ne_zero (by norm_num) (h.nz hz))

lemma Chart.force_continuous {A : Base} {U : Set Vec4} (h : A.Chart U)
    (h₁ : ∀ z∈U,A.tr 1 z=1) (hl : ∀ z∈U,0<A.l z)
    (i : Fin 4) {r : Vec4→ℝ} (hr : ContinuousOn r U) :
    ContinuousOn (intrinsicForce A r i) U := by
  have hg : ∀ a b : Fin 4,ContDiffOn ℝ 2 (fun z=>A.metric z a b) U :=
    contDiffOn_doubleNullMetric4 h.cd contDiffOn_const contDiffOn_const h.cl h.cm h.cn
  have hR : ContinuousOn (fun z=>ricci4 A.metric z 1 i) U :=
    (contDiffOn_ricci4_nat 0 h.op hg (fun z hz=>h.det_ne hz (hl z hz)) 1 i).continuousOn
  have hD : ContinuousOn (pderiv4 i (A.logD 1)) U :=
    (contDiffOn_pderiv4_of_open 0 i h.op (h.logD_C1 1)).continuousOn
  apply (hr.mul ((hD.add (h.logD_C1 i).continuousOn).sub hR)).congr
  intro z hz
  simp [intrinsicForce,h₁ z hz]

end Base

namespace Polarization

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {s n : ℕ}

namespace WindowPack

variable (pack : WindowPack X s n)

theorem round_force {a : X→ℝ} {C : Bool→Data X} (c : Bool) (x : X)
    {U : Set Vec4} {z : Vec4}
    (hB : (pack.centralBase a C c x).Chart U)
    (hlog : ∀ w∈U,(pack.centralBase a C c x).logD 1 w=pack.expense c x w)
    (hz : z∈U)
    (hS : pack.shape c x=ᶠ[𝓝 z] (fun w=>roundMetric (angle w)))
    (hE : pack.expense c x=ᶠ[𝓝 z] (fun _=>1/4)) :
    pack.instantForce a C c x 2 z=0 ∧ pack.instantForce a C c x 3 z=0 := by
  let B := pack.centralBase a C c x
  let A := plus.window B.Ω (fun _=>0)
  have hΩ : B.Ω=A.Ω := rfl
  have he (j : Fin 3) : (fun w=>pack.metricField c x w j)=ᶠ[𝓝 z]
      (fun w=>![A.l w,A.m w,A.n w] j) := by
    filter_upwards [hS] with w hw
    unfold metricField
    rw [hw]
    fin_cases j <;> simp [A,Polarization.window,Polarization.shear,windowArea,roundWeight4,angle,
      roundMetric,Pi.smul_apply,smul_eq_mul]
  have hg := Base.gradient_germ hΩ (he 0) (he 1) (he 2) density
  have h := hB.gradient_eq_force hz density
  have hh : A.logD 1=ᶠ[𝓝 z] Polarization.expense (fun _=>0) := by
    change B.logD 1=ᶠ[𝓝 z] _
    filter_upwards [hB.op.mem_nhds hz,hE] with w hw he
    rw [hlog w hw,he]
    simp [Polarization.expense,pderiv4_const]
  have hρ : ContDiffAt ℝ 2 (fun _ : Vec4=>(0:ℝ)) z := contDiffAt_const
  have hx := plus.gradient_x hρ hh
  have hy := plus.gradient_y hρ hh
  have hX : impulse (fun _=>0) 2 plus.x plus.y z=0 := by simp [impulse,work,lateral,pderiv4_const]
  have hY : impulse (fun _=>0) 3 plus.y (-plus.x) z=0 := by simp [impulse,work,lateral,pderiv4_const]
  exact ⟨h.1.symm.trans (hg.1.trans (hx.trans hX)),h.2.symm.trans (hg.2.trans (hy.trans hY))⟩

theorem off_force {a : X→ℝ} {C : Bool→Data X} (c : Bool) (x : X)
    {U : Set Vec4} {z : Vec4}
    (hB : (pack.centralBase a C c x).Chart U)
    (hlog : ∀ w∈U,(pack.centralBase a C c x).logD 1 w=pack.expense c x w)
    (hz : z∈U) (ht : ∀ i,1/16 < |z 1-(pack.W i).center|) :
    pack.instantForce a C c x 2 z=0 ∧ pack.instantForce a C c x 3 z=0 := by
  have hh (i : Fin n) : ∀ᶠ w in 𝓝 z,1/16 < |w 1-(pack.W i).center| := by
    have hc : Continuous (fun w : Vec4=>|w 1-(pack.W i).center|) :=
      (((coordCLM4 1).continuous).sub continuous_const).abs
    exact (isOpen_lt continuous_const hc).mem_nhds (ht i)
  apply pack.round_force c x hB hlog hz
  · filter_upwards [eventually_all.mpr hh] with w hw
    exact pack.shape_round c x hw
  · filter_upwards [eventually_all.mpr hh] with w hw
    exact pack.expense_round c x hw

theorem quiet_other_force {a : X→ℝ} {C : Bool→Data X} (x : X) (i : Fin n)
    {U : Set Vec4} {z : Vec4}
    (hB : (pack.centralBase a C (!(pack.W i).source) x).Chart U)
    (hlog : ∀ w∈U,(pack.centralBase a C (!(pack.W i).source) x).logD 1 w=
      pack.expense (!(pack.W i).source) x w)
    (hz : z∈U) (ht : |z 1-(pack.W i).center|≤1/4) (hp : normSq2 (angle z)<1/4) :
    pack.instantForce a C (!(pack.W i).source) x 2 z=0 ∧
      pack.instantForce a C (!(pack.W i).source) x 3 z=0 := by
  let W := pack.W i
  let c := !W.source
  obtain ⟨hs,he⟩ := pack.wide_window c x i ht
  have hc : Continuous (fun w : Vec4=>normSq2 (angle w)) :=
    Disk.norm_smooth.continuous.comp ((coordCLM4 2).continuous.prodMk (coordCLM4 3).continuous)
  have hq : ∀ᶠ w in 𝓝 z,normSq2 (angle w)<1/4 := (isOpen_lt hc continuous_const).mem_nhds hp
  apply pack.round_force c x hB hlog hz
  · filter_upwards [hs,hq] with w hw hq'
    rw [hw,SphereWindow.shape,W.rho_other_zero x hq',windowShape_zero]
  · filter_upwards [he,hq] with w hw hq'
    rw [hw,Polarization.expense,W.rho_time_global,W.rhoV_other_zero x hq']
    norm_num

end WindowPack
end Polarization
end TruthMines.SubextremalKerrHorizonGluing.Optics
