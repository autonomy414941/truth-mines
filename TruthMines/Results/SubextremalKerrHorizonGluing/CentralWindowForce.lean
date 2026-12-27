module

public import TruthMines.Results.SubextremalKerrHorizonGluing.CentralTorsionChart
public import TruthMines.Results.SubextremalKerrHorizonGluing.GlobalScalarRegularity

/-!
# The exact torsion force in a separated central window

The intrinsic force of the actual central chart agrees with the
polarized model on a neighborhood of each point of a source
window. In particular the integrated moment formulas compute the
force of the actual metric, not a separately prescribed ansatz.
-/

@[expose] public section
noncomputable section

open Filter Set Topology MeasureTheory
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics

open Superposition Collar Rotation Correction Pulse TruthMines.BlackHoleUniqueness

namespace Base

theorem angular_germ {A B : Base} {z : Vec4} (hl : A.l=ᶠ[𝓝 z] B.l)
    (hm : A.m=ᶠ[𝓝 z] B.m) (hn : A.n=ᶠ[𝓝 z] B.n) (i : Fin 4) :
    A.xx i=ᶠ[𝓝 z] B.xx i ∧ A.xy i=ᶠ[𝓝 z] B.xy i ∧
      A.yx i=ᶠ[𝓝 z] B.yx i ∧ A.yy i=ᶠ[𝓝 z] B.yy i ∧ A.tr i=ᶠ[𝓝 z] B.tr i := by
  have he : ∀ᶠ w in 𝓝 z,A.xx i w=B.xx i w ∧ A.xy i w=B.xy i w ∧
      A.yx i w=B.yx i w ∧ A.yy i w=B.yy i w := by
    filter_upwards [hl.eventually_nhds,hm.eventually_nhds,hn.eventually_nhds] with w h₀ h₁ h₂
    simp only [xx,xy,yx,yy,x,y,Base.w,det,pderiv4_eq_of_eventuallyEq h₀,pderiv4_eq_of_eventuallyEq h₁,
      pderiv4_eq_of_eventuallyEq h₂,h₀.self_of_nhds,h₁.self_of_nhds,h₂.self_of_nhds,true_and,and_self]
  exact ⟨he.mono fun _ h=>h.1,he.mono fun _ h=>h.2.1,he.mono fun _ h=>h.2.2.1,
    he.mono fun _ h=>h.2.2.2,he.mono fun _ h=>by simp [tr,h.1,h.2.2.2]⟩

theorem gradient_germ {A B : Base} {z : Vec4} (hΩ : A.Ω=B.Ω) (hl : A.l=ᶠ[𝓝 z] B.l)
    (hm : A.m=ᶠ[𝓝 z] B.m) (hn : A.n=ᶠ[𝓝 z] B.n) (r : Vec4→ℝ) :
    A.gradient r 2 (A.xx 1) (A.yx 1) z=B.gradient r 2 (B.xx 1) (B.yx 1) z ∧
    A.gradient r 3 (A.xy 1) (A.yy 1) z=B.gradient r 3 (B.xy 1) (B.yy 1) z := by
  obtain ⟨x₁,y₁,w₁,v₁,t₁⟩ := angular_germ hl hm hn 1
  obtain ⟨x₂,y₂,w₂,v₂,t₂⟩ := angular_germ hl hm hn 2
  obtain ⟨x₃,y₃,w₃,v₃,t₃⟩ := angular_germ hl hm hn 3
  have hq : A.q=B.q := by
    funext w; unfold q; rw [hΩ]
  have hd : A.logD 1=B.logD 1 := by unfold logD; rw [hq]
  simp only [gradient,div,contract,hd,pderiv4_eq_of_eventuallyEq t₁,
    pderiv4_eq_of_eventuallyEq x₁,pderiv4_eq_of_eventuallyEq y₁,pderiv4_eq_of_eventuallyEq w₁,
    pderiv4_eq_of_eventuallyEq v₁,x₁.eq_of_nhds,y₁.eq_of_nhds,w₁.eq_of_nhds,v₁.eq_of_nhds,
    x₂.eq_of_nhds,y₂.eq_of_nhds,w₂.eq_of_nhds,v₂.eq_of_nhds,t₂.eq_of_nhds,
    x₃.eq_of_nhds,y₃.eq_of_nhds,w₃.eq_of_nhds,v₃.eq_of_nhds,t₃.eq_of_nhds,true_and]

end Base

namespace Polarization

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {s n : ℕ}

namespace SphereWindow

variable (W : SphereWindow X s)

lemma amplitude_C2 (c : Bool) (x : X) : ContDiff ℝ 2 (W.amplitude c x) :=
  Disk.eval_globally_regular (k:=2) (by omega) (W.A x) c

lemma quadrature_C2 (c : Bool) (x : X) : ContDiff ℝ 2 (W.quadrature c x) :=
  Disk.eval_globally_regular (k:=2) (by omega) (W.B x) c

lemma rho_mixed (c : Bool) (x : X) :
    W.rho c x=mixedPulse W.f W.g (W.amplitude c x) (W.quadrature c x) W.center := rfl

lemma rhoV_mixed (c : Bool) (x : X) :
    W.rhoV c x=mixedPulse W.f.diff W.g.diff (W.amplitude c x) (W.quadrature c x) W.center := rfl

lemma rho_time_global (c : Bool) (x : X) (z : Vec4) :
    pderiv4 1 (W.rho c x) z=W.rhoV c x z := by
  rw [W.rho_mixed,W.rhoV_mixed,mixedPulse_time _ _ (W.amplitude_C2 c x) (W.quadrature_C2 c x)]

end SphereWindow

namespace WindowPack

variable (pack : WindowPack X s n)

lemma neighbors_off_wide {i j : Fin n} (hij : i≠j) {z : Vec4}
    (hz : |z 1-(pack.W i).center|<3/8) : 1/16 < |z 1-(pack.W j).center| := by
  have h := pack.separated i j hij
  have he : |(pack.W i).center-(pack.W j).center|≤
      |z 1-(pack.W i).center|+|z 1-(pack.W j).center| := by
    simpa only [abs_sub_comm (pack.W i).center (z 1)] using
      abs_sub_le ((pack.W i).center) (z 1) ((pack.W j).center)
  linarith

lemma wide_window (c : Bool) (x : X) (i : Fin n) {z : Vec4}
    (hz : |z 1-(pack.W i).center|≤1/4) :
    (pack.shape c x=ᶠ[𝓝 z] (pack.W i).shape c x) ∧
    (pack.expense c x=ᶠ[𝓝 z] Polarization.expense ((pack.W i).rho c x)) := by
  have hc : Continuous (fun w : Vec4=>|w 1-(pack.W i).center|) :=
    (((coordCLM4 1).continuous).sub continuous_const).abs
  have he : ∀ᶠ w in 𝓝 z,|w 1-(pack.W i).center|<3/8 :=
    (isOpen_lt hc continuous_const).mem_nhds (show |z 1-(pack.W i).center|<(3/8:ℝ) from
      lt_of_le_of_lt hz (by norm_num))
  constructor
  · filter_upwards [he] with w hw
    unfold shape
    rw [Finset.sum_eq_single i]
    · abel
    · intro j _ hji
      rw [(pack.W j).shape_off c x (pack.neighbors_off_wide hji.symm hw),sub_self]
    · simp
  · filter_upwards [he] with w hw
    change 1/4+∑ j : Fin n,((pack.W j).rhoV c x w)^2/4=_
    rw [Finset.sum_eq_single i]
    · unfold Polarization.expense
      rw [(pack.W i).rho_time_global]
      ring
    · intro j _ hji
      rw [(pack.W j).rhoV_off c x (pack.neighbors_off_wide hji.symm hw)]
      norm_num
    · simp

theorem source_window {a : X→ℝ} {C : Bool→Data X} (x : X) (i : Fin n)
    {U : Set Vec4} {z : Vec4}
    (hB : (pack.centralBase a C (pack.W i).source x).Chart U)
    (hlog : ∀ w∈U,(pack.centralBase a C (pack.W i).source x).logD 1 w=
      pack.expense (pack.W i).source x w)
    (hz : z∈U) (ht : |z 1-(pack.W i).center|≤1/4) :
    let b := (pack.W i).source
    let B := pack.centralBase a C b x
    let W := pack.W i
    let A := W.pol.window B.Ω (W.rho b x)
    (A.logD 1=ᶠ[𝓝 z] Polarization.expense (W.rho b x)) ∧
    Base.intrinsicForce B density 2 z=A.gradient density 2 (A.xx 1) (A.yx 1) z ∧
    Base.intrinsicForce B density 3 z=A.gradient density 3 (A.xy 1) (A.yy 1) z := by
  dsimp only
  let W := pack.W i
  let B := pack.centralBase a C W.source x
  let A := W.pol.window B.Ω (W.rho W.source x)
  obtain ⟨hshape,hexp⟩ := pack.wide_window W.source x i ht
  have hΩ : B.Ω=A.Ω := rfl
  have he (j : Fin 3) : (fun w=>pack.metricField W.source x w j)=ᶠ[𝓝 z]
      (fun w=>![A.l w,A.m w,A.n w] j) := by
    filter_upwards [hshape] with w hw
    unfold metricField
    rw [hw]
    change (density w • W.shape W.source x w) j=_
    rw [SphereWindow.shape,windowShape_native]
    fin_cases j <;> simp [A,Polarization.window,Polarization.shear,windowArea,roundWeight4,angle,
      Pi.smul_apply,smul_eq_mul] <;> ring
  have hg := Base.gradient_germ hΩ (he 0) (he 1) (he 2) density
  have h := hB.gradient_eq_force hz density
  refine ⟨?_,h.1.symm.trans hg.1,h.2.symm.trans hg.2⟩
  change B.logD 1=ᶠ[𝓝 z] _
  filter_upwards [hB.op.mem_nhds hz,hexp] with w hw hx
  exact (hlog w hw).trans hx

end WindowPack

end Polarization
end TruthMines.SubextremalKerrHorizonGluing.Optics
