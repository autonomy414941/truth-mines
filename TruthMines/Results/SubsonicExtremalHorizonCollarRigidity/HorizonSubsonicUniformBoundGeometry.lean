/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.HorizonInvariantCalculus
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp

/-!
# Native horizon isometry under the actual circle action

The angular Raychaudhuri result supplies generator invariance only on
the horizon. Pulling that equality back through a derived normal chart
and composing with the stipulated helical isometry gives the true
section isometry, without assuming collar rigidity.
-/
@[expose] public noncomputable section
open Set Matrix Finset Filter TruthMines.Core.Geometry.Lorentzian
open scoped ContDiff Topology
namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

def uniformEmbed4 : E4→L[ℝ] E :=
  embed4CLM.comp (ContinuousLinearMap.prod (0:E4→L[ℝ]ℝ) (ContinuousLinearMap.id ℝ E4))

lemma uniformEmbed4_apply (u : E4) : uniformEmbed4 u=embed4 0 u := by
  simp [uniformEmbed4,embed4CLM_apply]

lemma uniform_rot_smooth (S : HorizonShell4) (θ : ℝ) :
    ContDiffOn ℝ ∞ (S.rotFlow θ) S.U_shell := by
  apply S.smooth_rot.comp (contDiffOn_const.prodMk contDiffOn_id)
  intro x hx
  exact ⟨mem_univ _,hx⟩

lemma uniform_rot_deriv_tangent (S : HorizonShell4) (θ : ℝ) {q : E4}
    (hq : q∈S.U_shell) (u : E4) :
    dot4 (S.gradR (S.rotFlow θ q)) (fderiv ℝ (S.rotFlow θ) q u)=dot4 (S.gradR q) u := by
  have hF := ((uniform_rot_smooth S θ).contDiffAt (S.isOpen_shell.mem_nhds hq)).differentiableAt (by simp)
  have hr := (S.smooth_r.contDiffAt (S.isOpen_shell.mem_nhds (S.rot_mapsTo θ hq))).differentiableAt (by simp)
  have he : S.r_fn ∘ S.rotFlow θ =ᶠ[𝓝 q] S.r_fn := by
    filter_upwards [S.isOpen_shell.mem_nhds hq] with x hx
    exact S.rot_preserves_r θ x hx
  have hd := (fderiv_comp q hr hF).symm.trans (he.fderiv_eq (𝕜:=ℝ))
  have h := DFunLike.congr_fun hd u
  rw [ContinuousLinearMap.comp_apply,S.gradR_fderiv_apply,S.gradR_fderiv_apply] at h
  exact h

lemma uniform_rot_section (S : HorizonShell4) (θ : ℝ) {q : E4} (hq : q∈S.crossSection) :
    S.rotFlow θ q∈S.crossSection :=
  ⟨S.rot_mapsTo θ hq.1,(S.rot_preserves_r θ q hq.1).trans hq.2⟩

lemma uniform_form_angular_eq {m n : Matrix I I ℝ} {u w : E}
    (hu0 : u 0=0) (hu1 : u 1=0) (hw0 : w 0=0) (hw1 : w 1=0)
    (h : ∀ a b : Fin 3, m (angularIndex a) (angularIndex b)=n (angularIndex a) (angularIndex b)) :
    form m u w=form n u w := by
  unfold form
  apply Finset.sum_congr rfl
  intro i _
  refine Fin.cases ?_ (fun a=>?_ ) i
  · simp [hu0]
  refine Fin.cases ?_ (fun a=>?_ ) a
  · change (∑ j:I,m 1 j*u 1*w j)=_
    simp [hu1]
  apply Finset.sum_congr rfl
  intro j _
  refine Fin.cases ?_ (fun b=>?_ ) j
  · simp [hw0]
  refine Fin.cases ?_ (fun b=>?_ ) b
  · change m a.succ.succ 1*u a.succ.succ*w 1=_
    simp [hw1]
  exact congrArg (fun x:ℝ=>x*u a.succ.succ*w b.succ.succ) (h a b)

theorem uniform_horizon_form_time {S : HorizonShell4} {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) (hΩ : Ω≠0) {q : E4} (hq : q∈S.crossSection)
    (s : ℝ) (u w : E4) (hu : dot4 (S.gradR q) u=0) (hw : dot4 (S.gradR q) w=0) :
    form (g (embed4 s q)) (embed4 0 u) (embed4 0 w)=sectionForm g q u w := by
  obtain ⟨c,hc⟩ := exists_normalChart4 S hq
  let y := c.coord q
  let z := embed4 0 y
  let z' := embed4 s y
  have hy : y∈c.coord.target := c.coord.map_source hc
  have hz : z∈c.spacetimeDomain := by change proj4 (embed4 0 y)∈c.coord.target; rwa [proj4_embed4]
  have hz' : z'∈c.spacetimeDomain := by change proj4 (embed4 s y)∈c.coord.target; rwa [proj4_embed4]
  have hi : c.coord.symm y=q := c.coord.left_inv hc
  have hq0 : z 1=0 := by
    change c.coord q 0=0
    rw [c.fromNormal,HorizonShell4.normalCoordinates_zero]
    exact hq.2
  have hIz : c.spacetimeInverse z=embed4 0 q := by
    simp only [NormalChart4.spacetimeInverse,z,embed4_zero_coord,proj4_embed4,hi]
  have hIz' : c.spacetimeInverse z'=embed4 s q := by
    simp only [NormalChart4.spacetimeInverse,z',embed4_zero_coord,proj4_embed4,hi]
  have hsur : Function.Surjective (fderiv ℝ c.spacetimeInverse z) :=
    LinearMap.injective_iff_surjective.mp (c.spacetimeInverse_fderiv_injective hz)
  obtain ⟨U,hU⟩ := hsur (embed4 0 u)
  obtain ⟨W,hW⟩ := hsur (embed4 0 w)
  have hUV (v : E4) (V : E) (hV : fderiv ℝ c.spacetimeInverse z V=embed4 0 v)
      (ht : dot4 (S.gradR q) v=0) :
      V 0=0 ∧ V 1=0 ∧ fderiv ℝ c.spacetimeInverse z' V=embed4 0 v := by
    have hv0 := congrFun hV 0
    rw [c.spacetimeInverse_fderiv hz] at hv0
    simp only [embed4_zero_coord] at hv0
    have hv := congrArg proj4 hV
    rw [c.spacetimeInverse_fderiv hz,proj4_embed4,proj4_embed4] at hv
    have hj := c.inverse_fderiv_tangent hz (proj4 V)
    have hzproj : proj4 z=y := proj4_embed4 0 y
    have hz'proj : proj4 z'=y := proj4_embed4 s y
    rw [hzproj,hv,proj4_embed4,hi,ht] at hj
    have hv1 : V 1=0 := hj.symm
    refine ⟨hv0,hv1,?_⟩
    rw [c.spacetimeInverse_fderiv hz',hz'proj,hv,hv0,proj4_embed4]
  have hU' := hUV u U hU hu
  have hW' := hUV w W hW hw
  have hM (a b : Fin 3) : c.metric g z' (angularIndex a) (angularIndex b)=
      c.metric g z (angularIndex a) (angularIndex b) := by
    have hh := c.horizon_angularMetric_invariant hg hΩ a b s z hz hq0
    change c.metric g (HorizonShell4.vTranslationFlow s z) (angularIndex a) (angularIndex b)=_ at hh
    simpa only [HorizonShell4.vTranslationFlow,NormalChart4.angularMetric,z,z',embed4_zero_coord,proj4_embed4,zero_add] using hh
  have he := uniform_form_angular_eq hU'.1 hU'.2.1 hW'.1 hW'.2.1 hM
  rw [c.metric_form_eq g hz',c.metric_form_eq g hz,hIz',hIz,hU'.2.2,hW'.2.2,hU,hW] at he
  exact he

lemma uniform_stationary_fderiv_spatial (S : HorizonShell4) (Ω s : ℝ) {q : E4}
    (hq : q∈S.crossSection) (u : E4) :
    fderiv ℝ (S.stationaryFlow Ω s) (embed4 0 q) (embed4 0 u)=
      embed4 0 (fderiv ℝ (S.rotFlow (s*Ω)) q u) := by
  have hx : embed4 0 q∈S.collar S.r₀ := by
    refine ⟨?_,?_⟩
    · rw [proj4_embed4];exact hq.1
    · rw [proj4_embed4,hq.2,abs_zero];exact S.rad_pos
  have hT := ((S.contDiffOn_stationaryFlow Ω s S.r₀).contDiffAt
    ((S.collar_isOpen S.r₀).mem_nhds hx)).differentiableAt (by simp)
  have hT' : DifferentiableAt ℝ (S.stationaryFlow Ω s) (uniformEmbed4 q) := by
    rw [uniformEmbed4_apply];exact hT
  have hF := ((uniform_rot_smooth S (s*Ω)).contDiffAt (S.isOpen_shell.mem_nhds hq.1)).differentiableAt (by simp)
  have hf := hT'.hasFDerivAt.comp q uniformEmbed4.hasFDerivAt
  have he : S.stationaryFlow Ω s ∘ uniformEmbed4=fun x=>embed4 s (S.rotFlow (s*Ω) x) := by
    funext x
    simp [HorizonShell4.stationaryFlow,uniformEmbed4_apply]
  have hpair := (hasFDerivAt_const s q).prodMk hF.hasFDerivAt
  have h' := embed4CLM.hasFDerivAt.comp q hpair
  have he' : (⇑embed4CLM ∘ fun x : E4 => (s,S.rotFlow (s*Ω) x)) =
      fun x=>embed4 s (S.rotFlow (s*Ω) x) := by
    funext x
    exact embed4CLM_apply _
  have h1 := hf.fderiv
  have h2 := h'.fderiv
  rw [he] at h1
  rw [he'] at h2
  have hh := congrArg (fun L:E4→L[ℝ]E=>L u) (h1.symm.trans h2)
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,
    _root_.zero_apply,embed4CLM_apply,uniformEmbed4_apply] at hh
  exact hh

theorem uniform_section_rot_isometry {S : HorizonShell4} {Ω δ : ℝ} {g : MetricField}
    {Γ : E4→ℝ} {k : E4→E4} (hg : SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ : Ω≠0)
    (θ : ℝ) {q : E4} (hq : q∈S.crossSection) (u w : E4)
    (hu : dot4 (S.gradR q) u=0) (hw : dot4 (S.gradR q) w=0) :
    sectionForm g (S.rotFlow θ q) (fderiv ℝ (S.rotFlow θ) q u) (fderiv ℝ (S.rotFlow θ) q w)=
      sectionForm g q u w := by
  let s := θ/Ω
  have hs : s*Ω=θ := div_mul_cancel₀ _ hΩ
  have hx : embed4 0 q∈S.collar S.r₀ := by
    refine ⟨?_,?_⟩
    · rw [proj4_embed4];exact hq.1
    · rw [proj4_embed4,hq.2,abs_zero];exact S.rad_pos
  have h := hg.stationary_isometry s (embed4 0 q) hx (embed4 0 u) (embed4 0 w)
  rw [uniform_stationary_fderiv_spatial S Ω s hq u,
    uniform_stationary_fderiv_spatial S Ω s hq w,hs] at h
  have he : S.stationaryFlow Ω s (embed4 0 q)=embed4 s (S.rotFlow θ q) := by
    simp [HorizonShell4.stationaryFlow,hs]
  rw [he,uniform_horizon_form_time hg.toGaussianNullVacuumData4 hΩ (uniform_rot_section S θ hq) s _ _
    ((uniform_rot_deriv_tangent S θ hq.1 u).trans hu)
    ((uniform_rot_deriv_tangent S θ hq.1 w).trans hw)] at h
  exact h

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
