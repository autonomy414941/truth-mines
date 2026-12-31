/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicPreparedCompactTube
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicScalarWaveCutoff
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicTailCutoff
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicLogCarlemanWave

/-!
# Genuine angular and radial cutoff jets on the logarithmic collar

The angular cutoff is the actual partition weight at the radius-zero
section point, not an independently bounded coordinate function.
Translation along either distinguished coordinate preserves the
weight and its angular derivatives. The compact supported section
therefore controls all cutoff jets, including the angular rotation
term, independently of the logarithmic cutoff parameters.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
open TruthMines.Core.Geometry.Lorentzian
open NormalChart4

private lemma D_of_global_translate {f:E→ℝ} (b:E)
    (h:∀ y,f (y+b)=f y) (z:E) (a:I) :
    D a f (z+b)=D a f z := by
  unfold D Coordinate.partialAlong
  rw [← fderiv_comp_add_right, funext h]

namespace NormalChart4
variable {S:HorizonShell4} (c:NormalChart4 S)

lemma chartCalibration_horizon_smooth {w:E4→ℝ}
    (hw:ContDiffOn ℝ ∞ w S.U_shell) :
    ContDiffOn ℝ ∞ (c.chartCalibration w) c.chartHorizonDomain := by
  have h:=hw.comp c.chartHorizonPoint_smooth
    (fun z hz=>(c.chartHorizonPoint_mem_projected hz).1)
  exact h.congr (fun z _=>by
    change w (c.horizonSectionPoint z)=w (c.chartHorizonPoint z)
    rw [c.horizonSectionPoint_eq_chartHorizonPoint])

private lemma calibration_shift (w:E4→ℝ) (z:E) (s:ℝ) {j:I} (hj:j=0∨j=1) :
    c.chartCalibration w (z+s • e j)=c.chartCalibration w z := by
  rcases hj with rfl|rfl
  · exact c.chartCalibration_add_time w s z
  · exact c.chartCalibration_add_radial w s z

lemma chartCalibration_D_shift (w:E4→ℝ) (z:E) (s:ℝ) {j:I}
    (hj:j=0∨j=1) (a:I) :
    D a (c.chartCalibration w) (z+s • e j)=D a (c.chartCalibration w) z :=
  D_of_global_translate _ (fun y=>c.calibration_shift w y s hj) z a

lemma chartCalibration_DD_shift (w:E4→ℝ) (z:E) (s:ℝ) {j:I}
    (hj:j=0∨j=1) (a b:I) :
    D a (D b (c.chartCalibration w)) (z+s • e j)=D a (D b (c.chartCalibration w)) z :=
  D_of_global_translate _ (fun y=>c.chartCalibration_D_shift w y s hj b) z a

lemma chartCalibration_D_distinguished_zero {w:E4→ℝ}
    (hw:ContDiffOn ℝ ∞ w S.U_shell) {z:E} (hz:z∈c.chartHorizonDomain)
    {a:I} (ha:a=0∨a=1) :
    D a (c.chartCalibration w) z=0 :=
  D_zero_of_line_const
    (((c.chartCalibration_horizon_smooth hw).contDiffAt
      (c.chartHorizonDomain_open.mem_nhds hz)).differentiableAt (by simp))
    a (fun s=>c.calibration_shift w z s ha)

lemma chartCalibration_DD_distinguished_zero {w:E4→ℝ}
    (hw:ContDiffOn ℝ ∞ w S.U_shell) {z:E} (hz:z∈c.chartHorizonDomain)
    (a b:I) (h:a=0∨a=1∨b=0∨b=1) :
    D a (D b (c.chartCalibration w)) z=0 := by
  have hs:=c.chartCalibration_horizon_smooth hw
  by_cases ha:a=0∨a=1
  · exact D_zero_of_line_const
      (((D_smooth c.chartHorizonDomain_open hs b).contDiffAt
        (c.chartHorizonDomain_open.mem_nhds hz)).differentiableAt (by simp))
      a (fun s=>c.chartCalibration_D_shift w z s ha b)
  · have hb:b=0∨b=1:=by
      rcases h with h|h|h|h
      · exact False.elim (ha (Or.inl h))
      · exact False.elim (ha (Or.inr h))
      · exact Or.inl h
      · exact Or.inr h
    exact D_const_on_open c.chartHorizonDomain_open
      (fun y hy=>c.chartCalibration_D_distinguished_zero hw hy hb) hz a

lemma chartRotGenerator_eq_calibration (z:E) (a:Fin 3) :
    c.chartRotGenerator z a=c.chartCalibration (fun q=>S.rotGen q (c.index.succAbove a)) z := by
  unfold chartRotGenerator chartCalibration horizonSectionPoint
  have he:angularBaseCLM (angularProjectionCLM z)=proj4 (radialScale 0 z):=by
    funext j
    refine Fin.cases ?_ (fun l=>?_) j
    · rw [angularBaseCLM_apply]
      change (0:ℝ)=radialScale 0 z 1
      simp
    · rw [angularBaseCLM_apply]
      change z (angularIndex l)=radialScale 0 z l.succ.succ
      rw [radialScale_other 0 _ (by fin_cases l <;> decide)]
      rfl
  rw [he]

private lemma calibration_zero_nhds {w:E4→ℝ} {z:E}
    (hz:z∈c.chartHorizonDomain) (hout:c.horizonSectionPoint z∉tsupport w) :
    c.chartCalibration w=ᶠ[𝓝 z](fun _=>0) := by
  have hh:ContinuousAt c.chartHorizonPoint z:=
    c.chartHorizonPoint_smooth.continuousOn.continuousAt
      (c.chartHorizonDomain_open.mem_nhds hz)
  have hnot:c.chartHorizonPoint z∈(tsupport w)ᶜ:=by
    change c.chartHorizonPoint z∉tsupport w
    rwa [←c.horizonSectionPoint_eq_chartHorizonPoint]
  filter_upwards [hh.tendsto.eventually (isClosed_closure.isOpen_compl.mem_nhds hnot)] with y hy
  change w (c.horizonSectionPoint y)=0
  rw [c.horizonSectionPoint_eq_chartHorizonPoint]
  exact Function.notMem_support.mp (fun h=>hy (subset_closure h))

lemma chartCalibration_jets_zero_outside {w:E4→ℝ} {z:E}
    (hz:z∈c.chartHorizonDomain) (hout:c.horizonSectionPoint z∉tsupport w) :
    c.chartCalibration w z=0 ∧ (∀ a:I,D a (c.chartCalibration w) z=0) ∧
      (∀ a b:I,D a (D b (c.chartCalibration w)) z=0) := by
  have h:=c.calibration_zero_nhds hz hout
  have hD(a:I):D a (c.chartCalibration w)=ᶠ[𝓝 z](fun _=>0):=by
    filter_upwards [h.eventually_nhds] with y hy
    rw [D_congr_nhds hy a]
    simp [D,Coordinate.partialAlong_const]
  refine ⟨h.eq_of_nhds,fun a=>(hD a).eq_of_nhds,fun a b=>?_⟩
  rw [D_congr_nhds (hD b) a]
  simp [D,Coordinate.partialAlong_const]

end NormalChart4

namespace HorizonShell4.AngularPartition
variable {S:HorizonShell4} (p:S.AngularPartition) (i:Fin p.n)

private lemma base_in_horizonDomain :
    p.baseSpacetime i⊆(p.chart i).chartHorizonDomain := by
  rintro b ⟨y,hy,rfl⟩
  have hrad:(embed4 0 y) 1=0:=(p.baseSpacetime_zero i ⟨y,hy,rfl⟩).2
  change horizonProjectCLM (embed4 0 y)∈(p.chart i).spacetimeDomain
  rw [horizonProjectCLM_apply,hrad,zero_smul,sub_zero]
  exact (show proj4 (embed4 0 y)∈(p.chart i).coord.target from by
    rw [proj4_embed4];exact p.baseCoordinates_in_target i hy)

private lemma supported_base {z:E} (hz:z∈(p.chart i).chartHorizonDomain)
    (hs:(p.chart i).horizonSectionPoint z∈tsupport (p.weight i)) :
    ∃ b∈p.baseSpacetime i,z=b+z 0 • e 0+z 1 • e 1 := by
  let c:=p.chart i
  let q:=c.horizonSectionPoint z
  let y:=proj4 (radialScale 0 z)
  have hy:y∈c.coord.target:=by
    change horizonProjectCLM z∈c.spacetimeDomain at hz
    rw [←radialScale_zero_eq_horizonProject] at hz
    exact hz
  have hq:q∈S.crossSection:=by
    rw [show q=c.chartHorizonPoint z from c.horizonSectionPoint_eq_chartHorizonPoint z]
    exact c.chartHorizonPoint_mem_projected hz
  have hb:embed4 0 y∈p.baseSpacetime i:=by
    refine ⟨y,?_,rfl⟩
    exact ⟨q,⟨hq,hs⟩,c.coord.right_inv hy⟩
  refine ⟨embed4 0 y,hb,?_⟩
  funext a
  refine Fin.cases ?_ (fun j=>?_) a
  · simp [e,embed4]
  · change z j.succ=radialScale 0 z j.succ+z 0*e 0 j.succ+z 1*e 1 j.succ
    by_cases hj:j.succ=(1:I)
    · rw [hj];simp [e]
    · rw [radialScale_other 0 _ hj];simp [e,hj]

/-- One constant bounds the actual weight, all its first and second
coordinate derivatives, and the true angular rotation generator on
the supported section. Only the weight jets are asserted to vanish
off support, not the rotation generator itself. -/
theorem calibration_angular_jets_uniform :
    let c:=p.chart i
    let χ:=c.chartCalibration (p.weight i)
    ∃ C≥1,∀ z∈c.chartHorizonDomain,
      |χ z|≤C ∧ (∀ a:I,|D a χ z|≤C) ∧
      (∀ a b:I,|D a (D b χ) z|≤C) ∧
      (c.horizonSectionPoint z∈tsupport (p.weight i) →
        ∀ a:Fin 3,|c.chartRotGenerator z a|≤C) := by
  classical
  intro c χ
  have hχ:ContDiffOn ℝ ∞ χ c.chartHorizonDomain:=
    c.chartCalibration_horizon_smooth (p.smooth i).contDiffOn
  let F:Unit⊕(I⊕((I×I)⊕Fin 3))→E→ℝ:=fun a=>
    match a with
    | Sum.inl _=>χ
    | Sum.inr (Sum.inl a)=>D a χ
    | Sum.inr (Sum.inr (Sum.inl (a,b)))=>D a (D b χ)
    | Sum.inr (Sum.inr (Sum.inr a))=>fun z=>c.chartRotGenerator z a
  have hF(a:Unit⊕(I⊕((I×I)⊕Fin 3))):ContDiffOn ℝ ∞ (F a) c.chartHorizonDomain:=by
    rcases a with _|a
    · exact hχ
    · rcases a with a|a
      · exact D_smooth c.chartHorizonDomain_open hχ a
      · rcases a with ⟨a,b⟩|a
        · exact D_smooth c.chartHorizonDomain_open (D_smooth c.chartHorizonDomain_open hχ b) a
        · change ContDiffOn ℝ ∞ (fun z=>c.chartRotGenerator z a) c.chartHorizonDomain
          simp_rw [c.chartRotGenerator_eq_calibration]
          exact c.chartCalibration_horizon_smooth
            ((ContinuousLinearMap.proj (c.index.succAbove a):E4→L[ℝ]ℝ).contDiff.comp_contDiffOn
              (uniform_rotGen_smooth S))
  have hK(a:Unit⊕(I⊕((I×I)⊕Fin 3))):∃ C:ℝ,∀ z∈p.baseSpacetime i,|F a z|≤C:=by
    simpa only [Real.norm_eq_abs] using (p.baseSpacetime_compact i).exists_bound_of_continuousOn
      ((hF a).continuousOn.mono (p.base_in_horizonDomain i))
  choose C hC using hK
  let B:=1+∑ a:Unit⊕(I⊕((I×I)⊕Fin 3)),max 0 (C a)
  have hB:1≤B:=by
    have h:0≤∑ a:Unit⊕(I⊕((I×I)⊕Fin 3)),max 0 (C a):=
      Finset.sum_nonneg (fun _ _=>le_max_left 0 _)
    dsimp [B]
    linarith
  have hBa(a:Unit⊕(I⊕((I×I)⊕Fin 3))) (z:E) (hz:z∈p.baseSpacetime i):
      |F a z|≤B:=by
    exact (hC a z hz).trans ((le_max_right _ _).trans
      ((Finset.single_le_sum (fun j _=>le_max_left 0 (C j)) (Finset.mem_univ a)).trans (by dsimp [B];linarith)))
  refine ⟨B,hB,?_⟩
  intro z hz
  by_cases hs:c.horizonSectionPoint z∈tsupport (p.weight i)
  · obtain ⟨b,hb,hz'⟩:=p.supported_base i hz hs
    have h0:χ z=χ b:=by
      change c.chartCalibration (p.weight i) z=c.chartCalibration (p.weight i) b
      conv_lhs=>rw [hz']
      rw [c.chartCalibration_add_radial,c.chartCalibration_add_time]
    have h1(a:I):D a χ z=D a χ b:=by
      change D a (c.chartCalibration (p.weight i)) z=D a (c.chartCalibration (p.weight i)) b
      conv_lhs=>rw [hz']
      exact (c.chartCalibration_D_shift (p.weight i) (b+z 0 • e 0) (z 1) (Or.inr rfl) a).trans
        (c.chartCalibration_D_shift (p.weight i) b (z 0) (Or.inl rfl) a)
    have h2(a b':I):D a (D b' χ) z=D a (D b' χ) b:=by
      change D a (D b' (c.chartCalibration (p.weight i))) z=D a (D b' (c.chartCalibration (p.weight i))) b
      conv_lhs=>rw [hz']
      exact (c.chartCalibration_DD_shift (p.weight i) (b+z 0 • e 0) (z 1) (Or.inr rfl) a b').trans
        (c.chartCalibration_DD_shift (p.weight i) b (z 0) (Or.inl rfl) a b')
    refine ⟨?_,fun a=>?_,fun a b'=>?_,fun _ a=>?_⟩
    · rw [h0];exact hBa (Sum.inl ()) b hb
    · rw [h1];exact hBa (Sum.inr (Sum.inl a)) b hb
    · rw [h2];exact hBa (Sum.inr (Sum.inr (Sum.inl (a,b')))) b hb
    · have he:c.chartRotGenerator z a=c.chartRotGenerator b a:=by
        rw [c.chartRotGenerator_eq_calibration,c.chartRotGenerator_eq_calibration]
        conv_lhs=>rw [hz']
        rw [c.chartCalibration_add_radial,c.chartCalibration_add_time]
      rw [he];exact hBa (Sum.inr (Sum.inr (Sum.inr a))) b hb
  · obtain ⟨h0,h1,h2⟩:=c.chartCalibration_jets_zero_outside hz hs
    change χ z=0 at h0
    change ∀ a:I,D a χ z=0 at h1
    change ∀ a b:I,D a (D b χ) z=0 at h2
    exact ⟨by rw [h0,abs_zero];linarith,
      fun a=>by rw [h1,abs_zero];linarith,
      fun a b=>by rw [h2,abs_zero];linarith,
      fun h=>False.elim (hs h)⟩

end HorizonShell4.AngularPartition

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
