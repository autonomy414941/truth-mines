/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.HorizonSubsonicUniformBoundChart
import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.ReferenceMPSectionFlow
import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.HorizonAngularRicci
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Native chart transport of the calibrated Killing equations

The prescribed section vector is pushed forward by the actual spatial
chart. Its Lie derivative of the angular metric and its directional
derivative of Gamma vanish by the chain rule. In particular the
coordinate velocity derivatives include the second derivative of the
chart, which cancels by symmetry of the actual second differential.
-/
@[expose] public noncomputable section
open Set Matrix Finset Filter TruthMines.Core.Geometry.Lorentzian
open scoped ContDiff Topology
namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
namespace NormalChart4

variable {S : HorizonShell4} (c : NormalChart4 S)

/-- Radius-zero projection as a genuine continuous linear map. -/
def horizonProjectCLM : E→L[ℝ] E := ContinuousLinearMap.id ℝ E-
  (ContinuousLinearMap.proj (1:I)).smulRight (e 1)

lemma horizonProjectCLM_apply (z : E) : horizonProjectCLM z=z-z 1 • e 1 := by
  simp [horizonProjectCLM,_root_.sub_apply]

/-- Domain of the smooth extensions obtained by projection onto the
 radius-zero chart. -/
def chartHorizonDomain : Set E := horizonProjectCLM ⁻¹' c.spacetimeDomain

lemma chartHorizonDomain_open : IsOpen c.chartHorizonDomain :=
  c.spacetimeDomain_open.preimage horizonProjectCLM.continuous

lemma chartHorizonDomain_mem {z : E} (hz : z∈c.chartHorizonDomain) :
    z-z 1 • e 1∈c.spacetimeDomain := by
  change horizonProjectCLM z∈c.spacetimeDomain at hz
  rwa [horizonProjectCLM_apply] at hz

/-- The true angular metric, evaluated at the literal radius-zero point. -/
def chartHorizonAngularMetric (g : MetricField) (z : E) : Matrix (Fin 3) (Fin 3) ℝ :=
  c.angularMetric g (z-z 1 • e 1)

/-- The physical calibration Gamma transported to the normal chart. -/
def chartHorizonGamma (Γ : E4→ℝ) (z : E) : ℝ := Γ (c.chartHorizonPoint z)

lemma chartHorizonPoint_mem_projected {z : E} (hz : z∈c.chartHorizonDomain) :
    c.chartHorizonPoint z∈S.crossSection := by
  have h := c.chartHorizonPoint_mem (c.chartHorizonDomain_mem hz) (chartHorizon_project_zero z)
  rwa [c.chartHorizonPoint_project] at h

lemma chartHorizonPoint_smooth : ContDiffOn ℝ ∞ c.chartHorizonPoint c.chartHorizonDomain := by
  let P := proj4CLM.comp horizonProjectCLM
  have h := c.smooth_inv.comp P.contDiff.contDiffOn
    (show MapsTo P c.chartHorizonDomain c.coord.target from fun x hx=>hx)
  change ContDiffOn ℝ ∞ (fun x=>c.coord.symm (proj4 (x-x 1 • e 1))) c.chartHorizonDomain
  simpa only [Function.comp_def,P,ContinuousLinearMap.comp_apply,proj4CLM_apply,
    horizonProjectCLM_apply] using h

lemma chartHorizonAngularMetric_smooth {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) (a b : Fin 3) :
    ContDiffOn ℝ ∞ (fun z=>c.chartHorizonAngularMetric g z a b) c.chartHorizonDomain := by
  have h := (c.metric_smooth hg (angularIndex a) (angularIndex b)).comp
    horizonProjectCLM.contDiff.contDiffOn
    (show MapsTo horizonProjectCLM c.chartHorizonDomain c.spacetimeDomain from fun _ hx=>hx)
  simpa only [Function.comp_def,horizonProjectCLM_apply,chartHorizonAngularMetric,angularMetric] using h

lemma chartHorizonAngularVector_smooth {V : E4→E4} (hV : ContDiffOn ℝ ∞ V S.U_shell) :
    ContDiffOn ℝ ∞ (c.chartHorizonAngularVector V) c.chartHorizonDomain := by
  have hq : MapsTo c.chartHorizonPoint c.chartHorizonDomain c.coord.source := by
    intro z hz
    exact c.coord.map_target (c.chartHorizonDomain_mem hz)
  have hX : MapsTo c.chartHorizonPoint c.chartHorizonDomain S.U_shell := fun z hz=>
    (c.chartHorizonPoint_mem_projected hz).1
  have hD := (c.smooth.fderiv_of_isOpen (m:=∞) c.coord.open_source (by simp)).comp
    c.chartHorizonPoint_smooth hq
  have h := hD.clm_apply (hV.comp c.chartHorizonPoint_smooth hX)
  apply contDiffOn_pi.mpr
  intro a
  simpa only [Function.comp_def,chartHorizonAngularVector,ContinuousLinearMap.proj_apply] using
    ((ContinuousLinearMap.proj a.succ : E4→L[ℝ]ℝ).contDiff.comp_contDiffOn h)

/-- Pure angular insertion with two vanishing null components. -/
def horizonAngularCLM : (Fin 3→ℝ)→L[ℝ]E := ∑ a:Fin 3,
  (ContinuousLinearMap.proj a).smulRight (e (angularIndex a))

lemma horizonAngularCLM_apply (u : Fin 3→ℝ) : horizonAngularCLM u=angularLift u := by
  ext i
  simp only [horizonAngularCLM,_root_.sum_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply]
  refine Fin.cases ?_ (fun j=>?_) i
  · simp [angularLift_zero,angularIndex,e]
  refine Fin.cases ?_ (fun b=>?_) j
  · change (∑ a:Fin 3, (u a • e (angularIndex a)) 1)=0
    apply Finset.sum_eq_zero
    intro a _
    fin_cases a <;> simp [angularIndex,e]
  · change (∑ a:Fin 3, (u a • e (angularIndex a)) (angularIndex b))=u b
    simp [e,angularIndex,Pi.single_apply]

lemma horizonAngular_basis (a : Fin 3) : angularLift (Pi.single a (1:ℝ))=e (angularIndex a) := by
  funext i
  refine Fin.cases ?_ (fun j=>?_) i
  · simp [angularIndex,e]
  refine Fin.cases ?_ (fun b=>?_) j
  · change (0:ℝ)=e (angularIndex a) 1
    fin_cases a <;> simp [angularIndex,e]
  · change (Pi.single a (1:ℝ) : Fin 3→ℝ) b=e (angularIndex a) (angularIndex b)
    simp [e,angularIndex,Pi.single_apply]

lemma horizonProject_angular (u : Fin 3→ℝ) :
    (proj4CLM.comp horizonProjectCLM) (angularLift u)=Fin.cases 0 u := by
  rw [ContinuousLinearMap.comp_apply,horizonProjectCLM_apply,angularLift_one,zero_smul,sub_zero]
  exact proj4_embed4 0 (Fin.cases 0 u)

lemma chartHorizonPoint_fderiv_angular {z : E} (hz : z∈c.chartHorizonDomain) (u : Fin 3→ℝ) :
    fderiv ℝ c.chartHorizonPoint z (angularLift u)=c.chartAngularTangent (z-z 1 • e 1) u := by
  let P := proj4CLM.comp horizonProjectCLM
  have h : P z∈c.coord.target := hz
  have hf := (c.smooth_inv.contDiffAt (c.coord.open_target.mem_nhds h)).differentiableAt (by simp)
  have hF := hf.hasFDerivAt.comp z P.hasFDerivAt
  have he : (c.coord.symm : E4→E4) ∘ P=c.chartHorizonPoint := by
    funext x
    simp [chartHorizonPoint,P,horizonProjectCLM_apply]
  have hd := hF.fderiv
  rw [he] at hd
  have hh := DFunLike.congr_fun hd (angularLift u)
  rw [ContinuousLinearMap.comp_apply] at hh
  change _ = fderiv ℝ (c.coord.symm : E4→E4) (P z) (P (angularLift u)) at hh
  rw [show P (angularLift u)=Fin.cases 0 u from horizonProject_angular u] at hh
  simpa [P,chartAngularTangent,horizonProjectCLM_apply] using hh

lemma chartHorizonPoint_fderiv_K {V : E4→E4} {z : E} (hz : z∈c.chartHorizonDomain)
    (hV : dot4 (S.gradR (c.chartHorizonPoint z)) (V (c.chartHorizonPoint z))=0) :
    fderiv ℝ c.chartHorizonPoint z (angularLift (c.chartHorizonAngularVector V z))=V (c.chartHorizonPoint z) := by
  rw [c.chartHorizonPoint_fderiv_angular hz,← c.chartHorizonAngularVector_project V z]
  have hV' : dot4 (S.gradR (c.chartHorizonPoint (z-z 1 • e 1)))
      (V (c.chartHorizonPoint (z-z 1 • e 1)))=0 := by
    rwa [c.chartHorizonPoint_project]
  have he := c.chartAngularTangent_forward (c.chartHorizonDomain_mem hz) (chartHorizon_project_zero z) V hV'
  rwa [c.chartHorizonPoint_project] at he

lemma horizonAngular_directional {f : E→ℝ} {z : E} (u : Fin 3→ℝ) :
    fderiv ℝ f z (angularLift u)=∑ a:Fin 3,u a*D (angularIndex a) f z := by
  rw [← horizonAngularCLM_apply]
  unfold horizonAngularCLM
  simp only [_root_.sum_apply,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.proj_apply,
    map_sum,map_smul,smul_eq_mul,D,Coordinate.partialAlong]

lemma chartHorizonGamma_smooth {Γ : E4→ℝ} (hΓ : ContDiffOn ℝ ∞ Γ S.U_shell) :
    ContDiffOn ℝ ∞ (c.chartHorizonGamma Γ) c.chartHorizonDomain :=
  hΓ.comp c.chartHorizonPoint_smooth (fun _ hz=>(c.chartHorizonPoint_mem_projected hz).1)

/-- Actual angular direction derivative of Gamma vanishes on the
 entire projected chart domain. -/
theorem horizonGammaKilling_projected {Ω δ : ℝ} {g : MetricField} {Γ : E4→ℝ} {k : E4→E4}
    (hg : SubsonicExtremalCollarVacuum S Ω g Γ k δ) {z : E} (hz : z∈c.chartHorizonDomain) :
    ∑ b:Fin 3,c.chartHorizonAngularVector k z b*D (angularIndex b) (c.chartHorizonGamma Γ) z=0 := by
  let q := c.chartHorizonPoint z
  have hq : q∈S.crossSection := c.chartHorizonPoint_mem_projected hz
  have hΓ := (hg.smooth_Γ.contDiffAt (S.isOpen_shell.mem_nhds hq.1)).differentiableAt (by simp)
  have hφ := (c.chartHorizonPoint_smooth.contDiffAt (c.chartHorizonDomain_open.mem_nhds hz)).differentiableAt (by simp)
  have he := fderiv_comp z hΓ hφ
  rw [← horizonAngular_directional]
  change fderiv ℝ (Γ ∘ c.chartHorizonPoint) z (angularLift (c.chartHorizonAngularVector k z))=0
  rw [he,ContinuousLinearMap.comp_apply,c.chartHorizonPoint_fderiv_K (V:=k) hz (hg.tangent_k q hq.1),refSectionD_directional]
  exact hg.k_preserves_Γ q hq

lemma chartHorizonForm_pull {Ω : ℝ} {g : MetricField} (hg : GaussianNullVacuumData4 S Ω g)
    (hΩ : Ω≠0) {z : E} (hz : z∈c.chartHorizonDomain) (u v : Fin 3→ℝ) :
    sectionForm g (c.chartHorizonPoint z)
      (fderiv ℝ c.chartHorizonPoint z (angularLift u))
      (fderiv ℝ c.chartHorizonPoint z (angularLift v))=u ⬝ᵥ (c.chartHorizonAngularMetric g z *ᵥ v) := by
  rw [c.chartHorizonPoint_fderiv_angular hz,c.chartHorizonPoint_fderiv_angular hz,
    ← c.chartHorizonPoint_project z]
  exact c.chartAngularTangent_form hg hΩ (c.chartHorizonDomain_mem hz) (chartHorizon_project_zero z) u v

lemma chartHorizonForm_basis {Ω : ℝ} {g : MetricField} (hg : GaussianNullVacuumData4 S Ω g)
    (hΩ : Ω≠0) {z : E} (hz : z∈c.chartHorizonDomain) (a b : Fin 3) :
    sectionForm g (c.chartHorizonPoint z)
      (fderiv ℝ c.chartHorizonPoint z (e (angularIndex a)))
      (fderiv ℝ c.chartHorizonPoint z (e (angularIndex b)))=c.chartHorizonAngularMetric g z a b := by
  have h := c.chartHorizonForm_pull hg hΩ hz (Pi.single a 1) (Pi.single b 1)
  simp only [horizonAngular_basis] at h
  simpa [dotProduct,Matrix.mulVec,Pi.single_apply] using h

lemma chartHorizonTangent_basis {z : E} (hz : z∈c.chartHorizonDomain) (a : Fin 3) :
    dot4 (S.gradR (c.chartHorizonPoint z)) (fderiv ℝ c.chartHorizonPoint z (e (angularIndex a)))=0 := by
  rw [← horizonAngular_basis a,c.chartHorizonPoint_fderiv_angular hz,← c.chartHorizonPoint_project z]
  exact c.chartAngularTangent_tangent (c.chartHorizonDomain_mem hz) (chartHorizon_project_zero z) _

/-- Differentiating the transported actual vector identity once and
 using Hessian symmetry gives the moving-frame correction. -/
lemma chartHorizonK_frame_deriv {k : E4→E4} (hk : ContDiffOn ℝ ∞ k S.U_shell)
    (ht : ∀ q∈S.U_shell,dot4 (S.gradR q) (k q)=0) {z : E} (hz : z∈c.chartHorizonDomain)
    (a : Fin 3) :
    let φ := c.chartHorizonPoint
    let K := c.chartHorizonAngularVector k
    let W := fderiv ℝ φ z (e (angularIndex a))
    fderiv ℝ (fun x=>fderiv ℝ φ x (e (angularIndex a))) z (angularLift (K z)) +
      fderiv ℝ φ z (angularLift (fderiv ℝ K z (e (angularIndex a))))=
        fderiv ℝ k (φ z) W := by
  dsimp only
  let φ := c.chartHorizonPoint
  let K := c.chartHorizonAngularVector k
  let L := fun x=>horizonAngularCLM (K x)
  let v := e (angularIndex a)
  have hφ := c.chartHorizonPoint_smooth.contDiffAt (c.chartHorizonDomain_open.mem_nhds hz)
  have hD := (hφ.fderiv_right (m:=1) (by simp)).differentiableAt one_ne_zero
  have hK := ((c.chartHorizonAngularVector_smooth hk).contDiffAt
    (c.chartHorizonDomain_open.mem_nhds hz)).differentiableAt (by simp)
  have hL := horizonAngularCLM.hasFDerivAt.comp z hK.hasFDerivAt
  have hk' := (hk.contDiffAt (S.isOpen_shell.mem_nhds (c.chartHorizonPoint_mem_projected hz).1)).differentiableAt (by simp)
  have hprod := hD.hasFDerivAt.clm_apply hL
  have he : (fun x=>fderiv ℝ φ x (L x))=ᶠ[𝓝 z] k ∘ φ := by
    filter_upwards [c.chartHorizonDomain_open.mem_nhds hz] with x hx
    change fderiv ℝ c.chartHorizonPoint x (horizonAngularCLM (K x))=k (φ x)
    rw [horizonAngularCLM_apply]
    exact c.chartHorizonPoint_fderiv_K (V:=k) hx (ht _ (c.chartHorizonPoint_mem_projected hx).1)
  have hp : HasFDerivAt (fun x=>fderiv ℝ φ x (L x))
      ((fderiv ℝ φ z).comp (horizonAngularCLM.comp (fderiv ℝ K z)) +
        (fderiv ℝ (fderiv ℝ φ) z).flip (L z)) z := hprod
  have hc : HasFDerivAt (k ∘ φ) ((fderiv ℝ k (φ z)).comp (fderiv ℝ φ z)) z :=
    hk'.hasFDerivAt.comp z (hφ.differentiableAt (by simp)).hasFDerivAt
  have h := he.fderiv_eq (𝕜:=ℝ)
  rw [hp.fderiv,hc.fderiv] at h
  have hh := DFunLike.congr_fun h v
  have hframe := ((ContinuousLinearMap.apply ℝ E4 v).hasFDerivAt).comp z hD.hasFDerivAt
  have hs := (hφ.isSymmSndFDerivAt (by simp)).eq v (angularLift (K z))
  have h1 := DFunLike.congr_fun hframe.fderiv (angularLift (K z))
  change fderiv ℝ φ z (horizonAngularCLM (fderiv ℝ K z v))+
    fderiv ℝ (fderiv ℝ φ) z v (L z)=fderiv ℝ k (φ z) (fderiv ℝ φ z v) at hh
  change fderiv ℝ (fun x=>fderiv ℝ φ x v) z (angularLift (K z))=
    fderiv ℝ (fderiv ℝ φ) z (angularLift (K z)) v at h1
  change fderiv ℝ (fun x=>fderiv ℝ φ x v) z (angularLift (K z)) +
    fderiv ℝ φ z (angularLift (fderiv ℝ K z v))=fderiv ℝ k (φ z) (fderiv ℝ φ z v)
  rw [h1,← hs]
  rw [horizonAngularCLM_apply,show L z=angularLift (K z) from horizonAngularCLM_apply _] at hh
  exact (add_comm _ _).trans hh

/-- The actual angular covariant metric has zero Lie derivative under
 the native transported Killing field on the projected chart. -/
theorem horizonAngularKilling_projected {Ω δ : ℝ} {g : MetricField} {Γ : E4→ℝ} {k : E4→E4}
    (hg : SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ : Ω≠0) {z : E}
    (hz : z∈c.chartHorizonDomain) (a b : Fin 3) :
    (∑ j:Fin 3,c.chartHorizonAngularVector k z j*D (angularIndex j)
      (fun x=>c.chartHorizonAngularMetric g x a b) z)+
    (∑ j:Fin 3,D (angularIndex a) (fun x=>c.chartHorizonAngularVector k x j) z*c.chartHorizonAngularMetric g z j b)+
    (∑ j:Fin 3,c.chartHorizonAngularMetric g z a j*D (angularIndex b) (fun x=>c.chartHorizonAngularVector k x j) z)=0 := by
  let φ := c.chartHorizonPoint
  let K := c.chartHorizonAngularVector k
  let Q := c.chartHorizonAngularMetric g
  let q := φ z
  let L := angularLift (K z)
  let U := fun x=>fderiv ℝ φ x (e (angularIndex a))
  let V := fun x=>fderiv ℝ φ x (e (angularIndex b))
  let F := fun x=>Q x a b
  have hq : q∈S.crossSection := c.chartHorizonPoint_mem_projected hz
  have hk : ContDiffOn ℝ ∞ k S.U_shell := contDiffOn_pi.mpr hg.smooth_k
  have hφ := c.chartHorizonPoint_smooth.contDiffAt (c.chartHorizonDomain_open.mem_nhds hz)
  have hD := (hφ.fderiv_right (m:=1) (by simp)).differentiableAt one_ne_zero
  have hU := ((ContinuousLinearMap.apply ℝ E4 (e (angularIndex a))).hasFDerivAt.comp z hD.hasFDerivAt).differentiableAt
  have hV := ((ContinuousLinearMap.apply ℝ E4 (e (angularIndex b))).hasFDerivAt.comp z hD.hasFDerivAt).differentiableAt
  have hF := ((c.chartHorizonAngularMetric_smooth hg.toGaussianNullVacuumData4 a b).contDiffAt
    (c.chartHorizonDomain_open.mem_nhds hz)).differentiableAt (by simp)
  let line := fun t:ℝ=>z+t • L
  have hline : HasDerivAt line L 0 := affineLine_hasDerivAt z L 0
  have h0 : line 0=z := by simp [line]
  have hdφ : HasDerivAt (fun t=>φ (line t)) (k q) 0 := by
    have h := (hφ.differentiableAt (by simp)).hasFDerivAt
    rw [← h0] at h
    have hd := h.comp_hasDerivAt 0 hline
    rw [h0,c.chartHorizonPoint_fderiv_K (V:=k) hz (hg.tangent_k q hq.1)] at hd
    exact hd
  have hdU : HasDerivAt (fun t=>U (line t)) (fderiv ℝ U z L) 0 := by
    have h : DifferentiableAt ℝ U z := hU
    have hd := h.hasFDerivAt
    rw [← h0] at hd
    have he := hd.comp_hasDerivAt 0 hline
    rwa [h0] at he
  have hdV : HasDerivAt (fun t=>V (line t)) (fderiv ℝ V z L) 0 := by
    have h : DifferentiableAt ℝ V z := hV
    have hd := h.hasFDerivAt
    rw [← h0] at hd
    have he := hd.comp_hasDerivAt 0 hline
    rwa [h0] at he
  have hcurve := refSectionLie_deriv (refSectionDifferentiable hg.smooth hq)
    (congrArg φ h0) (congrArg U h0) (congrArg V h0) hdφ hdU hdV
  have hF' : HasDerivAt (fun t=>F (line t)) (fderiv ℝ F z L) 0 := by
    have h : DifferentiableAt ℝ F z := hF
    have hd := h.hasFDerivAt
    rw [← h0] at hd
    have he := hd.comp_hasDerivAt 0 hline
    rwa [h0] at he
  have heq : (fun t=>sectionForm g (φ (line t)) (U (line t)) (V (line t)))=ᶠ[𝓝 0]
      fun t=>F (line t) := by
    have hmem : ∀ᶠ t : ℝ in 𝓝 0,line t∈c.chartHorizonDomain := hline.continuousAt.preimage_mem_nhds
      (by rw [h0];exact c.chartHorizonDomain_open.mem_nhds hz)
    filter_upwards [hmem] with t ht
    exact c.chartHorizonForm_basis hg.toGaussianNullVacuumData4 hΩ ht a b
  have hdF := (hcurve.congr_of_eventuallyEq heq.symm).unique hF'
  have ha := c.chartHorizonK_frame_deriv hk hg.tangent_k hz a
  have hb := c.chartHorizonK_frame_deriv hk hg.tangent_k hz b
  change fderiv ℝ U z L + fderiv ℝ φ z (angularLift (fderiv ℝ K z (e (angularIndex a))))=
    fderiv ℝ k q (U z) at ha
  change fderiv ℝ V z L + fderiv ℝ φ z (angularLift (fderiv ℝ K z (e (angularIndex b))))=
    fderiv ℝ k q (V z) at hb
  have hkill := hg.k_killing_section q hq (U z) (V z)
    (c.chartHorizonTangent_basis hz a) (c.chartHorizonTangent_basis hz b)
  rw [← ha,← hb,sectionForm_add_left,uniform_section_symm hg hq (U z) _,sectionForm_add_left,
    uniform_section_symm hg hq _ (U z),uniform_section_symm hg hq _ (U z)] at hkill
  have hfirst : sectionForm g q (fderiv ℝ φ z (angularLift (fderiv ℝ K z (e (angularIndex a))))) (V z)=
      ∑ j:Fin 3,D (angularIndex a) (fun x=>K x j) z*Q z j b := by
    have h := c.chartHorizonForm_pull hg.toGaussianNullVacuumData4 hΩ hz
      (fderiv ℝ K z (e (angularIndex a))) (Pi.single b 1)
    rw [horizonAngular_basis] at h
    have hK := ((c.chartHorizonAngularVector_smooth hk).contDiffAt
      (c.chartHorizonDomain_open.mem_nhds hz)).differentiableAt (by simp)
    have hd (j : Fin 3) : fderiv ℝ K z (e (angularIndex a)) j=D (angularIndex a) (fun x=>K x j) z := by
      have h := ((ContinuousLinearMap.proj j : (Fin 3→ℝ)→L[ℝ]ℝ).hasFDerivAt.comp z hK.hasFDerivAt).fderiv
      unfold D Coordinate.partialAlong
      exact (DFunLike.congr_fun h (e (angularIndex a))).symm
    simpa [dotProduct,Matrix.mulVec,Pi.single_apply,hd,φ,V,q,Q] using h
  have hsecond : sectionForm g q (U z) (fderiv ℝ φ z (angularLift (fderiv ℝ K z (e (angularIndex b)))))=
      ∑ j:Fin 3,Q z a j*D (angularIndex b) (fun x=>K x j) z := by
    have h := c.chartHorizonForm_pull hg.toGaussianNullVacuumData4 hΩ hz
      (Pi.single a 1) (fderiv ℝ K z (e (angularIndex b)))
    rw [horizonAngular_basis] at h
    have hK := ((c.chartHorizonAngularVector_smooth hk).contDiffAt
      (c.chartHorizonDomain_open.mem_nhds hz)).differentiableAt (by simp)
    have hd (j : Fin 3) : fderiv ℝ K z (e (angularIndex b)) j=D (angularIndex b) (fun x=>K x j) z := by
      have h := ((ContinuousLinearMap.proj j : (Fin 3→ℝ)→L[ℝ]ℝ).hasFDerivAt.comp z hK.hasFDerivAt).fderiv
      unfold D Coordinate.partialAlong
      exact (DFunLike.congr_fun h (e (angularIndex b))).symm
    simpa [dotProduct,Matrix.mulVec,Pi.single_apply,hd,φ,U,q,Q] using h
  rw [hfirst,hsecond] at hkill
  rw [horizonAngular_directional] at hdF
  change (∑ j:Fin 3,K z j*D (angularIndex j) F z)+_+_=0
  linarith [hdF,hkill]

/-- The same equation with the original angular metric on the actual
 radius-zero slice, not only its projected extension. -/
theorem horizonAngularKilling {Ω δ : ℝ} {g : MetricField} {Γ : E4→ℝ} {k : E4→E4}
    (hg : SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ : Ω≠0) {z : E}
    (hz : z∈c.spacetimeDomain) (h0 : z 1=0) (a b : Fin 3) :
    (∑ j:Fin 3,c.chartHorizonAngularVector k z j*D (angularIndex j)
      (fun x=>c.angularMetric g x a b) z)+
    (∑ j:Fin 3,D (angularIndex a) (fun x=>c.chartHorizonAngularVector k x j) z*c.angularMetric g z j b)+
    (∑ j:Fin 3,c.angularMetric g z a j*D (angularIndex b) (fun x=>c.chartHorizonAngularVector k x j) z)=0 := by
  have hz' : z∈c.chartHorizonDomain := by simpa [chartHorizonDomain,horizonProjectCLM_apply,h0] using hz
  have h := c.horizonAngularKilling_projected hg hΩ hz' a b
  have hd (j : Fin 3) : D (angularIndex j) (fun x=>c.chartHorizonAngularMetric g x a b) z=
      D (angularIndex j) (fun x=>c.angularMetric g x a b) z := by
    apply D_tangent_congr (c.chartHorizonDomain_open.inter c.spacetimeDomain_open)
      ((c.chartHorizonAngularMetric_smooth hg.toGaussianNullVacuumData4 a b).mono inter_subset_left)
      ((c.metric_smooth hg.toGaussianNullVacuumData4 (angularIndex a) (angularIndex b)).mono inter_subset_right)
      (fun x _ hx=>by simp [chartHorizonAngularMetric,angularMetric,hx]) ⟨hz',hz⟩ h0 (angularIndex_ne_radial j)
  simp_rw [hd] at h
  simpa only [chartHorizonAngularMetric,h0,zero_smul,sub_zero] using h

end NormalChart4
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
