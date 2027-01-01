/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisNormalDensity
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerCurrentBounds
import all TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisReflectedPotentials
import all TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisNormalDensity
import Mathlib.Tactic

/-! # The actual matched conserved current at an ordinary open axis

The physical longitudinal translation and signed inward normal form
an orthogonal affine map. The native physical current is pulled to
these coordinates and divided by the genuine matching density scale.
Its divergence and boundary normal component are exact. The
pointwise norm estimate has the same matched density and gradient;
no annular mass or semicircle bound is asserted.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped ContDiff Topology BigOperators
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- The normal sign of the physical open-axis chart, with the longitudinal
coordinate first. -/
def openAxisCurrentSign (north : Bool) (i : Fin 2) : ℝ :=
  if i=0 then 1 else if north then 1 else -1

theorem openAxisCurrentSign_sq (north : Bool) (i : Fin 2) :
    (openAxisCurrentSign north i)^2=1 := by
  cases north <;> fin_cases i <;> norm_num [openAxisCurrentSign]

/-- Exact physical partial derivative, including the southern inward sign. -/
theorem nativeOpenAxisChart_partial (S : Space) (north : Bool) (c : ℝ)
    {f : OrbitPlane→ℝ} {z : E₂} (hf : DifferentiableAt ℝ f (nativeOpenAxisChart S north c z))
    (i : Fin 2) : partialDeriv i (f∘nativeOpenAxisChart S north c) z=
      openAxisCurrentSign north i*d S.μ i f (nativeOpenAxisChart S north c z) := by
  have hf' : DifferentiableAt ℝ f (physicalTargetPoint S (nativeOpenAxisAffine north c z)) := hf
  have hg : DifferentiableAt ℝ (physicalTargetScalar S f) (nativeOpenAxisAffine north c z) :=
    hf'.comp _ ((physicalTargetPoint_smooth S).differentiable (by simp) _)
  change partialDeriv i (physicalTargetScalar S f∘nativeOpenAxisAffine north c) z=_
  unfold nativeOpenAxisAffine at hg hf' ⊢
  rw [polarAffine_partial _ _ _ hg,physicalTargetScalar_partial S hf']
  cases north <;> fin_cases i <;> simp [polarSign,openAxisCurrentSign,nativeOpenAxisChart,nativeOpenAxisAffine]

private theorem axisChart_gradient_norm (S : Space) (north : Bool) (c : ℝ)
    {f : OrbitPlane→ℝ} {z : E₂} (hf : DifferentiableAt ℝ f (nativeOpenAxisChart S north c z)) :
    ‖planarGradient (f∘nativeOpenAxisChart S north c) z‖=
      currentNorm (fun i=>d S.μ i f) (nativeOpenAxisChart S north c z) := by
  rw [PiLp.norm_eq_of_L2,currentNorm_eq]
  simp only [planarGradient,PiLp.toLp_apply,Real.norm_eq_abs,sq_abs]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [nativeOpenAxisChart_partial S north c hf,mul_pow,openAxisCurrentSign_sq,one_mul]

private theorem axisCurrentNorm_scale (k : ℝ) (F : Fin 2→OrbitPlane→ℝ) (p : OrbitPlane) :
    currentNorm (fun i w=>k*F i w) p=|k| * currentNorm F p := by
  rw [currentNorm_eq,currentNorm_eq]
  simp only [Fin.sum_univ_two]
  rw [show (k*F 0 p)^2+(k*F 1 p)^2=k^2*((F 0 p)^2+(F 1 p)^2) by ring,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]

/-- Matched density and lapse logarithm in the same actual chart. -/
def nativeOpenAxisMatchedDensity (S : Space) (north : Bool) (c m : ℝ) : E₂→ℝ :=
  (fun p=> (Real.exp m)⁻¹*nativeCurrentDensity S p)∘nativeOpenAxisChart S north c

def nativeOpenAxisMatchedLogLapse (S : Space) (north : Bool) (c m : ℝ) : E₂→ℝ :=
  (fun p=>Real.log (S.U p)-m/2)∘nativeOpenAxisChart S north c

def nativeOpenAxisMatchedCurrent (S : Space) (T : GlobalTwist S) (north : Bool)
    (c m : ℝ) (z : E₂) : E₂ :=
  let p:=nativeOpenAxisChart S north c z
  let k:=(Real.exp m)⁻¹
  microscopicEuclidean (openAxisCurrentSign north 0*(k*nativeAxisConserved S T north 0 p),
    openAxisCurrentSign north 1*(k*nativeAxisConserved S T north 1 p))

theorem nativeOpenAxisMatchedCurrent_component (S : Space) (T : GlobalTwist S)
    (north : Bool) (c m : ℝ) (z : E₂) (i : Fin 2) :
    nativeOpenAxisMatchedCurrent S T north c m z i=
      openAxisCurrentSign north i*((Real.exp m)⁻¹*nativeAxisConserved S T north i
        (nativeOpenAxisChart S north c z)) := by
  fin_cases i <;> rfl

theorem nativeOpenAxisMatchedDensity_smooth (S : Space) (north : Bool) (c m : ℝ) :
    ContDiff ℝ ∞ (nativeOpenAxisMatchedDensity S north c m) :=
  (contDiff_const.mul (nativeCurrentDensity_smooth S)).comp (nativeOpenAxisChart_smooth S north c)

private theorem nativeOpenAxisCurrent_chart_regular (S : Space) (T : GlobalTwist S)
    (north : Bool) (c : ℝ) {z : E₂} (hz : z∈nativeOpenAxisChartDomain S c Real.pi)
    (i : Fin 2) : ContDiffAt ℝ ∞ (nativeAxisConserved S T north i)
      (nativeOpenAxisChart S north c z) := by
  let p:=nativeOpenAxisChart S north c z
  have hx:p.1∈Ioo (0:ℝ) Real.pi:=by
    rw [show p.1=(c+z 0)/S.μ by dsimp [p];rw [nativeOpenAxisChart_coords]]
    exact ⟨div_pos hz.1 S.μ_pos,(div_lt_iff₀ S.μ_pos).mpr (by linarith [hz.2.1])⟩
  have hcos:=Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg (z 1)) (le_refl Real.pi) hz.2.2
  rw [Real.cos_pi,Real.cos_abs] at hcos
  have hden:1+relativeAxisSign north*Real.cos p.2≠0:=by
    rw [show p.2=(if north then z 1 else Real.pi-z 1) by dsimp [p];rw [nativeOpenAxisChart_coords]]
    cases north <;> simp [relativeAxisSign,Real.cos_pi_sub] <;> linarith
  have hu:0<S.U p:=mul_pos (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2) (uProfile_pos S p)
  exact nativeEdgeConserved_smoothAt_regular S T north false (vProfile_pos S p).ne' hden hu.ne' i

private theorem nativeOpenAxisMatchedCurrent_smoothAt_of (S : Space) (T : GlobalTwist S)
    (north : Bool) (c m : ℝ) {z : E₂}
    (h : ∀i,ContDiffAt ℝ ∞ (nativeAxisConserved S T north i) (nativeOpenAxisChart S north c z)) :
    ContDiffAt ℝ ∞ (nativeOpenAxisMatchedCurrent S T north c m) z := by
  have hc := (nativeOpenAxisChart_smooth S north c).contDiffAt (x:=z)
  have H (i : Fin 2) : ContDiffAt ℝ ∞
      (fun w=>openAxisCurrentSign north i*((Real.exp m)⁻¹*
        nativeAxisConserved S T north i (nativeOpenAxisChart S north c w))) z :=
    contDiffAt_const.mul (contDiffAt_const.mul ((h i).comp z hc))
  unfold nativeOpenAxisMatchedCurrent
  exact microscopicEuclidean_smooth.contDiffAt.comp z ((H 0).prodMk (H 1))

theorem nativeOpenAxisMatchedCurrent_smoothAt (S : Space) (T : GlobalTwist S)
    (north : Bool) (c m : ℝ) {z : E₂} (hz : z∈nativeOpenAxisChartDomain S c Real.pi) :
    ContDiffAt ℝ ∞ (nativeOpenAxisMatchedCurrent S T north c m) z :=
  nativeOpenAxisMatchedCurrent_smoothAt_of S T north c m
    (nativeOpenAxisCurrent_chart_regular S T north c hz)

/-- Orthogonal affine transport preserves the genuine Euclidean divergence
of the matched physical conserved current. -/
theorem nativeOpenAxisMatchedCurrent_divergence (S : Space) (T : GlobalTwist S)
    (north : Bool) (c m : ℝ) {z : E₂} (hz : nativeOpenAxisChart S north c z∈Exterior) :
    TruthMines.Core.Topology.BrouwerDegree.divergence
      (nativeOpenAxisMatchedCurrent S T north c m) z=0 := by
  let p:=nativeOpenAxisChart S north c
  let K:=nativeAxisConserved S T north
  let G:=nativeOpenAxisMatchedCurrent S T north c m
  let k:=(Real.exp m)⁻¹
  let J:Fin 2→OrbitPlane→ℝ:=fun i w=>openAxisCurrentSign north i*(k*K i w)
  have hK(i:Fin 2):ContDiffAt ℝ ∞ (K i) (p z):=
    nativeEdgeConserved_smoothAt_regular S T north false (vProfile_pos S _).ne'
      (by
        have h:=hz.2
        have H:=Real.sin_sq_add_cos_sq (p z).2
        have Hsin:=Real.sin_pos_of_pos_of_lt_pi h.1 h.2
        cases north <;> simp [relativeAxisSign] <;> intro he <;> nlinarith)
      (U_pos S hz).ne' i
  have hG:=nativeOpenAxisMatchedCurrent_smoothAt_of S T north c m hK
  have hJ(i:Fin 2):DifferentiableAt ℝ (J i) (p z):=
    ((contDiffAt_const.mul (contDiffAt_const.mul (hK i)))).differentiableAt (by simp)
  change TruthMines.Core.Topology.BrouwerDegree.divergence G z=0
  rw [TruthMines.Core.Topology.BrouwerDegree.divergence_eq_sum_fderiv_coord (hG.differentiableAt (by simp))]
  have E(i:Fin 2):(fun w=>G w i)=J i∘p:=
    funext fun w=>nativeOpenAxisMatchedCurrent_component S T north c m w i
  change (∑ i:Fin 2,partialDeriv i (fun w=>G w i) z)=0
  have hpartial (i:Fin 2):partialDeriv i (J i∘p) z=
      openAxisCurrentSign north i*d S.μ i (J i) (p z):=
    nativeOpenAxisChart_partial S north c (hJ i) i
  simp_rw [E,hpartial]
  have hD(i:Fin 2):openAxisCurrentSign north i*d S.μ i (J i) (p z)=k*d S.μ i (K i) (p z):=by
    unfold J
    rw [d_scale S.μ i _ ((contDiffAt_const.mul (hK i)).differentiableAt (by simp)),
      d_scale S.μ i _ ((hK i).differentiableAt (by simp))]
    have hs:=openAxisCurrentSign_sq north i
    calc _=(openAxisCurrentSign north i)^2*(k*d S.μ i (K i) (p z)):=by ring
         _=_:=by rw [hs,one_mul]
  simp_rw [hD]
  rw [←Finset.mul_sum]
  change k*divergence S.μ K (p z)=0
  rw [nativeAxisConserved_divergence S T north hz,mul_zero]

/-- Norm of the actual current, with the same density normalization. -/
theorem nativeOpenAxisMatchedCurrent_norm (S : Space) (T : GlobalTwist S)
    (north : Bool) (c m : ℝ) (z : E₂) :
    ‖nativeOpenAxisMatchedCurrent S T north c m z‖=
      (Real.exp m)⁻¹*currentNorm (nativeAxisConserved S T north) (nativeOpenAxisChart S north c z) := by
  rw [PiLp.norm_eq_of_L2]
  simp only [Real.norm_eq_abs,sq_abs,nativeOpenAxisMatchedCurrent_component,mul_pow,openAxisCurrentSign_sq,one_mul]
  rw [←Finset.mul_sum,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (inv_nonneg.mpr (Real.exp_pos _).le),currentNorm_eq]

/-- At a genuine open-axis diameter the corrected current is the whole
matched density gradient. The inward component equals the exact
exponentiated regular trace in the matched normalization. -/
theorem nativeOpenAxisMatchedCurrent_edge (S : Space) (T : GlobalTwist S)
    (north : Bool) (c m B s : ℝ) (hx : 0<c+s) (hx' : c+s<S.μ*Real.pi) :
    let z:=microscopicEuclidean (s,0)
    let G:=nativeOpenAxisMatchedCurrent S T north c m
    let R:=nativeOpenAxisMatchedDensity S north c m
    ContDiffAt ℝ ∞ G z ∧
      (∀i,G z i=partialDeriv i R z) ∧
      G z 1=Real.exp (nativeOpenAxisReflectedW S T north c B z-m) ∧ 0<G z 1 := by
  let z:=microscopicEuclidean (s,0)
  let G:=nativeOpenAxisMatchedCurrent S T north c m
  let R:=nativeOpenAxisMatchedDensity S north c m
  let p:=nativeOpenAxisChart S north c z
  let k:=(Real.exp m)⁻¹
  have hx₀ : (c+s)/S.μ∈Ioo 0 Real.pi :=
    ⟨div_pos hx S.μ_pos,(div_lt_iff₀ S.μ_pos).mpr (by linarith)⟩
  have hp:p=((c+s)/S.μ,if north then 0 else Real.pi):=by
    dsimp [p,z]
    rw [nativeOpenAxisChart_coords]
    cases north <;> simp [microscopicEuclidean]
  have H(i:Fin 2):ContDiffAt ℝ ∞ (nativeAxisConserved S T north i) p∧
      nativeAxisConserved S T north i p=d S.μ i (nativeCurrentDensity S) p:=by
    rw [hp]
    have h:=nativeAxisCurrent_open_axis S T north hx₀ i
    exact ⟨h.2.1,h.2.2.2⟩
  have hG:ContDiffAt ℝ ∞ G z:=nativeOpenAxisMatchedCurrent_smoothAt_of S T north c m (fun i=>(H i).1)
  have he(i:Fin 2):G z i=partialDeriv i R z:=by
    rw [nativeOpenAxisMatchedCurrent_component,(H i).2]
    change openAxisCurrentSign north i*(k*d S.μ i (nativeCurrentDensity S) p)=_
    rw [show R=(fun w=>k*nativeCurrentDensity S w)∘nativeOpenAxisChart S north c from rfl,
      nativeOpenAxisChart_partial S north c
        ((contDiffAt_const.mul (nativeCurrentDensity_smooth S).contDiffAt).differentiableAt (by simp)),
      d_scale S.μ i k ((nativeCurrentDensity_smooth S).differentiable (by simp) p)]
  have hraw:ContDiff ℝ ∞ (nativeCurrentDensity S∘nativeOpenAxisChart S north c):=
    (nativeCurrentDensity_smooth S).comp (nativeOpenAxisChart_smooth S north c)
  have hnormal:partialDeriv 0 (nativeOpenAxisNormalDensity S north c) (microscopicEuclidean (0,s))=
      partialDeriv 1 (nativeCurrentDensity S∘nativeOpenAxisChart S north c) z:=by
    change partialDeriv 0 ((nativeCurrentDensity S∘nativeOpenAxisChart S north c)∘axisNormalSwap)
      (microscopicEuclidean (0,s))=_
    rw [axisNormalSwap_partial0 hraw,axisNormalSwap_apply]
    rfl
  have hscaled:partialDeriv 1 R z=k*partialDeriv 1 (nativeCurrentDensity S∘nativeOpenAxisChart S north c) z:=by
    change partialDeriv 1 (fun w=>k*(nativeCurrentDensity S∘nativeOpenAxisChart S north c) w) z=_
    unfold partialDeriv
    rw [((hraw.differentiable (by simp) z).hasFDerivAt.const_mul k).fderiv]
    rfl
  have hflux:G z 1=Real.exp (nativeOpenAxisReflectedW S T north c B z-m):=by
    rw [he 1,hscaled,←hnormal,←nativeOpenAxisNormalDensity_trace S T north c B s hx hx',Real.exp_sub]
    change k*Real.exp (nativeOpenAxisReflectedW S T north c B z)=_
    simp [k,div_eq_mul_inv,mul_comm]
  exact ⟨hG,he,hflux,by rw [hflux];exact Real.exp_pos _⟩

/-- The literal norm inequality (4.9) in the matched physical chart. -/
theorem nativeOpenAxisMatchedCurrent_norm_le (S : Space) (T : GlobalTwist S)
    (north : Bool) (c m : ℝ) {z : E₂} (hz : nativeOpenAxisChart S north c z∈Exterior) :
    let p:=nativeOpenAxisChart S north c z
    let R:=nativeOpenAxisMatchedDensity S north c m
    let a:=nativeOpenAxisMatchedLogLapse S north c m
    let b:=nativeAxisNormalizedTwist S T north p
    ‖nativeOpenAxisMatchedCurrent S T north c m z‖≤
      ‖planarGradient R z‖+2*R z*(‖planarGradient a z‖+
        |b| * Real.sqrt (targetTwistEnergy S.μ (actualTargetBackground S T) p)) := by
  let p:=nativeOpenAxisChart S north c z
  let R:=nativeOpenAxisMatchedDensity S north c m
  let a:=nativeOpenAxisMatchedLogLapse S north c m
  let b:=nativeAxisNormalizedTwist S T north p
  let k:=(Real.exp m)⁻¹
  let g:OrbitPlane→ℝ:=fun w=>Real.log (S.U w)
  have hk:0<k:=inv_pos.mpr (Real.exp_pos _)
  have hg:DifferentiableAt ℝ g p:=((U_smooth S).contDiffAt.log (U_pos S hz).ne').differentiableAt (by simp)
  have hR:‖planarGradient R z‖=k*currentNorm (fun i=>d S.μ i (nativeCurrentDensity S)) p:=by
    unfold R nativeOpenAxisMatchedDensity
    rw [axisChart_gradient_norm S north c
      ((contDiffAt_const.mul (nativeCurrentDensity_smooth S).contDiffAt).differentiableAt (by simp))]
    have H (i:Fin 2):d S.μ i (fun w=>k*nativeCurrentDensity S w) p=
        k*d S.μ i (nativeCurrentDensity S) p:=
      d_scale S.μ i k ((nativeCurrentDensity_smooth S).differentiable (by simp) p)
    change currentNorm (fun i=>d S.μ i (fun w=>k*nativeCurrentDensity S w)) p=_
    calc
      _=currentNorm (fun i w=>k*d S.μ i (nativeCurrentDensity S) w) p:=by
        rw [currentNorm_eq,currentNorm_eq,Fin.sum_univ_two,Fin.sum_univ_two,H 0,H 1]
      _=_:=by rw [axisCurrentNorm_scale,abs_of_pos hk]
  have ha:‖planarGradient a z‖=currentNorm (fun i=>d S.μ i g) p:=by
    change ‖planarGradient ((fun w=>g w-m/2)∘nativeOpenAxisChart S north c) z‖=_
    rw [axisChart_gradient_norm S north c (hg.sub_const _)]
    have E(i:Fin 2):d S.μ i (fun w=>g w-m/2) p=d S.μ i g p:=by
      unfold d directional
      rw [hg.hasFDerivAt.sub_const _ |>.fderiv]
    rw [currentNorm_eq,currentNorm_eq,Fin.sum_univ_two,Fin.sum_univ_two,E 0,E 1]
  have hnative:=nativeAxisConserved_norm_le S T north hz (le_refl |b|)
  change ‖nativeOpenAxisMatchedCurrent S T north c m z‖≤
    ‖planarGradient R z‖+2*R z*(‖planarGradient a z‖+
      |b| * Real.sqrt (targetTwistEnergy S.μ (actualTargetBackground S T) p))
  rw [nativeOpenAxisMatchedCurrent_norm,hR,ha,show R z=k*nativeCurrentDensity S p from rfl]
  exact (mul_le_mul_of_nonneg_left hnative hk.le).trans_eq (by ring)

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
