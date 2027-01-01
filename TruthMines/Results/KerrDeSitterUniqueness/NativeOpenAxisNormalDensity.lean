/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisReflectedPotentials
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerRetainedDensity
import all TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisReflectedPotentials
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerRetainedDensity
import Mathlib.Tactic

/-! # The actual normal density on an ordinary open axis

The physical chart is translated along the axis and reflected with
the true inward sign at either pole. Its normal-first density is odd,
the physical potential even, and the original density equation
holds in the Euclidean coordinates. The inward derivative is the
exponential of the exact regular axis trace, without any moment or
good-set hypothesis.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped ContDiff Topology Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

def axisNormalSwap : E₂ → E₂ :=
  microscopicEuclidean ∘ cornerNormalOrbit false ∘ euclideanPlane

private theorem axisNormalSwap_apply (z : E₂) :
    axisNormalSwap z=microscopicEuclidean (z 1,z 0) := by
  simp [axisNormalSwap,cornerNormalOrbit_apply,cornerNormalOffset,cornerNormalSign,euclideanPlane_apply]

private theorem axisNormalSwap_smooth : ContDiff ℝ ∞ axisNormalSwap :=
  microscopicEuclidean_smooth.comp ((cornerNormalOrbit_smooth false).comp euclideanPlane.contDiff)

private theorem axisNormalSwap_packed (f : E₂ → ℝ) :
    (f∘axisNormalSwap)∘microscopicEuclidean=(f∘microscopicEuclidean)∘cornerNormalOrbit false := by
  funext p
  simp [axisNormalSwap,Function.comp_def,microscopicEuclidean_plane]

private theorem axisNormalSwap_partial0 {f : E₂ → ℝ} (hf : ContDiff ℝ ∞ f) (z : E₂) :
    partialDeriv 0 (f∘axisNormalSwap) z=partialDeriv 1 f (axisNormalSwap z) := by
  have H := retainedPacked_orbD_at
    ((hf.comp axisNormalSwap_smooth).differentiable (by simp) (microscopicEuclidean (euclideanPlane z))) 0
  rw [microscopicEuclidean_leftInv,axisNormalSwap_packed,cornerNormal_partial false
    ((hf.comp microscopicEuclidean_smooth).differentiable (by simp) _) 0] at H
  rw [← H]
  simpa [cornerNormalCoefficient,cornerNormalSign,cornerNormalSlot,axisNormalSwap,Function.comp_def]
    using retainedPacked_orbD_at (hf.differentiable (by simp)
      (microscopicEuclidean (cornerNormalOrbit false (euclideanPlane z)))) 1

private theorem axisNormalSwap_laplacian {f : E₂ → ℝ} (hf : ContDiff ℝ ∞ f) (z : E₂) :
    Δ (f∘axisNormalSwap) z=Δ f (axisNormalSwap z) := by
  have H := retainedPacked_laplacianOn (U:=univ) isOpen_univ
    (hf.comp axisNormalSwap_smooth).contDiffOn
    (show microscopicEuclidean (euclideanPlane z)∈(univ:Set E₂) by simp)
  rw [microscopicEuclidean_leftInv,axisNormalSwap_packed,
    cornerNormal_laplacian false (hf.comp microscopicEuclidean_smooth)] at H
  rw [← H]
  exact retainedPacked_laplacianOn (U:=univ) isOpen_univ hf.contDiffOn
    (show microscopicEuclidean (cornerNormalOrbit false (euclideanPlane z))∈(univ:Set E₂) by simp)

/-- The physical inward normal followed by the physical axial coordinate. -/
def nativeOpenAxisNormalChart (S : Space) (north : Bool) (c : ℝ) : E₂ → OrbitPlane :=
  nativeOpenAxisChart S north c ∘ axisNormalSwap

theorem nativeOpenAxisNormalChart_coords (S : Space) (north : Bool) (c : ℝ) (z : E₂) :
    nativeOpenAxisNormalChart S north c z=((c+z 1)/S.μ,if north then z 0 else Real.pi-z 0) := by
  change nativeOpenAxisChart S north c (axisNormalSwap z)=_
  rw [axisNormalSwap_apply,nativeOpenAxisChart_coords]
  rfl

theorem nativeOpenAxisNormalChart_smooth (S : Space) (north : Bool) (c : ℝ) :
    ContDiff ℝ ∞ (nativeOpenAxisNormalChart S north c) :=
  (nativeOpenAxisChart_smooth S north c).comp axisNormalSwap_smooth

def nativeOpenAxisNormalDensity (S : Space) (north : Bool) (c : ℝ) (z : E₂) : ℝ :=
  S.U (nativeOpenAxisNormalChart S north c z)*S.V (nativeOpenAxisNormalChart S north c z)

def nativeOpenAxisNormalPotential (S : Space) (north : Bool) (c : ℝ) (z : E₂) : ℝ :=
  2*S.Λ*Real.exp (2*S.a (nativeOpenAxisNormalChart S north c z))

theorem nativeOpenAxisNormalDensity_smooth (S : Space) (north : Bool) (c : ℝ) :
    ContDiff ℝ ∞ (nativeOpenAxisNormalDensity S north c) :=
  ((U_smooth S).comp (nativeOpenAxisNormalChart_smooth S north c)).mul
    ((V_smooth S).comp (nativeOpenAxisNormalChart_smooth S north c))

theorem nativeOpenAxisNormalPotential_smooth (S : Space) (north : Bool) (c : ℝ) :
    ContDiff ℝ ∞ (nativeOpenAxisNormalPotential S north c) :=
  contDiff_const.mul (Real.contDiff_exp.comp
    (contDiff_const.mul (S.a_smooth.comp (nativeOpenAxisNormalChart_smooth S north c))))

theorem nativeOpenAxisNormalDensity_odd (S : Space) (north : Bool) (c x t : ℝ) :
    nativeOpenAxisNormalDensity S north c (microscopicEuclidean (-x,t)) =
      -nativeOpenAxisNormalDensity S north c (microscopicEuclidean (x,t)) := by
  unfold nativeOpenAxisNormalDensity
  rw [nativeOpenAxisNormalChart_coords,nativeOpenAxisNormalChart_coords]
  change S.U ((c+t)/S.μ,if north then -x else Real.pi- -x)*
    S.V ((c+t)/S.μ,if north then -x else Real.pi- -x)=
    -(S.U ((c+t)/S.μ,if north then x else Real.pi-x)*
      S.V ((c+t)/S.μ,if north then x else Real.pi-x))
  cases north
  · rw [show Real.pi- -x=2*Real.pi-(Real.pi-x) by ring]
    have hu := (S.u₀_reflected ((c+t)/S.μ) (Real.pi-x)).2.2.2
    have hv := (S.v₀_reflected ((c+t)/S.μ) (Real.pi-x)).2.2.2
    simp [TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.U,
      TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V,hu,hv,Real.sin_sub]
  · simp [TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.U,
      TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V,
      (S.u₀_reflected ((c+t)/S.μ) x).2.2.1,
      (S.v₀_reflected ((c+t)/S.μ) x).2.2.1]

theorem nativeOpenAxisNormalPotential_even (S : Space) (north : Bool) (c x t : ℝ) :
    nativeOpenAxisNormalPotential S north c (microscopicEuclidean (-x,t)) =
      nativeOpenAxisNormalPotential S north c (microscopicEuclidean (x,t)) := by
  unfold nativeOpenAxisNormalPotential
  rw [nativeOpenAxisNormalChart_coords,nativeOpenAxisNormalChart_coords]
  change 2*S.Λ*Real.exp (2*S.a ((c+t)/S.μ,if north then -x else Real.pi- -x))=
    2*S.Λ*Real.exp (2*S.a ((c+t)/S.μ,if north then x else Real.pi-x))
  cases north
  · simp [show Real.pi- -x=2*Real.pi-(Real.pi-x) by ring,
      (S.a_reflected ((c+t)/S.μ) (Real.pi-x)).2.2.2]
  · simp [(S.a_reflected ((c+t)/S.μ) x).2.2.1]

theorem nativeOpenAxisNormalDensity_equation (S : Space) (T : GlobalTwist S)
    (north : Bool) (c : ℝ) (z : E₂) :
    Δ (nativeOpenAxisNormalDensity S north c) z=
      -(nativeOpenAxisNormalPotential S north c z*nativeOpenAxisNormalDensity S north c z) := by
  let R : OrbitPlane→ℝ := fun p=>S.U p*S.V p
  let g := physicalTargetScalar S R∘nativeOpenAxisAffine north c
  have hR : ContDiff ℝ ∞ R := (U_smooth S).mul (V_smooth S)
  have hP : ContDiff ℝ ∞ (physicalTargetScalar S R) :=
    hR.comp (physicalTargetPoint_smooth S)
  have hg : ContDiff ℝ ∞ g := hP.comp (polarAffine_smooth _ _ _)
  change Δ (g∘axisNormalSwap) z=_
  rw [axisNormalSwap_laplacian hg]
  change Δ (physicalTargetScalar S R∘nativeOpenAxisAffine north c) (axisNormalSwap z)=_
  unfold nativeOpenAxisAffine
  rw [polarAffine_laplacian _ _ _ hP.contDiffAt,
    physicalTargetScalar_laplacian_at S hR.contDiffAt,
    laplacian_eq_dsum S.μ hR.contDiffAt]
  let p := nativeOpenAxisNormalChart S north c z
  have H := actualTargetRho_equation_all S T p
  change laplacian S.μ (actualTargetBackground S T).ρ p+
    2*targetPotential (actualTargetBackground S T) p*(actualTargetBackground S T).ρ p=0 at H
  rw [actualTargetRho_eq,actualTargetPotential_eq] at H
  change laplacian S.μ R p= -(2*S.Λ*Real.exp (2*S.a p)*R p)
  linarith only [H]

/-- Inward normal derivative in the physical coordinates, including
the sign reversal at the southern axis. -/
theorem nativeOpenAxisNormalDensity_edge_deriv (S : Space) (north : Bool) (c s : ℝ) :
    partialDeriv 0 (nativeOpenAxisNormalDensity S north c) (microscopicEuclidean (0,s)) =
      S.U ((c+s)/S.μ,if north then 0 else Real.pi)*
        S.v₀ ((c+s)/S.μ,if north then 0 else Real.pi) := by
  let R : OrbitPlane→ℝ := fun p=>S.U p*S.V p
  let g := physicalTargetScalar S R∘nativeOpenAxisAffine north c
  let z := microscopicEuclidean (0,s)
  let p := ((c+s)/S.μ,if north then 0 else Real.pi)
  have hR : ContDiff ℝ ∞ R := (U_smooth S).mul (V_smooth S)
  have hP : ContDiff ℝ ∞ (physicalTargetScalar S R) :=
    hR.comp (physicalTargetPoint_smooth S)
  have hg : ContDiff ℝ ∞ g := hP.comp (polarAffine_smooth _ _ _)
  change partialDeriv 0 (g∘axisNormalSwap) z=_
  rw [axisNormalSwap_partial0 hg]
  change partialDeriv 1 (physicalTargetScalar S R∘nativeOpenAxisAffine north c) (axisNormalSwap z)=_
  unfold nativeOpenAxisAffine
  rw [polarAffine_partial _ _ _ (hP.differentiable (by simp) _) 1,
    physicalTargetScalar_partial S (hR.differentiable (by simp) _) 1]
  have hp : nativeOpenAxisNormalChart S north c z=p := by
    rw [nativeOpenAxisNormalChart_coords]
    cases north <;> simp [z,p,microscopicEuclidean]
  change polarSign (!north) 1*d S.μ 1 R (nativeOpenAxisNormalChart S north c z)=_
  rw [hp,d1]
  change polarSign (!north) 1*orbD 1 R p=S.U p*S.v₀ p
  dsimp [R]
  rw [orbD_mul (U_smooth S) (V_smooth S),V_dy]
  have hs : Real.sin p.2=0 := by cases north <;> simp [p]
  have hv : S.V p=0 := by
    change Real.sin p.2*S.v₀ p=0
    rw [hs,zero_mul]
  rw [hv,hs]
  cases north <;> simp [polarSign,p]

theorem nativeOpenAxisNormalDensity_edge_pos (S : Space) (north : Bool) (c s : ℝ)
    (hx : 0<c+s) (hx' : c+s<S.μ*Real.pi) :
    0<partialDeriv 0 (nativeOpenAxisNormalDensity S north c) (microscopicEuclidean (0,s)) := by
  rw [nativeOpenAxisNormalDensity_edge_deriv]
  exact mul_pos (mul_pos (Real.sin_pos_of_pos_of_lt_pi (div_pos hx S.μ_pos)
    ((div_lt_iff₀ S.μ_pos).mpr (by linarith))) (uProfile_pos S _)) (vProfile_pos S _)

/-- The genuine regular axis potential is the logarithm of the inward
derivative, on either open axis. -/
theorem nativeOpenAxisNormalDensity_trace (S : Space) (T : GlobalTwist S)
    (north : Bool) (c B s : ℝ) (hx : 0<c+s) (hx' : c+s<S.μ*Real.pi) :
    Real.exp (nativeOpenAxisReflectedW S T north c B (microscopicEuclidean (s,0)))=
      partialDeriv 0 (nativeOpenAxisNormalDensity S north c) (microscopicEuclidean (0,s)) := by
  let p := ((c+s)/S.μ,if north then 0 else Real.pi)
  have hx₀ : (c+s)/S.μ∈Ioo 0 Real.pi :=
    ⟨div_pos hx S.μ_pos,(div_lt_iff₀ S.μ_pos).mpr (by linarith)⟩
  have hp : nativeOpenAxisChart S north c (microscopicEuclidean (s,0))=p := by
    rw [nativeOpenAxisChart_coords]
    cases north <;> simp [p,microscopicEuclidean]
  have hU : 0<S.U p :=
    mul_pos (Real.sin_pos_of_pos_of_lt_pi hx₀.1 hx₀.2) (uProfile_pos S p)
  have hs : Real.sin p.2=0 := by cases north <;> simp [p]
  have hc : |Real.cos p.2|=1 := by cases north <;> simp [p]
  have hv : S.V p=0 := by
    change Real.sin p.2*S.v₀ p=0
    rw [hs,zero_mul]
  have hrate : |d S.μ 1 (actualTargetBackground S T).ρ p|=S.U p*S.v₀ p := by
    rw [actualTargetRho_eq,d1]
    change |orbD 1 (fun w=>S.U w*S.V w) p|=_
    rw [orbD_mul (U_smooth S) (V_smooth S),hv,V_dy,hs]
    simp only [mul_zero,zero_add,zero_mul,add_zero,abs_mul,abs_of_pos hU,hc,
      abs_of_pos (vProfile_pos S p),one_mul]
  change Real.exp (nativeAxisSquarePotential S T north (axisSquareEta B)
    (nativeOpenAxisChart S north c (microscopicEuclidean (s,0))))=_
  rw [hp,(nativeAxisSquarePotential_axis_trace S T north (axisSquareEta B) hx₀).2.2,
    hrate,Real.exp_log (mul_pos hU (vProfile_pos S p)),nativeOpenAxisNormalDensity_edge_deriv]

private theorem openAxisNormal_ball_bounds {y h : ℝ} {z : E₂}
    (hz : z∈ball (microscopicEuclidean (0,y)) (h/2)) :
    |z 0|<h/2 ∧ |z 1-y|<h/2 := by
  let p := microscopicEuclidean (0,y)
  have H : ‖z-p‖<h/2 := by simpa [p,mem_ball,dist_eq_norm] using hz
  have H₀ := (microscopic_coordinate_abs_le (z-p) 0).trans_lt H
  have H₁ := (microscopic_coordinate_abs_le (z-p) 1).trans_lt H
  change |z 0-p 0|<_ at H₀
  change |z 1-p 1|<_ at H₁
  have hp₀ : p 0=0 := rfl
  have hp₁ : p 1=y := rfl
  rw [hp₀,sub_zero] at H₀
  rw [hp₁] at H₁
  exact ⟨H₀,H₁⟩

/-- Actual local reflected density data at an ordinary regular axis.
The positive-side disk lies strictly between the horizons. -/
theorem nativeOpenAxis_retainedOddDensityData (S : Space) (T : GlobalTwist S)
    (north : Bool) (c : ℝ) {y h : ℝ} (hh : 0<h) (hπ : h≤Real.pi/2)
    (hx : 0<c+y-h) (hx' : c+y+h<S.μ*Real.pi) :
    RetainedOddDensityData (nativeOpenAxisNormalDensity S north c)
      (nativeOpenAxisNormalPotential S north c) y h := by
  refine ⟨(nativeOpenAxisNormalDensity_smooth S north c).contDiffOn,
    (nativeOpenAxisNormalPotential_smooth S north c).contDiffOn,
    fun x t _=>nativeOpenAxisNormalDensity_odd S north c x t,
    fun x t _=>nativeOpenAxisNormalPotential_even S north c x t,?_,?_,?_,?_⟩
  · intro z hz hpos
    obtain ⟨H₀,H₁⟩ := openAxisNormal_ball_bounds hz
    rw [abs_of_pos hpos] at H₀
    have H₁' := abs_lt.mp H₁
    have hp : nativeOpenAxisNormalChart S north c z∈Exterior := by
      rw [nativeOpenAxisNormalChart_coords]
      refine ⟨⟨div_pos (by linarith) S.μ_pos,
        (div_lt_iff₀ S.μ_pos).mpr (by linarith)⟩,?_⟩
      cases north <;> simp <;> constructor <;> linarith [Real.pi_pos]
    exact mul_pos (U_pos S hp) (V_pos S hp)
  · intro z hz he
    have H := abs_lt.mp (openAxisNormal_ball_bounds hz).2
    have E : z=microscopicEuclidean (0,z 1) := by
      calc
        z=microscopicEuclidean (euclideanPlane z) := (microscopicEuclidean_leftInv z).symm
        _=microscopicEuclidean (0,z 1) := by rw [euclideanPlane_apply,he]
    rw [E]
    exact nativeOpenAxisNormalDensity_edge_pos S north c (z 1) (by linarith) (by linarith)
  · intro z _ _
    exact nativeOpenAxisNormalDensity_equation S T north c z
  · intro z _
    exact mul_nonneg (mul_nonneg (by norm_num) S.Λ_pos.le) (Real.exp_pos _).le

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
