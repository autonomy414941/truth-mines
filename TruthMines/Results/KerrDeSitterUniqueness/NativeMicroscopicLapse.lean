/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeMicroscopicStripSequences
public import TruthMines.Results.KerrDeSitterUniqueness.HorizonSurfaceGravity
import all TruthMines.Results.KerrDeSitterUniqueness.NativeMicroscopicStripEquations
import Mathlib.Tactic

/-! # The normalized microscopic lapse

The genuine area function is odd across the two horizons, and
the physical Einstein lapse equation extends by signed periodicity.
Its rescaled equation and actual inward derivatives are those of
(6.16)--(6.17). The gravity normalization uses the larger of the two
strictly positive surface gravities. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped ContDiff Topology BigOperators Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
namespace TruthMines.Results.KerrDeSitterUniqueness

theorem actualTargetRho_eq (S : Space) (T : GlobalTwist S) :
    (actualTargetBackground S T).ρ=fun p=>S.U p*S.V p :=
  nativeRegularFields_rho S T

theorem actualTargetRho_signed (S : Space) (T : GlobalTwist S) :
    SignedPeriodic (actualTargetBackground S T).ρ (-1) (-1) := by
  have U := sinX_signed.mul (SignedPeriodic.of_reflected S.u₀_smooth S.u₀_reflected)
  have V := sinY_signed.mul (SignedPeriodic.of_reflected S.v₀_smooth S.v₀_reflected)
  rw [actualTargetRho_eq]
  simpa only [TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.U,
    TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V,one_mul,mul_one] using U.mul V

private theorem lapse_lap_signed (S : Space) {f : OrbitPlane→ℝ} {sx sy : ℝ}
    (h : SignedPeriodic f sx sy) :
    SignedPeriodic (fun p=>lap S.μ f p) sx sy := by
  have a : SignedPeriodic (orbD 0 (orbD 0 f)) sx sy := by simpa only [neg_neg] using h.derivX.derivX
  have b : SignedPeriodic (orbD 1 (orbD 1 f)) sx sy := by simpa only [neg_neg] using h.derivY.derivY
  change SignedPeriodic (fun p=>S.μ⁻¹^2*orbD 0 (orbD 0 f) p+orbD 1 (orbD 1 f) p) sx sy
  exact (by simpa only [one_mul] using (SignedPeriodic.const (S.μ⁻¹^2)).mul a :
    SignedPeriodic (fun p=>S.μ⁻¹^2*orbD 0 (orbD 0 f) p) sx sy).add b

theorem actualTargetPotential_eq (S : Space) (T : GlobalTwist S) (p : OrbitPlane) :
    targetPotential (actualTargetBackground S T) p=S.Λ*Real.exp (2*S.a p) := by
  let A := actualTargetBackground S T
  change S.Λ*Real.exp (2*(A.p p+S.a p-A.p p))=_
  congr 2
  ring

/-- The actual area residual vanishes on the entire reflected plane. -/
theorem actualTargetRho_equation_all (S : Space) (T : GlobalTwist S) (p : OrbitPlane) :
    let A := actualTargetBackground S T
    laplacian S.μ A.ρ p+2*targetPotential A p*A.ρ p=0 := by
  let A := actualTargetBackground S T
  let F := fun p=>lap S.μ A.ρ p+(2*S.Λ*Real.exp (2*S.a p))*A.ρ p
  have hs := actualTargetRho_signed S T
  have w := SignedPeriodic.of_reflected S.a_smooth S.a_reflected
  have e : SignedPeriodic (fun p=>Real.exp (2*S.a p)) 1 1 :=
    exp_even_signed (by simpa only [one_mul] using (SignedPeriodic.const 2).mul w)
  have h1 := ((SignedPeriodic.const (2*S.Λ)).mul e).mul hs
  have fs : SignedPeriodic F (-1) (-1) :=
    (lapse_lap_signed S hs).add (by simpa only [one_mul] using h1)
  have L (p : OrbitPlane) : laplacian S.μ A.ρ p=lap S.μ A.ρ p :=
    (laplacian_eq_dsum S.μ hs.smooth.contDiffAt).symm
  have E : EqOn F (fun _=>0) Exterior := by
    intro z hz
    have H := (actualTargetBackground_equations S T hz).1
    change laplacian S.μ A.ρ z+2*targetPotential A z*A.ρ z=0 at H
    rw [L,actualTargetPotential_eq S T] at H
    change lap S.μ A.ρ z+(2*S.Λ*Real.exp (2*S.a z))*A.ρ z=0
    linear_combination H
  have cl : closure Exterior=closedOrbitRect2 := by
    unfold Exterior closedOrbitRect2
    simp only [closure_prod_eq,closure_Ioo Real.pi_pos.ne]
  have H : EqOn F (fun _=>0) closedOrbitRect2 :=
    E.of_subset_closure fs.smooth.continuous.continuousOn continuous_const.continuousOn
      (by rw [←cl];exact subset_closure) (by rw [cl])
  have Z := signed_zero_extension fs (by norm_num) (by norm_num) (fun z hz=>H hz) p
  change laplacian S.μ A.ρ p+2*targetPotential A p*A.ρ p=0
  rw [L,actualTargetPotential_eq S T]
  unfold F at Z
  linear_combination Z

namespace RadialLift

def microscopicGravityMax (S : Space) : ℝ :=
  max (surfaceGravityProfile S (0,0)) (surfaceGravityProfile S (Real.pi,0))

theorem microscopicGravityMax_pos (S : Space) : 0<microscopicGravityMax S :=
  (surfaceGravityProfile_pos S (0,0)).trans_le (le_max_left _ _)

def microscopicLeftRatio (S : Space) : ℝ :=
  surfaceGravityProfile S (0,0)/microscopicGravityMax S

def microscopicRightRatio (S : Space) : ℝ :=
  surfaceGravityProfile S (Real.pi,0)/microscopicGravityMax S

theorem microscopicGravityRatios (S : Space) :
    0<microscopicLeftRatio S ∧ microscopicLeftRatio S≤1 ∧
    0<microscopicRightRatio S ∧ microscopicRightRatio S≤1 ∧
    max (microscopicLeftRatio S) (microscopicRightRatio S)=1 := by
  have h := microscopicGravityMax_pos S
  refine ⟨div_pos (surfaceGravityProfile_pos S _) h,
    (div_le_one h).2 (le_max_left _ _),
    div_pos (surfaceGravityProfile_pos S _) h,
    (div_le_one h).2 (le_max_right _ _),?_⟩
  unfold microscopicLeftRatio microscopicRightRatio microscopicGravityMax
  rcases le_total (surfaceGravityProfile S (0,0)) (surfaceGravityProfile S (Real.pi,0)) with H|H
  · rw [max_eq_right H,max_eq_right ((div_le_div_iff_of_pos_right
      (surfaceGravityProfile_pos S (Real.pi,0))).2 H),div_self (surfaceGravityProfile_pos S _).ne']
  · rw [max_eq_left H,max_eq_left ((div_le_div_iff_of_pos_right
      (surfaceGravityProfile_pos S (0,0))).2 H),div_self (surfaceGravityProfile_pos S _).ne']

def microscopicLapse (S : Space) (T : GlobalTwist S) (c : ℝ) : E₂→ℝ :=
  microscopicPull S c (fun p=>(S.μ*Real.pi*microscopicGravityMax S)⁻¹*(actualTargetBackground S T).ρ p)

theorem microscopicLapse_eq (S : Space) (T : GlobalTwist S) (c : ℝ) (z : E₂) :
    microscopicLapse S T c z=
      (actualTargetBackground S T).ρ (microscopicPoint S c z)/(S.μ*Real.pi*microscopicGravityMax S) := by
  unfold microscopicLapse microscopicPull
  ring

def microscopicLapsePotential (S : Space) (T : GlobalTwist S) (c : ℝ) (z : E₂) : ℝ :=
  2*(S.μ*Real.pi)^2*S.Λ*Real.exp (2*(microscopicQ S T c z-microscopicP S T c z))

theorem microscopicLapsePotential_eq (S : Space) (T : GlobalTwist S) (c : ℝ) (z : E₂) :
    microscopicLapsePotential S T c z=
      2*(S.μ*Real.pi)^2*S.Λ*Real.exp (2*S.a (microscopicPoint S c z)) := by
  unfold microscopicLapsePotential microscopicQ microscopicP microscopicPull
  change 2*(S.μ*Real.pi)^2*S.Λ*Real.exp (2*((actualTargetBackground S T).p _+
    S.a (microscopicPoint S c z)-(actualTargetBackground S T).p _))=_
  congr 3
  ring

theorem microscopicLapse_smooth (S : Space) (T : GlobalTwist S) (c : ℝ) :
    ContDiff ℝ ∞ (microscopicLapse S T c) :=
  (contDiff_const.mul (actualTargetRho_signed S T).smooth).comp (microscopicPoint_smooth S c)

theorem microscopicLapsePotential_smooth (S : Space) (T : GlobalTwist S) (c : ℝ) :
    ContDiff ℝ ∞ (microscopicLapsePotential S T c) := by
  rw [funext (microscopicLapsePotential_eq S T c)]
  exact contDiff_const.mul ((contDiff_const.mul (S.a_smooth.comp (microscopicPoint_smooth S c))).exp)

theorem microscopicLapsePotential_pos (S : Space) (T : GlobalTwist S) (c : ℝ) (z : E₂) :
    0<microscopicLapsePotential S T c z := by
  unfold microscopicLapsePotential
  have hp := mul_pos S.μ_pos Real.pi_pos
  exact mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ)<2) (pow_pos hp 2)) S.Λ_pos) (Real.exp_pos _)

/-- Exact (6.16) with the actual reflected Einstein area equation. -/
theorem microscopicLapse_equation (S : Space) (T : GlobalTwist S) (c : ℝ) (z : E₂) :
    Δ (microscopicLapse S T c) z+microscopicLapsePotential S T c z*microscopicLapse S T c z=0 := by
  let A := actualTargetBackground S T
  let K := (S.μ*Real.pi*microscopicGravityMax S)⁻¹
  have hs := (actualTargetRho_signed S T).smooth
  have k : K≠0 := inv_ne_zero (mul_pos (mul_pos S.μ_pos Real.pi_pos) (microscopicGravityMax_pos S)).ne'
  have L := microscopicPull_laplacian S c isOpen_univ
    (contDiff_const.mul hs : ContDiff ℝ ∞ (fun p=>K*A.ρ p)).contDiffOn
    (mem_univ (microscopicPoint S c z))
  change Δ (microscopicLapse S T c) z=_ at L
  have eq (p : OrbitPlane) : laplacian S.μ (fun p=>K*A.ρ p) p=K*laplacian S.μ A.ρ p := by
    unfold laplacian divergence
    simp_rw [funext (d_scale_nonzero S.μ _ k A.ρ)]
    simp only [d_scale_nonzero S.μ _ k,Finset.mul_sum]
  rw [L,eq,microscopicLapsePotential_eq,microscopicLapse_eq]
  have H := actualTargetRho_equation_all S T (microscopicPoint S c z)
  change laplacian S.μ A.ρ _+2*targetPotential A _*A.ρ _=0 at H
  rw [actualTargetPotential_eq S T] at H
  change (S.μ*Real.pi)^2*(K*laplacian S.μ A.ρ _)+
    2*(S.μ*Real.pi)^2*S.Λ*Real.exp (2*S.a _)*(A.ρ _/(S.μ*Real.pi*microscopicGravityMax S))=0
  rw [show A.ρ (microscopicPoint S c z)/(S.μ*Real.pi*microscopicGravityMax S)=K*A.ρ (microscopicPoint S c z) by
    unfold K;ring]
  linear_combination ((S.μ*Real.pi)^2*K)*H

theorem microscopicLapse_pos (S : Space) (T : GlobalTwist S) (c : ℝ) {z : E₂}
    (hx : (euclideanPlane z).1∈Ioo (0:ℝ) 1)
    (hy : microscopicPoint S c z∈microscopicPolarBand) :
    0<microscopicLapse S T c z := by
  have h : microscopicPoint S c z∈Exterior := by
    refine ⟨⟨?_,?_⟩,hy⟩
    · exact mul_pos Real.pi_pos hx.1
    · change Real.pi*(euclideanPlane z).1<Real.pi
      calc _ < Real.pi*1 := mul_lt_mul_of_pos_left hx.2 Real.pi_pos
           _ = _ := mul_one _
  rw [microscopicLapse_eq,actualTargetRho_eq]
  exact div_pos (mul_pos (U_pos S h) (V_pos S h))
    (mul_pos (mul_pos S.μ_pos Real.pi_pos) (microscopicGravityMax_pos S))

theorem microscopicLapse_nonneg (S : Space) (T : GlobalTwist S) (c : ℝ) {z : E₂}
    (hx : (euclideanPlane z).1∈Icc (0:ℝ) 1)
    (hy : microscopicPoint S c z∈microscopicPolarBand) :
    0≤microscopicLapse S T c z := by
  let p := microscopicPoint S c z
  have h : p.1∈Icc (0:ℝ) Real.pi := by
    refine ⟨mul_nonneg Real.pi_pos.le hx.1,?_⟩
    change Real.pi*(euclideanPlane z).1≤Real.pi
    calc _ ≤ Real.pi*1 := mul_le_mul_of_nonneg_left hx.2 Real.pi_pos.le
         _ = _ := mul_one _
  rw [microscopicLapse_eq,actualTargetRho_eq]
  change 0≤(Real.sin p.1*S.u₀ p*(Real.sin p.2*S.v₀ p))/(S.μ*Real.pi*microscopicGravityMax S)
  exact div_nonneg (mul_nonneg (mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h.1 h.2) (uProfile_pos S p).le)
    (mul_pos (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2) (vProfile_pos S p)).le)
    (mul_pos (mul_pos S.μ_pos Real.pi_pos) (microscopicGravityMax_pos S)).le

private theorem microscopicPoint_coords (S : Space) (c x y : ℝ) :
    microscopicPoint S c (microscopicEuclidean (x,y))=(Real.pi*x,c+(S.μ*Real.pi)*y) := by
  unfold microscopicPoint microscopicPlane
  rw [microscopicEuclidean_plane]

theorem microscopicLapse_boundary (S : Space) (T : GlobalTwist S) (c y : ℝ) :
    microscopicLapse S T c (microscopicEuclidean (0,y))=0 ∧
    microscopicLapse S T c (microscopicEuclidean (1,y))=0 := by
  simp only [microscopicLapse_eq,actualTargetRho_eq,microscopicPoint_coords,mul_zero,mul_one]
  constructor <;> simp [TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.U]

private theorem microscopicLapse_partial0 (S : Space) (T : GlobalTwist S) (c : ℝ) (z : E₂) :
    partialDeriv 0 (microscopicLapse S T c) z=
      (microscopicGravityMax S)⁻¹*d S.μ 0 (actualTargetBackground S T).ρ (microscopicPoint S c z) := by
  let K := (S.μ*Real.pi*microscopicGravityMax S)⁻¹
  have hs := (actualTargetRho_signed S T).smooth
  unfold microscopicLapse
  rw [microscopicPull_partial S c ((contDiff_const.mul hs :
    ContDiff ℝ ∞ (fun p=>K*(actualTargetBackground S T).ρ p)).differentiable (by simp) _) 0,
    d_scale S.μ 0 _ (hs.differentiable (by simp) _)]
  unfold K
  field_simp [S.μ_pos.ne',Real.pi_pos.ne',(microscopicGravityMax_pos S).ne']

private theorem targetRho_horizon_rate (S : Space) (T : GlobalTwist S) {x y : ℝ}
    (hx : x=0∨x=Real.pi) (hy : y∈Ioo (0:ℝ) Real.pi) :
    d S.μ 0 (actualTargetBackground S T).ρ (x,y)=
      Real.cos x*surfaceGravityProfile S (x,0)*Real.exp ((actualTargetBackground S T).q (x,y)) := by
  have sz : Real.sin x=0 := by rcases hx with rfl|rfl <;> simp
  have vp : 0<S.V (x,y) := mul_pos (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2) (vProfile_pos S _)
  have Q : (actualTargetBackground S T).q (x,y)=Real.log (S.V (x,y))+S.a (x,y) := by
    change Real.log ((nativeRegularFields S T).axial (x,y))+S.a (x,y)=_
    rw [nativeRegularFields_axial]
  rw [actualTargetRho_eq,d0,show dxConformal=orbD 0 from rfl,orbD_mul (U_smooth S) (V_smooth S),U_dx,Q,
    Real.exp_add,Real.exp_log vp,←horizon_surfaceGravity_constant S hx (Ioo_subset_Icc_self hy)]
  unfold surfaceGravityProfile TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.U
  simp only [sz,zero_mul,add_zero,Real.exp_neg]
  field_simp [(Real.exp_pos (S.a (x,y))).ne']

/-- Exact normalized inward derivatives (6.17). -/
theorem microscopicLapse_inward_derivatives (S : Space) (T : GlobalTwist S) (c y : ℝ)
    (hy : c+(S.μ*Real.pi)*y∈Ioo (0:ℝ) Real.pi) :
    partialDeriv 0 (microscopicLapse S T c) (microscopicEuclidean (0,y))=
      microscopicLeftRatio S*Real.exp (microscopicQ S T c (microscopicEuclidean (0,y))) ∧
    -partialDeriv 0 (microscopicLapse S T c) (microscopicEuclidean (1,y))=
      microscopicRightRatio S*Real.exp (microscopicQ S T c (microscopicEuclidean (1,y))) := by
  simp only [microscopicLapse_partial0,microscopicQ,microscopicPull,microscopicPoint_coords,mul_zero,mul_one]
  rw [targetRho_horizon_rate S T (Or.inl rfl) hy,
    targetRho_horizon_rate S T (Or.inr rfl) hy,Real.cos_zero,Real.cos_pi]
  unfold microscopicLeftRatio microscopicRightRatio
  constructor <;> ring

theorem microscopicLapse_odd (S : Space) (T : GlobalTwist S) (c x y : ℝ) :
    microscopicLapse S T c (microscopicEuclidean (-x,y))= -microscopicLapse S T c (microscopicEuclidean (x,y)) ∧
    microscopicLapse S T c (microscopicEuclidean (2-x,y))= -microscopicLapse S T c (microscopicEuclidean (x,y)) := by
  have h := actualTargetRho_signed S T
  have E := h.px (-(Real.pi*x),c+S.μ*Real.pi*y)
  change (actualTargetBackground S T).ρ (-(Real.pi*x)+2*Real.pi,c+S.μ*Real.pi*y+0)=_ at E
  rw [add_zero] at E
  simp only [microscopicLapse_eq,microscopicPoint_coords]
  rw [show Real.pi*(-x)= -(Real.pi*x) by ring,
    show Real.pi*(2-x)= -(Real.pi*x)+2*Real.pi by ring,E,h.signX]
  constructor <;> ring

theorem microscopicLapsePotential_even (S : Space) (T : GlobalTwist S) (c x y : ℝ) :
    microscopicLapsePotential S T c (microscopicEuclidean (-x,y))=microscopicLapsePotential S T c (microscopicEuclidean (x,y)) ∧
    microscopicLapsePotential S T c (microscopicEuclidean (2-x,y))=microscopicLapsePotential S T c (microscopicEuclidean (x,y)) := by
  have h := SignedPeriodic.of_reflected S.a_smooth S.a_reflected
  have E := h.px (-(Real.pi*x),c+S.μ*Real.pi*y)
  change S.a (-(Real.pi*x)+2*Real.pi,c+S.μ*Real.pi*y+0)=_ at E
  rw [add_zero] at E
  simp only [microscopicLapsePotential_eq,microscopicPoint_coords]
  rw [show Real.pi*(-x)= -(Real.pi*x) by ring,
    show Real.pi*(2-x)= -(Real.pi*x)+2*Real.pi by ring,E,h.signX,one_mul]
  exact ⟨rfl,rfl⟩

end RadialLift
end TruthMines.Results.KerrDeSitterUniqueness
