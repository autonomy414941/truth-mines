/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskHyperbolicLiouville
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskPoissonHolder
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskPoissonWeakLimit
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskWeakSchauderGreen
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import TruthMines.Results.KerrDeSitterUniqueness.NativeBlowupFields
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Tactic

/-! # The genuine two-component weak hyperbolic harmonic system

Pack the actual two real half-plane coordinate functions into the
Euclidean two-space, with their true Fréchet derivatives. The source
is smooth on the entire value-and-first-derivative jet space. These
identities permit the actual local weak semilinear Schauder theorem
to be applied to the second blow-up; they do not assume that the weak
limit is already smooth.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff BigOperators Laplacian NNReal ENNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

def hyperbolicPair (p Y : Plane→ℝ) (x : Plane) : Plane :=
  p x • stdBasis (0:Fin 2)+Y x • stdBasis (1:Fin 2)

theorem hyperbolicPair_apply_zero (p Y : Plane→ℝ) (x : Plane) :
    hyperbolicPair p Y x 0=p x := by simp [hyperbolicPair,stdBasis]

theorem hyperbolicPair_apply_one (p Y : Plane→ℝ) (x : Plane) :
    hyperbolicPair p Y x 1=Y x := by simp [hyperbolicPair,stdBasis]

theorem hyperbolicPair_contDiff {p Y : Plane→ℝ} {m : ℕ∞}
    (hp : ContDiff ℝ m p) (hY : ContDiff ℝ m Y) :
    ContDiff ℝ m (hyperbolicPair p Y) :=
  (hp.smul contDiff_const).add (hY.smul contDiff_const)

theorem hyperbolicPair_fderiv {p Y : Plane→ℝ}
    (hp : ContDiff ℝ 1 p) (hY : ContDiff ℝ 1 Y) (x : Plane) :
    fderiv ℝ (hyperbolicPair p Y) x=
      (fderiv ℝ p x).smulRight (stdBasis (0:Fin 2))+
      (fderiv ℝ Y x).smulRight (stdBasis (1:Fin 2)) := by
  have hP := (hp.differentiable (by norm_num) x).hasFDerivAt
  have hD := (hY.differentiable (by norm_num) x).hasFDerivAt
  exact ((hP.smul_const _).add (hD.smul_const _)).fderiv

theorem hyperbolicPair_fderiv_coordinate_zero {p Y : Plane→ℝ}
    (hp : ContDiff ℝ 1 p) (hY : ContDiff ℝ 1 Y) (x : Plane) (i : Fin 2) :
    (fderiv ℝ (hyperbolicPair p Y) x (stdBasis i)) 0=partialDeriv i p x := by
  rw [hyperbolicPair_fderiv hp hY]
  simp [stdBasis,partialDeriv]

theorem hyperbolicPair_fderiv_coordinate_one {p Y : Plane→ℝ}
    (hp : ContDiff ℝ 1 p) (hY : ContDiff ℝ 1 Y) (x : Plane) (i : Fin 2) :
    (fderiv ℝ (hyperbolicPair p Y) x (stdBasis i)) 1=partialDeriv i Y x := by
  rw [hyperbolicPair_fderiv hp hY]
  simp [stdBasis,partialDeriv]

/-- The actual derivative of the Euclidean pair inherits the same
Hölder exponent from the actual two scalar derivatives. -/
theorem hyperbolicPair_fderiv_holder {p Y : Plane→ℝ} {K : Set Plane}
    (hp : ContDiff ℝ 1 p) (hY : ContDiff ℝ 1 Y)
    {α Cp CY : ℝ≥0}
    (hpH : HolderOnWith Cp α (fderiv ℝ p) K)
    (hYH : HolderOnWith CY α (fderiv ℝ Y) K) :
    HolderOnWith (Cp+CY) α (fderiv ℝ (hyperbolicPair p Y)) K := by
  let v0 : Plane := stdBasis (0:Fin 2)
  let v1 : Plane := stdBasis (1:Fin 2)
  have hl (l : Plane→L[ℝ]ℝ) (v : Plane) (hv : ‖v‖=1) :
      ‖l.smulRight v‖≤‖l‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    rw [ContinuousLinearMap.smulRight_apply,norm_smul,Real.norm_eq_abs,hv,mul_one]
    exact l.le_opNorm x
  have hnorm0 : ‖v0‖=1 := by simp [v0,stdBasis]
  have hnorm1 : ‖v1‖=1 := by simp [v1,stdBasis]
  intro x hx y hy
  rw [edist_nndist,edist_nndist,←ENNReal.coe_rpow_of_nonneg _ α.coe_nonneg,
    ←ENNReal.coe_mul,ENNReal.coe_le_coe]
  have H :
      dist (fderiv ℝ (hyperbolicPair p Y) x) (fderiv ℝ (hyperbolicPair p Y) y)≤
      ((Cp+CY:ℝ≥0):ℝ)*(dist x y)^(α:ℝ) := by
    have h0 := hpH.dist_le hx hy
    have h1 := hYH.dist_le hx hy
    rw [hyperbolicPair_fderiv hp hY,hyperbolicPair_fderiv hp hY]
    rw [dist_eq_norm]
    have hEq :
        ((fderiv ℝ p x).smulRight v0+(fderiv ℝ Y x).smulRight v1)-
          ((fderiv ℝ p y).smulRight v0+(fderiv ℝ Y y).smulRight v1)=
        (fderiv ℝ p x-fderiv ℝ p y).smulRight v0+
          (fderiv ℝ Y x-fderiv ℝ Y y).smulRight v1 := by
      ext a j
      simp only [add_apply,sub_apply,
        ContinuousLinearMap.smulRight_apply,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,
        smul_eq_mul]
      ring
    change ‖((fderiv ℝ p x).smulRight v0+(fderiv ℝ Y x).smulRight v1)-
          ((fderiv ℝ p y).smulRight v0+(fderiv ℝ Y y).smulRight v1)‖≤_
    rw [hEq]
    have hsum := norm_add_le ((fderiv ℝ p x-fderiv ℝ p y).smulRight v0)
      ((fderiv ℝ Y x-fderiv ℝ Y y).smulRight v1)
    rw [dist_eq_norm] at h0 h1
    simp only [NNReal.coe_add]
    linarith only [hsum,hl (fderiv ℝ p x-fderiv ℝ p y) v0 hnorm0,
      hl (fderiv ℝ Y x-fderiv ℝ Y y) v1 hnorm1,h0,h1,
      show ((Cp:ℝ)+(CY:ℝ))*(dist x y)^(α:ℝ)=
        (Cp:ℝ)*(dist x y)^(α:ℝ)+(CY:ℝ)*(dist x y)^(α:ℝ) by ring]
  exact_mod_cast H

abbrev HyperbolicJet := Plane×(Plane→L[ℝ]Plane)

def hyperbolicJetZ (v : HyperbolicJet) (i : Fin 2) : ℝ :=
  (1/2)*Real.exp (-2*v.1 0)*(v.2 (stdBasis i)) 1

def hyperbolicJetPSource (v : HyperbolicJet) : ℝ :=
  -2*∑ i : Fin 2,(hyperbolicJetZ v i)^2

def hyperbolicJetYSource (v : HyperbolicJet) : ℝ :=
  4*∑ i : Fin 2,(v.2 (stdBasis i)) 0*(v.2 (stdBasis i)) 1

def hyperbolicJetRHS (v : HyperbolicJet) : Plane :=
  hyperbolicJetPSource v • stdBasis (0:Fin 2)+hyperbolicJetYSource v • stdBasis (1:Fin 2)

theorem hyperbolicJetRHS_smooth : ContDiff ℝ ∞ hyperbolicJetRHS := by
  have hv (j : Fin 2) : ContDiff ℝ ∞ (fun v : HyperbolicJet=>v.1 j) :=
    ((EuclideanSpace.proj (𝕜:=ℝ) j).comp
      (ContinuousLinearMap.fst ℝ Plane (Plane→L[ℝ]Plane))).contDiff
  have hd (i j : Fin 2) : ContDiff ℝ ∞ (fun v : HyperbolicJet=>(v.2 (stdBasis i)) j) :=
    (((EuclideanSpace.proj (𝕜:=ℝ) j).comp
      (ContinuousLinearMap.apply ℝ Plane (stdBasis i))).comp
      (ContinuousLinearMap.snd ℝ Plane (Plane→L[ℝ]Plane))).contDiff
  have hZ (i : Fin 2) : ContDiff ℝ ∞ (fun v : HyperbolicJet=>hyperbolicJetZ v i) :=
    (contDiff_const.mul ((contDiff_const.mul (hv 0)).exp)).mul (hd i 1)
  have hP : ContDiff ℝ ∞ hyperbolicJetPSource := by
    unfold hyperbolicJetPSource
    simp only [Fin.sum_univ_two]
    exact contDiff_const.mul (((hZ 0).pow 2).add ((hZ 1).pow 2))
  have hY : ContDiff ℝ ∞ hyperbolicJetYSource := by
    unfold hyperbolicJetYSource
    simp only [Fin.sum_univ_two]
    exact contDiff_const.mul (((hd 0 0).mul (hd 0 1)).add ((hd 1 0).mul (hd 1 1)))
  exact (hP.smul contDiff_const).add (hY.smul contDiff_const)

theorem hyperbolicJetRHS_coordinate_zero {p Y : Plane→ℝ}
    (hp : ContDiff ℝ 1 p) (hY : ContDiff ℝ 1 Y) (x : Plane) :
    hyperbolicJetRHS (hyperbolicPair p Y x,fderiv ℝ (hyperbolicPair p Y) x) 0=
      -2*∑ i : Fin 2,(hyperbolicZ p Y i x)^2 := by
  have h0 : hyperbolicJetRHS (hyperbolicPair p Y x,fderiv ℝ (hyperbolicPair p Y) x) 0=
      hyperbolicJetPSource (hyperbolicPair p Y x,fderiv ℝ (hyperbolicPair p Y) x) := by
    simp [hyperbolicJetRHS,stdBasis]
  rw [h0]
  simp only [hyperbolicJetPSource,hyperbolicJetZ,hyperbolicPair_apply_zero,
    hyperbolicPair_fderiv_coordinate_one hp hY,hyperbolicZ]

theorem hyperbolicJetRHS_coordinate_one {p Y : Plane→ℝ}
    (hp : ContDiff ℝ 1 p) (hY : ContDiff ℝ 1 Y) (x : Plane) :
    hyperbolicJetRHS (hyperbolicPair p Y x,fderiv ℝ (hyperbolicPair p Y) x) 1=
      4*physicalGradientDot p Y x := by
  have h1 : hyperbolicJetRHS (hyperbolicPair p Y x,fderiv ℝ (hyperbolicPair p Y) x) 1=
      hyperbolicJetYSource (hyperbolicPair p Y x,fderiv ℝ (hyperbolicPair p Y) x) := by
    simp [hyperbolicJetRHS,stdBasis]
  rw [h1]
  simp only [hyperbolicJetYSource,hyperbolicPair_fderiv_coordinate_zero hp hY,
    hyperbolicPair_fderiv_coordinate_one hp hY,physicalGradientDot]


theorem hyperbolicPair_weak {p Y : Plane→ℝ} (hp : ContDiff ℝ 1 p) (hY : ContDiff ℝ 1 Y)
    (hpw : ∀φ,IsSmoothTestOn (univ:Set Plane) φ→
      (∫ x,p x*Δ φ x)=∫ x,(-2*∑ i : Fin 2,(hyperbolicZ p Y i x)^2)*φ x)
    (hYw : ∀φ,IsSmoothTestOn (univ:Set Plane) φ→
      (∫ x,Y x*Δ φ x)=∫ x,(4*physicalGradientDot p Y x)*φ x) :
    ∀i : Fin 2,∀φ,IsSmoothTestOn (univ:Set Plane) φ→
      (∫ x,hyperbolicPair p Y x i*Δ φ x)=
      ∫ x,hyperbolicJetRHS (hyperbolicPair p Y x,fderiv ℝ (hyperbolicPair p Y) x) i*φ x := by
  intro i φ hφ
  have hi : i=0 ∨ i=1 := by omega
  rcases hi with rfl | rfl
  · simp only [hyperbolicPair_apply_zero,hyperbolicJetRHS_coordinate_zero hp hY]
    exact hpw φ hφ
  · simp only [hyperbolicPair_apply_one,hyperbolicJetRHS_coordinate_one hp hY]
    exact hYw φ hφ

/-- A smooth function satisfying the actual weak equation has the
same pointwise Laplacian, by Green's identity and test uniqueness. -/
theorem smooth_weak_poisson_pointwise {u f : Plane→ℝ}
    (hu : ContDiff ℝ ∞ u) (hf : Continuous f)
    (hw : ∀φ,IsSmoothTestOn (univ:Set Plane) φ→
      (∫ x,u x*Δ φ x)=∫ x,f x*φ x) :
    Δ u=f := by
  have hc := laplacian_continuous hu
  have he : (Δ u)=ᵐ[volume] f := by
    apply ae_eq_of_integral_contDiff_smul_eq hc.locallyIntegrable hf.locallyIntegrable
    intro φ hφ hφc
    have H := hw φ ⟨hφ,hφc,subset_univ _⟩
    rw [weakSchauder_integral_green_second (hu.of_le (by simp))
      (hφ.of_le (by simp)) hφc] at H
    simpa only [smul_eq_mul,mul_comm] using H
  exact Measure.eq_of_ae_eq he hc hf

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
