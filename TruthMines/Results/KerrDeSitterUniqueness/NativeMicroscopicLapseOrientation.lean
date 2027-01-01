/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeMicroscopicLapse
import Mathlib.Tactic

/-! # Orienting the normalized lapse

Reverse the longitudinal Euclidean coordinate when the right
surface gravity is the larger. This is a genuine affine isometry:
the diagonal second derivatives are unchanged and only the normal
first derivative changes sign. The first normalized surface
gravity is then exactly one, without choosing a subsequence. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped ContDiff Topology BigOperators Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

def microscopicReverseD : E₂ →L[ℝ] E₂ :=
  ContinuousLinearMap.id ℝ E₂ -
    (2:ℝ) • ((EuclideanSpace.proj (0:Fin 2)).smulRight (stdBasis 0))

def microscopicReverse (z : E₂) : E₂ := stdBasis 0+microscopicReverseD z

theorem microscopicReverse_coords (z : E₂) :
    euclideanPlane (microscopicReverse z)=(1-(euclideanPlane z).1,(euclideanPlane z).2) := by
  rw [euclideanPlane_apply,euclideanPlane_apply]
  apply Prod.ext
  · simp [microscopicReverse,microscopicReverseD,stdBasis]
    ring
  · simp [microscopicReverse,microscopicReverseD,stdBasis]

theorem microscopicReverse_euclidean (x y : ℝ) :
    microscopicReverse (microscopicEuclidean (x,y))=microscopicEuclidean (1-x,y) := by
  have h := microscopicReverse_coords (microscopicEuclidean (x,y))
  rw [microscopicEuclidean_plane] at h
  ext i
  fin_cases i
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

theorem microscopicReverse_smooth : ContDiff ℝ ∞ microscopicReverse :=
  contDiff_const.add microscopicReverseD.contDiff

private theorem microscopicReverse_hasFDerivAt (z : E₂) :
    HasFDerivAt microscopicReverse microscopicReverseD z := by
  have h := (hasFDerivAt_const (stdBasis 0) z).add microscopicReverseD.hasFDerivAt
  convert h using 1
  · funext w
    rfl
  · rw [zero_add]

private def normalSign (i : Fin 2) : ℝ := if i=0 then -1 else 1

private theorem microscopicReverseD_basis (i : Fin 2) :
    microscopicReverseD (stdBasis i)=normalSign i • stdBasis i := by
  ext j
  fin_cases i <;> fin_cases j <;> norm_num [microscopicReverseD,normalSign,stdBasis]

private theorem microscopicReverse_partial {f : E₂→ℝ} {z : E₂}
    (hf : DifferentiableAt ℝ f (microscopicReverse z)) (i : Fin 2) :
    partialDeriv i (f∘microscopicReverse) z=normalSign i*partialDeriv i f (microscopicReverse z) := by
  unfold partialDeriv
  rw [(hf.hasFDerivAt.comp z (microscopicReverse_hasFDerivAt z)).fderiv,
    ContinuousLinearMap.comp_apply,microscopicReverseD_basis,map_smul,smul_eq_mul]

private theorem microscopicReverse_laplacian {f : E₂→ℝ} (hf : ContDiff ℝ ∞ f) (z : E₂) :
    Δ (f∘microscopicReverse) z=Δ f (microscopicReverse z) := by
  rw [euclidean_laplacian_eq_partial_sum (hf.comp microscopicReverse_smooth).contDiffAt,
    euclidean_laplacian_eq_partial_sum hf.contDiffAt]
  apply Finset.sum_congr rfl
  intro i _
  have E : partialDeriv i (f∘microscopicReverse)=
      fun z=>normalSign i*(partialDeriv i f ∘ microscopicReverse) z :=
    funext fun w=>microscopicReverse_partial (hf.differentiable (by simp) _) i
  have hd : ContDiff ℝ ∞ (partialDeriv i f) :=
    (hf.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const
  rw [E]
  have H : partialDeriv i (fun z=>normalSign i*(partialDeriv i f ∘ microscopicReverse) z) z=
      normalSign i*partialDeriv i (partialDeriv i f ∘ microscopicReverse) z := by
    change fderiv ℝ (fun w=>normalSign i*(partialDeriv i f ∘ microscopicReverse) w) z (stdBasis i)=
      normalSign i*fderiv ℝ (partialDeriv i f ∘ microscopicReverse) z (stdBasis i)
    rw [(((hd.comp microscopicReverse_smooth).differentiable (by simp) z).hasFDerivAt.const_mul _).fderiv]
    rfl
  rw [H,microscopicReverse_partial (hd.differentiable (by simp) _) i]
  fin_cases i <;> simp [normalSign]

def microscopicOrient (S : Space) (z : E₂) : E₂ :=
  if surfaceGravityProfile S (Real.pi,0)≤surfaceGravityProfile S (0,0)
    then z else microscopicReverse z

theorem microscopicOrient_smooth (S : Space) : ContDiff ℝ ∞ (microscopicOrient S) := by
  unfold microscopicOrient
  split <;> first | exact contDiff_id | exact microscopicReverse_smooth

theorem microscopicOrient_polar (S : Space) (c : ℝ) (z : E₂) :
    (microscopicPoint S c (microscopicOrient S z)).2=(microscopicPoint S c z).2 := by
  unfold microscopicOrient
  split
  · rfl
  · unfold microscopicPoint microscopicPlane
    rw [microscopicReverse_coords]

theorem microscopicOrient_unit (S : Space) {z : E₂}
    (h : (euclideanPlane z).1∈Icc (0:ℝ) 1) :
    (euclideanPlane (microscopicOrient S z)).1∈Icc (0:ℝ) 1 := by
  unfold microscopicOrient
  split
  · exact h
  · rw [microscopicReverse_coords]
    exact ⟨sub_nonneg.mpr h.2,by linarith [h.1]⟩

theorem microscopicOrient_open_unit (S : Space) {z : E₂}
    (h : (euclideanPlane z).1∈Ioo (0:ℝ) 1) :
    (euclideanPlane (microscopicOrient S z)).1∈Ioo (0:ℝ) 1 := by
  unfold microscopicOrient
  split
  · exact h
  · rw [microscopicReverse_coords]
    exact ⟨sub_pos.mpr h.2,by linarith [h.1]⟩

theorem microscopicOrient_laplacian (S : Space) {f : E₂→ℝ}
    (hf : ContDiff ℝ ∞ f) (z : E₂) :
    Δ (f∘microscopicOrient S) z=Δ f (microscopicOrient S z) := by
  by_cases H:surfaceGravityProfile S (Real.pi,0)≤surfaceGravityProfile S (0,0)
  · have E : microscopicOrient S=id := funext fun w=>by simp [microscopicOrient,H]
    rw [E,Function.comp_id,id_eq]
  · have E : microscopicOrient S=microscopicReverse := funext fun w=>by simp [microscopicOrient,H]
    rw [E]
    exact microscopicReverse_laplacian hf z

def orientedMicroscopicLapse (S : Space) (T : GlobalTwist S) (c : ℝ) : E₂→ℝ :=
  microscopicLapse S T c∘microscopicOrient S

def orientedMicroscopicPotential (S : Space) (T : GlobalTwist S) (c : ℝ) : E₂→ℝ :=
  microscopicLapsePotential S T c∘microscopicOrient S

def orientedMicroscopicP (S : Space) (T : GlobalTwist S) (c : ℝ) : E₂→ℝ :=
  microscopicP S T c∘microscopicOrient S

def orientedMicroscopicQ (S : Space) (T : GlobalTwist S) (c : ℝ) : E₂→ℝ :=
  microscopicQ S T c∘microscopicOrient S

def orientedMicroscopicSource (S : Space) (T : GlobalTwist S) (c : ℝ) : E₂→ℝ :=
  microscopicSource S T c∘microscopicOrient S

def orientedMicroscopicRatio (S : Space) : ℝ :=
  min (microscopicLeftRatio S) (microscopicRightRatio S)

theorem orientedMicroscopicRatio_bounds (S : Space) :
    0<orientedMicroscopicRatio S ∧ orientedMicroscopicRatio S≤1 := by
  have H := microscopicGravityRatios S
  exact ⟨lt_min H.1 H.2.2.1,(min_le_left _ _).trans H.2.1⟩

theorem orientedMicroscopicPotential_eq (S : Space) (T : GlobalTwist S) (c : ℝ) (z : E₂) :
    orientedMicroscopicPotential S T c z=
      2*(S.μ*Real.pi)^2*S.Λ*Real.exp (2*(orientedMicroscopicQ S T c z-orientedMicroscopicP S T c z)) := rfl

theorem orientedMicroscopicLapse_equation (S : Space) (T : GlobalTwist S) (c : ℝ) (z : E₂) :
    Δ (orientedMicroscopicLapse S T c) z+orientedMicroscopicPotential S T c z*orientedMicroscopicLapse S T c z=0 := by
  unfold orientedMicroscopicLapse orientedMicroscopicPotential
  rw [microscopicOrient_laplacian S (microscopicLapse_smooth S T c)]
  exact microscopicLapse_equation S T c (microscopicOrient S z)

theorem orientedMicroscopicLapse_pos (S : Space) (T : GlobalTwist S) (c : ℝ) {z : E₂}
    (hx : (euclideanPlane z).1∈Ioo (0:ℝ) 1)
    (hy : microscopicPoint S c z∈microscopicPolarBand) :
    0<orientedMicroscopicLapse S T c z :=
  microscopicLapse_pos S T c (microscopicOrient_open_unit S hx) (by
    unfold microscopicPolarBand at *
    simpa only [mem_ofPred_eq,microscopicOrient_polar] using hy)

theorem orientedMicroscopicLapse_nonneg (S : Space) (T : GlobalTwist S) (c : ℝ) {z : E₂}
    (hx : (euclideanPlane z).1∈Icc (0:ℝ) 1)
    (hy : microscopicPoint S c z∈microscopicPolarBand) :
    0≤orientedMicroscopicLapse S T c z :=
  microscopicLapse_nonneg S T c (microscopicOrient_unit S hx) (by
    unfold microscopicPolarBand at *
    simpa only [mem_ofPred_eq,microscopicOrient_polar] using hy)

theorem orientedMicroscopicLapse_boundary (S : Space) (T : GlobalTwist S) (c y : ℝ) :
    orientedMicroscopicLapse S T c (microscopicEuclidean (0,y))=0 ∧
    orientedMicroscopicLapse S T c (microscopicEuclidean (1,y))=0 := by
  unfold orientedMicroscopicLapse
  by_cases H:surfaceGravityProfile S (Real.pi,0)≤surfaceGravityProfile S (0,0)
  · simpa [microscopicOrient,H] using microscopicLapse_boundary S T c y
  · simpa [microscopicOrient,H,microscopicReverse_euclidean] using (microscopicLapse_boundary S T c y).symm

/-- The inward derivative on the first horizon has exactly unit
normalized gravity after this orientation. -/
theorem orientedMicroscopicLapse_inward_derivatives (S : Space) (T : GlobalTwist S) (c y : ℝ)
    (hy : c+(S.μ*Real.pi)*y∈Ioo (0:ℝ) Real.pi) :
    partialDeriv 0 (orientedMicroscopicLapse S T c) (microscopicEuclidean (0,y))=
      Real.exp (orientedMicroscopicQ S T c (microscopicEuclidean (0,y))) ∧
    -partialDeriv 0 (orientedMicroscopicLapse S T c) (microscopicEuclidean (1,y))=
      orientedMicroscopicRatio S*Real.exp (orientedMicroscopicQ S T c (microscopicEuclidean (1,y))) := by
  have h := microscopicLapse_inward_derivatives S T c y hy
  unfold orientedMicroscopicLapse orientedMicroscopicQ orientedMicroscopicRatio
  by_cases H:surfaceGravityProfile S (Real.pi,0)≤surfaceGravityProfile S (0,0)
  · have L : microscopicLeftRatio S=1 := by
      unfold microscopicLeftRatio microscopicGravityMax
      rw [max_eq_left H,div_self (surfaceGravityProfile_pos S _).ne']
    have R : min (microscopicLeftRatio S) (microscopicRightRatio S)=microscopicRightRatio S :=
      min_eq_right ((div_le_div_iff_of_pos_right (microscopicGravityMax_pos S)).mpr H)
    have E : microscopicOrient S=id := funext fun w=>by simp [microscopicOrient,H]
    rw [E]
    simp only [Function.comp_id,R]
    rw [h.1,h.2,L,one_mul]
    exact ⟨rfl,rfl⟩
  · have H' := le_of_not_ge H
    have R : microscopicRightRatio S=1 := by
      unfold microscopicRightRatio microscopicGravityMax
      rw [max_eq_right H',div_self (surfaceGravityProfile_pos S _).ne']
    have L : min (microscopicLeftRatio S) (microscopicRightRatio S)=microscopicLeftRatio S :=
      min_eq_left ((div_le_div_iff_of_pos_right (microscopicGravityMax_pos S)).mpr H')
    have hs := microscopicLapse_smooth S T c
    have E : microscopicOrient S=microscopicReverse := funext fun w=>by simp [microscopicOrient,H]
    rw [E]
    simp only [L,Function.comp_apply,
      microscopicReverse_partial (hs.differentiable (by simp) _),normalSign,ite_true,
      microscopicReverse_euclidean,sub_zero,sub_self,neg_one_mul,neg_neg]
    rw [h.2,h.1,R,one_mul]
    exact ⟨rfl,rfl⟩

theorem orientedMicroscopicLapse_odd (S : Space) (T : GlobalTwist S) (c x y : ℝ) :
    orientedMicroscopicLapse S T c (microscopicEuclidean (-x,y))= -orientedMicroscopicLapse S T c (microscopicEuclidean (x,y)) ∧
    orientedMicroscopicLapse S T c (microscopicEuclidean (2-x,y))= -orientedMicroscopicLapse S T c (microscopicEuclidean (x,y)) := by
  unfold orientedMicroscopicLapse
  by_cases H:surfaceGravityProfile S (Real.pi,0)≤surfaceGravityProfile S (0,0)
  · simpa [microscopicOrient,H] using microscopicLapse_odd S T c x y
  · simp only [microscopicOrient,H,ite_false,Function.comp_apply,microscopicReverse_euclidean]
    rw [show 1-(-x)=2-(1-x) by ring,show 1-(2-x)= -(1-x) by ring]
    exact (microscopicLapse_odd S T c (1-x) y).symm

theorem orientedMicroscopicPotential_even (S : Space) (T : GlobalTwist S) (c x y : ℝ) :
    orientedMicroscopicPotential S T c (microscopicEuclidean (-x,y))=orientedMicroscopicPotential S T c (microscopicEuclidean (x,y)) ∧
    orientedMicroscopicPotential S T c (microscopicEuclidean (2-x,y))=orientedMicroscopicPotential S T c (microscopicEuclidean (x,y)) := by
  unfold orientedMicroscopicPotential
  by_cases H:surfaceGravityProfile S (Real.pi,0)≤surfaceGravityProfile S (0,0)
  · simpa [microscopicOrient,H] using microscopicLapsePotential_even S T c x y
  · simp only [microscopicOrient,H,ite_false,Function.comp_apply,microscopicReverse_euclidean]
    rw [show 1-(-x)=2-(1-x) by ring,show 1-(2-x)= -(1-x) by ring]
    exact (microscopicLapsePotential_even S T c (1-x) y).symm

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
