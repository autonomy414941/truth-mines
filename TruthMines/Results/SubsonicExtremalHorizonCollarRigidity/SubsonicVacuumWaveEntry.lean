/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.EuclideanNormalChart
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKVacuumCurvatureWave5

/-!
# The actual general-coordinate vacuum curvature wave equation

The normal-chart angular metric is positive definite. The
Gaussian-null matrix therefore has the genuine Lorentzian signature
required by the already proved five-dimensional Penrose curvature
wave equation. An explicit timelike vector and an explicit
four-dimensional positive subspace are supplied, rather than
using nonsingularity alone as a signature hypothesis.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Finset Matrix
open scoped ContDiff Real Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
namespace NormalChart4

open TruthMines.Results.FiveDimDegenerateHawkingRigidity
  (Vec5 IsLorentzianMatrix5 SatisfiesEinsteinVacuum5 quadForm5 bilinForm5 mkVec5
    gncBlockMat5 gncBlockMat5_det basisVec5)

variable {S:HorizonShell4} (c:NormalChart4 S)

private theorem gncBlock_lorentzian (F:ℝ) (b:Fin 3→ℝ) (Q:Matrix (Fin 3) (Fin 3) ℝ)
    (hQ:Q.PosDef) (hs:(gncBlockMat5 F b Q).IsSymm) :
    IsLorentzianMatrix5 (gncBlockMat5 F b Q) := by
  refine ⟨hs,by rw [gncBlockMat5_det]; exact neg_neg_of_pos hQ.det_pos,?_,?_⟩
  · refine ⟨mkVec5 1 (-(F+1)/2) 0 0 0,?_⟩
    have h : quadForm5 (gncBlockMat5 F b Q) (mkVec5 1 (-(F+1)/2) 0 0 0) = -1 := by
      unfold quadForm5 bilinForm5
      simp [Fin.sum_univ_five,gncBlockMat5,mkVec5]
      ring
    rw [h]
    norm_num
  · let W := fun d:Fin 4→ℝ =>
      mkVec5 (d 0) ((1-F)/2*d 0 - ∑ a:Fin 3,b a*d a.succ) (d 1) (d 2) (d 3)
    refine ⟨fun i=>W (Pi.single i 1),?_⟩
    intro d hd
    have hw : (∑ i:Fin 4,d i • W (Pi.single i 1))=W d := by
      apply PiLp.ext
      intro i
      fin_cases i <;> simp [W,mkVec5,Fin.sum_univ_four,Fin.sum_univ_three,Pi.single_apply] <;> ring
    rw [hw]
    let u:=fun a:Fin 3=>d a.succ
    have he : quadForm5 (gncBlockMat5 F b Q) (W d)=(d 0)^2+u⬝ᵥ(Q *ᵥ u) := by
      unfold W quadForm5 bilinForm5 dotProduct Matrix.mulVec
      simp [Fin.sum_univ_five,Fin.sum_univ_three,gncBlockMat5,mkVec5,u]
      simp only [dotProduct,Fin.sum_univ_three,show (0:Fin 3).succ=(1:Fin 4) from rfl,
        show (1:Fin 3).succ=(2:Fin 4) from rfl,show (2:Fin 3).succ=(3:Fin 4) from rfl]
      ring
    rw [he]
    by_cases hu:u=0
    · have hd0:d 0≠0 := by
        intro h
        obtain ⟨i,hi⟩:=hd
        fin_cases i
        · exact hi h
        · exact hi (congrFun hu 0)
        · exact hi (congrFun hu 1)
        · exact hi (congrFun hu 2)
      rw [hu,Matrix.mulVec_zero,dotProduct_zero,add_zero]
      exact sq_pos_of_ne_zero hd0
    · have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hQ).2 hu
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (by simpa only [star_trivial] using hpos)

/-- Direct instantiation of the canonical five-dimensional vacuum
wave input on the actual derived chart and Euclidean norm. -/
theorem euclideanMetric_satisfiesVacuum {Ω:ℝ} {g:MetricField}
    (hg:GaussianNullVacuumData4 S Ω g) :
    SatisfiesEinsteinVacuum5 (c.euclideanMetric g) c.euclideanDomain := by
  refine ⟨c.euclideanDomain_open,c.euclideanMetric_smooth hg,?_,fun _ hx=>c.euclideanMetric_vacuum hg hx⟩
  intro x hx
  change IsLorentzianMatrix5 (c.metric g (euclideanCoordinates5 x))
  rw [c.metric_eq_GN hg hx]
  exact gncBlock_lorentzian _ _ _ (c.angularMetric_posDef hg hx)
    (by rw [←c.metric_eq_GN hg hx];exact c.metric_symmetric hg hx)

end NormalChart4
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

