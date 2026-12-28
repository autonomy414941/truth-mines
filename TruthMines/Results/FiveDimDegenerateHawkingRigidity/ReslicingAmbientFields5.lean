/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingTangentSpan5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingRadialHessian5

@[expose] public noncomputable section

open Filter Finset Function Matrix Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

def ambientBcoeff (S : CompactT2HorizonShell3) (g : Sym2Field5) (q : Vec4) (i : Fin 4) : ℝ :=
  ambientRescaledTwistPair S g q (basisVec4 i)

lemma ambientBcoeff_smooth {S : CompactT2HorizonShell3} {g : Sym2Field5}
    (hg : SatisfiesEinsteinVacuum5 g S.collarDomain5) (i : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun q => ambientBcoeff S g q i) S.U_shell := by
  unfold ambientBcoeff ambientRescaledTwistPair
  exact (ambientTwist_smooth hg (V:=fun _ => embed4_5 0 (basisVec4 i)) fun _ => contDiffOn_const).add
    (contDiffOn_const.mul ((ambientNormalizedF_smooth hg).fderiv_of_isOpen S.isOpen_shell (by simp) |>.clm_apply contDiffOn_const))

lemma ambientBcoeff_pair {S : CompactT2HorizonShell3} {g : Sym2Field5}
    (hg : SatisfiesEinsteinVacuum5 g S.collarDomain5)
    {q : Vec4} (hq : q∈S.U_shell) (v : Vec4) :
    ambientRescaledTwistPair S g q v=∑ i : Fin 4,v i*ambientBcoeff S g q i := by
  unfold ambientBcoeff ambientRescaledTwistPair
  simp_rw [horizonTwistForm_coeff hg (embedSection_maps S hq)]
  have hv := congr_arg (fun v => fderiv ℝ (ambientNormalizedF S g) q v) (vec4_eq_sum_basis v)
  rw [map_sum] at hv
  simp only [map_smul,smul_eq_mul] at hv
  rw [hv]
  simp [Fin.sum_univ_four,Fin.sum_univ_five,embed4_5,mkVec5,basisVec4,EuclideanSpace.single]
  ring

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
