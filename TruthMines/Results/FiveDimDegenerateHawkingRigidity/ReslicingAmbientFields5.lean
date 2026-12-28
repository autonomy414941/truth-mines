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

def ambientJcoeff (S : CompactT2HorizonShell3) (g : Sym2Field5) (q : Vec4) (i j : Fin 4) : ℝ :=
  ambientJPair S g q (basisVec4 i) (basisVec4 j)

lemma ambientJcoeff_smooth {S : CompactT2HorizonShell3} {g : Sym2Field5}
    (hg : SatisfiesEinsteinVacuum5 g S.collarDomain5) (i j : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun q => ambientJcoeff S g q i j) S.U_shell := by
  have hn := S.contDiffOn_gradR4
  have hn' : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ S.gradR4) S.U_shell := hn.fderiv_of_isOpen S.isOpen_shell (by simp)
  have hν (k : Fin 4) : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => S.gradR4 q k) S.U_shell :=
    (proj4CLM k).contDiff.comp_contDiffOn hn
  have hdν (a k : Fin 4) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q => fderiv ℝ S.gradR4 q (basisVec4 a) k) S.U_shell :=
    (proj4CLM k).contDiff.comp_contDiffOn (hn'.clm_apply contDiffOn_const)
  unfold ambientJcoeff ambientJPair
  apply contDiffOn_const.mul
  exact ContDiffOn.sum fun k _ => ContDiffOn.sum fun l _ =>
    (((ContDiffOn.sum fun m _ => (hν m).mul (pderiv4_smooth S.isOpen_shell (spatialG4_smooth hg k l) m)).mul
      contDiffOn_const).mul contDiffOn_const).add
      (((spatialG4_smooth hg k l).mul (hdν i k)).mul contDiffOn_const) |>.add
      (((spatialG4_smooth hg k l).mul contDiffOn_const).mul (hdν j l))

lemma ambientJcoeff_pair (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (q u v : Vec4) :
    ambientJPair S g q u v=∑ i : Fin 4, ∑ j : Fin 4,ambientJcoeff S g q i j*u i*v j := by
  have hd (w : Vec4) (k : Fin 4) :
      fderiv ℝ S.gradR4 q w k=∑ a : Fin 4,w a*fderiv ℝ S.gradR4 q (basisVec4 a) k := by
    conv_lhs => rw [vec4_eq_sum_basis w,map_sum]
    simp [Fin.sum_univ_four]
  unfold ambientJcoeff ambientJPair
  rw [show fderiv ℝ S.gradR4 q u=(∑ i : Fin 4,u i • fderiv ℝ S.gradR4 q (basisVec4 i)) by
    ext k; rw [hd]; simp [Fin.sum_univ_four]]
  rw [show fderiv ℝ S.gradR4 q v=(∑ i : Fin 4,v i • fderiv ℝ S.gradR4 q (basisVec4 i)) by
    ext k; rw [hd]; simp [Fin.sum_univ_four]]
  simp [Fin.sum_univ_four,basisVec4,EuclideanSpace.single]
  ring

def ambientJTensor (S : CompactT2HorizonShell3) (g : Sym2Field5) (q : Vec4) : Hess4 :=
  ambientNormalizedA S g q • pullHess (tangentProj4CLM S q) (hessOfEntries (ambientJcoeff S g q))

lemma ambientJTensor_smooth {S : CompactT2HorizonShell3} {g : Sym2Field5}
    (hg : SatisfiesEinsteinVacuum5 g S.collarDomain5) :
    ContDiffOn ℝ (⊤ : ℕ∞) (ambientJTensor S g) S.U_shell := by
  have hh := pullHess_smooth (tangentProj4CLM_smooth S) (hessOfEntries_smooth (ambientJcoeff_smooth hg))
  change ContDiffOn ℝ (⊤ : ℕ∞) (fun q => ambientNormalizedA S g q •
    pullHess (tangentProj4CLM S q) (hessOfEntries (ambientJcoeff S g q))) S.U_shell
  rw [contDiffOn_clm_apply]
  intro u
  rw [contDiffOn_clm_apply]
  intro v
  simp only [_root_.smul_apply,smul_eq_mul]
  exact (ambientNormalizedA_smooth hg).mul ((hh.clm_apply contDiffOn_const).clm_apply contDiffOn_const)

lemma ambientJTensor_belt {S : CompactT2HorizonShell3} {g : Sym2Field5}
    {Ω₁ Ω₂ : ℝ} (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {x : Vec3} (hx : x∈beltDomain3) (a b : Fin 3) :
    ambientJTensor S g (sectionChartPoint S x) (sectionChartTangent S x a) (sectionChartTangent S x b)=
      rescaledTransverseJ S g x a b := by
  unfold ambientJTensor rescaledTransverseJ
  simp only [_root_.smul_apply,smul_eq_mul,pullHess_apply]
  rw [tangentProj4CLM_fixed S (sectionChartTangent_orth S hx a),
    tangentProj4CLM_fixed S (sectionChartTangent_orth S hx b),
    hessOfEntries_eval,←ambientJcoeff_pair,←transverseJ_eq_ambientPair D hx]
  have hA : ambientNormalizedA S g (sectionChartPoint S x)=normalizedBeltA S g x := by
    unfold ambientNormalizedA normalizedBeltA
    unfold sectionChartPoint
    rw [ambientNormalizedF_eq_belt D hx]
  rw [hA]
  congr 1
  unfold transverseJ
  have hm := embedBelt3_5_mem_collarBeltRegSet5 D hx
  have hev : (fun w => collarBeltMetric5 S g w (spatialIdx5 a) (spatialIdx5 b))=ᶠ[𝓝 (embedBelt3_5CLM x)]
      (fun w => collarBeltMetric5 S g w (spatialIdx5 b) (spatialIdx5 a)) := by
    filter_upwards [(isOpen_collarBeltBox5 S).mem_nhds hm.1.1] with w hw
    exact congr_fun (congr_fun (collarBeltMetric5_isSymm S (fun z hz => (D.vacuum.lorentzian z hz).isSymm) hw) (spatialIdx5 b)) (spatialIdx5 a)
  unfold pderiv5 Coordinate.partialAlong
  rw [hev.fderiv_eq]

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
