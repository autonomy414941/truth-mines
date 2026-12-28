/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingRayColumns5

@[expose] public noncomputable section

open Filter Finset Function Matrix Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

def spatialG4 (g : Sym2Field5) (q : Vec4) (i j : Fin 4) : ℝ :=
  g (embed4_5 0 q) i.succ j.succ

lemma spatialG4_smooth {S : CompactT2HorizonShell3} {g : Sym2Field5}
    (hg : SatisfiesEinsteinVacuum5 g S.collarDomain5) (i j : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun q => spatialG4 g q i j) S.U_shell :=
  (hg.smooth i.succ j.succ).comp embedSection_smooth.contDiffOn (embedSection_maps S)

lemma spatialG4_pair_eq (g : Sym2Field5) (q V W : Vec4) :
    bilinForm5 (g (embed4_5 0 q)) (embed4_5 0 V) (embed4_5 0 W)=
      ∑ i : Fin 4, ∑ j : Fin 4, spatialG4 g q i j*V i*W j := by
  unfold bilinForm5 spatialG4
  simp [Fin.sum_univ_five,Fin.sum_univ_four,embed4_5,mkVec5]

def ambientRescaledTwistPair (S : CompactT2HorizonShell3) (g : Sym2Field5) (q V : Vec4) : ℝ :=
  S.horizonTwistForm5 g (embed4_5 0 q) (embed4_5 0 V)+2*fderiv ℝ (ambientNormalizedF S g) q V

lemma ambientRescaledTwist_eq_belt {S : CompactT2HorizonShell3} {g : Sym2Field5}
    {Ω₁ Ω₂ : ℝ} (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {x : Vec3} (hx : x∈beltDomain3) (a : Fin 3) :
    rescaledTwist S g x a=ambientRescaledTwistPair S g (sectionChartPoint S x) (sectionChartTangent S x a) := by
  obtain ⟨hz,hz1⟩ := embedBelt3_5_mem_collarBeltRegSet5 D hx
  have hcol := colJ5_collarBeltChart5_ray_spatial S hz.1 a
  rw [projBelt5_3_embedBelt3_5,hz1] at hcol
  simp only [radialRayTangent,zero_smul,add_zero] at hcol
  have hev : normalizedBeltF S g=ᶠ[𝓝 x] fun y => ambientNormalizedF S g (sectionChartPoint S y) := by
    filter_upwards [isOpen_beltDomain3.mem_nhds hx] with y hy
    exact (ambientNormalizedF_eq_belt D hy).symm
  have hdF := ((ambientNormalizedF_smooth D.vacuum).contDiffAt
    (S.isOpen_shell.mem_nhds (sectionChartPoint_mem S hx).1)).differentiableAt (by simp)
  have hdX := ((sectionChartPoint_smooth S).contDiffAt
    (isOpen_beltDomain3.mem_nhds hx)).differentiableAt (by simp)
  have hh := hdF.hasFDerivAt.comp x hdX.hasFDerivAt
  change HasFDerivAt (fun y => ambientNormalizedF S g (sectionChartPoint S y)) _ x at hh
  unfold rescaledTwist nativeTwist ambientRescaledTwistPair
  rw [beltBeta_eq_twist D hx a,hcol,pderiv3_congr_at hev a]
  change _+2*fderiv ℝ (fun y => ambientNormalizedF S g (sectionChartPoint S y)) x (basisVec3 a)=_
  rw [hh.fderiv]
  rfl

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
