/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingTorusIntegrals5

@[expose] public noncomputable section

open Filter Finset Function intervalIntegral Matrix MeasureTheory Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

def ambientAlpha (S : CompactT2HorizonShell3) (g : Sym2Field5) (q : Vec4) : ℝ :=
  S.horizonSurfaceGravity5 g (embed4_5 0 q)

def ambientBeta1 (S : CompactT2HorizonShell3) (g : Sym2Field5) (q : Vec4) : ℝ :=
  S.horizonTwistForm5 g (embed4_5 0 q) (torusGen1_5 (embed4_5 0 q))

def ambientBeta2 (S : CompactT2HorizonShell3) (g : Sym2Field5) (q : Vec4) : ℝ :=
  S.horizonTwistForm5 g (embed4_5 0 q) (torusGen2_5 (embed4_5 0 q))

lemma radialDir5_smooth (S : CompactT2HorizonShell3) :
    ContDiffOn ℝ (⊤ : ℕ∞) S.radialDir5 S.collarDomain5 := by
  unfold CompactT2HorizonShell3.radialDir5
  exact contDiff_embed4_5.comp_contDiffOn
    (contDiffOn_const.prodMk
      (S.contDiffOn_gradR4.comp contDiff_proj4.contDiffOn fun _ hx => hx))

lemma embedSection_maps (S : CompactT2HorizonShell3) :
    MapsTo (embed4_5 0) S.U_shell S.collarDomain5 := by
  intro q hq
  simpa [CompactT2HorizonShell3.collarDomain5] using hq

lemma embedSection_smooth :
    ContDiff ℝ (⊤ : ℕ∞) (embed4_5 0) :=
  contDiff_embed4_5.comp (contDiff_const.prodMk contDiff_id)

lemma horizonTwistForm_coeff {S : CompactT2HorizonShell3} {g : Sym2Field5}
    (hg : SatisfiesEinsteinVacuum5 g S.collarDomain5) {x : Vec5}
    (hx : x∈S.collarDomain5) (V : Vec5) :
    S.horizonTwistForm5 g x V =
      -∑ μ : Fin 5, S.radialDir5 x μ *
        ∑ ν : Fin 5, pderiv5 μ (fun z => g z 0 ν) x * V ν := by
  unfold CompactT2HorizonShell3.horizonTwistForm5
  congr 1
  refine Finset.sum_congr rfl fun μ _ => ?_
  congr 1
  have hbf : (fun z : Vec5 => bilinForm5 (g z) (horizonNullGen5 z) V) =
      fun z => ∑ ν : Fin 5, g z 0 ν * V ν := by
    funext z
    simp [bilinForm5,horizonNullGen5,basisVec5,EuclideanSpace.single,Fin.sum_univ_five]
  rw [hbf]
  have hd (ν : Fin 5) : DifferentiableAt ℝ (fun z => g z 0 ν) x :=
    ((hg.smooth 0 ν).contDiffAt (hg.isOpen_domain.mem_nhds hx)).differentiableAt (by simp)
  unfold pderiv5
  rw [partialAlong_sum basisVec5 Finset.univ fun ν _ => (hd ν).mul_const (V ν)]
  exact Finset.sum_congr rfl fun ν _ => by
    rw [partialAlong_mul basisVec5 (hd ν) (differentiableAt_const (V ν)) μ,
      partialAlong_const,mul_zero,add_zero]

lemma ambientAlpha_smooth {S : CompactT2HorizonShell3} {g : Sym2Field5}
    (hg : SatisfiesEinsteinVacuum5 g S.collarDomain5) :
    ContDiffOn ℝ (⊤ : ℕ∞) (ambientAlpha S g) S.U_shell := by
  unfold ambientAlpha CompactT2HorizonShell3.horizonSurfaceGravity5
  refine contDiffOn_const.mul (ContDiffOn.sum fun μ _ => ?_)
  exact ((proj5CLM μ).contDiff.comp_contDiffOn
      ((radialDir5_smooth S).comp embedSection_smooth.contDiffOn (embedSection_maps S))).mul
    ((contDiffOn_pderiv5_of_isOpen hg.isOpen_domain (hg.smooth 0 0) μ).comp
      embedSection_smooth.contDiffOn (embedSection_maps S))

lemma ambientTwist_smooth {S : CompactT2HorizonShell3} {g : Sym2Field5}
    (hg : SatisfiesEinsteinVacuum5 g S.collarDomain5) {V : Vec4→Vec5}
    (hV : ∀ ν, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => V q ν) S.U_shell) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q => S.horizonTwistForm5 g (embed4_5 0 q) (V q)) S.U_shell := by
  refine (ContDiffOn.neg (ContDiffOn.sum fun μ _ => ?_)).congr fun q hq =>
    horizonTwistForm_coeff hg (embedSection_maps S hq) (V q)
  refine ((proj5CLM μ).contDiff.comp_contDiffOn
      ((radialDir5_smooth S).comp embedSection_smooth.contDiffOn (embedSection_maps S))).mul
        (ContDiffOn.sum fun ν _ => ?_)
  exact ((contDiffOn_pderiv5_of_isOpen hg.isOpen_domain (hg.smooth 0 ν) μ).comp
    embedSection_smooth.contDiffOn (embedSection_maps S)).mul (hV ν)

lemma ambientBeta1_smooth {S : CompactT2HorizonShell3} {g : Sym2Field5}
    (hg : SatisfiesEinsteinVacuum5 g S.collarDomain5) :
    ContDiffOn ℝ (⊤ : ℕ∞) (ambientBeta1 S g) S.U_shell := by
  unfold ambientBeta1
  apply ambientTwist_smooth hg
  intro ν
  have h (i : Fin 5) : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => embed4_5 0 q i) S.U_shell :=
    ((proj5CLM i).contDiff.comp embedSection_smooth).contDiffOn
  fin_cases ν <;> simp [torusGen1_5,mkVec5]
  · exact contDiffOn_const
  · exact (h 2).neg
  · exact h 1
  · exact contDiffOn_const
  · exact contDiffOn_const

lemma ambientBeta2_smooth {S : CompactT2HorizonShell3} {g : Sym2Field5}
    (hg : SatisfiesEinsteinVacuum5 g S.collarDomain5) :
    ContDiffOn ℝ (⊤ : ℕ∞) (ambientBeta2 S g) S.U_shell := by
  unfold ambientBeta2
  apply ambientTwist_smooth hg
  intro ν
  have h (i : Fin 5) : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => embed4_5 0 q i) S.U_shell :=
    ((proj5CLM i).contDiff.comp embedSection_smooth).contDiffOn
  fin_cases ν <;> simp [torusGen2_5,mkVec5]
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact (h 4).neg
  · exact h 3

lemma collarBeltChart5_embedSection (S : CompactT2HorizonShell3) (x : Vec3) :
    collarBeltChart5 S (embedBelt3_5CLM x)=embed4_5 0 (S.chart (x 0) (x 1) (x 2)) := by
  rw [embedBelt3_5CLM_eq_mkVec5]
  simp [collarBeltChart5,mkVec5]

lemma beltAlpha_eq_ambient {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {x : Vec3} (hx : x∈beltDomain3) :
    beltAlpha S g x=ambientAlpha S g (S.chart (x 0) (x 1) (x 2)) := by
  obtain ⟨hz,_⟩ := embedBelt3_5_mem_collarBeltRegSet5 D hx
  unfold beltAlpha ambientAlpha
  rw [pderiv5_one_collarBeltMetric5_zero_zero S D.vacuum.smooth hz.1,
    collarBeltChart5_embedSection]
  ring

lemma beltBeta_eq_twist {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {x : Vec3} (hx : x∈beltDomain3) (a : Fin 3) :
    beltBeta S g a x=S.horizonTwistForm5 g (embed4_5 0 (S.chart (x 0) (x 1) (x 2)))
      (colJ5 (collarBeltChart5 S) (embedBelt3_5CLM x) (spatialIdx5 a)) := by
  obtain ⟨hz,hz1⟩ := embedBelt3_5_mem_collarBeltRegSet5 D hx
  have heq : pderiv5 1 (fun w => collarBeltMetric5 S g w (spatialIdx5 a) 0) (embedBelt3_5CLM x) =
      pderiv5 1 (fun w => collarBeltMetric5 S g w 0 (spatialIdx5 a)) (embedBelt3_5CLM x) := by
    apply pderiv5_congr_nhds
    filter_upwards [(isOpen_collarBeltBox5 S).mem_nhds hz.1] with w hw
    exact (collarBeltMetric5_isSymm S (fun z hz => (D.vacuum.lorentzian z hz).isSymm) hw).apply _ _
  unfold beltBeta
  rw [heq,radialJet_eq_twistForm D hz.1 hz1 a,neg_neg,collarBeltChart5_embedSection]

lemma beltBeta_angular_eq_ambient {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {x : Vec3} (hx : x∈beltDomain3) :
    beltBeta S g 1 x=ambientBeta1 S g (S.chart (x 0) (x 1) (x 2)) ∧
    beltBeta S g 2 x=ambientBeta2 S g (S.chart (x 0) (x 1) (x 2)) := by
  obtain ⟨hz,hz1⟩ := embedBelt3_5_mem_collarBeltRegSet5 D hx
  have htr := chart_pderiv3_one_two_eq_torusGen S (show x 0∈Ioo (-1:ℝ) 1 from hx) (x 1) (x 2) 0
  constructor
  · rw [beltBeta_eq_twist D hx, colJ5_collarBeltChart5_horizon_spatial S hz.1 hz1]
    unfold ambientBeta1
    rw [← htr.1]
    congr 2
    simp [embedBelt3_5CLM_eq_mkVec5,mkVec5]
  · rw [beltBeta_eq_twist D hx, colJ5_collarBeltChart5_horizon_spatial S hz.1 hz1]
    unfold ambientBeta2
    rw [← htr.2]
    congr 2
    simp [embedBelt3_5CLM_eq_mkVec5,mkVec5]

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
