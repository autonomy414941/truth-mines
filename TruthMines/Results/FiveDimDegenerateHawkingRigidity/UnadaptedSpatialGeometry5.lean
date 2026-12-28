/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingBeltCalculus5

@[expose] public noncomputable section

open Filter Finset Function intervalIntegral Matrix MeasureTheory Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

lemma embedBelt_eq_zeroTime {z : Vec5} (hz0 : z 0=0) (hz1 : z 1=0) :
    embedBelt3_5CLM (projBelt5_3 z)=z := by
  rw [embedBelt3_5CLM_eq_mkVec5]
  ext i
  fin_cases i <;> simp [projBelt5_3,mkVec3,mkVec5,hz0,hz1]

def nativeTwist (S : CompactT2HorizonShell3) (g : Sym2Field5) (x : Vec3) (a : Fin 3) : ℝ :=
  beltBeta S g a x

lemma nativeTwist_smooth {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂) (a : Fin 3) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => nativeTwist S g x a) beltDomain3 := beltBeta_smooth D a

lemma sectionChartMetric3_smooth
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂) (a b : Fin 3) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => S.sectionChartMetric3 g x a b) beltDomain3 :=
  ((contDiffOn_collarBeltMetric5 S D.vacuum.smooth (spatialIdx5 a) (spatialIdx5 b)).comp
      embedBelt3_5CLM.contDiff.contDiffOn (fun _ hx => (embedBelt3_5_mem_collarBeltRegSet5 D hx).1.1)).congr
      fun _x hx => sectionChartMetric3_eq_collarBeltMetric5 S g hx a b

lemma sectionChartMetric3_matches_zeroTime
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {z : Vec5}
    (hz : z∈collarBeltRegSet5 S g) (hz1 : z 1=0) (hz0 : z 0=0) (a b : Fin 3) :
    collarBeltMetric5 S g z (spatialIdx5 a) (spatialIdx5 b) =
      S.sectionChartMetric3 g (projBelt5_3 z) a b := by
  have hx : projBelt5_3 z∈beltDomain3 := hz.1.2
  rw [sectionChartMetric3_eq_collarBeltMetric5 S g hx,embedBelt_eq_zeroTime hz0 hz1]

lemma collarBeltMetric5_horizon_inv_spatial_eq
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {z : Vec5} (hz : z ∈ collarBeltRegSet5 S g) (hz1 : z 1 = 0) (hz0 : z 0=0) (a b : Fin 3) :
    (collarBeltMetric5 S g z)⁻¹ (spatialIdx5 a) (spatialIdx5 b) =
      (S.sectionChartMetric3 g (projBelt5_3 z))⁻¹ a b := by
  have hx : projBelt5_3 z ∈ beltDomain3 := by
    simpa [projBelt5_3, beltDomain3, mkVec3] using hz.1.2
  have hγ_eq : (fun c d : Fin 3 => collarBeltMetric5 S g z (spatialIdx5 c) (spatialIdx5 d)) =
      S.sectionChartMetric3 g (projBelt5_3 z) := by
    ext c d
    exact sectionChartMetric3_matches_zeroTime hz hz1 hz0 c d
  rw [collarBeltMetric5_inv_eq D hz, hγ_eq]
  fin_cases a <;> fin_cases b <;> rfl

lemma sectionChartMetric3_det_ne_zero
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {x : Vec3} (hx : x ∈ beltDomain3) :
    (S.sectionChartMetric3 g x).det ≠ 0 := by
  obtain ⟨hw_reg, hw1⟩ := embedBelt3_5_mem_collarBeltRegSet5 D hx
  let M := collarBeltMetric5 S g (embedBelt3_5CLM x)
  have hMMi : M * M⁻¹ = 1 :=
    Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hw_reg.2)
  obtain ⟨_, h0a, _⟩ := collarBeltMetric5_horizon_zero_entries D hw_reg.1 hw1
  obtain ⟨_, _, _, h1a⟩ := collarBeltMetric5_one_entries D hw_reg.1
  have hsym := collarBeltMetric5_isSymm S
    (fun z hz => (D.vacuum.lorentzian z hz).isSymm) hw_reg.1
  have hγ_mul : S.sectionChartMetric3 g x * (S.sectionChartMetric3 g x)⁻¹ = 1 := by
    ext a c
    have hm := congr_fun (congr_fun hMMi (spatialIdx5 a)) (spatialIdx5 c)
    rw [Matrix.mul_apply, Fin.sum_univ_five] at hm
    have hM_a0 : M (spatialIdx5 a) 0 = 0 := by
      have hs := congr_fun (congr_fun hsym 0) (spatialIdx5 a)
      simpa [Matrix.transpose_apply, M] using hs.trans (h0a a)
    have hM_a1 : M (spatialIdx5 a) 1 = 0 := h1a.2 a
    rw [hM_a0, hM_a1, zero_mul, zero_mul, zero_add, zero_add] at hm
    have hpr : projBelt5_3 (embedBelt3_5CLM x) = x := projBelt5_3_embedBelt3_5 x
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    have hrew : ∀ b : Fin 3,
        S.sectionChartMetric3 g x a b * (S.sectionChartMetric3 g x)⁻¹ b c =
          M (spatialIdx5 a) (spatialIdx5 b) * M⁻¹ (spatialIdx5 b) (spatialIdx5 c) := fun b => by
      rw [sectionChartMetric3_eq_collarBeltMetric5 S g hx a b,
          collarBeltMetric5_horizon_inv_spatial_eq D hw_reg hw1 (by simp [embedBelt3_5CLM_eq_mkVec5,mkVec5]) b c, hpr]
    rw [hrew 0, hrew 1, hrew 2]
    have h1_eq : (1 : Matrix (Fin 5) (Fin 5) ℝ) (spatialIdx5 a) (spatialIdx5 c) =
        (1 : Matrix (Fin 3) (Fin 3) ℝ) a c := by
      fin_cases a <;> fin_cases c <;> simp [spatialIdx5, Matrix.one_apply]
    simpa [spatialIdx5, h1_eq] using hm
  have hdet1 : (S.sectionChartMetric3 g x).det * (S.sectionChartMetric3 g x)⁻¹.det = 1 := by
    rw [← Matrix.det_mul, hγ_mul, Matrix.det_one]
  exact left_ne_zero_of_mul_eq_one hdet1

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
