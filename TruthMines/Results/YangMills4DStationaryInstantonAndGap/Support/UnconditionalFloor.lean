/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DStationaryInstantonAndGap.Support.DiscreteGN4D
public import TruthMines.Results.YangMills4DStationaryGap.VacuumIsolation

/-! Quantitative classical vacuum isolation using a direct mixed-axis
lattice Gagliardo–Nirenberg estimate and the accepted Wilson Weitzenböck identity. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.YangMills4DStationaryInstantonAndGap.Support

open TruthMines.Results.YangMills4DStationaryGap

open TruthMines.Core.MeasureTheory.GaugeTheory
open DiscreteGN
open scoped BigOperators

def pairLatticeEquiv : L4 ≃ SiteZ4 :=
  (Equiv.prodAssoc ℤ ℤ (ℤ × ℤ)).trans siteEquivInt4

theorem pairLattice_outerStep1 (x : L4) :
    pairLatticeEquiv (outerStep1 x) = shiftSiteZ4 (pairLatticeEquiv x) 0 := by
  ext i
  fin_cases i <;> simp [pairLatticeEquiv, siteEquivInt4, shiftSiteZ4, outerStep1, step1Equiv]

theorem pairLattice_outerStep2 (x : L4) :
    pairLatticeEquiv (outerStep2 x) = shiftSiteZ4 (pairLatticeEquiv x) 1 := by
  ext i
  fin_cases i <;> simp [pairLatticeEquiv, siteEquivInt4, shiftSiteZ4, outerStep2, step2Equiv]

theorem pairLattice_innerStep1 (x : L4) :
    pairLatticeEquiv (innerStep1 x) = shiftSiteZ4 (pairLatticeEquiv x) 2 := by
  ext i
  fin_cases i <;> simp [pairLatticeEquiv, siteEquivInt4, shiftSiteZ4, innerStep1, step1Equiv]

theorem pairLattice_innerStep2 (x : L4) :
    pairLatticeEquiv (innerStep2 x) = shiftSiteZ4 (pairLatticeEquiv x) 3 := by
  ext i
  fin_cases i <;> simp [pairLatticeEquiv, siteEquivInt4, shiftSiteZ4, innerStep2, step2Equiv]

def siteDiff (u : SiteZ4 → ℝ) (i : Fin 4) (x : SiteZ4) : ℝ :=
  u (shiftSiteZ4 x i)-u x

set_option maxHeartbeats 800000 in
theorem site_energy_eq (u : SiteZ4 → ℝ)
    (hu : Summable fun x : SiteZ4 => ∑ i : Fin 4, siteDiff u i x^2) :
    outerEnergy (u ∘ pairLatticeEquiv) + innerEnergy (u ∘ pairLatticeEquiv) =
      ∑' x : SiteZ4, ∑ i : Fin 4, siteDiff u i x^2 := by
  have hs (i : Fin 4) : Summable (fun x : SiteZ4 => siteDiff u i x^2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun x =>
      Finset.single_le_sum (f := fun j : Fin 4 => siteDiff u j x^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)) hu
  have he1 : eqDiff outerStep1 (u ∘ pairLatticeEquiv) = (siteDiff u 0) ∘ pairLatticeEquiv := by
    funext x
    simp [eqDiff,siteDiff,Function.comp_def,pairLattice_outerStep1]
  have he2 : eqDiff outerStep2 (u ∘ pairLatticeEquiv) = (siteDiff u 1) ∘ pairLatticeEquiv := by
    funext x
    simp [eqDiff,siteDiff,Function.comp_def,pairLattice_outerStep2]
  have he3 : eqDiff innerStep1 (u ∘ pairLatticeEquiv) = (siteDiff u 2) ∘ pairLatticeEquiv := by
    funext x
    simp [eqDiff,siteDiff,Function.comp_def,pairLattice_innerStep1]
  have he4 : eqDiff innerStep2 (u ∘ pairLatticeEquiv) = (siteDiff u 3) ∘ pairLatticeEquiv := by
    funext x
    simp [eqDiff,siteDiff,Function.comp_def,pairLattice_innerStep2]
  rw [outerEnergy,innerEnergy,he1,he2,he3,he4]
  simp_rw [sqSum_equiv]
  rw [Summable.tsum_finsetSum (fun i _ => hs i)]
  simp [Fin.sum_univ_succ, sqSum] <;> ring

theorem site_gagliardo_nirenberg (u : SiteZ4 → ℝ) (h0 : ∀ x, 0 ≤ u x)
    (hu : Summable fun x => u x^2)
    (he : Summable fun x : SiteZ4 => ∑ i : Fin 4, siteDiff u i x^2) :
    (∑' x, u x^3) ≤ Real.sqrt (∑' x, u x^2) *
      (∑' x : SiteZ4, ∑ i : Fin 4, siteDiff u i x^2)/4 := by
  have hg := (gagliardoNirenberg4 (u := u ∘ pairLatticeEquiv) (fun x => h0 _) (summable_sq_equiv pairLatticeEquiv hu)).2
  rw [sqSum_equiv,site_energy_eq u he] at hg
  have hC : (∑' x : L4, (u ∘ pairLatticeEquiv) x^3) = (∑' x : SiteZ4, u x^3) :=
    Equiv.tsum_eq pairLatticeEquiv (fun x => u x^3)
  rw [hC] at hg
  exact hg

theorem stationaryActionFloor_threeSixteenths (U : LinkField (SUN 2))
    (hstat : IsStationaryWilsonZ4 U) (hnot : ¬ IsPureGaugeZ4 U) :
    (3/16 : ℝ) < wilsonDefectActionZ4 U := by
  by_contra hn
  have hS : wilsonDefectActionZ4 U ≤ (3/16 : ℝ) := le_of_not_gt hn
  have hd (p : PlaquetteZ4) : plaquetteDefectZ4 U p ≤ (3/16 : ℝ) :=
    (Summable.le_tsum hstat.1 p (fun q _ => plaquetteDefectZ4_nonneg (by decide) U q)).trans hS
  have hsq : Summable fun x => siteH U x^2 :=
    (summable_siteH2 hstat.1).congr fun x => (siteH_sq U x).symm
  have hnorm : (∑' x, siteH U x^2) = 2 * wilsonDefectActionZ4 U := by
    simp_rw [siteH_sq]
    exact tsum_siteH2_eq_two_wilsonDefectActionZ4 hstat.1
  have hD := summable_siteD hstat hd
  obtain ⟨hEs,hEl⟩ := tsum_weighted_siteH_diff_sq_le U (fun _ => 1) (fun _ => zero_le_one)
    (K := 1) le_rfl (fun _ _ => by simp) (by simpa only [one_mul] using hD)
  simp only [one_mul] at hEs hEl
  have hgn := site_gagliardo_nirenberg (siteH U) (siteH_nonneg U) hsq hEs
  rw [hnorm] at hgn
  have hN : Real.sqrt (2*wilsonDefectActionZ4 U) ≤ (31/50 : ℝ) := by
    refine (Real.sqrt_le_sqrt (show 2*wilsonDefectActionZ4 U ≤ (31/50 : ℝ)^2 by linarith)).trans_eq ?_
    exact Real.sqrt_sq (by norm_num)
  have hM : Real.sqrt (2*(3/16 : ℝ)) ≤ (31/50 : ℝ) := by
    refine (Real.sqrt_le_sqrt (show 2*(3/16 : ℝ) ≤ (31/50 : ℝ)^2 by norm_num)).trans_eq ?_
    exact Real.sqrt_sq (by norm_num)
  have hrt6lo : (12/5 : ℝ) ≤ Real.sqrt 6 := by
    have h := Real.sqrt_le_sqrt (show (12/5 : ℝ)^2 ≤ 6 by norm_num)
    rwa [Real.sqrt_sq (by norm_num)] at h
  have hrt6hi : Real.sqrt 6 ≤ (49/20 : ℝ) := by
    have h := Real.sqrt_le_sqrt (show (6 : ℝ) ≤ (49/20 : ℝ)^2 by norm_num)
    rwa [Real.sqrt_sq (by norm_num)] at h
  have hC1 : 8/Real.sqrt 6 ≤ (10/3 : ℝ) := by
    have hpos : 0 < Real.sqrt 6 := by positivity
    rw [div_le_iff₀ hpos]
    linarith
  have hC2 : 2*Real.sqrt 6*Real.sqrt (2*(3/16 : ℝ)) ≤ (2*(49/20)*(31/50) : ℝ) := by
    exact mul_le_mul (mul_le_mul_of_nonneg_left hrt6hi (by norm_num)) hM
      (Real.sqrt_nonneg _) (by norm_num)
  have hC : 8/Real.sqrt 6+2*Real.sqrt 6*Real.sqrt (2*(3/16 : ℝ)) ≤ (32/5 : ℝ) := by
    linarith
  let Q := ∑' x, siteH U x^3
  have hQ0 : 0 ≤ Q := tsum_nonneg fun x => pow_nonneg (siteH_nonneg U x) 3
  have hEnn : 0 ≤ ∑' x : SiteZ4, ∑ i : Fin 4, siteDiff (siteH U) i x^2 :=
    tsum_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcontract : Q ≤ (124/125 : ℝ)*Q := by
    calc
      Q ≤ Real.sqrt (2*wilsonDefectActionZ4 U) *
          (∑' x : SiteZ4, ∑ i : Fin 4, siteDiff (siteH U) i x^2)/4 := hgn
      _ ≤ (31/50 : ℝ)*(∑' x, siteD U x)/4 := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul hN hEl hEnn (by norm_num)) (by norm_num)
      _ ≤ (31/50 : ℝ)*((32/5 : ℝ)*Q)/4 := by
        have hDD := (tsum_siteD_le hstat hd).trans (mul_le_mul_of_nonneg_right hC hQ0)
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hDD (by norm_num)) (by norm_num)
      _ = _ := by ring
  exact hnot (isPureGaugeZ4_of_siteH_cube_contraction hstat.1 hd (by norm_num) hcontract)

end TruthMines.Results.YangMills4DStationaryInstantonAndGap.Support
