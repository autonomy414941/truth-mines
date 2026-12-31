/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble.SzegoToeplitz
public import Mathlib.MeasureTheory.Integral.PeakFunction
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Group.Integral

/-! # Fejér averages on the actual rank-one unitary circle

The nonnegative Fejér kernel has unit normalized Haar mass, its standard
triangular Fourier coefficients, and is an approximation of the identity.
These averages will transfer the strong Szegő estimate from finite
Fourier logarithms to integrable logarithms.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Matrix Topology ENNReal
open Matrix Finset MeasureTheory Filter Set
namespace TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble

open TruthMines.Core.LinearAlgebra
open UnitaryWeylIntegration

def circleGeom (u : UN 1) (m : ℕ) : ℂ :=
  ∑ i ∈ Finset.range m, (un1Entry u)^i

private theorem circleGeom_cross (u : UN 1) (m : ℕ) :
    star (circleGeom u m)*(un1Entry u)^m =
      ∑ i ∈ Finset.range m, (un1Entry u)^(i+1) := by
  unfold circleGeom
  rw [star_sum,Finset.sum_mul,← Finset.sum_range_reflect (f:=fun i => (un1Entry u)^(i+1))]
  apply Finset.sum_congr rfl
  intro i hi
  have h : m=i+(m-1-i+1) := by have := Finset.mem_range.mp hi; omega
  rw [star_pow,un1Entry_star,inv_pow,show (un1Entry u)^m=(un1Entry u)^i*(un1Entry u)^(m-1-i+1) by
    rw [← pow_add,← h],← mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ (un1Entry_ne_zero u)),one_mul]

private theorem circleGeom_normExpansion (u : UN 1) (m : ℕ) :
    star (circleGeom u m)*circleGeom u m =
      (m:ℂ) + ∑ j ∈ Finset.range m, ((m-(j+1):ℕ):ℂ)*((un1Entry u)^(j+1)+star ((un1Entry u)^(j+1))) := by
  induction m with
  | zero => simp [circleGeom]
  | succ m ih =>
    have hnext : circleGeom u (m+1)=circleGeom u m+(un1Entry u)^m := by
      simp [circleGeom,Finset.sum_range_succ]
    have hstar : star ((un1Entry u)^m)*circleGeom u m =
        ∑ i ∈ Finset.range m, star ((un1Entry u)^(i+1)) := by
      have h := congrArg star (circleGeom_cross u m)
      simpa only [star_mul,star_star,star_sum] using h
    have hunit : star ((un1Entry u)^m)*(un1Entry u)^m=1 := by
      rw [complex_star_mul_eq_norm_sq,norm_pow,un1Entry_norm]
      norm_num
    rw [hnext,star_add,add_mul,mul_add,mul_add,ih,circleGeom_cross,hstar,hunit,Finset.sum_range_succ]
    simp only [Nat.sub_self,Nat.cast_zero,zero_mul,add_zero,Nat.cast_succ]
    have hsum :
        ∑ j ∈ Finset.range m, ((m+1-(j+1):ℕ):ℂ)*((un1Entry u)^(j+1)+star ((un1Entry u)^(j+1))) =
        (∑ j ∈ Finset.range m, ((m-(j+1):ℕ):ℂ)*((un1Entry u)^(j+1)+star ((un1Entry u)^(j+1)))) +
          (∑ j ∈ Finset.range m, (un1Entry u)^(j+1)) +
          ∑ j ∈ Finset.range m, star ((un1Entry u)^(j+1)) := by
      rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      have hh : m+1-(j+1)=(m-(j+1))+1 := by have := Finset.mem_range.mp hj; omega
      rw [hh,Nat.cast_add,Nat.cast_one]
      ring
    rw [hsum]
    abel

/-- Fejér kernel with m+1 terms in the geometric sum. -/
def fejerKernel (m : ℕ) (u : UN 1) : ℝ :=
  ‖circleGeom u (m+1)‖^2/((m+1:ℕ):ℝ)

theorem fejerKernel_nonneg (m : ℕ) (u : UN 1) : 0≤fejerKernel m u := by
  unfold fejerKernel; positivity

theorem continuous_fejerKernel (m : ℕ) : Continuous (fejerKernel m) := by
  unfold fejerKernel circleGeom
  exact ((continuous_finsetSum _ fun i hi => continuous_un1Entry.pow i).norm.pow _).div_const _

def fejerWeight (m : ℕ) (j : Fin (m+1)) : ℝ :=
  ((m+1-(j.val+1):ℕ):ℝ)/((m+1:ℕ):ℝ)

theorem fejerWeight_nonneg (m : ℕ) (j : Fin (m+1)) : 0≤fejerWeight m j := by
  unfold fejerWeight; positivity

theorem fejerWeight_le_one (m : ℕ) (j : Fin (m+1)) : fejerWeight m j≤1 := by
  unfold fejerWeight
  exact (div_le_one (by positivity)).2 (by exact_mod_cast Nat.sub_le _ _)

theorem fejerKernel_fourier (m : ℕ) (u : UN 1) :
    (fejerKernel m u:ℂ) =
      1 + ∑ j : Fin (m+1), (fejerWeight m j:ℂ)*((un1Entry u)^(j.val+1)+star ((un1Entry u)^(j.val+1))) := by
  unfold fejerKernel fejerWeight
  rw [Complex.ofReal_div,← complex_star_mul_eq_norm_sq,circleGeom_normExpansion]
  simp only [Complex.ofReal_natCast,Complex.ofReal_div]
  rw [add_div,div_self (by exact_mod_cast Nat.succ_ne_zero m),Finset.sum_div]
  rw [← Fin.sum_univ_eq_sum_range (fun j => ((m+1-(j+1):ℕ):ℂ) * ((un1Entry u)^(j+1)+star ((un1Entry u)^(j+1))) / ((m+1:ℕ):ℂ))]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem integral_fejerKernel (m : ℕ) : (∫ u, fejerKernel m u ∂unHaar 1)=1 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [fejerKernel_fourier]
  have hi (j : Fin (m+1)) :
      Integrable (fun u => (fejerWeight m j:ℂ)*((un1Entry u)^(j.val+1)+star ((un1Entry u)^(j.val+1)))) (unHaar 1) :=
    (continuous_const.mul ((continuous_un1Entry.pow _).add (continuous_un1Entry.pow _).star)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_add (integrable_const _) (integrable_finsetSum _ fun j hj=>hi j),
    integral_finsetSum _ (fun j hj => hi j)]
  have hp (j : Fin (m+1)) : (∫ u, (un1Entry u)^(j.val+1) ∂unHaar 1)=0 := by
    have h := integral_un1Entry_zpow ((j.val+1:ℕ):ℤ)
    rw [ite_eq_right (by exact_mod_cast Nat.succ_ne_zero j.val)] at h
    simpa only [zpow_natCast] using h
  have hI (j : Fin (m+1)) : Integrable (fun u => (un1Entry u)^(j.val+1)) (unHaar 1) :=
    (continuous_un1Entry.pow _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he (j : Fin (m+1)) :
      (∫ u, (fejerWeight m j:ℂ)*((un1Entry u)^(j.val+1)+star ((un1Entry u)^(j.val+1))) ∂unHaar 1)=0 := by
    have hs : Integrable (fun u => star ((un1Entry u)^(j.val+1))) (unHaar 1) :=
      (continuous_un1Entry.pow _).star.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hz : (∫ u, star ((un1Entry u)^(j.val+1)) ∂unHaar 1)=0 := by
      change (∫ u, (starRingEnd ℂ) ((un1Entry u)^(j.val+1)) ∂unHaar 1)=0
      rw [integral_conj,hp,map_zero]
    rw [integral_const_mul,integral_add (hI j) hs,hz,hp,add_zero,mul_zero]
  simp_rw [he]
  simp

private theorem un1Entry_one : un1Entry (1:UN 1)=1 := by simp [un1Entry]

private theorem un1Entry_inv (u : UN 1) : un1Entry u⁻¹=(un1Entry u)⁻¹ := by
  calc
    _ = un1Entry u⁻¹*(un1Entry u*(un1Entry u)⁻¹) := by rw [mul_inv_cancel₀ (un1Entry_ne_zero u),mul_one]
    _ = _ := by rw [← mul_assoc,← un1Entry_mul,inv_mul_cancel,un1Entry_one,one_mul]

private theorem fejerKernel_offIdentity (m : ℕ) (u : UN 1) {δ : ℝ}
    (hδ : 0<δ) (hu : δ≤‖un1Entry u-1‖) :
    fejerKernel m u ≤ (2/δ)^2/((m+1:ℕ):ℝ) := by
  have h := geom_sum_mul (un1Entry u) (m+1)
  change circleGeom u (m+1)*(un1Entry u-1)=(un1Entry u)^(m+1)-1 at h
  have hn := congrArg norm h
  rw [norm_mul] at hn
  have hle : ‖circleGeom u (m+1)‖ * δ ≤ 2 := calc
    _ ≤ ‖circleGeom u (m+1)‖*‖un1Entry u-1‖ := mul_le_mul_of_nonneg_left hu (norm_nonneg _)
    _ = _ := hn
    _ ≤ ‖(un1Entry u)^(m+1)‖+‖(1:ℂ)‖ := norm_sub_le _ _
    _ = 2 := by simp [norm_pow,un1Entry_norm]; norm_num
  unfold fejerKernel
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ((le_div_iff₀ hδ).2 hle) _) (by positivity)

theorem fejerKernel_tendstoUniformlyOn (V : Set (UN 1)) (hV : IsOpen V) (h1 : (1:UN 1)∈V) :
    TendstoUniformlyOn fejerKernel 0 atTop Vᶜ := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_cases hne : (Vᶜ).Nonempty
  · have hc : Continuous (fun u => ‖un1Entry u-1‖) := (continuous_un1Entry.sub continuous_const).norm
    obtain ⟨v,hv,hvmin⟩ := hV.isClosed_compl.isCompact.exists_isMinOn hne hc.continuousOn
    let δ := ‖un1Entry v-1‖
    have hδ : 0<δ := by
      apply norm_pos_iff.mpr
      intro he
      have hv1 : v=1 := entry_injective (by rw [un1Entry_one]; exact sub_eq_zero.mp he)
      exact hv (hv1.symm ▸ h1)
    have ht : Tendsto (fun m : ℕ => (2/δ)^2/((m+1:ℕ):ℝ)) atTop (𝓝 0) := by
      have htop : Tendsto (fun m : ℕ => ((m+1:ℕ):ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
      exact tendsto_const_nhds.div_atTop htop
    filter_upwards [(Metric.tendsto_nhds.mp ht) ε hε] with m hm u hu
    change dist (0:ℝ) (fejerKernel m u)<ε
    rw [dist_comm,Real.dist_eq,sub_zero,abs_of_nonneg (fejerKernel_nonneg m u)]
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (show 0≤(2/δ)^2/((m+1:ℕ):ℝ) by positivity)] at hm
    exact (fejerKernel_offIdentity m u hδ (hvmin hu)).trans_lt hm
  · exact Filter.Eventually.of_forall fun _ u hu => (hne ⟨u,hu⟩).elim


def logMean (L : UN 1 → ℝ) : ℝ := ∫ u, L u ∂unHaar 1

def fejerApprox (m : ℕ) (L : UN 1 → ℝ) (x : UN 1) : ℝ :=
  ∫ y, fejerKernel m (y*x⁻¹)*L y ∂unHaar 1

def fejerCoefficient (m : ℕ) (L : UN 1 → ℝ) (j : Fin (m+1)) : ℂ :=
  (fejerWeight m j:ℂ)*fourierCoefficient (fun u => (L u:ℂ)) (j.val+1)

theorem fejerApprox_translation (m : ℕ) (L : UN 1 → ℝ) (x : UN 1) :
    fejerApprox m L x = ∫ v, fejerKernel m v*L (v*x) ∂unHaar 1 := by
  unfold fejerApprox
  rw [← integral_mul_right_eq_self (fun y => fejerKernel m (y*x⁻¹)*L y) x]
  simp [mul_assoc]

private theorem integrable_log_mul_character {L : UN 1 → ℝ} (hL : Integrable L (unHaar 1)) (n : ℕ) :
    Integrable (fun y => (un1Entry y)^n*(L y:ℂ)) (unHaar 1) := by
  apply (Complex.ofRealCLM.integrable_comp hL).bdd_mul (c:=1)
    (continuous_un1Entry.pow n).aestronglyMeasurable
  exact ae_of_all _ fun u => by
    change ‖(un1Entry u)^n‖≤1
    rw [norm_pow,un1Entry_norm,one_pow]

private theorem integrable_log_mul_conjCharacter {L : UN 1 → ℝ} (hL : Integrable L (unHaar 1)) (n : ℕ) :
    Integrable (fun y => star ((un1Entry y)^n)*(L y:ℂ)) (unHaar 1) := by
  apply (Complex.ofRealCLM.integrable_comp hL).bdd_mul (c:=1)
    (continuous_un1Entry.pow n).star.aestronglyMeasurable
  exact ae_of_all _ fun u => by
    change ‖star ((un1Entry u)^n)‖≤1
    rw [norm_star,norm_pow,un1Entry_norm,one_pow]

private theorem positiveFourier_eq (L : UN 1 → ℝ) (n : ℕ) :
    fourierCoefficient (fun u => (L u:ℂ)) n =
      ∫ y, star ((un1Entry y)^n)*(L y:ℂ) ∂unHaar 1 := by
  unfold fourierCoefficient
  apply integral_congr_ae
  filter_upwards [] with y
  rw [star_pow,un1Entry_star,_root_.zpow_neg,zpow_natCast,inv_pow]

private theorem negativeFourier_eq (L : UN 1 → ℝ) (n : ℕ) :
    (∫ y, (un1Entry y)^n*(L y:ℂ) ∂unHaar 1) =
      star (fourierCoefficient (fun u => (L u:ℂ)) n) := by
  rw [positiveFourier_eq]
  change _ = (starRingEnd ℂ) (∫ y, star ((un1Entry y)^n)*(L y:ℂ) ∂unHaar 1)
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards [] with y
  change _ = star (star ((un1Entry y)^n)*(L y:ℂ))
  rw [star_mul,star_star,Complex.star_def,Complex.conj_ofReal,mul_comm]

/-- Fejér average as the exact finite Fourier polynomial, including the
constant coefficient and triangular weights. -/
theorem fejerApprox_fourier (m : ℕ) (L : UN 1 → ℝ) (hL : Integrable L (unHaar 1)) (x : UN 1) :
    fejerApprox m L x =
      logMean L+2*(∑ j : Fin (m+1), fejerCoefficient m L j*(un1Entry x)^(j.val+1)).re := by
  apply Complex.ofReal_injective
  let A : ℂ := ∑ j : Fin (m+1), fejerCoefficient m L j*(un1Entry x)^(j.val+1)
  change _ = ((logMean L+2*A.re:ℝ):ℂ)
  have hre : ((2*A.re:ℝ):ℂ) = A+star A := by
    apply Complex.ext <;> simp only [Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,Complex.add_im,
      Complex.star_def,Complex.conj_re,Complex.conj_im] <;> ring
  rw [Complex.ofReal_add,hre,← add_assoc]
  unfold A fejerApprox logMean
  rw [← integral_complex_ofReal]
  have hp (y : UN 1) :
      ((fejerKernel m (y*x⁻¹)*L y:ℝ):ℂ) = (L y:ℂ) + ∑ j : Fin (m+1),
      (fejerWeight m j:ℂ)*((un1Entry y)^(j.val+1)*star ((un1Entry x)^(j.val+1))+
        (un1Entry x)^(j.val+1)*star ((un1Entry y)^(j.val+1)))*(L y:ℂ) := by
    simp only [Complex.ofReal_mul,fejerKernel_fourier,un1Entry_mul,un1Entry_inv,← un1Entry_star,
      mul_pow,star_mul,star_pow,star_star,add_mul,one_mul,Finset.sum_mul]
  simp_rw [hp]
  have hc : Integrable (fun y => (L y:ℂ)) (unHaar 1) := Complex.ofRealCLM.integrable_comp hL
  have hi (j : Fin (m+1)) : Integrable (fun y =>
      (fejerWeight m j:ℂ)*((un1Entry y)^(j.val+1)*star ((un1Entry x)^(j.val+1))+
        (un1Entry x)^(j.val+1)*star ((un1Entry y)^(j.val+1)))*(L y:ℂ)) (unHaar 1) := by
    let f : C(UN 1,ℂ) := ⟨fun y => (fejerWeight m j:ℂ)*
      ((un1Entry y)^(j.val+1)*star ((un1Entry x)^(j.val+1))+
        (un1Entry x)^(j.val+1)*star ((un1Entry y)^(j.val+1))),
      continuous_const.mul (((continuous_un1Entry.pow _).mul continuous_const).add
        (continuous_const.mul (continuous_un1Entry.pow _).star))⟩
    exact hc.bdd_mul f.continuous.aestronglyMeasurable (ae_of_all _ f.norm_coe_le_norm)
  rw [integral_add hc (integrable_finsetSum _ (fun j hj=>hi j)),integral_finsetSum _ (fun j hj=>hi j)]
  rw [integral_complex_ofReal,star_sum,add_assoc,← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hsplit (y : UN 1) :
      (fejerWeight m j:ℂ)*((un1Entry y)^(j.val+1)*star ((un1Entry x)^(j.val+1))+
        (un1Entry x)^(j.val+1)*star ((un1Entry y)^(j.val+1)))*(L y:ℂ) =
        ((fejerWeight m j:ℂ)*star ((un1Entry x)^(j.val+1)))*((un1Entry y)^(j.val+1)*(L y:ℂ)) +
        ((fejerWeight m j:ℂ)*(un1Entry x)^(j.val+1))*(star ((un1Entry y)^(j.val+1))*(L y:ℂ)) := by ring
  simp_rw [hsplit]
  rw [integral_add ((integrable_log_mul_character hL _).const_mul _) ((integrable_log_mul_conjCharacter hL _).const_mul _),
    integral_const_mul,integral_const_mul,negativeFourier_eq,← positiveFourier_eq]
  unfold fejerCoefficient
  rw [star_mul,star_mul,Complex.star_def,Complex.conj_ofReal]
  push_cast
  ring

theorem continuous_fejerApprox (m : ℕ) (L : UN 1 → ℝ) (hL : Integrable L (unHaar 1)) :
    Continuous (fejerApprox m L) := by
  rw [show fejerApprox m L = (fun x => logMean L+2*(∑ j : Fin (m+1), fejerCoefficient m L j*(un1Entry x)^(j.val+1)).re) from
    funext (fejerApprox_fourier m L hL)]
  exact continuous_const.add (continuous_const.mul
    (Complex.continuous_re.comp (continuous_finsetSum _ fun j hj => continuous_const.mul (continuous_un1Entry.pow _))))

end TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble
