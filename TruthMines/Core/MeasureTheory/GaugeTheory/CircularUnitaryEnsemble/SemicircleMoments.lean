/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble.GrossWittenWeights
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic

/-! # Exact moments of the semicircular law

The standard real semicircle is realized via the existing semicircular
Haar weight: the image of the unitary rank-one coordinate under twice
its real part. Fourier orthogonality evaluates all moments. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Finset MeasureTheory Filter Set
open scoped BigOperators Topology ENNReal
namespace TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble

private theorem continuous_entry_zpow (k : ℤ) : Continuous (fun v : UN 1=>un1Entry v^k) :=
  continuous_un1Entry.zpow₀ k (fun v=>Or.inl (un1Entry_ne_zero v))

def circleBinomialMoment (n : ℕ) (k : ℤ) : ℂ :=
  ∫ v : UN 1, un1Entry v^k*(un1Entry v+(un1Entry v)⁻¹)^n ∂unHaar 1

private theorem binomial_integrable (n : ℕ) (k : ℤ) :
    Integrable (fun v : UN 1=>un1Entry v^k*(un1Entry v+(un1Entry v)⁻¹)^n) (unHaar 1) :=
  ((continuous_entry_zpow k).mul
    ((continuous_un1Entry.add (continuous_un1Entry.inv₀ un1Entry_ne_zero)).pow n)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

theorem circleBinomialMoment_eq (n : ℕ) (k : ℤ) :
    circleBinomialMoment n k =
      ∑ j∈range (n+1),(n.choose j:ℂ)*(if k+2*(j:ℤ)-(n:ℤ)=0 then 1 else 0) := by
  have he (v : UN 1) : un1Entry v^k*(un1Entry v+(un1Entry v)⁻¹)^n =
      ∑ j∈range (n+1),(n.choose j:ℂ)*un1Entry v^(k+2*(j:ℤ)-(n:ℤ)) := by
    let z := un1Entry v
    have hz : z≠0 := un1Entry_ne_zero v
    change z^k*(z+z⁻¹)^n=_
    rw [add_pow,mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hle := mem_range.mp hj
    calc
      _ = (n.choose j:ℂ)*(z^k*z^(j:ℤ)*z^(-((n-j:ℕ):ℤ))) := by
        simp only [zpow_natCast,zpow_neg,inv_pow]
        ring
      _ = (n.choose j:ℂ)*z^(k+(j:ℤ)-((n-j:ℕ):ℤ)) := by
        rw [← zpow_add₀ hz,← zpow_add₀ hz,sub_eq_add_neg]
      _ = _ := by
        congr 2
        push_cast [Nat.sub_le_iff_le_add]
        omega
  unfold circleBinomialMoment
  simp_rw [he]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j _
    rw [integral_const_mul,integral_un1Entry_zpow]
  · intro j _
    exact ((continuous_entry_zpow _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul _

private theorem two_re_eq (z : ℂ) (hz : ‖z‖=1) : ((2*z.re:ℝ):ℂ)=z+z⁻¹ := by
  rw [Complex.inv_eq_conj hz,Complex.add_conj]

private theorem weight_eq (v : UN 1) :
    (semicircleWeight v:ℂ)=1-(un1Entry v^(2:ℤ)+un1Entry v^(-2:ℤ))/2 := by
  unfold semicircleWeight
  rw [Complex.ofReal_sub,Complex.ofReal_one,zpow_neg,zpow_ofNat]
  have h := two_re_eq (un1Entry v^2) (by simp [norm_pow,un1Entry_norm])
  push_cast at h
  rw [← inv_pow]
  linear_combination -h/2

private theorem semicircle_moment_fourier (n : ℕ) :
    (((∫ v : UN 1,(2*(un1Entry v).re)^n ∂semicircleHaar):ℝ):ℂ)=
      circleBinomialMoment n 0-(circleBinomialMoment n 2+circleBinomialMoment n (-2))/2 := by
  rw [semicircleHaar,integral_circleWeightedHaar continuous_semicircleWeight.measurable semicircleWeight_nonneg,
    ← integral_complex_ofReal (μ:=unHaar 1) (f:=fun v : UN 1=>semicircleWeight v*(2*(un1Entry v).re)^n)]
  have he (v : UN 1) :
      ((semicircleWeight v*(2*(un1Entry v).re)^n:ℝ):ℂ)=
        un1Entry v^(0:ℤ)*(un1Entry v+(un1Entry v)⁻¹)^n-
        (un1Entry v^(2:ℤ)*(un1Entry v+(un1Entry v)⁻¹)^n+
         un1Entry v^(-2:ℤ)*(un1Entry v+(un1Entry v)⁻¹)^n)/2 := by
    rw [Complex.ofReal_mul,Complex.ofReal_pow,two_re_eq _ (un1Entry_norm v),weight_eq,zpow_zero]
    ring
  simp_rw [he]
  have hs : Integrable (fun v : UN 1=>un1Entry v^(2:ℤ)*(un1Entry v+(un1Entry v)⁻¹)^n+
      un1Entry v^(-2:ℤ)*(un1Entry v+(un1Entry v)⁻¹)^n) (unHaar 1) :=
    (binomial_integrable n 2).add (binomial_integrable n (-2))
  have hd : Integrable (fun v : UN 1=>(un1Entry v^(2:ℤ)*(un1Entry v+(un1Entry v)⁻¹)^n+
      un1Entry v^(-2:ℤ)*(un1Entry v+(un1Entry v)⁻¹)^n)/2) (unHaar 1) := hs.div_const 2
  rw [integral_sub (binomial_integrable n 0) hd,integral_div,
    integral_add (binomial_integrable n 2) (binomial_integrable n (-2))]
  rfl

private theorem circleBinomialMoment_odd (m : ℕ) (k : ℤ) (hk : Even k) :
    circleBinomialMoment (2*m+1) k=0 := by
  rw [circleBinomialMoment_eq]
  apply Finset.sum_eq_zero
  intro j hj
  obtain ⟨l,hl⟩ := hk
  rw [ite_eq_right (by omega),mul_zero]

private theorem circleBinomialMoment_even (m j : ℕ) (hj : j≤2*m) :
    circleBinomialMoment (2*m) ((2*m:ℕ)-2*(j:ℤ))=((2*m).choose j:ℂ) := by
  rw [circleBinomialMoment_eq,Finset.sum_eq_single j]
  · rw [ite_eq_left (by omega),mul_one]
  · intro l hl hne
    rw [ite_eq_right (by omega),mul_zero]
  · intro h
    exact False.elim (h (mem_range.mpr (by omega)))

theorem semicircle_odd_moment (m : ℕ) :
    (∫ v : UN 1,(2*(un1Entry v).re)^(2*m+1) ∂semicircleHaar)=0 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_zero,semicircle_moment_fourier,circleBinomialMoment_odd m 0 (by decide),
    circleBinomialMoment_odd m 2 (by decide),circleBinomialMoment_odd m (-2) (by decide)]
  ring

theorem semicircle_even_moment (m : ℕ) :
    (∫ v : UN 1,(2*(un1Entry v).re)^(2*m) ∂semicircleHaar)=(catalan m:ℝ) := by
  by_cases hm : m=0
  · subst m
    simp [catalan_zero]
  apply Complex.ofReal_injective
  rw [semicircle_moment_fourier]
  have h0 := circleBinomialMoment_even m m (by omega)
  have h2 := circleBinomialMoment_even m (m-1) (by omega)
  have hneg := circleBinomialMoment_even m (m+1) (by omega)
  have e0 : ((2*m:ℕ):ℤ)-2*(m:ℤ)=0 := by omega
  have e2 : ((2*m:ℕ):ℤ)-2*((m-1:ℕ):ℤ)=2 := by omega
  have eneg : ((2*m:ℕ):ℤ)-2*((m+1:ℕ):ℤ)=-2 := by omega
  rw [e0] at h0
  rw [e2] at h2
  rw [eneg] at hneg
  rw [h0,h2,hneg,Complex.ofReal_natCast]
  have hsym : (2*m).choose (m-1)=(2*m).choose (m+1) := by
    rw [← Nat.choose_symm (show m+1≤2*m by omega)]
    congr 1
    omega
  rw [hsym]
  have hc := Nat.choose_succ_right_eq (2*m) m
  have he : 2*m-m=m := by omega
  rw [he] at hc
  have hc' := succ_mul_catalan_eq_centralBinom m
  rw [Nat.centralBinom_eq_two_mul_choose] at hc'
  have hh : ((2*m).choose (m+1):ℂ)*(m+1) = ((2*m).choose m:ℂ)*m := by exact_mod_cast hc
  have hh' : (m+1:ℂ)*(catalan m:ℂ)=((2*m).choose m:ℂ) := by exact_mod_cast hc'
  have hm1 : (m+1:ℂ)≠0 := by exact_mod_cast (Nat.succ_ne_zero m)
  apply (mul_left_cancel₀ hm1)
  linear_combination -hh-hh'

/-- Real semicircular law, realized by the genuine normalized semicircle
Haar density, with variance σ². For σ = 0 it is the point mass at zero. -/
def semicircleLaw (σ : ℝ) : Measure ℝ :=
  semicircleHaar.map (fun v=>σ*(2*(un1Entry v).re))

private theorem continuous_semicircle_map (σ : ℝ) : Continuous (fun v : UN 1=>σ*(2*(un1Entry v).re)) :=
  continuous_const.mul (continuous_const.mul (Complex.continuous_re.comp continuous_un1Entry))

instance (σ : ℝ) : IsProbabilityMeasure (semicircleLaw σ) :=
  (Measure.isProbabilityMeasure_map_iff (continuous_semicircle_map σ).aemeasurable).2 inferInstance

theorem semicircleLaw_zero : semicircleLaw 0=Measure.dirac 0 := by
  unfold semicircleLaw
  simp [Measure.map_const]

theorem semicircleLaw_even_moment (σ : ℝ) (m : ℕ) :
    (∫ x : ℝ,x^(2*m) ∂semicircleLaw σ)=(catalan m:ℝ)*σ^(2*m) := by
  rw [semicircleLaw,integral_map (continuous_semicircle_map σ).aemeasurable
    (show AEStronglyMeasurable (fun x : ℝ=>x^(2*m)) _ from (continuous_id.pow (2*m)).aestronglyMeasurable)]
  change (∫ v : UN 1,(σ*(2*(un1Entry v).re))^(2*m) ∂semicircleHaar)=_
  simp_rw [mul_pow σ (2*(un1Entry _).re)]
  rw [integral_const_mul,semicircle_even_moment,mul_comm]

theorem semicircleLaw_odd_moment (σ : ℝ) (m : ℕ) :
    (∫ x : ℝ,x^(2*m+1) ∂semicircleLaw σ)=0 := by
  rw [semicircleLaw,integral_map (continuous_semicircle_map σ).aemeasurable
    (show AEStronglyMeasurable (fun x : ℝ=>x^(2*m+1)) _ from (continuous_id.pow (2*m+1)).aestronglyMeasurable)]
  change (∫ v : UN 1,(σ*(2*(un1Entry v).re))^(2*m+1) ∂semicircleHaar)=_
  simp_rw [mul_pow σ (2*(un1Entry _).re)]
  rw [integral_const_mul,semicircle_odd_moment,mul_zero]

theorem semicircleLaw_mean (σ : ℝ) : (∫ x : ℝ,x ∂semicircleLaw σ)=0 := by
  simpa using semicircleLaw_odd_moment σ 0

theorem semicircleLaw_secondMoment (σ : ℝ) : (∫ x : ℝ,x^2 ∂semicircleLaw σ)=σ^2 := by
  simpa [catalan_one] using semicircleLaw_even_moment σ 1

theorem semicircleLaw_supported (σ : ℝ) :
    ∀ᵐ x ∂semicircleLaw σ, |x|≤2*|σ| := by
  rw [semicircleLaw,ae_map_iff (continuous_semicircle_map σ).aemeasurable
    (isClosed_le continuous_abs continuous_const).measurableSet]
  filter_upwards [] with v
  have h := Complex.abs_re_le_norm (un1Entry v)
  rw [un1Entry_norm] at h
  rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  nlinarith [mul_nonneg (abs_nonneg σ) (sub_nonneg.mpr h)]

end TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble
