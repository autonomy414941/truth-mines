/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble.SzegoLimit

/-! # Sharp strong Szegő theorem: finite and infinite Fourier energy

The finite-degree Haar trace limit is transferred to every Fejér average.
Their positive Fourier energies increase to the full energy. Jensen gives
the lower bound on the original symbol; Fatou along the L1 approximation
subsequence gives the uniform upper bound when the energy is finite.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Matrix Topology ENNReal
open Matrix Finset MeasureTheory Filter Set
namespace TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble
open UnitaryWeylIntegration

theorem normalizedPartition_fejer_eq_traceExpNorm (N m : ℕ) [NeZero N] {L : UN 1 → ℝ}
    (hm : Measurable L) (hL : Integrable L (unHaar 1)) :
    normalizedPartition N (fejerApprox m L) = traceExpNorm N (fejerCoefficient m L) := by
  let S := fejerApprox m L
  let c := fejerCoefficient m L
  let h : C(FullTorus N,ℂ) := ⟨fun z => (Real.exp (∑ i, (S (z i)-logMean S)):ℂ),
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_finsetSum _ fun i hi =>
      ((continuous_fejerApprox m L hL).comp (continuous_apply i)).sub continuous_const))⟩
  have hs : IsSymmetric h := by
    intro z σ
    change ((Real.exp (∑ i, (S (z (σ i))-logMean S))):ℂ)=(Real.exp (∑ i, (S (z i)-logMean S)):ℂ)
    rw [Equiv.sum_comp σ (fun i => S (z i)-logMean S)]
  obtain ⟨f,_,hf,hI⟩ := cue_spectral_law h hs
  have he (p : UN N × FullTorus N) :
      h p.2 = ((‖analyticTraceExp c (conjugationParam p)‖^2:ℝ):ℂ) := by
    change ((Real.exp (∑ i, (S (p.2 i)-logMean S))):ℂ) = _
    apply congrArg Complex.ofReal
    rw [analyticTraceExp,Complex.norm_exp,pow_two,← Real.exp_add]
    congr 1
    have hmean : logMean S=logMean L := integral_fejerApprox m hm hL
    have htrace (j : Fin (m+1)) : tracePower (conjugationParam p) j = ∑ i, (un1Entry (p.2 i))^(j.val+1) := by
      exact trace_power_conjugationParam p (j.val+1)
    rw [hmean]
    simp_rw [show ∀ x, S x=logMean L+2*(∑ j, c j*(un1Entry x)^(j.val+1)).re from fejerApprox_fourier m L hL]
    simp only [add_sub_cancel_left]
    simp_rw [htrace,Finset.mul_sum]
    rw [← Finset.mul_sum,← Complex.re_sum,Finset.sum_comm]
    ring
  have hf' (U : UN N) : f U = ((‖analyticTraceExp c U‖^2:ℝ):ℂ) := by
    obtain ⟨p,rfl⟩ := conjugationParam_surjective U
    rw [hf,he]
  apply Complex.ofReal_injective
  unfold normalizedPartition traceExpNorm
  rw [← integral_complex_ofReal,← integral_complex_ofReal]
  change (∫ z,h z ∂cueLaw N) = ∫ U, ((‖analyticTraceExp c U‖^2:ℝ):ℂ) ∂unHaar N
  rw [← hI]
  exact integral_congr_ae (ae_of_all _ hf')

theorem normalizedPartition_fejer_tendsto (m : ℕ) {L : UN 1 → ℝ} (hm : Measurable L)
    (hL : Integrable L (unHaar 1)) :
    Tendsto (fun n : ℕ => normalizedPartition (n+1) (fejerApprox m L)) atTop
      (𝓝 (Real.exp (traceEnergy (fejerCoefficient m L)))) := by
  simp_rw [normalizedPartition_fejer_eq_traceExpNorm _ m hm hL]
  exact traceExpNorm_tendsto _

theorem normalizedPartition_fejer_upper (N m : ℕ) [NeZero N] {L : UN 1 → ℝ} (hm : Measurable L)
    (hL : Integrable L (unHaar 1)) :
    normalizedPartition N (fejerApprox m L)≤Real.exp (traceEnergy (fejerCoefficient m L)) := by
  rw [normalizedPartition_fejer_eq_traceExpNorm N m hm hL]
  exact traceExpNorm_le _ _

/-- The (j+1)th positive-frequency contribution to the Szegő energy. -/
def positiveFourierEnergy (L : UN 1 → ℝ) (j : ℕ) : ℝ :=
  ((j+1:ℕ):ℝ)*‖fourierCoefficient (fun u => (L u:ℂ)) (j+1:ℕ)‖^2

theorem positiveFourierEnergy_nonneg (L : UN 1 → ℝ) (j : ℕ) : 0≤positiveFourierEnergy L j := by
  unfold positiveFourierEnergy; positivity

def fejerWeightNat (m j : ℕ) : ℝ :=
  ((m+1-(j+1):ℕ):ℝ)/((m+1:ℕ):ℝ)

private theorem fejerWeightNat_nonneg (m j : ℕ) : 0≤fejerWeightNat m j := by
  unfold fejerWeightNat; positivity

private theorem fejerWeightNat_le_one (m j : ℕ) : fejerWeightNat m j≤1 := by
  unfold fejerWeightNat
  exact (div_le_one (by positivity)).2 (by exact_mod_cast Nat.sub_le _ _)

private theorem fejerWeightNat_tendsto (j : ℕ) :
    Tendsto (fun m => fejerWeightNat m j) atTop (𝓝 1) := by
  have ht : Tendsto (fun m : ℕ => ((m+1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have h : Tendsto (fun m : ℕ => (1:ℝ)-((j+1:ℕ):ℝ)/((m+1:ℕ):ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop ht :
      Tendsto (fun m : ℕ => ((j+1:ℕ):ℝ)/((m+1:ℕ):ℝ)) atTop (𝓝 0))
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop j] with m hm
  unfold fejerWeightNat
  rw [Nat.cast_sub (Nat.succ_le_succ hm),sub_div,div_self (by positivity)]

theorem fejerEnergy_eq (m : ℕ) (L : UN 1 → ℝ) :
    traceEnergy (fejerCoefficient m L) =
      ∑ j ∈ Finset.range (m+1), (fejerWeightNat m j)^2 * positiveFourierEnergy L j := by
  unfold traceEnergy fejerCoefficient positiveFourierEnergy fejerWeightNat fejerWeight
  rw [← Fin.sum_univ_eq_sum_range (fun j => ((((m+1-(j+1):ℕ):ℝ)/((m+1:ℕ):ℝ))^2) *
    (((j+1:ℕ):ℝ)*‖fourierCoefficient (fun u=> (L u:ℂ)) (j+1:ℕ)‖^2))]
  apply Finset.sum_congr rfl
  intro j hj
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),mul_pow]
  push_cast
  ring

theorem fejerEnergy_le_tsum {L : UN 1 → ℝ} (h : Summable (positiveFourierEnergy L)) (m : ℕ) :
    traceEnergy (fejerCoefficient m L) ≤ ∑' j, positiveFourierEnergy L j := by
  rw [fejerEnergy_eq]
  calc
    _ ≤ ∑ j ∈ Finset.range (m+1),positiveFourierEnergy L j := by
      apply Finset.sum_le_sum
      intro j hj
      have hp : (fejerWeightNat m j)^2 ≤ (1:ℝ) := by
        calc _ ≤ (1:ℝ)^2 := pow_le_pow_left₀ (fejerWeightNat_nonneg m j) (fejerWeightNat_le_one m j) 2
             _ = 1 := one_pow _
      exact (mul_le_mul_of_nonneg_right hp (positiveFourierEnergy_nonneg L j)).trans_eq (one_mul _)
    _ ≤ _ := h.sum_le_tsum _ fun j hj=>positiveFourierEnergy_nonneg L j

private theorem partialEnergy_eventual_lt (L : UN 1 → ℝ) (r : ℕ) (B : ℝ)
    (hB : B < ∑ j ∈ Finset.range r, positiveFourierEnergy L j) :
    ∀ᶠ m : ℕ in atTop, B < traceEnergy (fejerCoefficient m L) := by
  have ht : Tendsto (fun m => ∑ j∈Finset.range r, (fejerWeightNat m j)^2*positiveFourierEnergy L j)
    atTop (𝓝 (∑ j∈Finset.range r, positiveFourierEnergy L j)) := by
    apply tendsto_finsetSum
    intro j hj
    simpa only [one_pow,one_mul] using ((fejerWeightNat_tendsto j).pow 2).mul_const (positiveFourierEnergy L j)
  filter_upwards [(tendsto_order.mp ht).1 B hB,eventually_ge_atTop r] with m hm hr
  rw [fejerEnergy_eq]
  exact hm.trans_le (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (hr.trans (by omega)))
    (fun j hj hn => mul_nonneg (sq_nonneg _) (positiveFourierEnergy_nonneg L j)))

theorem fejerEnergy_tendsto {L : UN 1 → ℝ} (h : Summable (positiveFourierEnergy L)) :
    Tendsto (fun m => traceEnergy (fejerCoefficient m L)) atTop
      (𝓝 (∑' j, positiveFourierEnergy L j)) := by
  rw [tendsto_order]
  constructor
  · intro B hB
    obtain ⟨r,hr⟩ := ((tendsto_order.mp h.hasSum.tendsto_sum_nat).1 B hB).exists
    exact partialEnergy_eventual_lt L r B hr
  · intro B hB
    exact Filter.Eventually.of_forall fun m => (fejerEnergy_le_tsum h m).trans_lt hB

theorem fejerEnergy_tendsto_atTop {L : UN 1 → ℝ} (h : ¬Summable (positiveFourierEnergy L)) :
    Tendsto (fun m => traceEnergy (fejerCoefficient m L)) atTop atTop := by
  rw [tendsto_atTop]
  intro B
  have ht := (not_summable_iff_tendsto_nat_atTop_of_nonneg (positiveFourierEnergy_nonneg L)).mp h
  obtain ⟨r,hr⟩ := (ht.eventually_gt_atTop B).exists
  exact (partialEnergy_eventual_lt L r B hr).mono fun m hm=>hm.le


private theorem normalizedPartition_upper {L : UN 1 → ℝ} (hm : Measurable L)
    (hL : Integrable L (unHaar 1)) (hExp : Integrable (fun u => Real.exp (L u)) (unHaar 1))
    (hE : Summable (positiveFourierEnergy L)) (N : ℕ) [NeZero N] :
    normalizedPartition N L ≤ Real.exp (∑' j, positiveFourierEnergy L j) := by
  obtain ⟨ns,_,hae⟩ := fejerApprox_ae_subsequence hm hL
  have hfull : ∀ᵐ z : FullTorus N ∂fullHaar N, ∀ i : Fin N,
      Tendsto (fun n => fejerApprox (ns n) L (z i)) atTop (𝓝 (L (z i))) := by
    rw [ae_all_iff]
    intro i
    exact (measurePreserving_eval (μ:=fun _ : Fin N => unHaar 1) i).quasiMeasurePreserving.ae hae
  have hcue : ∀ᵐ z : FullTorus N ∂cueLaw N, ∀ i : Fin N,
      Tendsto (fun n => fejerApprox (ns n) L (z i)) atTop (𝓝 (L (z i))) :=
    (withDensity_absolutelyContinuous (fullHaar N) _).ae_le hfull
  let F (z : FullTorus N) : ℝ := Real.exp (∑ i,(L (z i)-logMean L))
  let G (n : ℕ) (z : FullTorus N) : ℝ :=
    Real.exp (∑ i,(fejerApprox (ns n) L (z i)-logMean (fejerApprox (ns n) L)))
  have hlim : ∀ᵐ z ∂cueLaw N, Tendsto (fun n => ENNReal.ofReal (G n z)) atTop (𝓝 (ENNReal.ofReal (F z))) := by
    filter_upwards [hcue] with z hz
    apply ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    apply Real.continuous_exp.continuousAt.tendsto.comp
    simp_rw [integral_fejerApprox _ hm hL]
    apply tendsto_finsetSum
    intro i hi
    exact (hz i).sub tendsto_const_nhds
  have hI : Integrable F (cueLaw N) := normalizedPartition_integrable N hExp
  have hG (n : ℕ) : Integrable (G n) (cueLaw N) :=
    normalizedPartition_integrable N ((Real.continuous_exp.comp (continuous_fejerApprox _ L hL)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  have hGm (n : ℕ) : Measurable (fun z => ENNReal.ofReal (G n z)) := by
    unfold G
    exact ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (Finset.measurable_sum _ fun i hi =>
        ((continuous_fejerApprox _ L hL).measurable.comp (measurable_pi_apply i)).sub measurable_const))
  have hfat := lintegral_liminf_le (μ:=cueLaw N) (u:=atTop) hGm
  have hcongr : (fun z => liminf (fun n => ENNReal.ofReal (G n z)) atTop) =ᵐ[cueLaw N]
      (fun z => ENNReal.ofReal (F z)) := hlim.mono fun z hz => hz.liminf_eq
  rw [lintegral_congr_ae hcongr] at hfat
  have hb (n : ℕ) : (∫⁻ z, ENNReal.ofReal (G n z) ∂cueLaw N)≤
      ENNReal.ofReal (Real.exp (∑' j, positiveFourierEnergy L j)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hG n) (ae_of_all _ fun _ => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal ((normalizedPartition_fejer_upper N (ns n) hm hL).trans
      (Real.exp_le_exp.mpr (fejerEnergy_le_tsum hE (ns n))))
  have hB := hfat.trans (liminf_le_of_frequently_le' (Frequently.of_forall hb))
  rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _ => (Real.exp_pos _).le)] at hB
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hB
  have hFn : 0≤∫ z,F z ∂cueLaw N := normalizedPartition_nonneg N L
  rw [ENNReal.toReal_ofReal hFn,ENNReal.toReal_ofReal (Real.exp_pos _).le] at hreal
  exact hreal

/-- Sharp strong Szegő limit, finite Fourier energy, for the true normalized
CUE partition function of every integrable measurable log symbol with
integrable exponential. -/
theorem normalizedPartition_tendsto {L : UN 1 → ℝ} (hm : Measurable L)
    (hL : Integrable L (unHaar 1)) (hExp : Integrable (fun u => Real.exp (L u)) (unHaar 1))
    (hE : Summable (positiveFourierEnergy L)) :
    Tendsto (fun n : ℕ => normalizedPartition (n+1) L) atTop
      (𝓝 (Real.exp (∑' j, positiveFourierEnergy L j))) := by
  rw [tendsto_order]
  constructor
  · intro B hB
    have ht : Tendsto (fun m => Real.exp (traceEnergy (fejerCoefficient m L))) atTop
      (𝓝 (Real.exp (∑' j, positiveFourierEnergy L j))) :=
      Real.continuous_exp.continuousAt.tendsto.comp (fejerEnergy_tendsto hE)
    obtain ⟨m,hm'⟩ := ((tendsto_order.mp ht).1 B hB).exists
    filter_upwards [(tendsto_order.mp (normalizedPartition_fejer_tendsto m hm hL)).1 B hm'] with n hn
    exact hn.trans_le (normalizedPartition_fejer_le (n+1) m hm hL hExp)
  · intro B hB
    exact Filter.Eventually.of_forall fun n => (normalizedPartition_upper hm hL hExp hE (n+1)).trans_lt hB

/-- Infinite Fourier energy gives divergence to positive infinity, not a
spurious finite value of a non-summable real series. -/
theorem normalizedPartition_tendsto_atTop {L : UN 1 → ℝ} (hm : Measurable L)
    (hL : Integrable L (unHaar 1)) (hExp : Integrable (fun u => Real.exp (L u)) (unHaar 1))
    (hE : ¬Summable (positiveFourierEnergy L)) :
    Tendsto (fun n : ℕ => normalizedPartition (n+1) L) atTop atTop := by
  rw [tendsto_atTop]
  intro B
  obtain ⟨m,hm'⟩ := ((Real.tendsto_exp_atTop.comp (fejerEnergy_tendsto_atTop hE)).eventually_gt_atTop B).exists
  filter_upwards [(tendsto_order.mp (normalizedPartition_fejer_tendsto m hm hL)).1 B hm'] with n hn
  exact hn.le.trans (normalizedPartition_fejer_le (n+1) m hm hL hExp)

private theorem positiveFourierEnergy_congr {L M : UN 1 → ℝ} (h : L=ᵐ[unHaar 1] M) :
    positiveFourierEnergy L=positiveFourierEnergy M := by
  funext j
  unfold positiveFourierEnergy
  have he : fourierCoefficient (fun u => (L u:ℂ)) (j+1:ℕ)=fourierCoefficient (fun u => (M u:ℂ)) (j+1:ℕ) := by
    unfold fourierCoefficient
    exact integral_congr_ae (h.mono fun u hu => by dsimp only; rw [hu])
  rw [he]

private theorem logMean_congr {L M : UN 1 → ℝ} (h : L=ᵐ[unHaar 1] M) :
    logMean L=logMean M := integral_congr_ae h

private theorem toeplitz_exp_congr {L M : UN 1 → ℝ} (h : L=ᵐ[unHaar 1] M) (N : ℕ) :
    toeplitzMatrix N (fun u => (Real.exp (L u):ℂ)) =
      toeplitzMatrix N (fun u => (Real.exp (M u):ℂ)) := by
  ext i j
  exact integral_congr_ae (h.mono fun u hu => by dsimp only; rw [hu])

/-- The real positive Toeplitz determinant normalized by the geometric mean.
The matrix entries are the native Fourier coefficients of the actual
positive symbol. -/
def normalizedToeplitzDet (N : ℕ) (L : UN 1 → ℝ) : ℝ :=
  Real.exp (-(N:ℝ)*logMean L)*(toeplitzMatrix N (fun u => (Real.exp (L u):ℂ))).det.re

theorem normalizedToeplitzDet_eq (N : ℕ) {L : UN 1 → ℝ}
    (hExp : Integrable (fun u => Real.exp (L u)) (unHaar 1)) :
    normalizedToeplitzDet N L = normalizedPartition N L :=
  (normalizedPartition_toeplitz N hExp).symm

/-- **Sharp strong Szegő theorem (finite energy).** For every integrable
real L with integrable exp L on the unit circle, the normalized genuine
Toeplitz determinant converges to the exponential of the weighted square
sum of the positive Fourier coefficients, when the series converges. -/
theorem strong_szego_finite {L : UN 1 → ℝ}
    (hL : Integrable L (unHaar 1)) (hExp : Integrable (fun u => Real.exp (L u)) (unHaar 1))
    (hE : Summable (positiveFourierEnergy L)) :
    Tendsto (fun n : ℕ => normalizedToeplitzDet (n+1) L) atTop
      (𝓝 (Real.exp (∑' j, positiveFourierEnergy L j))) := by
  let M := hL.aestronglyMeasurable.mk L
  have hM : Measurable M := hL.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have he : L=ᵐ[unHaar 1] M := hL.aestronglyMeasurable.ae_eq_mk
  have hE' := positiveFourierEnergy_congr he
  have hExp' : Integrable (fun u => Real.exp (M u)) (unHaar 1) := hExp.congr (he.mono fun u hu=>congrArg Real.exp hu)
  have hL' : Integrable M (unHaar 1) := hL.congr he
  have ht := normalizedPartition_tendsto hM hL' hExp' (hE' ▸ hE)
  have hdet (N : ℕ) : normalizedToeplitzDet N L = normalizedPartition N M := by
    unfold normalizedToeplitzDet
    rw [logMean_congr he,toeplitz_exp_congr he,← normalizedPartition_toeplitz N hExp']
  simp_rw [hdet,hE']
  exact ht

/-- **Sharp strong Szegő theorem (infinite energy).** The same normalized
determinants diverge to positive infinity when the weighted Fourier
energy is infinite. -/
theorem strong_szego_infinite {L : UN 1 → ℝ}
    (hL : Integrable L (unHaar 1)) (hExp : Integrable (fun u => Real.exp (L u)) (unHaar 1))
    (hE : ¬Summable (positiveFourierEnergy L)) :
    Tendsto (fun n : ℕ => normalizedToeplitzDet (n+1) L) atTop atTop := by
  let M := hL.aestronglyMeasurable.mk L
  have hM : Measurable M := hL.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have he : L=ᵐ[unHaar 1] M := hL.aestronglyMeasurable.ae_eq_mk
  have hE' := positiveFourierEnergy_congr he
  have hExp' : Integrable (fun u => Real.exp (M u)) (unHaar 1) := hExp.congr (he.mono fun u hu=>congrArg Real.exp hu)
  have hL' : Integrable M (unHaar 1) := hL.congr he
  have ht := normalizedPartition_tendsto_atTop hM hL' hExp' (hE' ▸ hE)
  have hdet (N : ℕ) : normalizedToeplitzDet N L = normalizedPartition N M := by
    unfold normalizedToeplitzDet
    rw [logMean_congr he,toeplitz_exp_congr he,← normalizedPartition_toeplitz N hExp']
  simpa only [hdet] using ht


/-- The real determinant in the theorem is exactly the actual complex
normalized Toeplitz determinant: no imaginary part is discarded. -/
theorem normalizedToeplitzDet_coe (N : ℕ) {L : UN 1 → ℝ}
    (hExp : Integrable (fun u => Real.exp (L u)) (unHaar 1)) :
    (normalizedToeplitzDet N L:ℂ) =
      (Real.exp (-(N:ℝ)*logMean L):ℂ)*(toeplitzMatrix N (fun u => (Real.exp (L u):ℂ))).det := by
  unfold normalizedToeplitzDet
  rw [heine_szego (N:=N) (fun u => (Real.exp (L u):ℂ)) hExp.ofReal]
  simp_rw [← Complex.ofReal_prod,integral_complex_ofReal,Complex.ofReal_re,Complex.ofReal_mul]

/-- Sharp strong Szegő theorem directly in the complex determinant
notation for finite Fourier energy. -/
theorem strong_szego_finite_complex {L : UN 1 → ℝ}
    (hL : Integrable L (unHaar 1)) (hExp : Integrable (fun u => Real.exp (L u)) (unHaar 1))
    (hE : Summable (positiveFourierEnergy L)) :
    Tendsto (fun n : ℕ => (Real.exp (-((n+1:ℕ):ℝ)*logMean L):ℂ)*
      (toeplitzMatrix (n+1) (fun u => (Real.exp (L u):ℂ))).det)
      atTop (𝓝 ((Real.exp (∑' j, positiveFourierEnergy L j)):ℂ)) := by
  simp_rw [← normalizedToeplitzDet_coe _ hExp]
  exact Complex.continuous_ofReal.continuousAt.tendsto.comp (strong_szego_finite hL hExp hE)

/-- Source-facing finite form with entries c_{j-i} exactly as in Simon,
Theorem 1.1. The determinant equality is checked rather than assumed. -/
theorem strong_szego_finite_source {L : UN 1 → ℝ}
    (hL : Integrable L (unHaar 1)) (hExp : Integrable (fun u => Real.exp (L u)) (unHaar 1))
    (hE : Summable (positiveFourierEnergy L)) :
    Tendsto (fun n : ℕ => (Real.exp (-((n+1:ℕ):ℝ)*logMean L):ℂ)*
      (Matrix.of (fun i j : Fin (n+1) => fourierCoefficient
        (fun u => (Real.exp (L u):ℂ)) ((j.val:ℤ)-i.val))).det)
      atTop (𝓝 ((Real.exp (∑' j, positiveFourierEnergy L j)):ℂ)) := by
  simp_rw [← toeplitz_det_source_fourier]
  exact strong_szego_finite_complex hL hExp hE

/-- Source-facing infinite-energy form of the same true determinant. -/
theorem strong_szego_infinite_source {L : UN 1 → ℝ}
    (hL : Integrable L (unHaar 1)) (hExp : Integrable (fun u => Real.exp (L u)) (unHaar 1))
    (hE : ¬Summable (positiveFourierEnergy L)) :
    Tendsto (fun n : ℕ => Real.exp (-((n+1:ℕ):ℝ)*logMean L)*
      (Matrix.of (fun i j : Fin (n+1) => fourierCoefficient
        (fun u => (Real.exp (L u):ℂ)) ((j.val:ℤ)-i.val))).det.re) atTop atTop := by
  simp_rw [← toeplitz_det_source_fourier]
  exact strong_szego_infinite hL hExp hE

end TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble
