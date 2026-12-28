/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.EulerProductAndSchur
public import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.HermitianPrimePowerBounds
public import TruthMines.Core.NumberTheory.Analytic.NonnegativeLogObstruction

/-! # The actual unramified Hermitian partial Euler product and its logarithmic series -/

@[expose] public noncomputable section
set_option autoImplicit false
open Matrix NumberField Filter Topology Set
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet
open TruthMines.Core.NumberTheory.Analytic
open scoped Classical
namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {K : Type*} [Field K] [NumberField K] {N : ℕ}
variable (F : Finset (FinPlace K)) (a : FinPlace K→SatakeParameter N)
local notation "V" => {v : FinPlace K//v∉F}

/-- The nonnegative actual logarithmic coefficients of the
unramified Hermitian partial Euler product, with repetitions of
prime powers of the same integer norm retained. -/
def hermitianPartialLogCoefficient (m : ℕ) : ℝ :=
  primePowerCoefficient F (hermitianPrimePower F (fun (v : V) => (a v.val).complexEigenvalues)) m

theorem hermitianPartialLogCoefficient_nonneg (m : ℕ) :
    0≤hermitianPartialLogCoefficient F a m :=
  primePowerCoefficient_nonneg F _ (fun x=>hermitianLogCoefficient_nonneg _ _) m

@[simp] theorem hermitianPartialLogCoefficient_zero :
    hermitianPartialLogCoefficient F a 0=0 := primePowerCoefficient_zero F _

private theorem log_term_eq (v : V) (k : ℕ) (s : ℂ) :
    (hermitianPrimePower F (fun (v : V) => (a v.val).complexEigenvalues) (v,k):ℂ)/(primePowerNorm F (v,k):ℂ)^s =
      (hermitianLogCoefficient (a v.val).complexEigenvalues k:ℂ)*
        (spectralUnit v.val s:ℂ)^(k+1) := by
  unfold hermitianPrimePower primePowerNorm
  rw [Nat.cast_pow,spectralUnit_val,←Complex.cpow_mul_nat,mul_comm (-s),
    Complex.natCast_cpow_natCast_mul,Complex.cpow_neg,div_eq_mul_inv]

private theorem complexEigenvalues_bound (σ : ℝ)
    (ha : ∀ v∉F,∀ z∈(a v).eigenvalues,‖(z:ℂ)‖≤(v.asIdeal.absNorm:ℝ)^σ) :
    ∀ v : V,∀ z∈(a v.val).complexEigenvalues,‖z‖≤(v.val.asIdeal.absNorm:ℝ)^σ := by
  intro v z hz
  obtain ⟨u,hu,rfl⟩ := Multiset.mem_map.mp hz
  exact ha v.val v.property u hu

/-- The actual partial Euler product is the exponential of its
nonnegative logarithmic Dirichlet series on the guaranteed
right half-plane. -/
theorem partialRankinSelbergL_eq_exp_logSeries
    (σ : ℝ) (ha : ∀ v∉F,∀ z∈(a v).eigenvalues,‖(z:ℂ)‖≤(v.asIdeal.absNorm:ℝ)^σ)
    (s : ℂ) (hs : 2*σ+1<s.re) :
    partialRankinSelbergL F a (fun v=>(a v).conj) s=
      Complex.exp (LSeries (fun m=>(hermitianPartialLogCoefficient F a m:ℂ)) s) := by
  let c := hermitianPrimePower F (fun (v : V) => (a v.val).complexEigenvalues)
  have hc : ∀ x,0≤c x := fun x=>hermitianLogCoefficient_nonneg _ _
  have hγ := complexEigenvalues_bound F a σ ha
  have hcard (v : V) : ((a v.val).complexEigenvalues).card=N := by
    simp [SatakeParameter.complexEigenvalues,SatakeParameter.card_eigenvalues]
  have hsreal : LSeriesSummable (fun m=>(hermitianPartialLogCoefficient F a m:ℂ)) (s.re:ℂ) :=
    (primePower_LSeriesSummable_iff F c hc s.re).mpr
      (hermitianPrimePower_summable F (fun (v : V) => (a v.val).complexEigenvalues) N σ s.re hs hcard hγ)
  have hsc : LSeriesSummable (fun m=>(hermitianPartialLogCoefficient F a m:ℂ)) s :=
    hsreal.of_re_le_re (by simp)
  obtain ⟨hg,hEq⟩ := primePower_LSeries_summable_and_eq_sum F c hc s hsc
  let g (x : V×ℕ) := (c x:ℂ)/(primePowerNorm F x:ℂ)^s
  have hsum : HasSum (fun v : V=>∑' k,g (v,k))
      (LSeries (fun m=>(hermitianPartialLogCoefficient F a m:ℂ)) s) := by
    change HasSum (fun v : V=>∑' k,g (v,k))
      (LSeries (fun m=>(primePowerCoefficient F c m:ℂ)) s)
    rw [hEq]
    exact hg.hasSum.prod_fiberwise fun v=>(hg.prod_factor v).hasSum
  have hlocal (v : V) : Complex.exp (∑' k,g (v,k)) =
      (((a v.val).tensor (a v.val).conj).eulerDen v.val s)⁻¹ := by
    let q : ℝ := v.val.asIdeal.absNorm
    have hq : 1<q := by
      dsimp [q]
      exact_mod_cast HeightOneSpectrum.one_lt_absNorm v.val
    have hq₀ := zero_lt_one.trans hq
    have hsmall (z : ℂ) (hz : z∈eigenProducts ((a v.val).complexEigenvalues) ((a v.val).complexEigenvalues)) :
        ‖z*(spectralUnit v.val s:ℂ)‖<1 := by
      obtain ⟨⟨x,y⟩,hp,rfl⟩ := Multiset.mem_map.mp hz
      obtain ⟨hx,hy⟩ := Multiset.mem_product.mp hp
      rw [norm_mul,norm_mul,norm_star,finitePlaceSpectralUnit_norm]
      calc ‖x‖*‖y‖*q^(-s.re)≤q^(σ+σ-s.re) := by
            rw [Real.rpow_sub hq₀,Real.rpow_add hq₀,div_eq_mul_inv,←Real.rpow_neg hq₀.le]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul (hγ v x hx) (hγ v y hy) (norm_nonneg _) (Real.rpow_nonneg hq₀.le _))
              (Real.rpow_nonneg hq₀.le _)
           _<1 := Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith)
    obtain ⟨l,hl,hExp⟩ := hasSum_hermitian_log_product ((a v.val).complexEigenvalues) (spectralUnit v.val s:ℂ) hsmall
    have hrow : HasSum (fun k=>g (v,k)) l := by
      simpa only [g,c,log_term_eq F a] using hl
    rw [hrow.tsum_eq,hExp,eulerDen_tensor_conj_eval_eq_prod]
  have hp := hsum.cexp
  have he : (Complex.exp ∘ fun v : V=>∑' k,g (v,k)) =
      fun v : V=>(((a v.val).tensor (a v.val).conj).eulerDen v.val s)⁻¹ :=
    funext hlocal
  rw [he] at hp
  exact hp.tprod_eq

/-- A meromorphic continuation of the genuine Hermitian Euler
product is singular at a strictly positive real point whenever
its degree is positive and its local determinant has modulus one. -/
theorem hermitianPartialL_exists_positive_singularity
    (hN : 0<N) (σ : ℝ)
    (ha : ∀ v∉F,∀ z∈(a v).eigenvalues,‖(z:ℂ)‖≤(v.asIdeal.absNorm:ℝ)^σ)
    (hdet : ∀ v∉F,‖(a v).complexEigenvalues.prod‖=1)
    (D : ℂ→ℂ) (hD : MeromorphicNFOn D univ)
    (hEq : ∀ s : ℂ,2*σ+1<s.re→D s=partialRankinSelbergL F a (fun v=>(a v).conj) s) :
    ∃ r : ℝ,0<r ∧ ¬AnalyticAt ℂ D (r:ℂ) := by
  have hcard (v : V) : ((a v.val).complexEigenvalues).card=N := by
    simp [SatakeParameter.complexEigenvalues,SatakeParameter.card_eigenvalues]
  obtain ⟨r,hr,hrT,habs⟩ := hermitianPrimePower_exists_abscissa F (fun (v : V) => (a v.val).complexEigenvalues) N hN σ hcard
    (fun v=>hdet v.val v.property) (complexEigenvalues_bound F a σ ha)
  exact ⟨r,hr,not_analyticAt_of_meromorphic_exp_LSeries
    (hermitianPartialLogCoefficient F a) (hermitianPartialLogCoefficient_nonneg F a)
    (hermitianPartialLogCoefficient_zero F a) r (2*σ+2) habs hrT D hD
    (fun s hs=> (hEq s (by linarith)).trans
      (partialRankinSelbergL_eq_exp_logSeries F a σ ha s (by linarith)))⟩

end TruthMines.Core.NumberTheory.Automorphic.Global
end
