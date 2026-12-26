/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.EulerProductAndSchur
public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.IntrinsicFactorization
public import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.IntrinsicHermitian
public import TruthMines.Core.NumberTheory.Automorphic.Spherical.UnitaryGrowth

/-! # The convergent partial Euler product of intrinsic Whittaker factors

At the good places of genuine unitary spherical representations the
normalized actual Whittaker functions supply the classical local
Hermitian Rankin–Selberg factors. A right half-plane of convergence is
obtained directly from the native Hecke action, without any Ramanujan
bound or nonzero induced Jacquet integral.
-/
@[expose] public noncomputable section
set_option autoImplicit false
open NumberField Matrix _root_.MeasureTheory Filter
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet
open TruthMines.Core.NumberTheory.Automorphic.Spherical
open TruthMines.Core.NumberTheory.Automorphic.Whittaker
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open scoped Classical BigOperators
namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {K E F : Type*} [Field K] [NumberField K] {n : ℕ}
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- An actual normalized spherical Whittaker family on each of two
unitary adelic representations gives a convergent nonzero partial
Rankin–Selberg Euler product of their genuine local integrals. The
unramified parameters used in the Euler product are the intrinsic
native Satake parameters of the actual actions. The excluded finite
set can contain both bad-place sets of the genuine cuspidal
factorization theorem. -/
theorem partialRankinSelbergL_hasProd_intrinsicWhittaker
    (S : Finset (FinPlace K))
    {ρ₁ : AdelicGL (n+1) K→*(E→L[ℂ] E)}
    {ρ₂ : AdelicGL (n+1) K→*(F→L[ℂ] F)}
    (hu₁ : ∀ g,(ρ₁ g).adjoint=ρ₁ g⁻¹)
    (hu₂ : ∀ g,(ρ₂ g).adjoint=ρ₂ g⁻¹)
    (a b : FinPlace K→SatakeParameter (n+1))
    (α β : {v : FinPlace K // v∉S}→Fin (n+1)→ℂˣ)
    (W V : (v : {v : FinPlace K // v∉S})→FinitePlaceGL (n+1) v.val→ℂ)
    (hα : ∀ v,SatakeParameter.ofInducingValues (α v)=a v.val)
    (hβ : ∀ v,SatakeParameter.ofInducingValues (β v)=b v.val)
    (ha : ∀ v : {v : FinPlace K // v∉S},IsAdelicSatakeParameter ρ₁ v.val (a v.val))
    (hb : ∀ v : {v : FinPlace K // v∉S},IsAdelicSatakeParameter ρ₂ v.val (b v.val))
    (hψ : ∀ v : {v : FinPlace K // v∉S},IsConductorZero v.val (StandardCharacter.standardGenericCharacter (n:=n+1) v.val))
    (hW : ∀ v,IsSphericalWhittaker v.val (StandardCharacter.standardGenericCharacter v.val) (W v))
    (hV : ∀ v,IsSphericalWhittaker v.val (StandardCharacter.standardGenericCharacter v.val) (V v))
    (hWE : ∀ v,HasMinusculeEigenvalues v.val (α v) (W v))
    (hVE : ∀ v,HasMinusculeEigenvalues v.val (β v) (V v))
    (hW1 : ∀ v,W v 1=1) (hV1 : ∀ v,V v 1=1)
    (s : ℂ)
    (hs : 2 * (((n+1)+(n+1)*(n+1)+1 : ℕ):ℝ)+1<s.re) :
    (∀ v,Integrable (intrinsicEqualRankIntegrand v.val (W v) (fun g=>star (V v g)) s)
      (leftUnipotentQuotientMeasure (n+1) v.val)) ∧
    HasProd (fun v : {v : FinPlace K // v∉S} =>
      ∫ q,intrinsicEqualRankIntegrand v.val (W v) (fun g=>star (V v g)) s q
        ∂leftUnipotentQuotientMeasure (n+1) v.val)
        (partialRankinSelbergL S a (fun v=>(b v).reciprocal) s) ∧
    partialRankinSelbergL S a (fun v=>(b v).reciprocal) s≠0 := by
  classical
  let σ : ℝ := ((n+1)+(n+1)*(n+1)+1 : ℕ)
  change 2*σ+1<s.re at hs
  have hA (v : {v : FinPlace K // v∉S}) (z : ℂˣ) (hz : z∈(a v.val).eigenvalues) :
      ‖(z:ℂ)‖≤(v.val.asIdeal.absNorm:ℝ)^σ := by
    simpa only [σ,Real.rpow_natCast] using (ha v).eigenvalue_growth hu₁ hz
  have hB (v : {v : FinPlace K // v∉S}) (z : ℂˣ) (hz : z∈(b v.val).eigenvalues) :
      ‖(z:ℂ)‖≤(v.val.asIdeal.absNorm:ℝ)^σ := by
    simpa only [σ,Real.rpow_natCast] using (hb v).eigenvalue_growth hu₂ hz
  have hconj (v : {v : FinPlace K // v∉S}) :
      (b v.val).conj=(b v.val).reciprocal := (hb v).conj_eq_reciprocal hu₂
  have hdual (v : FinPlace K) (hv : v∉S) (z : ℂˣ) (hz : z∈(b v).reciprocal.eigenvalues) :
      ‖(z:ℂ)‖≤(v.asIdeal.absNorm:ℝ)^σ := by
    have hz' : z∈(b v).conj.eigenvalues := by rwa [hconj ⟨v,hv⟩]
    change z∈((b v).eigenvalues.map (Units.map (starRingEnd ℂ).toMonoidHom)) at hz'
    obtain ⟨z₀,hz₀,rfl⟩ := Multiset.mem_map.mp hz'
    change ‖star (z₀:ℂ)‖≤_
    rw [norm_star]
    exact hB ⟨v,hv⟩ z₀ hz₀
  have hαbd (v : {v : FinPlace K // v∉S}) (i : Fin (n+1)) :
      ‖(α v i:ℂ)‖≤(v.val.asIdeal.absNorm:ℝ)^σ := by
    have h : IsAdelicSatakeParameter ρ₁ v.val (SatakeParameter.ofInducingValues (α v)) := by
      rw [hα v]; exact ha v
    simpa only [σ,Real.rpow_natCast] using h.rootGrowth hu₁ i
  have hβbd (v : {v : FinPlace K // v∉S}) (j : Fin (n+1)) :
      ‖(β v j:ℂ)‖≤(v.val.asIdeal.absNorm:ℝ)^σ := by
    have h : IsAdelicSatakeParameter ρ₂ v.val (SatakeParameter.ofInducingValues (β v)) := by
      rw [hβ v]; exact hb v
    simpa only [σ,Real.rpow_natCast] using h.rootGrowth hu₂ j
  have hsloc (v : {v : FinPlace K // v∉S}) (i j : Fin (n+1)) :
      ‖(α v i:ℂ)*star (β v j:ℂ)*(spectralUnit v.val s:ℂ)‖<1 := by
    let q : ℝ := v.val.asIdeal.absNorm
    have hq : 1<q := by
      change (1:ℝ)<(v.val.asIdeal.absNorm:ℝ)
      exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.val
    have hq0 : 0<q := zero_lt_one.trans hq
    rw [norm_mul,norm_mul,norm_star,finitePlaceSpectralUnit_norm]
    calc
      _ ≤ q^σ*q^σ*q^(-s.re) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (hαbd v i) (hβbd v j) (norm_nonneg _) (Real.rpow_nonneg hq0.le _))
          (Real.rpow_nonneg hq0.le _)
      _ = q^(σ+σ-s.re) := by rw [←Real.rpow_add hq0,←Real.rpow_add hq0,sub_eq_add_neg]
      _ < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith)
  have hlocal (v : {v : FinPlace K // v∉S}) :
      Integrable (intrinsicEqualRankIntegrand v.val (W v) (fun g=>star (V v g)) s)
        (leftUnipotentQuotientMeasure (n+1) v.val) ∧
      (∫ q,intrinsicEqualRankIntegrand v.val (W v) (fun g=>star (V v g)) s q
        ∂leftUnipotentQuotientMeasure (n+1) v.val) =
          (((a v.val).tensor (b v.val).reciprocal).eulerDen v.val s)⁻¹ := by
    have h := intrinsicEqualRankZeta_normalized_hermitian v.val (hψ v)
      (hW v) (hV v) (α v) (β v) (hWE v) (hVE v) (hW1 v) (hV1 v) s (hsloc v)
    rw [hα v,hβ v,hconj v] at h
    exact h
  obtain ⟨hp,hne⟩ := partialRankinSelbergL_hasProd_and_ne_zero S a (fun v=>(b v).reciprocal)
    (σ₀:=σ) (τ₀:=σ) (fun v hv=>hA ⟨v,hv⟩) hdual (by linarith)
  refine ⟨fun v=>(hlocal v).1,?_,hne⟩
  convert hp using 1
  funext v
  exact (hlocal v).2

end TruthMines.Core.NumberTheory.Automorphic.Global
end
