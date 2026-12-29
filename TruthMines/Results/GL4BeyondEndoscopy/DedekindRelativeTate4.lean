-- SPDX-License-Identifier: MIT
module

public import TruthMines.Core.NumberTheory.Arith.Thesis.TrivialFunctionalEquation
public import TruthMines.Core.NumberTheory.Arith.Thesis.LTheory
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Zeta.Trivial
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Rational

/-! # Actual Dedekind completion and comparison with a relative L-series -/

@[expose] public noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set NumberField InfinitePlace
open scoped Classical BigOperators Topology
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Thesis
open TruthMines.Core.NumberTheory.Arith.CFT
open TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis
open TruthMines.Core.NumberTheory

namespace TruthMines.Results.GL4BeyondEndoscopy

attribute [local instance] Thesis.assemblyStepLTheory

/-- The complete standard Tate gamma product with the true
normalization of each complex-place multiplicative measure. -/
def tateStandardGamma4 (K : Type) [Field K] [NumberField K] (s : ℂ) : ℂ :=
  ∏ w : InfinitePlace K, (1 : Hecke K).gammaFactor w s

theorem tateStandardGamma4_signature (K : Type) [Field K] [NumberField K] (s : ℂ) :
    tateStandardGamma4 K s =
      (Complex.Gammaℝ s)^(nrRealPlaces K) *
        ((Real.pi:ℂ)*Complex.Gammaℂ s)^(nrComplexPlaces K) := by
  unfold tateStandardGamma4
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun w : InfinitePlace K => w.IsReal)]
  have hr (w : {w : InfinitePlace K // w.IsReal}) :
      (1 : Hecke K).gammaFactor w.val s=Complex.Gammaℝ s := by
    rw [Hecke.gammaFactor,ite_eq_left w.property,Hecke.parityBit_one,Nat.cast_zero,add_zero]
  have hc (w : {w : InfinitePlace K // ¬ w.IsReal}) :
      (1 : Hecke K).gammaFactor w.val s=(Real.pi:ℂ)*Complex.Gammaℂ s := by
    rw [Hecke.gammaFactor,ite_eq_right w.property]
  simp_rw [hr,hc,Finset.prod_const,Finset.card_univ]
  have he : Fintype.card {w : InfinitePlace K // ¬ w.IsReal}=nrComplexPlaces K :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun w =>
      InfinitePlace.not_isReal_iff_isComplex (w:=w))
  rw [he]

theorem tateStandardGamma4_rat (s : ℂ) :
    tateStandardGamma4 ℚ s = Complex.Gammaℝ s := by
  rw [tateStandardGamma4_signature,
    nrRealPlaces_eq_one_of_finrank_eq_one (Module.finrank_self ℚ),
    nrComplexPlaces_eq_zero_of_finrank_eq_one (Module.finrank_self ℚ),pow_one,pow_zero,mul_one]

theorem Z_standard_eq_gamma_mul_L4 (K : Type) [Field K] [NumberField K] {s : ℂ}
    (hs : 0 < s.re) :
    Z (1 : Hecke K).standard (1 : Hecke K) s =
      tateStandardGamma4 K s * (1 : Hecke K).L ∅ s := by
  rw [(1 : Hecke K).L_eq_arch_mul_Z ((1 : Hecke K).invArch_ne hs)]
  unfold tateStandardGamma4 Hecke.invArch
  rw [←mul_assoc,←Finset.prod_mul_distrib]
  simp only [mul_inv_cancel₀ ((1 : Hecke K).gammaFactor_ne _ hs),Finset.prod_const_one,one_mul]

/-- The actual discriminant-normalized Tate completion. -/
def tateCompletedDedekind4 (K : Type) [Field K] [NumberField K] (s : ℂ) : ℂ :=
    ((NumberField.discr K).natAbs : ℂ)^(s/2) *
      Z (1 : Hecke K).standard (1 : Hecke K) s

theorem tateCompletedDedekind4_reflect (K : Type) [Field K] [NumberField K]
    (s : ℂ) (hs0 : s≠0) (hs1 : s≠1) :
    tateCompletedDedekind4 K s=tateCompletedDedekind4 K (1-s) := by
  unfold tateCompletedDedekind4
  nth_rw 1 [Z_standard_discriminant_reflect s hs0 hs1]
  rw [←mul_assoc,←Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero K)))]
  congr 2
  ring

/-- Entire relative zeta continuation identifies the actual Hecke
product at every ordinary value, not merely on the Euler domain. -/
theorem relativeDedekind4_cross_eq (K : Type) [Field K] [NumberField K]
    (L : ℂ → ℂ) (hL : Differentiable ℂ L)
    (hEq : ∀ s : ℂ, 1 < s.re → L s=dedekindZeta K s / riemannZeta s)
    (s : ℂ) (hs : s≠1) :
    L s * (1 : Hecke ℚ).L ∅ s=(1 : Hecke K).L ∅ s := by
  let f : ℂ → ℂ := fun s => L s * (1 : Hecke ℚ).L ∅ s
  let g : ℂ → ℂ := (1 : Hecke K).L ∅
  have hloc : f =ᶠ[𝓝[≠] (2:ℂ)] g := by
    apply eventually_nhdsWithin_of_eventually_nhds
    filter_upwards [Complex.continuous_re.continuousAt.eventually_const_lt (show 1<(2:ℂ).re by norm_num)] with z hz
    change L z * (1 : Hecke ℚ).L ∅ z=(1 : Hecke K).L ∅ z
    rw [hEq z hz,trivialL_eq_dedekindZeta ℚ hz,trivialL_eq_dedekindZeta K hz,dedekindZeta_rat hz]
    apply div_mul_cancel₀
    rw [←dedekindZeta_rat hz,←trivialL_eq_dedekindZeta ℚ hz]
    exact (1 : Hecke ℚ).L_ne_zero ∅ hz
  have hf : MeromorphicOn f univ := fun z _ =>
    (hL.analyticAt z).meromorphicAt.mul ((1 : Hecke ℚ).L_meromorphicAt ∅ z)
  have hg : MeromorphicOn g univ := (1 : Hecke K).L_meromorphicOn ∅
  have ha : AnalyticAt ℂ f s :=
    (hL.analyticAt s).mul ((1 : Hecke ℚ).L_analyticAt ∅ (fun _ => hs))
  exact mero_eval ha.meromorphicNFAt ((1 : Hecke K).L_meromorphicNFAt ∅ s)
    (mero_eq hf hg hloc s)

/-- The trivial rational Hecke L-function is nonzero on a punctured
neighborhood of every point, even when the center is a zero. -/
theorem trivialRatL_eventually_ne_zero4 (s : ℂ) :
    ∀ᶠ z in 𝓝[≠] s, (1 : Hecke ℚ).L ∅ z ≠ 0 := by
  let f : ℂ → ℂ := (1 : Hecke ℚ).L ∅
  have hf : MeromorphicOn f univ := (1 : Hecke ℚ).L_meromorphicOn ∅
  have h2 : f 2≠0 := (1 : Hecke ℚ).L_ne_zero ∅ (by norm_num)
  have hn : meromorphicOrderAt f 2 ≠ ⊤ := by
    have hz : meromorphicOrderAt f 2=0 :=
      ((1 : Hecke ℚ).L_meromorphicNFAt ∅ (2:ℂ)).meromorphicOrderAt_eq_zero_iff.mpr h2
    rw [hz]
    exact WithTop.coe_ne_top
  exact (Thesis.codiscrete_iff _).mp (mero_nonzero hf hn) s

end TruthMines.Results.GL4BeyondEndoscopy
