module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerTimeSemigroup
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.WickSemigroup
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.PhysicalScaleLimit
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.Minkowski
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Analysis.Complex.LocallyUniformLimit

@[expose] public section

set_option autoImplicit false

noncomputable section

/-! Analytic continuation of the actual intrinsic OS Schwinger time semigroup,
including its real reflected-test identity and convergent matrix coefficient sums. -/

open Filter TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTime
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.PhysicalScaleLimit
open scoped NNReal Topology InnerProductSpace SchwartzMap

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => H →L[ℂ] H

private theorem positive_eq_of_pos_pow {A B : Op}
    (hA : A.IsPositive) (hB : B.IsPositive) {n : ℕ} (hn : n ≠ 0) (he : A^n = B^n) :
    A = B := by
  have one (C : Op) (hC : C.IsPositive) : (C^n)^((n:ℝ)⁻¹) = C := by
    have hC' := ContinuousLinearMap.nonneg_iff_isPositive.mpr hC
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    rw [← CFC.rpow_natCast C n hC', CFC.rpow_rpow_of_exponent_nonneg _ _ _
      (Nat.cast_nonneg _) (inv_nonneg.mpr (Nat.cast_nonneg _)) hC',
      mul_inv_cancel₀ hn', CFC.rpow_one C hC']
  rw [← one A hA, he, one B hB]

def realComplex (t : ℝ≥0) : ℂ := (t : ℝ)

private theorem rc_closed (t : ℝ≥0) : realComplex t ∈ closedHalf := t.property

private theorem realWick_nonnegative (T : Op) (hT : T.IsPositive) (hn : ‖T‖ ≤ 1)
    (t : ℝ≥0) : (evolution T hT hn (realComplex t)).IsPositive := by
  apply ContinuousLinearMap.nonneg_iff_isPositive.mp
  have h := evolution_add T hT hn (rc_closed (t/2)) (rc_closed (t/2))
  have he : realComplex (t/2) + realComplex (t/2) = realComplex t := by
    simp only [realComplex, NNReal.coe_div, NNReal.coe_ofNat, Complex.ofReal_div, Complex.ofReal_ofNat]
    ring
  rw [he] at h
  have hs : star (evolution T hT hn (realComplex (t/2))) =
      evolution T hT hn (realComplex (t/2)) := by
    simpa [realComplex] using
      evolution_star T hT hn (rc_closed (t/2))
  rw [h]
  simpa only [hs] using star_mul_self_nonneg (evolution T hT hn (realComplex (t/2)))

private theorem hol_matches_real_semigroup (S : ℝ≥0 → Op) (h0 : S 0 = 1)
    (hAdd : ∀ s t, S (s+t) = S s * S t) (hP : ∀ t, (S t).IsPositive)
    (hN : ∀ t, ‖S t‖ ≤ 1) (hC : ∀ x, Continuous (fun t : ℝ≥0 => S t x))
    (t : ℝ≥0) : evolution (S 1) (hP 1) (hN 1) (realComplex t) = S t := by
  let E : ℂ → Op := evolution (S 1) (hP 1) (hN 1)
  let R := fun r : ℝ≥0 => E (realComplex r)
  have hOne : E 1 = S 1 := by
    simpa [E] using evolution_sample (S 1) (hP 1) (hN 1) 0
  have hZero : E 0 = 1 := by
    ext x
    apply positive_time_semigroup_injective S h0 hAdd hP hC 1
    have he : E ((1 : ℂ)+0) = E 1 * E 0 :=
      evolution_add (S 1) (hP 1) (hN 1) (by norm_num [closedHalf]) (by norm_num [closedHalf])
    rw [add_zero, hOne] at he
    exact (congrArg (fun A : Op => A x) he).symm
  have rzero : R 0 = 1 := hZero
  have radd (a b : ℝ≥0) : R (a+b) = R a * R b := by
    have he : realComplex (a+b) = realComplex a+realComplex b := by simp [realComplex]
    change E (realComplex (a+b)) = E (realComplex a) * E (realComplex b)
    rw [he]
    exact evolution_add (S 1) (hP 1) (hN 1) (rc_closed a) (rc_closed b)
  have rnat (m : ℕ) : R (m : ℝ≥0) = S (m : ℝ≥0) := by
    have hn₀ : (m:ℝ≥0) = m • (1 : ℝ≥0) := by simp
    rw [hn₀, time_semigroup_nsmul S h0 hAdd, time_semigroup_nsmul R rzero radd]
    congr 1
  have hq (m n : ℕ) (hh : n ≠ 0) : R ((m : ℝ≥0)/n) = S ((m : ℝ≥0)/n) := by
    apply positive_eq_of_pos_pow (realWick_nonnegative (S 1) (hP 1) (hN 1) _) (hP _) hh
    rw [← time_semigroup_nsmul R rzero radd, ← time_semigroup_nsmul S h0 hAdd]
    have hmul : n • ((m : ℝ≥0)/n) = (m : ℝ≥0) := by
      have hn : (n:ℝ≥0) ≠ 0 := by exact_mod_cast hh
      rw [nsmul_eq_mul, mul_div_left_comm, div_self hn, mul_one]
    rw [hmul]
    exact rnat m
  have rcont (x : H) : Continuous (fun r : ℝ≥0 => R r x) := by
    have hc : Continuous realComplex := Complex.continuous_ofReal.comp continuous_subtype_val
    apply (evolution_strong (S 1) (hP 1) (hN 1) x).comp_continuous hc
    exact rc_closed
  let a (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  let b (n : ℕ) : ℝ≥0 := (⌊(t:ℝ)/a n⌋₊ : ℝ≥0)/(n+1:ℕ)
  have ha0 : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim := latticeElapsed_tendsto (a := a) (t := (t:ℝ)) (fun _ => by dsimp [a]; positivity) t.property ha0
  have hb : Tendsto b atTop (𝓝 t) := by
    apply NNReal.tendsto_coe.mp
    change Tendsto (fun n : ℕ => (b n : ℝ)) atTop (𝓝 (t : ℝ))
    convert hlim using 1
    funext n
    simp [b, a, latticeElapsed, div_eq_mul_inv, mul_comm]
  ext x
  have he : (fun n => R (b n) x) = fun n => S (b n) x := by
    funext n
    exact congrArg (fun A : Op => A x) (hq _ _ (Nat.succ_ne_zero n))
  refine tendsto_nhds_unique (((rcont x).tendsto t).comp hb) ?_
  change Tendsto (fun n => R (b n) x) atTop (𝓝 (S t x))
  rw [he]
  exact ((hC x).tendsto t).comp hb

variable {L : Type*} {F : Family L}

abbrev Hilb (h : ReflectedOSTimeData F) := FormDomain.PhysicalHilbert (schwingerForm F h.reflected)

/-- The actual intrinsic Schwinger Hilbert semigroup, holomorphically
continued on the whole right half-plane via the existing Wick calculus. -/
def intrinsicHol (h : ReflectedOSTimeData F) (z : ℂ) : Hilb h →L[ℂ] Hilb h :=
  evolution (intrinsicT_reflected h 1) (intrinsicT_isPositive_reflected h 1) (intrinsicT_norm_reflected h 1) z

theorem intrinsicHol_real (h : ReflectedOSTimeData F) (t : ℝ≥0) :
    intrinsicHol h (realComplex t) = intrinsicT_reflected h t :=
  hol_matches_real_semigroup (intrinsicT_reflected h) (intrinsicT_zero_reflected h) (intrinsicT_add_reflected h)
    (intrinsicT_isPositive_reflected h) (intrinsicT_norm_reflected h) (intrinsicT_continuous_reflected h) t

theorem intrinsicHol_semigroup (h : ReflectedOSTimeData F) :
    IsSupportedHolomorphicSemigroup (intrinsicHol h) :=
  global_supported_evolution (intrinsicT_reflected h 1) (intrinsicT_isPositive_reflected h 1) (intrinsicT_norm_reflected h 1)

def actualGapCoeff (h : ReflectedOSTimeData F) (p q : TestPolynomial L) (z : ℂ) : ℂ :=
  let Q := FormDomain.quantize (schwingerForm F h.reflected)
  inner ℂ (Q p) (intrinsicHol h z (Q q))

theorem actualGapCoeff_real (h : ReflectedOSTimeData F) (p q : TestPolynomial L) (t : ℝ≥0) :
    actualGapCoeff h p q (realComplex t) = schwingerPair F p (advancePolynomial t q) := by
  rw [actualGapCoeff, intrinsicHol_real, intrinsicT_q_reflected, FormDomain.inner_quantize]
  rfl

theorem actualGapCoeff_hol (h : ReflectedOSTimeData F) (p q : TestPolynomial L) :
    DifferentiableOn ℂ (actualGapCoeff h p q) openHalf := by
  exact (innerSL ℂ _).differentiable.comp_differentiableOn
    (evolution_orbit_hol (intrinsicT_reflected h 1) (intrinsicT_isPositive_reflected h 1) (intrinsicT_norm_reflected h 1) _)

theorem actualGapCoeff_bound (h : ReflectedOSTimeData F) (p q : TestPolynomial L)
    {z : ℂ} (hz : z ∈ closedHalf) :
    let Q := FormDomain.quantize (schwingerForm F h.reflected)
    ‖actualGapCoeff h p q z‖ ≤ ‖Q p‖ * ‖Q q‖ := by
  let Q := FormDomain.quantize (schwingerForm F h.reflected)
  change ‖inner ℂ (Q p) (intrinsicHol h z (Q q))‖ ≤ ‖Q p‖ * ‖Q q‖
  apply (norm_inner_le_norm _ _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine ((intrinsicHol h z).le_opNorm (Q q)).trans ?_
  exact mul_le_of_le_one_left (norm_nonneg _) ((intrinsicHol_semigroup h).1 z hz)

def wordPolynomial (x : PositiveWord L) : TestPolynomial L := Finsupp.single x 1

def boundedGapSeries {ι : Type*} (h : ReflectedOSTimeData F) (p q : ι → TestPolynomial L)
    (c : ι → ℂ) (z : ℂ) : ℂ := ∑' i, c i * actualGapCoeff h (p i) (q i) z

/-- The actual OS analytic Gram accepts absolutely summable two-block
Schwartz expansions, with a bound measured in the actual reflected norms.
This does not assume that every joint test has such an expansion. -/
theorem boundedGapSeries_hol {ι : Type*} (h : ReflectedOSTimeData F)
    (p q : ι → TestPolynomial L) (c : ι → ℂ)
    (hc : let Q := FormDomain.quantize (schwingerForm F h.reflected)
      Summable (fun i => ‖c i‖ * (‖Q (p i)‖ * ‖Q (q i)‖))) :
    DifferentiableOn ℂ (boundedGapSeries h p q c) openHalf := by
  refine Complex.differentiableOn_tsum_of_summable_norm hc
    (fun i => (actualGapCoeff_hol h (p i) (q i)).const_mul (c i)) ?_ ?_
  · exact isOpen_lt continuous_const Complex.continuous_re
  · intro i z hz
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (actualGapCoeff_bound h (p i) (q i)
      (show z ∈ closedHalf from le_of_lt (show 0 < z.re from hz))) (norm_nonneg _)

/-- Absolute reflected-norm summability also gives the true continuous
boundary values of the same central-gap extension. -/
theorem boundedGapSeries_continuousOn {ι : Type*} (h : ReflectedOSTimeData F)
    (p q : ι → TestPolynomial L) (c : ι → ℂ)
    (hc : let Q := FormDomain.quantize (schwingerForm F h.reflected)
      Summable (fun i => ‖c i‖ * (‖Q (p i)‖ * ‖Q (q i)‖))) :
    ContinuousOn (boundedGapSeries h p q c) closedHalf := by
  let Q := FormDomain.quantize (schwingerForm F h.reflected)
  refine continuousOn_tsum (u := fun i => ‖c i‖ * (‖Q (p i)‖ * ‖Q (q i)‖)) ?_ hc ?_
  · intro i
    apply ContinuousOn.const_mul _ (c i)
    exact (innerSL ℂ (Q (p i))).continuous.comp_continuousOn
      ((intrinsicHol_semigroup h).2.2.2.2.1 (Q (q i)))
  · intro i z hz
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (actualGapCoeff_bound h (p i) (q i) hz) (norm_nonneg _)

theorem boundedGapSeries_real {ι : Type*} (h : ReflectedOSTimeData F)
    (p q : ι → TestPolynomial L) (c : ι → ℂ) (t : ℝ≥0) :
    boundedGapSeries h p q c (realComplex t) =
      ∑' i, c i * schwingerPair F (p i) (advancePolynomial t (q i)) := by
  simp only [boundedGapSeries, actualGapCoeff_real]




section JointKernel

open scoped SchwartzMap

/-- The Euclidean time specialization of the existing Wightman
suffix-translation operator on the same genuine Schwartz space. -/
noncomputable abbrev jointAdvance (m n : ℕ) (t : ℝ≥0) : Test (m+n) →L[ℂ] Test (m+n) :=
  TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.suffixTranslation m n (timeVector t)

def makeWord {n : ℕ} (f : Test n) (hf : PositiveOrdered f) : PositiveWord PUnit :=
  ⟨n, fun _ => PUnit.unit, f, hf⟩

theorem jointAdvance_word {F : Family PUnit} {m n : ℕ}
    (p : Test m) (q : Test n) (hp : PositiveOrdered p) (hq : PositiveOrdered q) (t : ℝ≥0) :
    F (m+n) (fun _ => PUnit.unit) (jointAdvance m n t (reflectedTestPair timeFlip p q)) =
    schwingerPair F (wordPolynomial (makeWord p hp))
      (advancePolynomial t (wordPolynomial (makeWord q hq))) := by
  change F (m+n) (fun _ => PUnit.unit)
    (SchwartzMap.compSubConstCLM ℂ (shiftSecondBlock m n t) (reflectedTestPair timeFlip p q)) = _
  rw [← reflectedTestPair_advance_second]
  simp only [wordPolynomial, advancePolynomial, realizePolynomial_single, one_smul,
    schwingerPair, star_star, schwingerKernel]
  rfl

end JointKernel


/-- Uniform right-half-plane control for the actual reflected Gram series. -/
theorem boundedGapSeries_norm_le {ι : Type*} {F : Family PUnit} (h : ReflectedOSTimeData F)
    (p q : ι → TestPolynomial PUnit) (c : ι → ℂ)
    (hB : let J := FormDomain.quantize (schwingerForm F h.reflected)
      Summable (fun i => ‖c i‖ * (‖J (p i)‖ * ‖J (q i)‖)))
    {z : ℂ} (hz : z ∈ closedHalf) :
    let J := FormDomain.quantize (schwingerForm F h.reflected)
    ‖boundedGapSeries h p q c z‖ ≤ ∑' i, ‖c i‖ * (‖J (p i)‖ * ‖J (q i)‖) := by
  let J := FormDomain.quantize (schwingerForm F h.reflected)
  have hpt (i) : ‖c i*actualGapCoeff h (p i) (q i) z‖ ≤ ‖c i‖ * (‖J (p i)‖ * ‖J (q i)‖) := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (actualGapCoeff_bound h _ _ hz) (norm_nonneg _)
  have hsum : Summable (fun i => ‖c i * actualGapCoeff h (p i) (q i) z‖) :=
    hB.of_nonneg_of_le (fun _ => norm_nonneg _) hpt
  exact (norm_tsum_le_tsum_norm hsum).trans (hsum.tsum_le_tsum hpt hB)


end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick
