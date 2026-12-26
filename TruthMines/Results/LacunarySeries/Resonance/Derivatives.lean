module

public import TruthMines.Results.LacunarySeries.Resonance.Rescale
public import TruthMines.Results.LacunarySeries.Analytic
public import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Ordinary derivatives as polynomial weights

The falling factorial represents the effect of differentiating a
power, even at exponents below the differentiation order. Its top
Taylor coefficient is always one, so the top level remembers the
original alphabet up to a common nonzero factor.
-/

@[expose] public section
noncomputable section

namespace TruthMines.LacunarySeries.Resonance

open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods
open Filter Real Polynomial
open scoped Classical Topology

variable {z : ℂ} {u : ℕ → ℕ} {ρ : ℝ} {b : ℕ → PeriodComplex}

/-- The weight for order `l` when `s` is the reciprocal of the point. -/
def jet (s : PeriodComplex) (b : ℕ → PeriodComplex) (l k : ℕ) : Weight :=
  C (s ^ l * b k) * descPochhammer PeriodComplex l

theorem jet_finite (s : PeriodComplex) (hb : (Set.range b).Finite) (l : ℕ) :
    (Set.range (jet s b l)).Finite := by
  let f (x : PeriodComplex) := C (s ^ l * x) * descPochhammer PeriodComplex l
  exact (hb.image f).subset (by rintro _ ⟨i,rfl⟩; exact ⟨_,Set.mem_range_self i,rfl⟩)

theorem jet_degree (s : PeriodComplex) (b : ℕ → PeriodComplex) (l k : ℕ) :
    (jet s b l k).natDegree ≤ l :=
  (natDegree_C_mul_le _ _).trans_eq (descPochhammer_natDegree _ l)

theorem jet_top (s : PeriodComplex) (b : ℕ → PeriodComplex) (l k m : ℕ) :
    shifted (jet s b l k) m l = s ^ l * b k := by
  have he : (taylor (m : PeriodComplex) (descPochhammer PeriodComplex l)).coeff l = 1 := by
    have h := (leadingCoeff_taylor (m : PeriodComplex) (descPochhammer PeriodComplex l)).trans
      (monic_descPochhammer PeriodComplex l)
    rwa [leadingCoeff,natDegree_taylor,descPochhammer_natDegree] at h
  rw [shifted,jet,taylor_mul,taylor_C,coeff_C_mul,he,mul_one]

private def coeffAt (u : ℕ → ℕ) (b : ℕ → PeriodComplex) (l k : ℕ) : ℂ :=
  (b k : ℂ) * (u k).descFactorial l

private theorem as_power (hz : z ≠ 0) (u : ℕ → ℕ) (b : ℕ → PeriodComplex) (l k : ℕ) :
    coeffAt u b l k * z ^ (u k - l) = z⁻¹ ^ l * (coeffAt u b l k * z ^ u k) := by
  rcases le_or_gt l (u k) with h | h
  · rw [pow_sub₀ _ hz h,inv_pow]
    ring
  · simp [coeffAt,Nat.descFactorial_eq_zero_iff_lt.mpr h]

private theorem jet_summable (hu : Hadamard u ρ) (hb : (Set.range b).Finite)
    (hz : z ≠ 0) (h : ‖z‖ < 1) (l : ℕ) :
    Summable (fun k => coeffAt u b l k * z ^ (u k - l)) := by
  refine ((digits_summable hu h (jet_finite 1 hb l)).mul_left (z⁻¹ ^ l)).congr fun k => ?_
  rw [as_power hz]
  simp [digits,jet,descPochhammer_eval_eq_descFactorial,coeffAt]

private theorem next (u : ℕ → ℕ) (b : ℕ → PeriodComplex) (z : ℂ) (l k : ℕ) :
    coeffAt u b l k * (((u k - l : ℕ) : ℂ) * z ^ (u k - l - 1)) =
      coeffAt u b (l+1) k * z ^ (u k - (l+1)) := by
  rw [coeffAt,coeffAt,Nat.descFactorial_succ,Nat.cast_mul,Nat.sub_sub]
  ring

private theorem iterated (hu : Hadamard u ρ) (hb : (Set.range b).Finite)
    (l : ℕ) (hz : z ≠ 0) (h : ‖z‖ < 1) :
    iteratedDeriv l (fun x => alphabetValue x u b) z =
      ∑' k, coeffAt u b l k * z ^ (u k - l) := by
  induction l generalizing z with
  | zero => simp [alphabetValue,coeffAt]
  | succ l ih =>
    obtain ⟨R,hr,hR⟩ := exists_between h
    have hp := (norm_nonneg _).trans_lt hr
    have hs := jet_summable hu hb (Complex.ofReal_ne_zero.mpr hp.ne')
      (show ‖(R : ℂ)‖ < 1 by simpa [abs_of_pos hp] using hR) (l+1)
    have hm : Summable (fun k => ‖coeffAt u b l k‖ *
        (((u k - l : ℕ) : ℝ) * R ^ (u k - l - 1))) := by
      refine hs.norm.congr fun k => ?_
      rw [← next,norm_mul,norm_mul,norm_pow,Complex.norm_natCast,Complex.norm_real,
        Real.norm_eq_abs,abs_of_pos hp]
    have hd := hasDerivAt_gapSeries hr (jet_summable hu hb hz h l) hm
    have he : iteratedDeriv l (fun x => alphabetValue x u b) =ᶠ[𝓝 z]
        (fun x => ∑' k, coeffAt u b l k * x ^ (u k - l)) := by
      filter_upwards [eventually_ne_nhds hz,
        isOpen_lt continuous_norm continuous_const |>.mem_nhds h] with x hx hx'
      exact ih hx hx'
    rw [iteratedDeriv_succ,(hd.congr_of_eventuallyEq he).deriv]
    exact tsum_congr (next u b z l)

theorem derivative_eq (hu : Hadamard u ρ) (hb : (Set.range b).Finite)
    (hz : z ∈ points) (l : ℕ) :
    iteratedDeriv l (fun x => alphabetValue x u b) z =
      weightedValue z u (jet (⟨z,algebraic_period hz.1⟩ : PeriodComplex)⁻¹ b l) := by
  rw [iterated hu hb l hz.2.1 hz.2.2,weightedValue,alphabetValue]
  refine tsum_congr fun k => ?_
  rw [as_power hz.2.1]
  simp [digits,jet,descPochhammer_eval_eq_descFactorial,coeffAt]
  ring

end TruthMines.LacunarySeries.Resonance
