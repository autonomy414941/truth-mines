module

public import TruthMines.Results.Unlinking.Sectors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Strict monotonicity after integrating the private coordinate

For s ≠ 0, substitute x=st over the whole real line. All s-dependence
moves into the Gaussian density at st. It decreases pointwise as |s|
increases, strictly away from a finite exceptional set. -/

@[expose] public noncomputable section

open scoped Classical RealInnerProductSpace ENNReal NNReal
open Set Filter Topology MeasureTheory ProbabilityTheory WithLp
namespace TruthMines.Results.Unlinking


variable {F : PairFn} {d : ℕ}

theorem integral_strict {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [NeZero ν] {A B : Ω → ℝ} (ha : Integrable A ν) (hb : Integrable B ν)
    (h : ∀ᵐ t ∂ν, A t < B t) : ∫ t, A t ∂ν < ∫ t, B t ∂ν := by
  have hh : A ≤ᵐ[ν] B := h.mono fun _ h' => h'.le
  refine lt_of_le_of_ne (integral_mono_ae ha hb hh) fun he => ?_
  obtain ⟨t, hlt, heq⟩ := (h.and ((integral_eq_iff_of_ae_le ha hb hh).mp he)).exists
  exact hlt.ne heq

def slice (F : PairFn) (d : ℕ) (s : ℝ) := ∫ x, moment F d (s,x) ∂γ

def kernel (F : PairFn) (d : ℕ) (s t : ℝ) := rho (s*t) * inverseRoot d (F t 1)

def Decreases (A : ℝ → ℝ) :=
  ∃ P : ℝ → Prop, (∀ᵐ s ∂γ, P s) ∧ ∀ s t, P s → P t → |s| < |t| → A t < A s

theorem Chart.kernel_eq (h : Chart F d) {s : ℝ} (hs : s ≠ 0) :
    kernel F d s = fun t => |s| * (rho (s*t) * moment F d (s,s*t)) := by
  funext t
  rw [moment, h.subst hs, mul_div_cancel_left₀ _ hs]
  unfold kernel
  field_simp

theorem Chart.slice_eq (h : Chart F d) {s : ℝ} (hs : s ≠ 0) :
    slice F d s = ∫ t, kernel F d s t := by
  rw [slice, integral_gamma, h.kernel_eq hs, integral_const_mul,
    Measure.integral_comp_mul_left (fun x => rho x * moment F d (s,x)), smul_eq_mul, abs_inv,
    mul_inv_cancel_left₀ (abs_ne_zero.mpr hs)]

theorem Chart.good (h : Chart F d) (hi : Integrable (moment F d) (γ.prod γ)) :
    ∀ᵐ s ∂γ, s ≠ 0 ∧ Integrable (kernel F d s) := by
  filter_upwards [gamma_ae, hi.prod_right_ae] with s hs hsi
  refine ⟨hs, ?_⟩
  rw [h.kernel_eq hs]
  exact ((integrable_comp_mul_left_iff _ hs).mpr ((integrable_gamma _).mp hsi)).const_mul _

theorem Chart.nozero (h : Chart F d) : ∀ᵐ t, F t 1 ≠ 0 := by
  obtain ⟨p, hp, he, _⟩ := h.multiplicities
  rw [ae_iff]
  simp only [he, ne_eq, not_not]
  exact (Polynomial.finite_setOfPred_isRoot hp).measure_zero volume

theorem rho_strict {s t x : ℝ} (hst : |s| < |t|) (hx : x ≠ 0) :
    rho (t*x) < rho (s*x) := by
  have hh := pow_lt_pow_left₀ hst (abs_nonneg s) (by decide : (2 : ℕ) ≠ 0)
  rw [sq_abs, sq_abs] at hh
  unfold rho
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) c_pos
  rw [mul_pow, mul_pow]
  linarith [mul_lt_mul_of_pos_right hh (sq_pos_of_ne_zero hx)]

theorem Chart.decreases (h : Chart F d) (hi : Integrable (moment F d) (γ.prod γ)) :
    Decreases (slice F d) := by
  refine ⟨_, h.good hi, fun s t hs ht hlt => ?_⟩
  rw [h.slice_eq hs.1, h.slice_eq ht.1]
  refine integral_strict ht.2 hs.2 ?_
  filter_upwards [ae_distinct volume 0, h.nozero] with x hx hx'
  exact mul_lt_mul_of_pos_right (rho_strict hlt hx) (inv_pos _ hx')

end TruthMines.Results.Unlinking
