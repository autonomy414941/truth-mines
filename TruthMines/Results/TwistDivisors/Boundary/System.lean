module

public import TruthMines.Results.TwistDivisors.Boundary.Probe

/-! # Uniform hypotheses on the small linear perturbation and the available decay -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TwistDivisors.Boundary

open TruthMines.Results.HybridDensity
open Complex Filter Set Topology
open scoped ComplexConjugate

open Arch LocalTheory Polar
open scoped Classical

variable {h : ℝ} {L : ℕ}

structure Estimates (L : ℕ) (S : Law h) : Prop extends Base L where
  short : η L ≤ 1 / 1000000
  traceCost : S.cost ≤ 1 / 10000 * Real.log L
  mixedCost : (12 * Cross.cost + 2 * S.cost) * η L ≤ 1 / 10000

lemma ample (S : Law h) : ∀ᶠ L : ℕ in atTop, Estimates L S := by
  have h₀ := Cross.cost_pos
  have h₁ := S.pos_cost
  have h₂ : Tendsto (fun L : ℕ => Real.log L) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h₃ : 0 < 12 * Cross.cost + 2 * S.cost := by positivity
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2 : ℝ)),
    h₂.eventually (eventually_ge_atTop 1), h₂.eventually (eventually_ge_atTop (10000 * S.cost)),
    mass_small (by norm_num : (0:ℝ) < 1 / 1000000),
    mass_small (div_pos (by norm_num : (0:ℝ) < 1 / 10000) h₃)] with L h₄ h₅ h₆ h₇ h₈
  exact ⟨⟨h₄,h₅⟩, h₇, by linarith, (mul_comm _ _).le.trans ((le_div_iff₀ h₃).mp h₈)⟩

/-- The data entering the regular logarithm. The diagonal pole has already
been separated from the prescribed translation. -/
structure System (L : ℕ) (h : ℝ) where
  law : Law h
  pos : 0 < h
  width : h ≤ 1 / 6
  room : Estimates L law
  input : Nat.Primes → ℝ
  input_bound : ∀ p, |input p| ≤ 1 / 1000000 * scale h p
  offset : Twist → ℂ → ℂ
  analytic : ∀ i, DifferentiableOn ℂ (offset i) {z | lo < z.re}
  real : ∀ i z, lo ≤ z.re → offset (dual i) (conj z) = conj (offset i z)
  small : ∀ i z, lo ≤ z.re → ‖offset i z‖ ≤ 1 / 10000 * ℓ L i z.im

namespace System

variable (A : System L h)

include A in
lemma base : Base L := A.room.toBase

def trace (V : Profile) (p : Nat.Primes) := A.input p + increment h L V p

lemma allowed (V : Profile) (p : Nat.Primes) : Allowed h p (A.trace V p) := by
  unfold trace Allowed
  refine (abs_add_le _ _).trans ((add_le_add (A.input_bound p) (inc_bound A.base A.pos V p)).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith [A.room.short]) (scale_nonneg _ _)

lemma varies (V W : Profile) (p : Nat.Primes) :
    |A.trace V p - A.trace W p| ≤ 2 * η L * dist V W * scale h p := by
  rw [trace, trace, add_sub_add_left_eq_sub]
  exact inc_lip A.base A.pos V W p

def adjustment (V : Profile) (i : Twist) (z : ℂ) :=
  A.offset i z + A.law.total (A.trace V) i z + pair L V (probe Cross.kernel h i z)

lemma adjustment_diff (V : Profile) (i : Twist) {z : ℂ} (hz : lo < z.re) :
    DifferentiableAt ℂ (A.adjustment V i) z := by
  have hm : {z : ℂ | lo < z.re} ∈ 𝓝 z := (isOpen_lt continuous_const continuous_re).mem_nhds hz
  exact (((A.analytic i).differentiableAt hm).add
    ((A.law.total_diff (A.allowed V) i).differentiableAt hm)).add
      (regular_diff Cross.kernel A.base A.pos A.width Cross.cost_pos.le V i hz)

lemma adjustment_conj (V : Profile) (i : Twist) {z : ℂ} (hz : lo ≤ z.re) :
    A.adjustment V (dual i) (conj z) = conj (A.adjustment V i z) := by
  rw [adjustment, adjustment, A.real i z hz, A.law.total_conj (A.allowed V) i hz,
    regular_conj Cross.kernel A.base A.pos A.width Cross.cost_pos.le V i hz, map_add, map_add]

end System

end TruthMines.Results.TwistDivisors.Boundary
