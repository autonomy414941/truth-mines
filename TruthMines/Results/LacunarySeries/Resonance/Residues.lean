module

public import TruthMines.Results.LacunarySeries.Resonance.Weight

/-!
# Division of a weighted relation

At a fixed label, the reduction of a normalized sum is insensitive to
exact cancellations. Division by a model monomial of maximal magnitude
converts a residue identity into an ordinary complex identity.
-/

@[expose] public section
noncomputable section

namespace TruthMines.LacunarySeries.Resonance

open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods
open Filter Real Polynomial
open scoped Classical Topology

variable {ι : Type} {s : Scale} {z : ℂ} {r : ℝ} {e : ι → ℕ → ℕ} {a : ι → ℂ}
  {q p : ι → Weight} {I : Finset ι}

structure Regular (s : Scale) (r : ℝ) (e : ι → ℕ → ℕ) (I : Finset ι) : Prop where
  lim : ∀ i ∈ I, Tendsto (fun n => (e i n : ℝ) / s.t n) s.along (𝓝 r)
  slow : ∀ i ∈ I, Slow s (fun n => (e i n : ℂ))

def multiplier (s : Scale) (z : ℂ) (r : ℝ) (e : ℕ → ℕ) (q : Weight) : ℕ → ℂ :=
  residualPower s z r e * fun n => factor q (e n)

theorem Regular.slow_mul (h : Regular s r e I) (hz : z ≠ 0) {i : ι} (hi : i ∈ I)
    (q : Weight) : Slow s (multiplier s z r (e i) q) :=
  (residualPower_slow hz (h.lim _ hi)).mul (slow_factor q (h.slow _ hi))

def linear (s : Scale) (z : ℂ) (r : ℝ) (e : ι → ℕ → ℕ) (q : ι → Weight)
    (a : ι → ℂ) (I : Finset ι) : s.Residue :=
  ∑ i ∈ I, s.red (multiplier s z r (e i) (q i)) * algebraMap ℂ s.Residue (a i)

def exactSum (z : ℂ) (e : ι → ℕ → ℕ) (q : ι → Weight) (a : ι → ℂ)
    (I : Finset ι) (n : ℕ) : ℂ :=
  ∑ i ∈ I, z ^ e i n * factor (q i) (e i n) * a i

theorem Regular.reduce (h : Regular s r e I) (hz : z ≠ 0) (q : ι → Weight) (a : ι → ℂ) :
    Slow s (exactSum z e q a I / magnitude s (log ‖z‖) r) ∧
    s.red (exactSum z e q a I / magnitude s (log ‖z‖) r) = linear s z r e q a I := by
  let f (i : I) := multiplier s z r (e i) (q i) * fun _ => a i
  have hs (i : I) : Slow s (f i) := (h.slow_mul hz i.property _).mul (slow_const _ _)
  have he : exactSum z e q a I / magnitude s (log ‖z‖) r = ∑ i ∈ I.attach, f i := by
    funext n
    simp only [Pi.div_apply, exactSum, Finset.sum_div, Finset.sum_apply, f, Pi.mul_apply,
      multiplier, residualPower, div_mul_eq_mul_div]
    exact (Finset.sum_attach I _).symm
  rw [he]
  refine ⟨s.slowAlgebra.sum_mem (fun i _ => hs i),?_⟩
  rw [Scale.red_sum I.attach hs,linear,← Finset.sum_attach I]
  exact Finset.sum_congr rfl fun i _ => by
    rw [show f i = _ from rfl, Scale.red_mul (h.slow_mul hz i.property _) (slow_const _ _),
      Scale.red_const]

theorem Regular.congr (h : Regular s r e I) (hz : z ≠ 0)
    (he : exactSum z e q a I =ᶠ[s.along] exactSum z e p a I) :
    linear s z r e q a I = linear s z r e p a I := by
  rw [← (h.reduce hz q a).2,← (h.reduce hz p a).2]
  exact Scale.red_congr (h.reduce hz q a).1 (h.reduce hz p a).1 (he.div .rfl)

theorem Regular.zero (h : Regular s r e I) (hz : z ≠ 0)
    (he : ∀ᶠ n in s.along, exactSum z e q a I n = 0) : linear s z r e q a I = 0 := by
  rw [← (h.reduce hz q a).2]
  exact Scale.red_fast (fast_of_eventually_zero (he.mono fun n hn => by simp [hn]))

private theorem slow_scale (s : Scale) : Slow s (fun n => (s.t n : ℂ)) := by
  intro a ha
  have ht := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (s.grows.const_mul_atTop (neg_pos.mpr ha))).div_const (-a)
  rw [zero_div] at ht
  refine decays_iff.mpr (ht.congr' ?_)
  filter_upwards [s.positive] with n hn
  simp only [Function.comp_apply, pow_one, neg_mul, neg_neg, Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hn]
  field_simp [ha.ne]

theorem Regular.divide (h : Regular s r e I) (hz : z ≠ 0)
    (ha : linear s z r e q a I = 0) {i : ι} (hi : i ∈ I) (k : ℕ) {c : ℂ}
    (ht : Tendsto (fun n => exactSum z e q a I n / (z ^ e i n * (s.t n : ℂ) ^ k))
      s.along (𝓝 c)) : c = 0 := by
  let f (n : ℕ) := exactSum z e q a I n / (z ^ e i n * (s.t n : ℂ) ^ k)
  have hs : Slow s f := slow_of_bounded (C := ‖c‖ + 1) (
    (ht.norm.eventually_lt_const (show ‖c‖ < ‖c‖ + 1 by linarith)).mono fun _ hn => hn.le)
  have hu := (residualPower_slow hz (h.lim i hi)).mul ((slow_scale s).pow k)
  have hn := Scale.red_ne_zero (slow_scale s) (by
    filter_upwards [s.grows.eventually (eventually_ge_atTop 1)] with n hn
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ s.t n)]
    exact hn)
  have he : s.red (residualPower s z r (e i) * (fun n => (s.t n : ℂ)) ^ k * f) = 0 := by
    rw [← ha, ← (h.reduce hz q a).2]
    refine Scale.red_congr (hu.mul hs) (h.reduce hz q a).1 ?_
    filter_upwards [s.positive] with n hn
    simp only [f,Pi.div_apply,Pi.mul_apply,Pi.pow_apply,residualPower]
    field_simp [Complex.ofReal_ne_zero.mpr hn.ne',magnitude_ne s (log ‖z‖) r n]
  rw [Scale.red_mul hu hs,Scale.red_mul (residualPower_slow hz (h.lim i hi))
    ((slow_scale s).pow _),Scale.red_pow (slow_scale s)] at he
  exact Scale.limit_of_red_zero hs ht ((mul_eq_zero.mp he).resolve_left
    (mul_ne_zero (residualPower_red_ne hz (h.lim i hi)) (pow_ne_zero _ hn)))

end TruthMines.LacunarySeries.Resonance
