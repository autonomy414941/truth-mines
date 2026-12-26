module

public import TruthMines.Results.LacunarySeries.Term

/-!
# Exponential errors at a moving scale

We keep track of the precision required for the subspace theorem.
Later, when separating derivatives, all positive exponential rates can
be discarded at once.
-/

@[expose] public section
noncomputable section

namespace TruthMines.LacunarySeries

open Filter Real
open scoped Classical Topology

variable {s : Scale} {f g : ℕ → ℂ} {a b : ℝ}

def Decays (s : Scale) (a : ℝ) (f : ℕ → ℂ) : Prop :=
  Tendsto (fun n => (exp (a * s.t n) : ℂ) * f n) s.along (𝓝 0)

/-- At most subexponential growth. -/
def Slow (s : Scale) (f : ℕ → ℂ) : Prop := ∀ a : ℝ, a < 0 → Decays s a f

/-- Exponential decay at some positive rate. -/
def Fast (s : Scale) (f : ℕ → ℂ) : Prop := ∃ a : ℝ, 0 < a ∧ Decays s a f

theorem decays_iff : Decays s a f ↔
    Tendsto (fun n => exp (a * s.t n) * ‖f n‖) s.along (𝓝 0) := by
  rw [Decays, tendsto_zero_iff_norm_tendsto_zero]
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _)]

theorem Decays.congr (hf : Decays s a f) (he : f =ᶠ[s.along] g) : Decays s a g :=
  Tendsto.congr' (he.mono fun _ h => by rw [h]) hf

theorem decays_zero : Decays s a 0 := by simp [Decays]

theorem Decays.add (hf : Decays s a f) (hg : Decays s a g) : Decays s a (f + g) := by
  unfold Decays at *
  simpa only [Pi.add_apply, mul_add, add_zero] using hf.add hg

theorem Decays.neg (hf : Decays s a f) : Decays s a (-f) := by
  unfold Decays at *
  simpa using hf.neg

theorem Decays.mul (hf : Decays s a f) (hg : Decays s b g) : Decays s (a+b) (f * g) := by
  unfold Decays at *
  simpa only [add_mul, exp_add, Complex.ofReal_mul, Pi.mul_apply, zero_mul,
    mul_mul_mul_comm] using hf.mul hg

theorem Decays.mono (hf : Decays s a f) (h : b ≤ a) : Decays s b f := by
  refine decays_iff.mpr (squeeze_zero' (.of_forall fun _ => by positivity) ?_ (decays_iff.mp hf))
  filter_upwards [s.positive] with n ht
  gcongr

theorem Decays.tendsto (hf : Decays s a f) (ha : 0 ≤ a) : Tendsto f s.along (𝓝 0) := by
  simpa only [Decays, zero_mul, exp_zero, Complex.ofReal_one, one_mul] using hf.mono ha

theorem Decays.bound (hf : Decays s a f) :
    ∀ᶠ n in s.along, ‖f n‖ ≤ exp (-a * s.t n) := by
  filter_upwards [(decays_iff.mp hf).eventually_lt_const zero_lt_one] with n hn
  rw [neg_mul, exp_neg, ← one_div, le_div_iff₀' (exp_pos _)]
  exact hn.le

theorem decays_of_bound {C : ℝ} (hab : a < b)
    (h : ∀ᶠ n in s.along, ‖f n‖ ≤ C * exp (-b * s.t n)) : Decays s a f := by
  have ht := (tendsto_exp_atBot.comp (s.grows.const_mul_atTop_of_neg (sub_neg.mpr hab))).const_mul C
  rw [mul_zero] at ht
  refine decays_iff.mpr (squeeze_zero' (.of_forall fun _ => by positivity) ?_ ht)
  filter_upwards [h] with n hn
  refine (mul_le_mul_of_nonneg_left hn (exp_pos _).le).trans_eq ?_
  simp only [Function.comp_apply, sub_eq_add_neg, add_mul, exp_add]
  ring

theorem slow_of_bounded {C : ℝ} (h : ∀ᶠ n in s.along, ‖f n‖ ≤ C) : Slow s f := by
  intro a ha
  exact decays_of_bound (C := C) ha (by simpa using h)

theorem slow_const (s : Scale) (z : ℂ) : Slow s (fun _ => z) :=
  slow_of_bounded (.of_forall fun _ => le_rfl)

theorem Slow.add (hf : Slow s f) (hg : Slow s g) : Slow s (f + g) :=
  fun _ ha => (hf _ ha).add (hg _ ha)

theorem Slow.neg (hf : Slow s f) : Slow s (-f) := fun _ ha => (hf _ ha).neg

theorem Slow.sub (hf : Slow s f) (hg : Slow s g) : Slow s (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem Slow.mul (hf : Slow s f) (hg : Slow s g) : Slow s (f * g) := by
  intro a ha
  simpa only [add_halves] using (hf _ (show a / 2 < 0 by linarith)).mul (hg _ (show a / 2 < 0 by linarith))

theorem Slow.pow (hf : Slow s f) (m : ℕ) : Slow s (f ^ m) := by
  induction m with
  | zero => rw [pow_zero]; exact slow_const _ 1
  | succ m ih => rw [pow_succ]; exact ih.mul hf

theorem Fast.slow (hf : Fast s f) : Slow s f := by
  obtain ⟨a, ha, hf⟩ := hf
  exact fun _ h => hf.mono (h.trans ha).le

theorem Fast.add (hf : Fast s f) (hg : Fast s g) : Fast s (f + g) := by
  obtain ⟨a, ha, hf⟩ := hf
  obtain ⟨b, hb, hg⟩ := hg
  exact ⟨min a b, lt_min ha hb, (hf.mono (min_le_left _ _)).add (hg.mono (min_le_right _ _))⟩

theorem Fast.mul (hf : Fast s f) (hg : Slow s g) : Fast s (f * g) := by
  obtain ⟨a, ha, hf⟩ := hf
  exact ⟨a + -(a / 2), by linarith, hf.mul (hg _ (by linarith))⟩

theorem fast_of_eventually_zero (h : f =ᶠ[s.along] 0) : Fast s f :=
  ⟨1, zero_lt_one, decays_zero.congr h.symm⟩

/-- The approximation error decays at the specified exponential rate. -/
def Approximates (s : Scale) (a : ℝ) (f : ℕ → ℂ) (z : ℂ) : Prop :=
  Decays s a (fun n => f n - z)

variable {y z : ℂ}

theorem Approximates.add (hf : Approximates s a f y) (hg : Approximates s a g z) :
    Approximates s a (f + g) (y + z) := by
  apply (Decays.add hf hg).congr
  exact .of_forall fun n => by simp [add_sub_add_comm]

theorem Approximates.mul (hf : Approximates s a f y) (hg : Approximates s a g z) (ha : 0 ≤ a) :
    Approximates s a (f * g) (y * z) := by
  have ht : Tendsto g s.along (𝓝 z) := by
    simpa using (Decays.tendsto hg ha).add_const z
  unfold Approximates Decays at *
  have h := (hf.mul ht).add (hg.const_mul y)
  rw [zero_mul, mul_zero, add_zero] at h
  exact h.congr' (.of_forall fun n => by simp only [Pi.mul_apply]; ring)

theorem approximates_const (s : Scale) (a : ℝ) (z : ℂ) :
    Approximates s a (fun _ => z) z := by simp [Approximates, Decays]

end TruthMines.LacunarySeries
