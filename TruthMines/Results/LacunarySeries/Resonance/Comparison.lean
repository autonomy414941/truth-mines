module

public import TruthMines.Results.LacunarySeries.Resonance.Spacing

/-!
# Which weighted powers survive division by the largest one?

For a fixed label compare log magnitudes with the polynomial factor
replaced by the corresponding power of the scale. Equal degrees allow
ties at fixed offsets. Different degrees require a logarithmic resonance.
-/

@[expose] public section
noncomputable section

namespace TruthMines.LacunarySeries.Resonance

open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods
open Filter Real Polynomial
open scoped Classical Topology

variable {ι : Type} {s : Scale} {z : ℂ} {b : ℝ} {e f : ℕ → ℕ} {k l D E : ℕ}

/-- The log magnitude of the model monomial at scale `s.t`. -/
def score (s : Scale) (b : ℝ) (e : ℕ → ℕ) (k n : ℕ) : ℝ :=
  k * log (s.t n) - b * e n

theorem maximal_score (s : Scale) (b : ℝ) (e : ι → ℕ → ℕ) (k : ι → ℕ)
    {I : Finset ι} (hI : I.Nonempty) :
    ∃ i ∈ I, ∀ᶠ n in s.along, ∀ j ∈ I, score s b (e j) (k j) n ≤ score s b (e i) (k i) n := by
  have h : ∃ᶠ n in s.along, ∃ i ∈ (I : Set ι),
      ∀ j ∈ I, score s b (e j) (k j) n ≤ score s b (e i) (k i) n :=
    (Eventually.of_forall fun n => Finset.exists_max_image I
      (fun i => score s b (e i) (k i) n) hI).frequently
  obtain ⟨i,hi,h'⟩ := (frequently_exists_finite I.finite_toSet).mp h
  exact ⟨i,hi,Ultrafilter.frequently_iff_eventually.mp h'⟩

private theorem score_far (h : Separated s b e f D) (hk : k ≤ D) (hl : l < k) :
    Tendsto (fun n => |score s b e k n - score s b f l n|) s.along atTop := by
  refine (h (k-l) (by omega) (by omega)).congr fun n => ?_
  rw [← abs_neg, Nat.cast_sub hl.le]
  unfold score
  congr 1
  ring

theorem compare_score (hb : 0 < b) (h : Separated s b e f D) (h' : Separated s b f e E)
    (hk : k ≤ D) (hl : l ≤ E)
    (hm : ∀ᶠ n in s.along, score s b f l n ≤ score s b e k n) :
    (l = k ∧ ∃ d : ℕ, ∀ᶠ n in s.along, f n = e n + d) ∨
    Tendsto (fun n => score s b f l n - score s b e k n) s.along atBot := by
  by_cases hn : l = k
  · subst l
    have he : ∀ᶠ n in s.along, e n ≤ f n := by
      filter_upwards [hm] with n hh
      unfold score at hh
      exact Nat.cast_le.mp ((mul_le_mul_iff_right₀ hb).mp (by linarith))
    rcases s.constant_or_grows (fun n => f n - e n) with ⟨d,hd⟩ | ht
    · left
      refine ⟨rfl,d,?_⟩
      filter_upwards [hd,he] with n h₁ h₂
      omega
    · right
      refine (tendsto_neg_atBot_iff.mpr ((tendsto_natCast_atTop_atTop.comp ht).const_mul_atTop hb)).congr' ?_
      filter_upwards [he] with n hn
      simp only [Function.comp_apply, Nat.cast_sub hn, score]
      ring
  right
  have ht : Tendsto (fun n => |score s b e k n - score s b f l n|) s.along atTop := by
    rcases lt_or_gt_of_ne hn with h₁ | h₁
    · exact score_far h hk h₁
    · exact (score_far h' hl h₁).congr fun _ => abs_sub_comm _ _
  refine (tendsto_neg_atBot_iff.mpr ht).congr' ?_
  filter_upwards [hm] with n hn
  rw [abs_of_nonneg (sub_nonneg.mpr hn),neg_sub]

/-- Divide model monomials at the same label. -/
def quotient (s : Scale) (z : ℂ) (e f : ℕ → ℕ) (k l n : ℕ) : ℂ :=
  z ^ f n * (s.t n : ℂ) ^ l / (z ^ e n * (s.t n : ℂ) ^ k)

theorem quotient_limit (hz : z ≠ 0)
    (ht : Tendsto (fun n => score s (logRate z) f l n - score s (logRate z) e k n)
      s.along atBot) :
    Tendsto (quotient s z e f k l) s.along (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine (tendsto_exp_atBot.comp ht).congr' ?_
  filter_upwards [s.positive] with n hn
  simp only [sub_zero, Function.comp_apply, quotient, norm_div, norm_mul, norm_pow,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hn]
  have hw (u : ℕ → ℕ) (m : ℕ) :
      exp (score s (logRate z) u m n) = ‖z‖ ^ u n * (s.t n) ^ m := by
    unfold score logRate
    rw [neg_mul, sub_neg_eq_add, add_comm, mul_comm _ (u n : ℝ),
      ← log_pow, ← log_pow, exp_add, exp_log (pow_pos (norm_pos_iff.mpr hz) _),
      exp_log (pow_pos hn _)]
  rw [exp_sub,hw,hw]

theorem quotient_fixed (hz : z ≠ 0) {d : ℕ} (h : ∀ᶠ n in s.along, f n = e n + d) :
    Tendsto (quotient s z e f k k) s.along (𝓝 (z ^ d)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h,s.positive] with n hn ht
  unfold quotient
  rw [hn,pow_add,eq_div_iff (mul_ne_zero (pow_ne_zero _ hz)
    (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ht.ne')))]
  ring

end TruthMines.LacunarySeries.Resonance
