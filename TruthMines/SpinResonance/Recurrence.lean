module

public import TruthMines.SpinResonance.Independent
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Measure.Real

@[expose] public noncomputable section

namespace TruthMines.SpinResonance
open Set MeasureTheory
open scoped ENNReal

open Filter

variable {W : ℝ} {K n : ℕ}

def missed (W : ℝ) (K n m : ℕ) : Set (ℤ → ℝ) :=
  batch n m ⁻¹' (univ.pi fun _ => (success W K n)ᶜ)

theorem missed_probability (hs : 512*4^K ≤ W) (n m : ℕ) :
    (iid W).real (missed W K n m) ≤ Real.exp (-(m : ℝ) * rate W K n) := by
  have hm : MeasurableSet (univ.pi fun _ : Fin m => (success W K n)ᶜ) :=
    MeasurableSet.univ_pi (fun _ => (success_measurable W K n).compl)
  rw [missed, (batch_law W n m).measureReal_preimage hm.nullMeasurableSet,
    real_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, neg_mul,
    ← mul_neg, Real.exp_nat_mul]
  apply pow_le_pow_left₀ measureReal_nonneg
  rw [measureReal_compl (success_measurable W K n), probReal_univ]
  linarith [probability_lower hs n, Real.add_one_le_exp (-rate W K n)]

theorem rate_pos (hK : 0 < K) (hs : 512*4^K ≤ W) (n : ℕ) : 0 < rate W K n := by
  have : 0 < W := by linarith [scale_admissible hs]
  unfold rate
  positivity

/-- An explicit search length. The expected number of hits in this
many trials is at least n. -/
def trials (W : ℝ) (K n : ℕ) := ⌈(n:ℝ) / rate W K n⌉₊

def lengthBound (W : ℝ) (K n : ℕ) := (5*n+6) * trials W K n

theorem missed_bound (hK : 0 < K) (hs : 512*4^K ≤ W) (n : ℕ) :
    (iid W).real (missed W K n (trials W K n)) ≤ Real.exp (-(n:ℝ)) := by
  apply (missed_probability hs _ _).trans
  apply Real.exp_le_exp.mpr
  rw [neg_mul, neg_le_neg_iff]
  exact (div_le_iff₀ (rate_pos hK hs n)).mp (Nat.le_ceil _)

theorem start_bounds {m j : ℕ} (hj : j < m) (n : ℕ) :
    1 ≤ start n j - buffer n ∧
    start n j + n + 1 + buffer n ≤ ((5*n+6)*m : ℕ) := by
  have h := Nat.mul_le_mul_left (5*n+6) (Nat.succ_le_of_lt hj)
  rw [Nat.mul_succ] at h
  have h' := Nat.zero_le ((5*n+6)*j)
  unfold start buffer
  rw [← Nat.cast_mul]
  omega

/-- Almost surely, for all sufficiently large separations n+1, an
explicit resonant interval occurs within the given finite prefix. -/
theorem recurring_resonance (hK : 0 < K) (hs : 512*4^K ≤ W) :
    ∀ᵐ ω ∂iid W, ∀ᶠ n : ℕ in atTop, ∃ x : ℤ,
      1 ≤ x - buffer n ∧ x + n + 1 + buffer n ≤ lengthBound W K n ∧
        Resonance W (readWindow n x ω) := by
  let D := fun n => missed W K n (trials W K n)
  have he : (∑' n, iid W (D n)) < ∞ := by
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum ?_) Real.summable_exp_neg_nat.tsum_ofReal_lt_top
    intro n
    simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using
      ENNReal.ofReal_le_ofReal (missed_bound hK hs n)
  filter_upwards [ae_eventually_notMem he.ne] with ω hω
  filter_upwards [hω] with n hn
  change ¬batch n (trials W K n) ω ∈ univ.pi (fun _ => (success W K n)ᶜ) at hn
  rw [mem_univ_pi, not_forall] at hn
  obtain ⟨i,hi⟩ := hn
  exact ⟨start n i.val, (start_bounds i.isLt n).1, (start_bounds i.isLt n).2,
    success_resonant hs (not_not.mp hi)⟩

end TruthMines.SpinResonance
