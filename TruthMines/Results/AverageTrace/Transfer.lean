module

public import TruthMines.Results.AverageTrace.Smooth

/-!
# Recovering an ordinary gap from tests after random shifts
-/

@[expose] public section

namespace TruthMines.Results.AverageTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real
open TruthMines.Core.InformationTheory.FiniteExperiment.Tests

variable {L m R k : ℕ} (p : Parameter) (Q : Experiment ℕ)

lemma residual_bound (hQ : spread Q R) {f : ℕ → ℝ} {a : ℝ}
    (h : ∀ i, k ≤ i → i ≤ k + m*R → |advance Q f i| ≤ a) :
    |f k - residual Q m f k| ≤ ((2:ℝ)^m-1)*a := by
  induction m generalizing k with
  | zero => simp [residual]
  | succ m ih =>
    rw [Nat.succ_mul] at h
    have h₁ := ih (k := k) fun i hi hi' => h i hi (by omega)
    have h₂ : |advance Q f k - advance Q (residual Q m f) k| ≤ ((2:ℝ)^m-1)*a := by
      unfold advance
      rw [← Q.sub]
      apply abs_mean
      intro j hj
      have := hQ _ hj
      exact ih fun i hi hi' => h i (by omega) (by omega)
    have h₃ := h k le_rfl (by omega)
    rw [residual,pow_succ]
    apply abs_le.mpr
    rw [abs_le] at h₁ h₂ h₃
    constructor <;> linarith

def precision (m : ℕ) : ℝ := ((2:ℝ)^m)⁻¹
def gap (m : ℕ) : ℝ := ((4:ℝ)^m)⁻¹

lemma gap_pos (m : ℕ) : 0 < gap m := by unfold gap; positivity
lemma gap_le (m : ℕ) : gap m ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

lemma precision_gap (m : ℕ) : 2^m * gap m = precision m := by
  unfold gap precision
  rw [show (4:ℝ) = 2*2 by norm_num,mul_pow]
  field_simp

/-- A gap in a test on the clean suffix gives a gap in one of finitely many
tests on the shifted suffix. The shift need not be concentrated near its mean. -/
theorem remove_shift (hR : 0 < R) (hv : 4 * (R:ℝ)^2 ≤ variance p L) (hQ : spread Q R)
    {x y : Bits} {f : Test} (hf : bounded f) (hx : m*L ≤ x.length)
    (hy : m*L ≤ y.length) (hk : m*L ≤ k)
    (h : 3 * precision m < |probe p x f k - probe p y f k|) :
    ∃ i, k ≤ i ∧ i ≤ k+m*R ∧
      gap m < |advance Q (probe p x f) i - advance Q (probe p y f) i| := by
  by_contra! h'
  have hb := residual_bound Q (m := m) (k := k) (f := fun i => probe p x f i - probe p y f i)
    hQ (a := gap m) fun i hi hu => by simpa only [advance,Q.sub] using h' i hi hu
  rw [residual_sub,sub_mul,precision_gap,one_mul,abs_le] at hb
  have ha := abs_le.mp (smoothing p Q hR hv hQ hf hx hk)
  have hc := abs_le.mp (smoothing p Q hR hv hQ hf hy hk)
  unfold precision at *
  apply h.not_ge
  exact abs_le.mpr (by constructor <;> linarith [gap_pos m])

end

end TruthMines.Results.AverageTrace
