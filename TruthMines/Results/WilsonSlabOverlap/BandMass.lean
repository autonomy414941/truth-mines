module

public import TruthMines.Results.WilsonSlabOverlap.Packing

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonSlabOverlap

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory

open scoped Quaternion RealInnerProductSpace

variable {n M : ℕ} [NeZero n]

def pitch (M : ℕ) (t : ℝ) : ℝ := (8*M*t)⁻¹
def level (M : ℕ) : ℝ := (256*M : ℝ)⁻¹

theorem pitch_pos (hM : 0 < M) {t : ℝ} (ht : 1 ≤ t) : 0 < pitch M t := by
  have : 0 < t := by linarith
  unfold pitch
  positivity

theorem pitch_le (hM : 0 < M) {t : ℝ} (ht : 1 ≤ t) : pitch M t ≤ 1 := by
  have hm : (1 : ℝ) ≤ M := by exact_mod_cast hM
  exact inv_le_one_of_one_le₀ (by nlinarith [one_le_mul_of_one_le_of_one_le hm ht])

theorem tick_size {t : ℝ} (ht : 1 ≤ t) (k : Fin M) :
    t * |(k.val : ℝ) * pitch M t| ≤ 1/8 := by
  have ht₀ : 0 < t := by linarith
  have hm : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.zero_lt_of_lt k.isLt)
  have hk : (k.val : ℝ) < M := by exact_mod_cast k.isLt
  unfold pitch
  rw [abs_of_nonneg (by positivity)]
  field_simp
  linarith

theorem tick_sep {w : ℝ} (hw : 0 < w) {k l : Fin M} (h : k ≠ l) :
    w ≤ |(k.val : ℝ) * w - (l.val : ℝ) * w| := by
  have aux {i j : ℕ} (hij : i < j) : w ≤ (j : ℝ) * w - i * w := by
    have : (i : ℝ)+1 ≤ j := by exact_mod_cast hij
    nlinarith
  rcases lt_or_gt_of_ne h with hl|hl
  · rw [abs_sub_comm]
    exact (aux hl).trans (le_abs_self _)
  · exact (aux hl).trans (le_abs_self _)

theorem continuous_narrow {Z : Field n → ℍ} (hZ : Continuous Z) (w : ℝ) (i : Fin 3) :
    MeasurableSet {V | narrow (Z V) w i} := by
  exact (measurableSet_le (Quaternion.continuous_re.comp hZ).abs.measurable
    measurable_const).inter (measurableSet_le measurable_const
    (Quaternion.continuous_re.comp ((continuous_const (y:=axis i)).mul hZ)).abs.measurable)

theorem narrow_mass (hn : 2 ≤ n) (hM : 0 < M) {t : ℝ} (ht : 1 ≤ t)
    (e : Edge n) (U : Field n) {Z : Field n → ℍ} (hZ : Continuous Z)
    (hz : ∀ V, ‖Z V‖ = 1) (hT : ∀ g V, Z (atLink e g * V) = quat g * Z V) (i : Fin 3) :
    (M : ℝ) * (∫ V, {v | narrow (Z v) (pitch M t) i}.indicator
      (fun x => boltzmannWeight (t^2) (splice {e} U x)) V ∂dg n) ≤
      2 * Real.exp 6 * (∫ V, boltzmannWeight (t^2) (splice {e} U V) ∂dg n) := by
  let s (k : Fin M) := (k.val : ℝ) * pitch M t
  have hs (k) : |s k| ≤ 1/8 := by
    have h : t * |s k| ≤ 1/8 := tick_size ht k
    exact (le_mul_of_one_le_left (abs_nonneg _) ht).trans h
  choose g hg using fun k => slope_exists i (hs k)
  have he {k l : Fin M} (h : k ≠ l) : pitch M t ≤ |s k - s l| := tick_sep (pitch_pos hM ht) h
  refine pack_both (continuous_narrow hZ _ _) (fun k => atLink e (g k))
    (fun k => atLink e (g k)⁻¹) ?_ ?_
    ((continuous_boltzmannWeight _).comp (continuous_splice_right {e} U))
    (fun _ => (boltzmannWeight_pos _ _).le) ?_
  · intro V k l hk hl
    simp only [Set.mem_ofPred_eq,atLink_inv,hT] at hk hl
    by_contra h
    exact slope_separated (hg k).inv (hg l).inv (by simpa using hs k) (by simpa using hs l)
      (pitch_pos hM ht) (by rw [show -s k - -s l = -(s k - s l) by ring,abs_neg]; exact he h) (hz V) hk hl
  · intro V k l hk hl
    simp only [Set.mem_ofPred_eq,atLink_inv,inv_inv,hT] at hk hl
    by_contra h
    exact slope_separated (hg k) (hg l) (hs k) (hs l) (pitch_pos hM ht) (he h) (hz V) hk hl
  · intro k V
    rw [splice_mul (atLink_supported e _),splice_mul (atLink_supported e _)]
    exact turn_both hn _ e ht (hg k) ((tick_size ht k).trans (by norm_num))

end TruthMines.Results.WilsonSlabOverlap
