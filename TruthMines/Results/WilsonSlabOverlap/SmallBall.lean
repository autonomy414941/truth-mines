module

public import TruthMines.Results.WilsonSlabOverlap.BandMass
public import TruthMines.Results.WilsonSlabOverlap.Peel

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonSlabOverlap

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory

open scoped Quaternion

variable {n M : ℕ} [NeZero n]

/-- One-coordinate anti-concentration for any strip whose direction can depend
arbitrarily on all other links. The enclosing strip need not be measurable in U. -/
theorem strip_peels (hn : 2 ≤ n) (hM : 0 < M) {t : ℝ} (ht : 1 ≤ t) (e : Edge n)
    {B : Set (Field n)} (hm : MeasurableSet B)
    (h : ∀ U, ∃ z : ℍ, ‖z‖ = 1 ∧ ∀ W, Off {e} W U → W ∈ B →
      |(quat (W e) * z).re| ≤ level M / t) :
    Peels (t^2) (6 * Real.exp 6 / M) {e} B := by
  refine FiberBound.peels (fun U => ?_) hm
  obtain ⟨z,hz,h⟩ := h U
  let Z (V : Field n) := quat (splice {e} U V e) * z
  have hZ : Continuous Z := (continuous_quat.comp
    ((continuous_apply e).comp (continuous_splice_right {e} U))).mul continuous_const
  have h₁ (V) : ‖Z V‖ = 1 := by simp [Z,norm_mul,hz]
  have hT (g : G) (V) : Z (atLink e g * V) = quat g * Z V := by
    simp [Z,splice_mul (atLink_supported e g),mul_assoc]
  let S (i : Fin 3) := {v | narrow (Z v) (pitch M t) i}
  let w (V) := boltzmannWeight (t^2) (splice {e} U V)
  have h₀ (V) : 0 ≤ w V := (boltzmannWeight_pos _ _).le
  have hi (i) (_ : i ∈ Finset.univ) : Integrable ((S i).indicator w) (dg n) := by
    have hw : Continuous w :=
      (continuous_boltzmannWeight _).comp (continuous_splice_right {e} U)
    exact (compactInt hw).indicator (continuous_narrow hZ _ _)
  have hle : (∫ V, markedWeight (t^2) B (splice {e} U V) ∂dg n) ≤
      ∑ i, ∫ V, (S i).indicator w V ∂dg n := by
    rw [← integral_finsetSum _ hi]
    refine integral_mono (marked_int _ hm _ U) (integrable_finsetSum _ hi) fun V => ?_
    have hn' (i) (_ : i ∈ Finset.univ) : 0 ≤ (S i).indicator w V :=
      Set.indicator_nonneg (fun a _ => h₀ a) _
    by_cases hV : splice {e} U V ∈ B
    · have ht0 : 0 < t := by linarith
      have he : level M / t = pitch M t / 32 := by
        have : (0 : ℝ) < M := Nat.cast_pos.mpr hM
        unfold level pitch
        field_simp
        norm_num
      obtain ⟨i,hi'⟩ := band_axes (h₁ V) (pitch_le hM ht)
        ((h _ (splice_off _ U V) hV).trans_eq he)
      refine le_trans ?_ (Finset.single_le_sum hn' (Finset.mem_univ i))
      rw [Set.indicator_of_mem (show V ∈ S i from hi'),markedWeight,Set.indicator_of_mem hV]
    · rw [markedWeight,Set.indicator_of_notMem hV]
      exact Finset.sum_nonneg hn'
  have hm' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  refine hle.trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hm',mul_comm,Finset.mul_sum]
  refine (Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    narrow_mass hn hM ht e U hZ h₁ hT i).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

end TruthMines.Results.WilsonSlabOverlap
