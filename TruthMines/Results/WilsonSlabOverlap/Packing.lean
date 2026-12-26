module

public import TruthMines.Results.WilsonSlabOverlap.Splice
public import TruthMines.Results.WilsonSlabOverlap.BandTurns

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonSlabOverlap

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory

open Set Filter
variable {n : ℕ} [NeZero n] {M : ℕ}

omit [NeZero n] in
private theorem pack_point {E : Set (Field n)} {g : Fin M → Field n}
    (hs : ∀ V i j, g i * V ∈ E → g j * V ∈ E → i = j)
    {w : Field n → ℝ} (h₀ : ∀ V, 0 ≤ w V) (V : Field n) :
    ∑ i, ((fun x => g i * x) ⁻¹' E).indicator w V ≤ w V := by
  by_cases hv : ∃ i, g i * V ∈ E
  · obtain ⟨i,hi⟩ := hv
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hji => ?_)]
    · exact (indicator_of_mem (show V ∈ (fun x => g i * x) ⁻¹' E from hi) w).le
    · exact indicator_of_notMem (show V ∉ (fun x => g j * x) ⁻¹' E from
        fun h => hji (hs V j i h hi)) w
  · push Not at hv
    simpa [Set.indicator,hv] using h₀ V

theorem pack_integral {E : Set (Field n)} (he : MeasurableSet E) (g : Fin M → Field n)
    (hs : ∀ V i j, (g i)⁻¹ * V ∈ E → (g j)⁻¹ * V ∈ E → i = j)
    {w : Field n → ℝ} (hw : Continuous w) (h₀ : ∀ V, 0 ≤ w V) :
    ∑ i, (∫ V, E.indicator (fun x => w (g i * x)) V ∂dg n) ≤ ∫ V, w V ∂dg n := by
  let F (i : Fin M) := ((fun x => (g i)⁻¹ * x) ⁻¹' E).indicator w
  have hi (i) (_ : i ∈ Finset.univ) : Integrable (F i) (dg n) :=
    (compactInt (μ:=dg n) hw).indicator ((measurable_const.mul measurable_id) he)
  have h (i : Fin M) : (∫ V, E.indicator (fun x => w (g i * x)) V ∂dg n) =
      ∫ V, F i V ∂dg n := by
    rw [← integral_mul_left_eq_self (F i) (g i)]
    refine integral_congr_ae (Eventually.of_forall fun V => ?_)
    by_cases hv : V ∈ E <;> simp [F, Set.indicator,hv]
  simp_rw [h]
  rw [← integral_finsetSum _ hi]
  exact integral_mono (integrable_finsetSum _ hi) (compactInt hw)
    (pack_point (g:=fun j => (g j)⁻¹) hs h₀)

theorem pack_both {E : Set (Field n)} (he : MeasurableSet E)
    (g f : Fin M → Field n)
    (hs : ∀ V i j, (g i)⁻¹ * V ∈ E → (g j)⁻¹ * V ∈ E → i = j)
    (ht : ∀ V i j, (f i)⁻¹ * V ∈ E → (f j)⁻¹ * V ∈ E → i = j)
    {w : Field n → ℝ} (hw : Continuous w) (h₀ : ∀ V, 0 ≤ w V)
    (h : ∀ i V, w V ≤ Real.exp 6 * (w (g i * V) + w (f i * V))) :
    (M : ℝ) * (∫ V, E.indicator w V ∂dg n) ≤
      2 * Real.exp 6 * (∫ V, w V ∂dg n) := by
  let A (g : Field n) := ∫ V, E.indicator (fun x => w (g * x)) V ∂dg n
  have hi (g : Field n) :
      Integrable (E.indicator (fun x => w (g*x))) (dg n) := by
    refine Integrable.indicator (compactInt ?_) he
    exact hw.comp (continuous_const.mul continuous_id)
  have ha (i : Fin M) : (∫ V, E.indicator w V ∂dg n) ≤ Real.exp 6 * (A (g i) + A (f i)) := by
    unfold A
    rw [← integral_add (hi _) (hi _),← integral_const_mul]
    refine integral_mono ((compactInt hw).indicator he) (((hi _).add (hi _)).const_mul _)
      fun V => ?_
    by_cases hv : V ∈ E
    · simpa only [Set.indicator_of_mem hv] using h i V
    · simp [hv]
  have hh := Finset.sum_le_sum (s:=Finset.univ) fun i _ => ha i
  rw [Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum,
    Finset.sum_add_distrib] at hh
  refine hh.trans ((mul_le_mul_of_nonneg_left (add_le_add (pack_integral he g hs hw h₀)
    (pack_integral he f ht hw h₀)) (Real.exp_pos 6).le).trans_eq ?_)
  ring

end TruthMines.Results.WilsonSlabOverlap
