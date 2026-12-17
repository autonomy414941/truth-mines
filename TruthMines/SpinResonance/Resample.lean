module

public import TruthMines.SpinResonance.Coordinates
public import TruthMines.SpinResonance.Magnon

@[expose] public noncomputable section

namespace TruthMines.SpinResonance
open Set MeasureTheory
open scoped ENNReal

variable {N : ℕ}

theorem fields_law (W : ℝ) (N : ℕ) :
    MeasurePreserving (fields N) (iid W) (lineLaw W (N+2)) := by
  have hi : Function.Injective (fun i : Sites N => (i.val : ℤ)) :=
    fun i j he => Fin.ext (Int.ofNat_injective he)
  refine ⟨Measurable.of_eval (fun _ => measurable_pi_apply _), ?_⟩
  unfold fields iid
  rw [Measure.map_infinitePi_infinitePi_of_inj hi, Measure.infinitePi_eq_pi]

def refresh (i : Sites N) (p : (Sites N → ℝ) × ℝ) :=
  Function.update p.1 i p.2

theorem refresh_law (W : ℝ) (i : Sites N) :
    MeasurePreserving (refresh i) ((lineLaw W (N+2)).prod (siteLaw W)) (lineLaw W (N+2)) := by
  have hm : Measurable (refresh i) := by
    apply Measurable.of_eval
    intro j
    by_cases h : j = i
    · subst j
      simpa [refresh] using (measurable_snd :
        Measurable (fun p : (Sites N → ℝ) × ℝ => p.2))
    · simpa [refresh,h,Function.comp_def] using ((measurable_pi_apply j).comp
        (measurable_fst : Measurable (fun p : (Sites N → ℝ) × ℝ => p.1)))
  refine ⟨hm, Eq.symm (Measure.pi_eq (fun s hs => ?_))⟩
  let t := fun j => if j = i then (univ : Set ℝ) else s j
  have he : refresh i ⁻¹' univ.pi s = univ.pi t ×ˢ s i := by
    ext ⟨w,r⟩
    simp only [mem_preimage, refresh, mem_univ_pi, mem_prod]
    constructor
    · intro h
      refine ⟨?_, by simpa using h i⟩
      intro j
      by_cases hj : j = i
      · simp [t,hj]
      · simpa [t,hj] using h j
    · rintro ⟨hw,hr⟩ j
      by_cases hj : j = i
      · simpa [hj] using hr
      · simpa [t,hj] using hw j
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), he, Measure.prod_prod,
    lineLaw, Measure.pi_pi]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  simp only [show t i = univ by simp [t], measure_univ, mul_one]
  rw [← Finset.prod_erase_mul _ (fun j => siteLaw W (s j)) (Finset.mem_univ i)]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by simp [t, (Finset.mem_erase.mp hj).1]

/-- A measurable exceptional set with countable sections at a single site
is null even when all other fields are held fixed in the section test. -/
theorem resample_null {W : ℝ} (hW : 0 < W) (i : Sites N)
    {A : Set (Sites N → ℝ)} (hA : MeasurableSet A)
    (hf : ∀ w, {t | Function.update w i t ∈ A}.Countable) :
    lineLaw W (N+2) A = 0 := by
  have hm := refresh_law W i
  rw [← hm.measure_preimage hA.nullMeasurableSet, Measure.prod_apply (hA.preimage hm.measurable)]
  have he (w : Sites N → ℝ) : siteLaw W (Prod.mk w ⁻¹' (refresh i ⁻¹' A)) = 0 := by
    simp only [siteLaw, hW, ↓reduceIte]
    rw [ProbabilityTheory.cond_apply measurableSet_Icc]
    exact mul_eq_zero_of_right _ (measure_mono_null inter_subset_right ((hf w).measure_zero volume))
  simp only [he, lintegral_zero]

end TruthMines.SpinResonance
