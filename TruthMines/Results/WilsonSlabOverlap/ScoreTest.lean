module

public import TruthMines.Results.WilsonSlabOverlap.ScoreTail

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonSlabOverlap

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory

open scoped Quaternion RealInnerProductSpace

variable {n : ℕ} [NeZero n] {ι : Type} [Fintype ι]

/-- A bounded list of possible simultaneous translations on a fixed fibre. -/
theorem charge_fiber {S : Finset (Edge n)} {B : Set (Field n)} (hm : MeasurableSet B)
    {b r : ℝ} (hr : 0 ≤ r) (U : Field n)
    (f : ι → Field n) (hf : ∀ i, Supported (f i) S)
    (h : ∀ V, splice S U V ∈ B → ∃ i, boltzmannWeight b (splice S U V) ≤
      r * boltzmannWeight b (f i * splice S U V)) :
    ∫ V, markedWeight b B (splice S U V) ∂dg n ≤
      Fintype.card ι * r * ∫ V, boltzmannWeight b (splice S U V) ∂dg n := by
  let w (V : Field n) := boltzmannWeight b (splice S U V)
  let F (i : ι) (V : Field n) := r * w (f i * V)
  have h₀ (V : Field n) (i : ι) (_ : i ∈ Finset.univ) : 0 ≤ F i V :=
    mul_nonneg hr (boltzmannWeight_pos _ _).le
  have hw : Continuous w :=
    (continuous_boltzmannWeight b).comp (continuous_splice_right S U)
  have hi (i) (_ : i ∈ Finset.univ) : Integrable (F i) (dg n) :=
    compactInt (continuous_const.mul (hw.comp (continuous_const.mul continuous_id)))
  calc
    _ ≤ ∫ V, ∑ i, F i V ∂dg n := by
      refine integral_mono (marked_int b hm S U) (integrable_finsetSum _ hi) fun V => ?_
      by_cases hV : splice S U V ∈ B
      · obtain ⟨i,hi⟩ := h V hV
        refine le_trans ?_ (Finset.single_le_sum (h₀ V) (Finset.mem_univ i))
        simpa only [markedWeight,Set.indicator_of_mem hV,F,w,splice_mul (hf i)] using hi
      · simpa [markedWeight,hV] using Finset.sum_nonneg (h₀ V)
    _ = _ := by
      rw [integral_finsetSum _ hi]
      simp only [F,integral_const_mul,integral_mul_left_eq_self w,Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_assoc]
      rfl

/-- The frame and all test signals may be random, provided they remain fixed
when the links whose scores we use are changed. -/
def scoreEvent (e : ι → Edge n) (P : Field n → ι → G) (X : Field n → ι → ℍ)
    (t K : ℝ) : Set (Field n) := {W | Loud t K (X W) (scored e (P W) W)}

theorem score_measurable (e : ι → Edge n) {P : Field n → ι → G} {X : Field n → ι → ℍ}
    (hP : Continuous P) (hX : Continuous X) (t K : ℝ) :
    MeasurableSet (scoreEvent e P X t K) := by
  refine (loud_open t K (Y:=fun W => scored e (P W) W) hX ?_).measurableSet
  exact (PiLp.continuous_toLp 2 (fun _ : ι => ℍ)).comp
    (f:=fun W : Field n => fun i => rot (P W i) (score W (e i))) (continuous_pi fun i =>
    continuous_rot.comp (f:=fun W : Field n => (P W i,score W (e i)))
      (((continuous_apply i).comp hP).prodMk (continuous_score (e i))))

theorem score_bound {e : ι → Edge n} (he : Function.Injective e)
    (hs : Sparse (Finset.univ.image e)) {P : Field n → ι → G} {X : Field n → ι → ℍ}
    (hP : Continuous P) (hX : Continuous X)
    (h : ∀ U W, Off (Finset.univ.image e) U W → P U = P W ∧ X U = X W)
    {t K : ℝ} (ht : 1 ≤ t) (hK : 0 ≤ K) :
    Peels (t^2) (32 * Real.exp (6-K)) (Finset.univ.image e) (scoreEvent e P X t K) := by
  have hm := score_measurable e hP hX t K
  refine FiberBound.peels (fun U => ?_) hm
  obtain ⟨d,hd,f,hf,hh⟩ := score_certificate he hs (P U) (X U) ht hK
  refine le_trans (charge_fiber hm (Real.exp_pos (6-K)).le U f hf ?_) ?_
  · intro V hV
    obtain ⟨hp,hx⟩ := h _ _ (splice_off (Finset.univ.image e) U V)
    apply hh
    simpa only [scoreEvent, Set.mem_ofPred_eq, hp, hx] using hV
  · have hd' : (Fintype.card (Fin d × Bool) : ℝ) ≤ 32 := by
      simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      exact_mod_cast (show d * 2 ≤ 32 by omega)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd' (Real.exp_pos _).le)
      (integral_nonneg fun _ => (boltzmannWeight_pos _ _).le)

end TruthMines.Results.WilsonSlabOverlap
