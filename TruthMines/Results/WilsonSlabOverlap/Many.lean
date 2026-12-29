module

public import TruthMines.Results.WilsonSlabOverlap.Peel

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonSlabOverlap

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory

open Set

variable {Ω ι : Type} [Fintype ι]

def vote (A : Set Ω) (x : Ω) : ℝ := A.indicator 1 x

@[simp] theorem vote_of_mem {A : Set Ω} {x : Ω} (h : x ∈ A) : vote A x = 1 :=
  indicator_of_mem h _

@[simp] theorem vote_of_notMem {A : Set Ω} {x : Ω} (h : x ∉ A) : vote A x = 0 :=
  indicator_of_notMem h _

theorem vote_nonneg (A : Set Ω) (x : Ω) : 0 ≤ vote A x :=
  indicator_nonneg (fun _ _ => le_of_lt zero_lt_one) _

def frequent (B : ι → Set Ω) : Set Ω :=
  {x | (Fintype.card ι : ℝ) / 2 ≤ ∑ i, vote (B i) x}

theorem frequent_meas [MeasurableSpace Ω] {B : ι → Set Ω} (hB : ∀ i, MeasurableSet (B i)) :
    MeasurableSet (frequent B) :=
  measurableSet_le measurable_const
    (Finset.measurable_fun_sum _ fun i _ => measurable_one.indicator (hB i))

theorem count_majority [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    [Nonempty ι] {A : Set Ω} (hA : MeasurableSet A)
    {B : ι → Set Ω} (hB : ∀ i, MeasurableSet (B i)) {r : ℝ}
    (hr : ∀ i, μ.real (A ∩ B i) ≤ r * μ.real A) :
    μ.real (A ∩ frequent B) ≤ 2*r * μ.real A := by
  let d := (Fintype.card ι : ℝ) / 2
  have hd : 0 < d := by unfold d; positivity
  have hv (x : Ω) : d * vote (A ∩ frequent B) x ≤ ∑ i, vote (A ∩ B i) x := by
    by_cases hx : x ∈ A ∩ frequent B
    · rw [vote_of_mem hx,mul_one]
      refine (show d ≤ ∑ i, vote (B i) x from hx.2).trans_eq (Finset.sum_congr rfl ?_)
      intro i _
      by_cases h : x ∈ B i <;> simp [vote,h,hx.1]
    · rw [vote_of_notMem hx, mul_zero]
      exact Finset.sum_nonneg fun i _ => vote_nonneg _ _
  have hi {E : Set Ω} (he : MeasurableSet E) : Integrable (vote E) μ :=
    (integrable_const 1).indicator he
  have hsum (i) (_ : i ∈ Finset.univ) : Integrable (vote (A ∩ B i)) μ :=
    hi (hA.inter (hB _))
  have h := integral_mono ((hi (hA.inter (frequent_meas hB))).const_mul d)
    (integrable_finsetSum _ hsum) hv
  rw [integral_const_mul, integral_finsetSum _ hsum] at h
  have h' {E : Set Ω} (he : MeasurableSet E) : ∫ x, vote E x ∂μ = μ.real E :=
    integral_indicator_one he
  rw [h' (hA.inter (frequent_meas hB))] at h
  apply le_of_mul_le_mul_left _ hd
  refine h.trans ((Finset.sum_le_sum fun i _ => (h' (hA.inter (hB i))).le.trans (hr i)).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  unfold d
  ring

variable {n : ℕ} [NeZero n]

theorem frequent_peels [Nonempty ι] {S : Finset (Edge n)} {b r : ℝ}
    {B : ι → Set (Field n)} (hm : ∀ i, MeasurableSet (B i))
    (hB : ∀ i, Peels b r S (B i)) :
    Peels b (2*r) S (frequent B) :=
  fun A hA hb => count_majority _ hA hm fun i => hB i A hA hb

theorem Peels.enlarge {S T : Finset (Edge n)} {b r : ℝ} {B : Set (Field n)}
    (h : Peels b r S B) (hs : S ⊆ T) : Peels b r T B :=
  fun A hA hb => h A hA fun U V hu => hb U V fun e he => hu e (fun hmem => he (hs hmem))

end TruthMines.Results.WilsonSlabOverlap
