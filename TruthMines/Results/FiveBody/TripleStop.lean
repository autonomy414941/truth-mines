module

public import TruthMines.Results.FiveBody.Displacement
public import TruthMines.Results.FiveBody.Stopping

/-!
# A triple stop implies a full time interval in an enlarged window
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

variable {ι : Type*} [Fintype ι] {m : ι → ℝ} {hm : ∀ i, 0 < m i}
    {q u : ℝ → Config ι} {T A v d B : ℝ}

variable {U δ : ℝ} {i j k : ι}

lemma distance_shift {x y : Config ι} (h : ‖x-y‖ ≤ 3*d) (i j : ι) :
    ‖y j-y i‖ ≤ ‖x j-x i‖ + 6*d := by
  have hi : ‖x i-y i‖ ≤ 3*d := (norm_le_pi_norm (x-y) i).trans h
  have hj : ‖x j-y j‖ ≤ 3*d := (norm_le_pi_norm (x-y) j).trans h
  rw [norm_sub_rev] at hj
  linarith only [hi,hj,norm_sub_le_norm_sub_add_norm_sub (y j) (x j) (y i),
    norm_sub_le_norm_sub_add_norm_sub (x j) (x i) (y i)]

lemma diameter_shift {x y : Config ι} (h : ‖x-y‖ ≤ 3*d) (i j k : ι) :
    diameter y i j k ≤ diameter x i j k + 6*d := by
  unfold diameter
  rw [← max_add_add_right,← max_add_add_right]
  exact max_le_max (max_le_max (distance_shift h i j) (distance_shift h i k))
    (distance_shift h j k)

theorem Regular.triple_stop (h : Regular m q u (Icc 0 T)) (hT : 0 ≤ T)
    (hc : SpeedCap m B U) (hg : ∀ t ∈ Icc 0 T, Guard hm d B (q t) (u t))
    (_hδ : 0 < δ) (hu : δ*U ≤ d)
    (h₀ : A + 6*d < diameter (q 0) i j k)
    (he : diameter (q T) i j k ≤ A) :
    δ ≤ T ∧ ∀ t ∈ Icc (T-δ) T, diameter (q t) i j k ≤ A + 6*d := by
  have hshort (t) (ht : t ∈ Icc 0 T) (hs : T-t ≤ δ) : diameter (q t) i j k ≤ A+6*d := by
    have hsub : Icc t T ⊆ Icc 0 T := Icc_subset_Icc_left ht.1
    have hh := (h.mono hsub).short_motion ht.2 hc (fun _ hz => hg _ (hsub hz))
      ((mul_le_mul_of_nonneg_right hs hc.1).trans hu)
    exact (diameter_shift hh i j k).trans (by gcongr)
  have ht : δ ≤ T := le_of_not_gt fun h' => h₀.not_ge
    (hshort 0 (left_mem_Icc.mpr hT) (by linarith))
  exact ⟨ht,fun t h' => hshort t ⟨(sub_nonneg.mpr ht).trans h'.1,h'.2⟩
    (by linarith [h'.1])⟩

end TruthMines.FiveBody
