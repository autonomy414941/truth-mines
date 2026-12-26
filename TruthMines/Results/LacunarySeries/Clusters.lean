module

public import TruthMines.Results.LacunarySeries.Expansion
public import TruthMines.Results.LacunarySeries.Magnitude

/-!
# Reading a sum of coefficients at a collision

An exact zero cluster near the target ray can be divided by the common
magnitude at the target. All slightly larger sums of labels disappear
under reduction. A left gap excludes smaller sums.
-/

@[expose] public section
noncomputable section

namespace TruthMines.LacunarySeries

open TruthMines.Core.NumberTheory
open Arith Transcendence.CurvePeriods
open Filter Real
open scoped Classical Topology

variable {K : Type} [Field K] [NumberField K] {S : Marks K} {d : Type} [Fintype d]

open MvPolynomial

variable {s : Scale} {f : Frame S s} {b x : ℝ} {D : ℕ} {B : Multiset ℝ}

theorem Frame.common_magnitude (he : f.factor = magnitude s b) (B : Multiset ℝ) :
    f.common B = magnitude s b B.sum := by
  induction B using Multiset.induction_on with
  | empty => funext n; simp [Frame.common]
  | cons a B ih =>
    rw [Multiset.sum_cons, magnitude_add, ← ih]
    funext n
    simp [common, he]

namespace Piece

private theorem scale_cluster (hb : b < 0) (he : f.factor = magnitude s b)
    {z : d → Piece f} {A : Finset d}
    (hi : ∀ i, (z i).t.w = x • f.V → i ∈ A)
    (hl : ∀ i ∈ A, x ≤ (z i).labels.sum)
    (hz : ∀ᶠ n in s.along, ∑ i ∈ A, (z i).value n = 0) :
    ∑ i, (if (z i).labels.sum = x then s.red (z i).a else 0) = 0 := by
  let r (i : d) := max ((z i).labels.sum - x) 0
  let u (i : d) := magnitude s b (r i) * (z i).a
  have hs (i : d) : Slow s (u i) := by
    rcases (le_max_right ((z i).labels.sum - x) 0).eq_or_lt with h | h
    · simpa only [u, show r i = 0 from h.symm, magnitude_zero, one_mul] using (z i).slow
    · exact ((magnitude_fast s hb h).mul (z i).slow).slow
  have hv (i : d) (hi : i ∈ A) : r i + x = (z i).labels.sum := by
    rw [show r i = (z i).labels.sum - x from max_eq_left (sub_nonneg.mpr (hl i hi))]
    exact sub_add_cancel _ _
  have ha : (∑ i ∈ A, u i) =ᶠ[s.along] 0 := by
    filter_upwards [hz] with n hn
    rw [Finset.sum_apply, Pi.zero_apply]
    apply (mul_eq_zero.mp (show (∑ i ∈ A, u i n) * magnitude s b x n = 0 by
      rw [Finset.sum_mul, ← hn]
      refine Finset.sum_congr rfl fun i h => ?_
      rw [value, (z i).eq, Frame.common_magnitude he, ← hv i h, magnitude_add]
      simp only [u, Pi.mul_apply]
      ring)).resolve_right (magnitude_ne _ _ _ _)
  have he' := Scale.red_fast (fast_of_eventually_zero ha)
  rw [Scale.red_sum A hs] at he'
  rw [← Finset.sum_subset (Finset.subset_univ A)]
  · refine (Finset.sum_congr rfl ?_).trans he'
    intro i h
    split
    · rename_i h'
      simp only [u, r, h', sub_self, max_self, magnitude_zero, one_mul]
    · rename_i h'
      have hp : 0 < r i := by linarith [hv i h, lt_of_le_of_ne (hl i h) (Ne.symm h')]
      exact (Scale.red_fast ((magnitude_fast s hb hp).mul (z i).slow)).symm
  · intro i _ h
    split
    · rename_i h'
      exact by_contra fun hn => h (hi _ (by rw [(z i).visible hn, h']))
    · rfl

theorem sole_coefficient (hb : b < 0) (he : f.factor = magnitude s b)
    {z : d → Piece f} {A : Finset d}
    (hc : ∀ i, (z i).labels.card ≤ D)
    (hi : ∀ i, (z i).t.w = B.sum • f.V → i ∈ A)
    (hl : ∀ i ∈ A, B.sum ≤ (z i).labels.sum)
    (hz : ∀ᶠ n in s.along, ∑ i ∈ A, (z i).value n = 0)
    (hk : ∀ T : Multiset ℝ, (∀ r ∈ T, r ∈ f.E) → T.card ≤ D →
      T.sum = B.sum → T ≠ B → (∑ i, (z i).symbol).coeff T.toFinsupp = 0) :
    (∑ i, (z i).symbol).coeff B.toFinsupp = 0 := by
  let I := Finset.univ.image (fun i => (z i).labels)
  have ha := scale_cluster hb he hi hl hz
  have hf (T : Multiset ℝ) :
      (∑ i ∈ Finset.univ with (z i).labels = T,
        if (z i).labels.sum = B.sum then s.red (z i).a else 0) =
      if T.sum = B.sum then (∑ i, (z i).symbol).coeff T.toFinsupp else 0 := by
    rw [Finset.sum_filter, coeff_sum]
    simp_rw [coeff_symbol]
    split
    · rename_i h
      exact Finset.sum_congr rfl fun i _ => by by_cases hi : (z i).labels = T <;> simp [hi,h]
    · rename_i h
      exact Finset.sum_eq_zero fun i _ => by by_cases hi : (z i).labels = T <;> simp [hi,h]
  have hm : ∀ i ∈ (Finset.univ : Finset d), (z i).labels ∈ insert B I :=
    fun i hi => Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi)
  rw [← Finset.sum_fiberwise_of_maps_to hm] at ha
  simp_rw [hf] at ha
  rw [Finset.sum_eq_single_of_mem B (Finset.mem_insert_self _ _), ite_eq_left rfl] at ha
  · exact ha
  · intro T ht hn
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ((Finset.mem_insert.mp ht).resolve_left hn)
    split
    · rename_i heq
      exact hk _ (z i).mem (hc i) heq hn
    · rfl

end Piece

end TruthMines.LacunarySeries
