module

public import TruthMines.Results.MahlerPeriods.SparseSeries
public import TruthMines.Results.MahlerPeriods.SparseHeight

/-!
# Approximation for arbitrary subsets of an orbit

Sampling along a single free ultrafilter fixes every finite window of
future digits. Thus the tail can be approximated to arbitrary exponential
precision by a polynomial in a single exponentially small parameter.
-/

public section
noncomputable section

open TruthMines.Core.NumberTheory.Transcendence.ExponentialApproximation

namespace TruthMines.MahlerPeriods.Gaps
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions
open TruthMines.Core.Combinatorics.Words (Sampling along)

open Core.NumberTheory.Transcendence Filter Finset

variable {q : ℕ} {a : ℂ} {I : Type} {x : I → ℕ → ℚ}

private theorem tail_estimate (hq : 1 < q) (ha : ‖a‖ < 1) (A : Set ℕ) (H : ℕ) :
    ‖(∑' n, A.indicator (fun k => a ^ (q ^ k)) n) -
      (∑ n ∈ range H, A.indicator (fun k => a ^ (q ^ k)) n)‖ ≤
      (1 - ‖a‖)⁻¹ * ‖a ^ (q ^ H)‖ := by
  have hh := (summable_powers hq ha).indicator A
  have ht := ((summable_nat_add_iff H).mpr hh).norm
  have hg := summable_geometric_of_lt_one (norm_nonneg _) ha
  have hm : StrictMono (fun k : ℕ => q ^ k) := fun _ _ h => Nat.pow_lt_pow_right hq h
  rw [← hh.sum_add_tsum_nat_add H, add_sub_cancel_left, norm_pow,
    ← tsum_geometric_of_lt_one (norm_nonneg _) ha, ← hg.tsum_mul_right]
  refine (norm_tsum_le_tsum_norm ht).trans (ht.tsum_le_tsum ?_ (hg.mul_right _))
  intro i
  apply (norm_indicator_le_norm_self _ _).trans
  rw [norm_pow, ← pow_add]
  exact pow_le_pow_of_le_one (norm_nonneg _) ha.le (hm.add_le_nat i H)

private theorem stable [Sampling] (A : Set ℕ) (s : ℕ → ℕ) :
    ∃ B : Set ℕ, ∀ j, ∀ᶠ n in along, s n + j ∈ A ↔ j ∈ B := by
  refine ⟨{j | ∀ᶠ n in along, s n + j ∈ A}, fun j => ?_⟩
  have he : (∀ᶠ n in along, s n + j ∈ A) ∨ ∀ᶠ n in along, s n + j ∉ A :=
    Ultrafilter.eventually_or.mp (Eventually.of_forall fun _ => em _)
  rcases he with h | h
  · exact h.mono (fun _ hn => iff_of_true hn h)
  · have hh : ¬ ∀ᶠ n in along, s n + j ∈ A := by
      intro hk
      obtain ⟨_, h₁, h₂⟩ := (h.and hk).exists
      exact h₁ h₂
    exact h.mono (fun _ hn => iff_of_false hn hh)

private theorem approximate [Sampling] {F : IntermediateField ℚ ℂ}
    (hq : 1 < q) (ha : ‖a‖ < 1) (A : Set ℕ) (s : ℕ → ℕ)
    (hu : (fun n => ∑ i ∈ range (s n), A.indicator (fun k => a ^ (q ^ k)) i) ∈ generators F x)
    (ht : (fun n => a ^ (q ^ s n)) ∈ parameters F x) :
    ShiftApprox F ∅ x 1 (∑' i, A.indicator (fun k => a ^ (q ^ k)) i) := by
  apply ShiftApprox.plain
  classical
  let t (n : ℕ) := a ^ (q ^ s n)
  let u (n : ℕ) := ∑ i ∈ range (s n), A.indicator (fun k => a ^ (q ^ k)) i
  obtain ⟨B, hB⟩ := stable A s
  intro w
  obtain ⟨J, hJ⟩ := exists_nat_gt w
  let v : ℕ → ℂ := ∑ j ∈ positions B J, t ^ (q ^ j)
  have hv : v ∈ level F x 0 := by
    refine Submodule.sum_mem _ (fun j _ => ?_)
    apply Submodule.mem_iSup_of_mem (q ^ j)
    rw [pow_zero, one_mul]
    exact Submodule.pow_mem_pow _ ht _
  have hu' : u ∈ level F x 1 := pow_le_level (by rw [pow_one]; exact hu)
  refine ⟨u + v, (level F x 1).add_mem hu' (level_mono (Nat.zero_le _) hv), ?_⟩
  have ht' : t ^ (q ^ J) ∈ growth (-w) := by
    apply growth.mono _ (growth.pow (show t ∈ growth (-1) from ht.2) (q ^ J))
    rw [mul_neg, mul_one, neg_le_neg_iff]
    exact hJ.le.trans (Nat.cast_le.mpr (Nat.lt_pow_self hq).le)
  obtain ⟨c, hc, h⟩ := ht'
  refine ⟨(1 - ‖a‖)⁻¹ * c, mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr ha.le)) hc, ?_⟩
  filter_upwards [h, (eventually_all_finset (range J)).mpr (fun j _ => hB j)] with n hn he
  have heq : (u + v) n =
      ∑ i ∈ range (s n + J), A.indicator (fun k => a ^ (q ^ k)) i := by
    rw [sum_range_add, Pi.add_apply]
    congr 1
    unfold v positions
    rw [Finset.sum_apply, sum_filter]
    simp only [Pi.pow_apply, t]
    apply sum_congr rfl
    intro j hj
    simp only [Set.indicator, he j hj, pow_add, pow_mul]
  rw [Pi.sub_apply, heq, mul_assoc]
  apply (tail_estimate hq ha A _).trans
  rw [pow_add, pow_mul]
  exact mul_le_mul_of_nonneg_left hn (inv_nonneg.mpr (sub_nonneg.mpr ha.le))

/-- Cutting a Mahler orbit by an arbitrary set of indices still gives
a representable sum, at every algebraic argument in the unit disk. -/
theorem subseries_finite [Sampling] (hq : 1 < q) {z : qbar} (hz : ‖(z : ℂ)‖ < 1)
    (A : Set ℕ) :
    FiniteRep (∑' i, A.indicator (fun k => (z : ℂ) ^ (q ^ k)) i) := by
  obtain ⟨s, L, hL, hs, hg⟩ := exists_stages hq hz
  let t (n : ℕ) := (z : ℂ) ^ (q ^ s n)
  let u (n : ℕ) := ∑ i ∈ range (s n), A.indicator (fun k => (z : ℂ) ^ (q ^ k)) i
  have ht : Generated t := by
    simpa only [IntermediateField.coe_pow] using (OrbitBound.orbit q z).generated hL hs
  have hu : Generated u := by
    have hu' := ((OrbitBound.orbit q z).partial_sums hq A).generated hL hs
    convert hu' using 1
    funext n
    unfold u
    refine Eq.trans ?_ (map_sum qbar.val _ _).symm
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ A <;> simp [hi]
  let v : Bool → ℕ → ℂ := fun i => if i then t else u
  have hv : ∀ i, Generated (v i) := by
    rintro (_ | _)
    · exact hu
    · exact ht
  obtain ⟨ι, _, y, F, hy, hf, hv'⟩ := Generated.together_finite hv
  exact ⟨F, hf, ι, inferInstance, y, hy, ∅, 1,
    approximate hq hz A s (hv' false) ⟨hv' true, hg⟩⟩

theorem subseries_representable [Sampling] (hq : 1 < q) {z : qbar} (hz : ‖(z : ℂ)‖ < 1)
    (A : Set ℕ) :
    Representable (∑' i, A.indicator (fun k => (z : ℂ) ^ (q ^ k)) i) :=
  (subseries_finite hq hz A).representable

end TruthMines.MahlerPeriods.Gaps
