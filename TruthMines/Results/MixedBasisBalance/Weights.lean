module

public import TruthMines.Results.MixedBasisBalance.Fourier

/-!
# Weights of zero sums with prescribed witnesses

Removing any prescribed part of a relation injects the completions into the
subsets representing the sum of that part. We use witnesses of sizes 1, 2 and
3 and account for multiplicities of coordinates in the size-1 estimate.
-/

@[expose] public section

noncomputable section
namespace TruthMines.Results.MixedBasisBalance
open Finset
open scoped BigOperators Classical

variable {I V : Type} [Fintype I] [AddCommGroup V] [Module F V] {k : ℕ}

def charge (v : I → V) (u : ℝ) (a : Finset I) : ℝ :=
  u ^ a.card * mass v u (∑ i ∈ a, v i)

omit [Module F V] in
theorem charge_nn (v : I → V) {u : ℝ} (hu : 0 ≤ u) (a : Finset I) :
    0 ≤ charge v u a := mul_nonneg (by positivity) (mass_nn _ hu _)

theorem forced_le (v : I → V) {u : ℝ} (hu : 0 ≤ u) (a : Finset I) :
    ∑ s ∈ reps v 0, (if a ⊆ s then u ^ s.card else 0) ≤ charge v u a := by
  let R := (reps v 0).filter fun s => a ⊆ s
  have ha (s : Finset I) (hs : s ∈ R) : a ⊆ s := (mem_filter.mp hs).2
  have hinj : Set.InjOn (fun s => s \ a) (R : Set (Finset I)) := by
    intro s hs t ht he
    simpa only [sdiff_union_of_subset (ha _ hs), sdiff_union_of_subset (ha _ ht)] using
      congrArg (fun r : Finset I => r ∪ a) he
  have him : (R.image (fun s => s \ a)) ⊆ reps v (∑ i ∈ a, v i) := by
    intro t ht
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
    have hz := mem_reps.mp (mem_filter.mp hs).1
    rw [mem_reps]
    apply add_right_cancel (b := ∑ i ∈ a, v i)
    rw [sum_sdiff (ha _ hs), hz, twice_eq_zero]
  rw [← sum_filter]
  calc
    _ = u ^ a.card * ∑ t ∈ R.image (fun s => s \ a), u ^ t.card := by
      rw [sum_image hinj, mul_sum]
      apply sum_congr rfl
      intro s hs
      rw [← pow_add, add_comm, card_sdiff_add_card_eq_card (ha _ hs)]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg him (fun _ _ _ => by positivity)) (by positivity)

/-- Use a collection of certificates for the short relations and a generating
function at twice the argument for the long ones. -/
theorem witness_bound (v : I → V) {u : ℝ} (hu : 0 ≤ u) (r : ℕ)
    (A T : Finset (Finset I)) (ha : A ⊆ reps v 0)
    (hc : ∀ s ∈ A, s.card ≤ r → ∃ t ∈ T, t ⊆ s) :
    ∑ s ∈ A, u ^ s.card ≤ (1/2:ℝ)^r * mass v (2*u) 0 + ∑ t ∈ T, charge v u t := by
  let f (s : Finset I) := (1/2:ℝ)^r * (2*u)^s.card
  let h (s t : Finset I) := if t ⊆ s then u ^ s.card else 0
  have hn (s t : Finset I) : 0 ≤ h s t := by unfold h; split <;> positivity
  calc
    _ ≤ ∑ s ∈ A, (f s + ∑ t ∈ T, h s t) := by
      apply sum_le_sum
      intro s hs
      by_cases hr : s.card ≤ r
      · obtain ⟨t,ht,hts⟩ := hc s hs hr
        have hle := single_le_sum (f := h s) (fun i _ => hn s i) ht
        rw [show h s t = u ^ s.card by simp [h,hts]] at hle
        exact le_add_of_nonneg_of_le (by unfold f; positivity) hle
      · apply le_add_of_le_of_nonneg _ (sum_nonneg fun i _ => hn s i)
        calc
          _ = (1/2:ℝ)^s.card * (2*u)^s.card := by rw [← mul_pow]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_of_not_ge hr)) (by positivity)
    _ ≤ ∑ s ∈ reps v 0, (f s + ∑ t ∈ T, h s t) := by
      apply sum_le_sum_of_subset_of_nonneg ha
      intro s _ _
      exact add_nonneg (by unfold f; positivity) (sum_nonneg fun i _ => hn s i)
    _ ≤ _ := by
      rw [sum_add_distrib, sum_comm (s := reps v 0) (t := T)]
      apply add_le_add
      · unfold mass
        rw [mul_sum]
      · exact sum_le_sum fun t _ => forced_le v hu t

variable [Fintype V] {v : I → V} {u C : ℝ}

omit [Module F V] in
theorem mass_le (hC : ∑ z, (mass v u z)^2 ≤ C) (z : V) :
    mass v u z ≤ C + 1 := by
  have h := (single_le_sum (s := univ) (f := fun z => (mass v u z)^2)
    (fun _ _ => sq_nonneg _) (mem_univ z)).trans hC
  nlinarith [sq_nonneg (mass v u z - 1)]

theorem indexed_mass_sq (hv : Thin k v) (E : Finset I)
    (hC : ∑ z, (mass v u z)^2 ≤ C) :
    ∑ i ∈ E, (mass v u (v i))^2 ≤ k * C := by
  rw [← sum_fiberwise E v]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hC (Nat.cast_nonneg _))
  rw [mul_sum]
  apply sum_le_sum
  intro z _
  have ht := (card_le_card (filter_subset_filter (fun i => v i = z) (subset_univ E))).trans
    (hv.fiber z)
  calc
    _ = ∑ _i ∈ E with v _i = z, (mass v u z)^2 := by
      exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (sq_nonneg _)

theorem singleton_charge (hv : Thin k v) (E : Finset I)
    (hC : ∑ z, (mass v u z)^2 ≤ C) :
    ∑ a ∈ E.image (fun i => ({i} : Finset I)), charge v u a ≤
      Real.sqrt ((E.card : ℝ) * u^2 * (k * C)) := by
  rw [sum_image (by intro i _ j _ h; simpa using h)]
  simp only [charge, card_singleton, pow_one, sum_singleton]
  apply Real.le_sqrt_of_sq_le
  have h := sum_mul_sq_le_sq_mul_sq E (fun _ => u) (fun i => mass v u (v i))
  refine h.trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left (indexed_mass_sq hv E hC) (by positivity)

omit [Module F V] in
theorem heavy_bound (hC : ∑ z, (mass v u z)^2 ≤ C) {τ : ℝ} (hτ : 0 < τ) :
    ((univ.filter fun z => τ ≤ mass v u z).card : ℝ) ≤ C / τ^2 := by
  rw [le_div_iff₀ (by positivity), ← nsmul_eq_mul, ← sum_const]
  refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg (filter_subset (fun z => τ ≤ mass v u z) univ)
    (fun _ _ _ => sq_nonneg _)).trans hC)
  apply sum_le_sum
  intro z hz
  exact pow_le_pow_left₀ hτ.le (mem_filter.mp hz).2 _

end TruthMines.Results.MixedBasisBalance
