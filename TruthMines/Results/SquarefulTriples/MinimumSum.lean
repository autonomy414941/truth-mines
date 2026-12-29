module

public import TruthMines.Results.SquarefulTriples.SmallPointCount

/-!
# Summing inverse radii

If at most L r² labels have minimum radius below r, then an error bounded
per label by K divided by its minimum radius costs at most 4 L K R on
a family of at most L R² labels.
-/

open Filter Finset Real

@[expose] public noncomputable section

namespace SquarefulTriples

theorem minimum_sum {S : Finset Form} {R K L : ℝ} {E : Form → ℝ}
    (hR : 1 ≤ R) (hK : 0 < K) (hL : 0 < L)
    (ht : (#S : ℝ) ≤ L*R^2)
    (hc : ∀ r : ℝ, 1 ≤ r → r ≤ R → ∀ T ⊆ S,
      (∀ f ∈ T, ¬ f.Minimum r) → (#T : ℝ) ≤ L*r^2)
    (he : ∀ f ∈ S, ∀ r : ℝ, 0 < r → f.Minimum r → E f ≤ K/r) :
    ∑ f ∈ S, E f ≤ 4*L*K*R := by
  classical
  have hh (r : ℝ) (hr : 1 ≤ r) {T : Finset Form} (hs : T ⊆ S)
      (ht : (#T : ℝ) ≤ L*r^2)
      (hm : ∀ f ∈ T, f.Minimum (r/2)) :
      ∑ f ∈ T, E f ≤ 2*L*K*r := by
    have hr' := zero_lt_one.trans_le hr
    have hu := sum_le_card_nsmul T E (K/(r/2))
      (fun f hf => he f (hs hf) _ (by positivity) (hm f hf))
    rw [nsmul_eq_mul] at hu
    refine hu.trans ((mul_le_mul_of_nonneg_right ht (by positivity)).trans_eq ?_)
    field_simp
  have low (r : ℝ) (hr : 1 ≤ r) (hr1 : r ≤ 2) {T : Finset Form} (hs : T ⊆ S)
      (ht : (#T : ℝ) ≤ L*r^2) : ∑ f ∈ T, E f ≤ 4*L*K*r := by
    have hm (f : Form) (_ : f ∈ T) : f.Minimum (r/2) := by
      intro v hv hz
      apply le_trans _ (f.minimum_one v hv hz)
      gcongr
      linarith
    exact (hh r hr hs ht hm).trans (by have := zero_lt_one.trans_le hr; gcongr; norm_num)
  have aux (n : ℕ) (r : ℝ) (hr : 1 ≤ r) (hr' : r ≤ R) (hn : r ≤ 2^n)
      (T : Finset Form) (hs : T ⊆ S) (ht : (#T : ℝ) ≤ L*r^2) :
      ∑ f ∈ T, E f ≤ 4*L*K*r := by
    induction n generalizing r T with
    | zero =>
      exact low r hr (by norm_num at hn; linarith) hs ht
    | succ n ih =>
      by_cases hr1 : r ≤ 2
      · exact low r hr hr1 hs ht
      have hr2 : 1 ≤ r/2 := by linarith
      have hr3 : r/2 ≤ R := by linarith
      have hn' : r/2 ≤ 2^n := by rw [pow_succ] at hn; linarith
      let P (f : Form) := f.Minimum (r/2)
      let A := T.filter P
      let B := T.filter (fun f => ¬ P f)
      have ha : (#A : ℝ) ≤ L*r^2 :=
        (Nat.cast_le.mpr (card_filter_le T P)).trans ht
      have hb : B ⊆ S := Subset.trans (filter_subset _ _) hs
      have h₁ := hh r hr (Subset.trans (filter_subset _ _) hs) ha
        (fun _ hf => (mem_filter.mp hf).2)
      have h₂ := ih _ hr2 hr3 hn' B hb
        (hc _ hr2 hr3 B hb (fun _ hf => (mem_filter.mp hf).2))
      rw [← sum_filter_add_sum_filter_not T P]
      exact (add_le_add h₁ h₂).trans_eq (by ring)
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt R (by norm_num : (1:ℝ) < 2)
  exact aux n R hR le_rfl hn.le S (Subset.refl _) ht

end SquarefulTriples
