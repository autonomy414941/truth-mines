module

public import TruthMines.Results.UniformCantor.Shifts

/-!
# Covering every large row by a finite energy increment
-/

@[expose] public noncomputable section

namespace TruthMines.Results.UniformCantor

open scoped Classical
open Finset

/-- The diagonal sums of the translated coefficient energies. -/
def spread (S : Finset ℕ) (f : ℕ → ℝ) (n : ℕ) :=
  ∑ s ∈ S, if s ≤ n then f (n-s) else 0

def Bounded (f : ℕ → ℝ) (B : ℝ) := ∀ U : Finset ℕ, ∑ n ∈ U, f n ≤ B

variable {f : ℕ → ℝ} {B δ : ℝ}

theorem spread_sum (h : Bounded f B) (S U : Finset ℕ) :
    ∑ n ∈ U, spread S f n ≤ S.card * B := by
  unfold spread
  rw [sum_comm]
  apply le_trans (b := ∑ _ ∈ S, B)
  · refine sum_le_sum fun s _ => ?_
    rw [← sum_filter]
    refine le_trans (le_of_eq ?_) (h ((U.filter (s ≤ ·)).image (· - s)))
    rw [sum_image]
    intro i hi j hj he
    have := (mem_filter.mp hi).2
    have := (mem_filter.mp hj).2
    dsimp at he
    omega
  · simp

private def window (S : Finset ℕ) (n : ℕ) := (S.filter (· ≤ n)).image (n - ·)

private theorem add_row {A S T : Finset ℕ} {n : ℕ}
    (h : ∀ s ∈ S, ∀ a ∈ A, s+a ∈ T) (hn : n ∉ T) :
    ∑ i ∈ A ∪ window S n, f i = (∑ i ∈ A, f i) + spread S f n := by
  have hd : Disjoint A (window S n) := by
    refine disjoint_left.mpr ?_
    intro a ha hw
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hw
    obtain ⟨hs,le⟩ := mem_filter.mp hs
    exact hn (by simpa [Nat.add_sub_of_le le] using h s hs _ ha)
  rw [sum_union hd,spread,← sum_filter,window,sum_image]
  intro a ha b hb he
  have := (mem_filter.mp ha).2
  have := (mem_filter.mp hb).2
  dsimp at he
  omega

private def Good (f : ℕ → ℝ) (δ : ℝ) (K : ℕ) :=
  ∃ S T : Finset ℕ, S.Nonempty ∧ #S ≤ K ∧ 2 * #T ≤ 3 * #S ∧
    ∀ n ∉ T, spread S f n ≤ δ

/-- Adding the sites of a bad row raises the captured energy by more than
δ. The uniform cardinal bound grows with each step but remains independent
of the locations and of the length of the sequence. -/
private theorem grow (B δ : ℝ) (r c : ℕ) :
    ∃ K : ℕ, ∀ (f : ℕ → ℝ) (A : Finset ℕ), Bounded f B → #A ≤ c →
      B < (∑ i ∈ A, f i) + r * δ → Good f δ K := by
  induction r generalizing c with
  | zero =>
    refine ⟨0,fun f A h _ hlt => ?_⟩
    simp only [Nat.cast_zero,zero_mul,add_zero] at hlt
    exact (hlt.not_ge (h A)).elim
  | succ r ih =>
    obtain ⟨D,hD⟩ := shifts c
    obtain ⟨L,hL⟩ := ih (c+D)
    refine ⟨max D L,?_⟩
    intro f A hf hc he
    obtain ⟨S,T,hS,hd,ht,hst⟩ := hD A hc
    by_cases h : ∀ n ∉ T, spread S f n ≤ δ
    · exact ⟨S,T,hS,hd.trans (le_max_left ..),ht,h⟩
    push Not at h
    obtain ⟨n,hn,hh⟩ := h
    have hs : #(A ∪ window S n) ≤ c+D :=
      (card_union_le ..).trans (Nat.add_le_add hc
        (card_image_le.trans ((card_filter_le ..).trans hd)))
    have hu : B < (∑ i ∈ A ∪ window S n, f i) + r * δ := by
      rw [add_row hst hn]
      push_cast at he
      linarith
    obtain ⟨U,V,hn,hv,hk,hb⟩ := hL f _ hf hs hu
    exact ⟨U,V,hn,hv.trans (le_max_right ..),hk,hb⟩

theorem cover (B : ℝ) (hδ : 0 < δ) :
    ∃ K : ℕ, ∀ f : ℕ → ℝ, Bounded f B →
      ∃ S T : Finset ℕ, S.Nonempty ∧ #S ≤ K ∧ 2 * #T ≤ 3 * #S ∧
        ∀ n ∉ T, spread S f n ≤ δ := by
  obtain ⟨r,hr⟩ := exists_nat_gt (B/δ)
  obtain ⟨K,hK⟩ := grow B δ r 0
  exact ⟨K,fun f hf => hK f ∅ hf le_rfl (by simpa using (div_lt_iff₀ hδ).mp hr)⟩

end TruthMines.Results.UniformCantor
