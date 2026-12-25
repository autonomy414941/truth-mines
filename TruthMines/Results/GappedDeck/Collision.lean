module

public import TruthMines.Results.GappedDeck.Tail

/-!
# Two-sided boundary recovery and the quadratic collision bound
-/

@[expose] public section

namespace TruthMines.Results.GappedDeck

noncomputable section

open Finset Polynomial

variable {i j k l m n N a b t r : ℕ} {x y : ℕ → Bool} {d : ℕ → ℝ}

lemma Moments.reverse (h : Moments N k d) : Moments N k (fun i => d (N-i)) := by
  intro j t hj
  have he := h t j (by omega)
  unfold dot at he
  rw [← sum_range_reflect] at he
  refine Eq.trans ?_ he
  apply sum_congr rfl
  intro i hi
  have hi := Nat.le_of_lt_succ (mem_range.mp hi)
  simp only [Nat.add_sub_cancel,Nat.sub_sub_self hi,mul_comm (count j i) (count t (N-i))]

lemma Moments.width (h : Moments N k d) (hk : 0 < k) (h₀ : d 0 = 0) (hN : d N = 0)
    (ha : a ≤ N) (hne : d a ≠ 0) :
    ∀ i ≤ N, d i ≠ 0 → i-a ≤ N - 2*(k-1) := by
  have he : k-1 < k := by omega
  have hl : k-1 ≤ a := le_of_not_gt fun hh => hne ((h.induct hN he).2 a ha hh)
  have he' : (fun i => d (N-i)) N = 0 := by simp [h₀]
  intro i hi hu
  have hr : k-1 ≤ N-i := by
    by_contra! hh
    have hg := (h.reverse.induct he' he).2 (N-i) (Nat.sub_le _ _) hh
    exact hu (by simpa only [Nat.sub_sub_self hi] using hg)
  omega

lemma Moments.obstruction (h : Moments N k d) (hk : 0 < k) (hN : d N = 0)
    (hv : ∀ i ≤ N, d i ≠ 0 → i-a ≤ l) (ha : a ≤ N) (he : |d a| = 1)
    (hd : ∀ i, |d i| ≤ 1) (hz : ∀ i < a, d i = 0) :
    k^4 < 32*l^2 := by
  have hl : 0 < l := by
    by_contra! he'
    have hh := h.constant hk 1
    unfold dot at hh
    rw [sum_eq_single_of_mem a (mem_range.mpr (Nat.lt_succ_of_le ha)),mul_one] at hh
    · simp [hh] at he
    intro i hi hn
    have hi := Nat.le_of_lt_succ (mem_range.mp hi)
    by_cases hd' : d i = 0
    · simp [hd']
    have hh := hv i hi hd'
    rw [hz i (by omega),zero_mul]
  let m := (k-1)/2
  have hm : 2*m < k := by unfold m; omega
  have hh := first_obstruction hl hv (h.induct hN hm).1 ha he hd hz
  have ht := Nat.pow_le_pow_left (show k ≤ 2*(m+1) by unfold m; omega) 4
  rw [mul_pow] at ht
  linarith

lemma collision (hn : 2 ≤ N) (hk : 3 ≤ k) (h : Moments N k (delta x y))
    (hne : ∃ i ≤ N, x i ≠ y i) : k^4 < 32*(N-2*(k-1))^2 := by
  classical
  obtain ⟨hl,hr⟩ := endpoints h hk hn
  obtain ⟨a,ha,hm⟩ := exists_min_image ((range (N+1)).filter fun i => x i ≠ y i)
    id (by obtain ⟨i,hi,hh⟩ := hne; exact ⟨i,by simp [hh,Nat.lt_succ_of_le hi]⟩)
  obtain ⟨ha,he⟩ := mem_filter.mp ha
  have ha := Nat.le_of_lt_succ (mem_range.mp ha)
  have hh : delta x y a ≠ 0 := by
    unfold delta bit
    cases hx : x a <;> cases hy : y a <;> simp [hx,hy] at he ⊢
  refine h.obstruction (by omega) hr (h.width (by omega) hl hr ha hh) ha
    ((delta_cases x y a).resolve_left hh) (delta_le x y) fun i hi => ?_
  have he : x i = y i := by
    by_contra hne
    exact hi.not_ge (hm _ (mem_filter.mpr ⟨mem_range.mpr (by omega),hne⟩))
  simp [delta,he]

end

end TruthMines.Results.GappedDeck
