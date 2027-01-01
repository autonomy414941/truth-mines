module

public import TruthMines.Results.RationalTwists.Local

/-!
# Common divisors and a lower bound for primitive points

A telescoping comparison suffices for both removing large common
divisors and retaining a positive fraction of the first quadrant.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree TruthMines.Core.NumberTheory.PowerFree.BinaryForms TruthMines.Core.NumberTheory.PowerFree.FiniteCounting
open scoped Classical Topology

noncomputable section

namespace RationalTwists

private lemma reciprocal_tail (s : Finset ℕ) {T : ℕ} (ht : 0 < T) (h : ∀ i ∈ s, T < i) :
    ∑ i ∈ s, 1/(i : ℝ)^2 ≤ 1/(T : ℝ) := by
  induction s using Finset.strongInductionOn generalizing T with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h₀|hs
    · rw [h₀,sum_empty]; positivity
    let j := s.min' hs
    have hj : j ∈ s := min'_mem s hs
    have hj' := h _ hj
    have hj₀ := ht.trans hj'
    have h' (i : ℕ) (hi : i ∈ s.erase j) : j < i :=
      lt_of_le_of_ne (min'_le _ _ (mem_erase.mp hi).2) (mem_erase.mp hi).1.symm
    rw [← add_sum_erase _ _ hj]
    apply (add_le_add_right (ih _ (erase_ssubset hj) hj₀ h') _).trans
    have hle : (T : ℝ)+1 ≤ j := by exact_mod_cast hj'
    field_simp
    nlinarith

private lemma reciprocal_sum (s : Finset ℕ) (h : ∀ i ∈ s, 2 ≤ i) :
    ∑ i ∈ s, 1/(i : ℝ)^2 ≤ 3/4 := by
  by_cases h₂ : 2 ∈ s
  · rw [← add_sum_erase _ _ h₂]
    have hb := reciprocal_tail (s.erase 2) (show 0 < 2 by decide) (fun i hi =>
      lt_of_le_of_ne (h _ (mem_erase.mp hi).2) (mem_erase.mp hi).1.symm)
    norm_num at hb ⊢
    linarith
  exact (reciprocal_tail s (show 0 < 2 by decide)
    (fun i hi => lt_of_le_of_ne (h _ hi) (fun he => h₂ (he.symm ▸ hi)))).trans (by norm_num)

private lemma multiples {Q : ℝ → Point → Prop} {A H B : ℝ} (ha : 0 ≤ A)
    (h : ∀ t : ℝ, 1 ≤ t → Bound (Q t) (A*t^2)) (s : Finset ℕ)
    (hs : ∀ i ∈ s, 0 < i ∧ (i : ℝ) ≤ H) (hb : ∑ i ∈ s, 1/(i : ℝ)^2 ≤ B) :
    Bound (fun p => ∃ i ∈ s, ∃ q, Q (H/i) q ∧ multiple i q = p) (A*H^2*B) := by
  have hh (i : ℕ) (hi : i ∈ s) :=
    (h (H/i) ((one_le_div (Nat.cast_pos.mpr (hs _ hi).1)).mpr (hs _ hi).2)).map (multiple i)
  apply (Bound.union hh).weaken
  apply le_trans _ (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ A*H^2))
  rw [mul_sum]
  exact sum_le_sum (fun i _ => le_of_eq (by ring))

lemma reduced_size {g : ℕ} {p : Point} {H : ℝ} (hg : 0 < g) (hq : prim p)
    (he : ht (multiple g p) ≤ H) : (g : ℝ) ≤ H ∧ ht p ≤ H/g := by
  rw [ht_multiple] at he
  exact ⟨(le_mul_of_one_le_right (Nat.cast_nonneg _) (ht_one hq)).trans he,
    (le_div_iff₀' (by positivity)).mpr he⟩

lemma common_bound {T : ℕ} (ht' : 0 < T) {H : ℝ} (hh : 1 ≤ H) :
    Bound (fun p => 0 < p.2 ∧ ht p ≤ H ∧ noCommon T p ∧ ¬prim p) (9*H^2*(1/T)) := by
  let s := Icc (T+1) ⌊H⌋₊
  have hs (i : ℕ) (hi : i ∈ s) : 0 < i ∧ (i : ℝ) ≤ H :=
    ⟨Nat.zero_lt_of_lt (mem_Icc.mp hi).1,
      (Nat.cast_le.mpr (mem_Icc.mp hi).2).trans (Nat.floor_le (zero_le_one.trans hh))⟩
  have hb (t : ℝ) (ht' : 1 ≤ t) : Bound (fun p => ht p ≤ t) (9*t^2) :=
    Bound.of_subset (fun _ => mem_square.mpr) (square_bound ht')
  refine (multiples (by norm_num) hb s hs
    (reciprocal_tail s ht' (fun i hi => (mem_Icc.mp hi).1))).mono ?_
  rintro p ⟨hp,he,hc,hp'⟩
  obtain ⟨g,q,hg,hq,rfl⟩ := remove_content hp
  obtain ⟨h₁,h₂⟩ := reduced_size hg hq he
  refine ⟨g,mem_Icc.mpr ⟨?_,Nat.le_floor h₁⟩,q,h₂,rfl⟩
  by_contra! h
  have he' := noCommon_small hc hg (by omega)
  apply hp'
  simpa [he',multiple] using hq

def quadrant (H : ℝ) := (Icc 1 (⌊H⌋₊ : ℤ)) ×ˢ (Icc 1 (⌊H⌋₊ : ℤ))

lemma card_quadrant (H : ℝ) : #(quadrant H) = ⌊H⌋₊^2 := by
  simp [quadrant,Int.card_Icc,sq]

lemma mem_quadrant {H : ℝ} (hh : 0 ≤ H) {p : Point} :
    p ∈ quadrant H ↔ 0 < p.1 ∧ 0 < p.2 ∧ ht p ≤ H := by
  have h (a : ℤ) : a ∈ Icc 1 (⌊H⌋₊ : ℤ) ↔ 0 < a ∧ |(a : ℝ)| ≤ H := by
    rw [mem_Icc,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast,← Nat.le_floor_iff hh]
    omega
  rw [quadrant,mem_product,h,h,ht,max_le_iff]
  tauto

lemma primitive_count {H : ℝ} (hh : 16 ≤ H) :
    H^2/8 ≤ (#((quadrant H).filter prim) : ℝ) := by
  have hp : 0 ≤ H := by linarith
  let s := Icc 2 ⌊H⌋₊
  have hs (i : ℕ) (hi : i ∈ s) : 0 < i ∧ (i : ℝ) ≤ H :=
    ⟨lt_of_lt_of_le (by decide : 0 < 2) (mem_Icc.mp hi).1,
      (Nat.cast_le.mpr (mem_Icc.mp hi).2).trans (Nat.floor_le hp)⟩
  have hb (t : ℝ) (ht' : 1 ≤ t) : Bound (fun p => p ∈ quadrant t) (1*t^2) := by
    apply Bound.of_subset (s := quadrant t) (fun _ h => h)
    rw [card_quadrant,Nat.cast_pow,one_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by linarith)) _
  have h := multiples (by norm_num) hb s hs (reciprocal_sum s (fun i hi => (mem_Icc.mp hi).1))
  have hl : (#(quadrant H) : ℝ) ≤ #((quadrant H).filter prim) + 1*H^2*(3/4) := by
    apply compare_count h
    intro p h₁ h₂
    have hn : ¬prim p := fun hp' => h₂ (mem_filter.mpr ⟨h₁,hp'⟩)
    obtain ⟨ha,hb,he⟩ := (mem_quadrant hp).mp h₁
    obtain ⟨g,q,hg,hq,rfl⟩ := remove_content hb
    obtain ⟨hg',h₀⟩ := reduced_size hg hq he
    have hne : g ≠ 1 := fun h => hn (by simpa [h,multiple] using hq)
    refine ⟨g,mem_Icc.mpr ⟨by omega,Nat.le_floor hg'⟩,q,?_,rfl⟩
    rw [mem_quadrant (by positivity)]
    exact ⟨pos_of_mul_pos_right ha (Nat.cast_nonneg _),hq.1,h₀⟩
  rw [card_quadrant,Nat.cast_pow] at hl
  have h' := Nat.lt_floor_add_one H
  nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ H-1)
    (by linarith : H-1 ≤ (⌊H⌋₊:ℝ)) 2]

end RationalTwists
