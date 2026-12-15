import TruthMines.CernyCubicResetBound.PinFranklAndAvoiding

/-!
# Comparing arbitrary replacements of a word

We want a single word that is expensive to compress further, including by
replacing part of the word instead of appending to it. We charge a fixed
number of letters for every state in the final image and minimize the sum
of length and charge, subject to a rank cutoff. The Pin–Frankl bound on
consecutive gaps controls the comparisons that cross the cutoff.
-/

open Finset TruthMines.CernyCubicResetBound

namespace TruthMines.SubcubicSynchronization

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}

def rank (A : Automaton Q α) (w : List α) : ℕ := #(A.image univ w)

/-- A competitor losing `h` outputs needs at least `d*h` more letters.
Gaining `h` outputs can save at most `n²*h` letters. -/
def Optimal (A : Automaton Q α) (d : ℕ) (w : List α) : Prop :=
  ∀ z : List α, w.length + d * (rank A w - rank A z) ≤
    z.length + Fintype.card Q ^ 2 * (rank A z - rank A w)

variable [Nonempty Q]

private lemma rank_pos (A : Automaton Q α) (w : List α) :
    0 < rank A w := card_pos.mpr (A.image_nonempty univ_nonempty _)

omit [Nonempty Q] in
private lemma rank_le (A : Automaton Q α) (w : List α) :
    rank A w ≤ Fintype.card Q := card_le_univ _

/-- Pin–Frankl summed between two cutoffs. -/
private lemma length_between (hs : A.IsSynchronizing) {a b : ℕ}
    (hab : a ≤ b) (hb : b < Fintype.card Q) :
    A.minCorankLength b ≤ A.minCorankLength a + Fintype.card Q ^ 2 * (b-a) := by
  rw [A.minCorankLength_eq_add_sum_corankGap hs hab hb]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _ ∈ Ico a b, Fintype.card Q ^ 2 := by
      refine sum_le_sum fun r hr => ?_
      have hr' := (mem_Ico.mp hr).2
      apply (A.corankGap_le_choose_add_two hs (by omega : r+1 < Fintype.card Q)).trans
      have h := two_mul_choose_two (r+2)
      have := Nat.mul_le_mul (by omega : r+2 ≤ Fintype.card Q)
        (by omega : r+2-1 ≤ Fintype.card Q)
      rw [sq]
      omega
    _ = _ := by simp [Nat.card_Ico, Nat.mul_comm]

/-- Comparison with an arbitrary competing word, even if it has rank
above the cutoff. -/
private lemma length_from_word (hs : A.IsSynchronizing) (z : List α) {r : ℕ}
    (hr : 0 < r) (hz : r ≤ rank A z) :
    A.minCorankLength (Fintype.card Q - r) ≤
      z.length + Fintype.card Q ^ 2 * (rank A z - r) := by
  let n := Fintype.card Q
  have hn := rank_le A z
  have h := length_between hs (Nat.sub_le_sub_left hz n) (by unfold n; omega)
  have he : n - r - (n - rank A z) = rank A z - r := by unfold n; omega
  rw [he] at h
  have hz' : A.minCorankLength (n - rank A z) ≤ z.length :=
    A.minCorankLength_le_of_card_add_le (by change rank A z + _ ≤ _; unfold n; omega)
  exact h.trans (Nat.add_le_add_right hz' _)

/-- Start just past an arbitrary time `L`. The rank restriction keeps the
minimizer past `L` even if an unconstrained minimum would be very early. -/
theorem exists_optimal (hs : A.IsSynchronizing) (d L : ℕ) (hL : L < A.resetThreshold) :
    ∃ w : List α, Optimal A d w ∧ L < w.length ∧
      w.length + d * rank A w ≤ L + Fintype.card Q ^ 2 + d * Fintype.card Q := by
  let n := Fintype.card Q
  let a := A.maxCorankAtLength L
  have ha : a < n := A.maxCorankAtLength_lt_card L
  have hfirst : A.minCorankLength a ≤ L := A.minCorankLength_maxCorankAtLength_le L
  have hnext : a+1 < n := by
    by_contra! h
    have he : a = Fintype.card Q - 1 := by unfold n at *; omega
    rw [he, A.minCorankLength_pred_card_eq_resetThreshold] at hfirst
    omega
  obtain ⟨u, hu, hr⟩ := A.exists_word_minCorankLength hs hnext
  change rank A u + a + 1 ≤ n at hr
  have hlen : u.length ≤ L + n^2 := by
    have := length_between hs (Nat.le_succ a) hnext
    rw [show a.succ - a = 1 by omega, Nat.mul_one] at this
    exact hu.le.trans (this.trans (Nat.add_le_add_right hfirst _))
  let C := {k : ℕ | ∃ w : List α, rank A w + a + 1 ≤ n ∧ w.length + d*rank A w = k}
  have hc : C.Nonempty := ⟨_,u,hr,rfl⟩
  obtain ⟨w, hw, hwc⟩ := Nat.sInf_mem hc
  have hmin (z : List α) (hz : rank A z + a + 1 ≤ n) :
      w.length + d * rank A w ≤ z.length + d * rank A z :=
    hwc.le.trans (Nat.sInf_le (s := C) ⟨z,hz,rfl⟩)
  have hcmp (z : List α) (hz : rank A z ≤ rank A w) :
      w.length + d * (rank A w - rank A z) ≤ z.length := by
    have := hmin z (by omega)
    have := Nat.mul_le_mul_left d hz
    rw [Nat.mul_sub]
    omega
  refine ⟨w, ?_, ?_, (hmin u hr).trans
    (Nat.add_le_add hlen (Nat.mul_le_mul_left d (rank_le A u)))⟩
  · intro z
    rcases le_total (rank A z) (rank A w) with hz | hz
    · exact (hcmp z hz).trans (Nat.le_add_right _ _)
    have hpos := rank_pos A w
    have hn : rank A w ≤ Fintype.card Q := rank_le A w
    obtain ⟨y, hy, hyr⟩ := A.exists_word_minCorankLength hs
      (by omega : Fintype.card Q - rank A w < Fintype.card Q)
    change rank A y + _ ≤ _ at hyr
    rw [Nat.sub_eq_zero_of_le hz, Nat.mul_zero, add_zero]
    have hshort := hcmp y (by omega)
    exact (Nat.le_add_right _ _).trans (hshort.trans
      (hy.le.trans (length_from_word hs z hpos hz)))
  · by_contra! h
    have hcor : n - rank A w ≤ a := A.corank_le_maxCorankAtLength h
    omega

/-- A cubic reset threshold forces a long optimal word of linear rank.
The parameters `L`, `d` and `r` control length, cost per loss and rank
independently. -/
theorem exists_long_optimal (hs : A.IsSynchronizing) (d L r : ℕ)
    (h : L + d * Fintype.card Q + Fintype.card Q ^ 2 * r < A.resetThreshold) :
    ∃ w : List α, Optimal A d w ∧ L < w.length ∧ r < rank A w := by
  obtain ⟨w,hw,hlen,hcost⟩ := exists_optimal hs d L (by omega)
  refine ⟨w, hw, hlen, ?_⟩
  have hpos := rank_pos A w
  have hrest := length_from_word hs w (by decide : 0 < 1) hpos
  rw [A.minCorankLength_pred_card_eq_resetThreshold] at hrest
  by_contra! hr
  have hmul := Nat.mul_le_mul_left (Fintype.card Q ^ 2) (by omega : rank A w - 1 + 1 ≤ r)
  rw [Nat.mul_add, Nat.mul_one] at hmul
  omega

omit [Nonempty Q] in
lemma Optimal.compare {w : List α} {d : ℕ} (hw : Optimal A d w)
    (hd : d ≤ Fintype.card Q ^ 2) (z : List α) :
    w.length + d * #(A.image univ w \ A.image univ z) ≤
      z.length + Fintype.card Q ^ 2 * #(A.image univ z \ A.image univ w) := by
  let S := A.image univ w
  let T := A.image univ z
  have h := hw z
  change w.length + d * (#S - #T) ≤ z.length + Fintype.card Q ^ 2 * (#T - #S) at h
  change w.length + d * #(S \ T) ≤ z.length + Fintype.card Q ^ 2 * #(T \ S)
  have hc := card_sdiff_add_card_inter S T
  have hc' := card_sdiff_add_card_inter T S
  rw [inter_comm] at hc'
  rcases le_total #S #T with hst | hst
  · have hdiff : #(T \ S) = #T - #S + #(S \ T) := by omega
    rw [hdiff, Nat.mul_add]
    have := Nat.mul_le_mul_right #(S \ T) hd
    omega
  · have hdiff : #(S \ T) = #S - #T + #(T \ S) := by omega
    rw [hdiff, Nat.mul_add]
    rw [Nat.sub_eq_zero_of_le hst, Nat.mul_zero, add_zero] at h
    have := Nat.mul_le_mul_right #(T \ S) hd
    omega

omit [Nonempty Q] in
/-- Each new output of a replacement can compensate for at most `n²` saved
letters. Missing original outputs incur an additional charge. -/
theorem Optimal.replace {p b q : List α} {d : ℕ} (hw : Optimal A d (p ++ b ++ q))
    (hd : d ≤ Fintype.card Q ^ 2) (u : List α) :
    let S := A.image univ (p ++ b ++ q)
    let T := A.image (A.image (A.image univ p) u) q
    b.length + d * #(S \ T) ≤ u.length + Fintype.card Q ^ 2 * #(T \ S) := by
  have h := hw.compare hd (p ++ u ++ q)
  rw [A.image_append univ (p ++ u), A.image_append univ p u] at h
  simp only [List.length_append] at h
  dsimp only
  omega

omit [Nonempty Q] in
/-- Accounting for losses both before and after the word, in a single
budget. Appending letters cannot increase the number of outputs. -/
lemma Optimal.sandwich {w : List α} {d : ℕ} (hw : Optimal A d w) (u v : List α) :
    d * (rank A w - rank A (u ++ w ++ v)) ≤ u.length + v.length := by
  have h := hw (u ++ w ++ v)
  have hle : rank A (u ++ w ++ v) ≤ rank A w := by
    unfold rank
    rw [A.image_append]
    exact (A.card_image_le _ _).trans (card_le_card (A.image_univ_append_subset u w))
  rw [Nat.sub_eq_zero_of_le hle, Nat.mul_zero, add_zero] at h
  simp only [List.length_append] at h
  omega

omit [Nonempty Q] in
/-- Every short word hits every fiber of the optimal word. -/
theorem Optimal.prepend {w : List α} {d : ℕ} (hw : Optimal A d w) {u : List α}
    (hu : u.length < d) : A.image univ (u ++ w) = A.image univ w := by
  have h := hw.sandwich u []
  simp only [List.append_nil, List.length_nil, add_zero] at h
  apply eq_of_subset_of_card_le (A.image_univ_append_subset _ _)
  change rank A w ≤ rank A (u ++ w)
  by_contra! hlt
  have := Nat.mul_le_mul_left d (show 1 ≤ rank A w - rank A (u ++ w) by omega)
  omega

omit [Nonempty Q] in
/-- Every short word is injective on the image of the optimal word. -/
theorem Optimal.append {w : List α} {d : ℕ} (hw : Optimal A d w) {v : List α}
    (hv : v.length < d) : Set.InjOn (fun x => A.eval x v) ↑(A.image univ w) := by
  have h := hw.sandwich [] v
  simp only [List.nil_append, List.length_nil, zero_add] at h
  apply card_image_iff.mp
  change #(A.image (A.image univ w) v) = rank A w
  apply le_antisymm (A.card_image_le _ _)
  rw [← A.image_append]
  change rank A w ≤ rank A (w ++ v)
  by_contra! hlt
  have := Nat.mul_le_mul_left d (show 1 ≤ rank A w - rank A (w ++ v) by omega)
  omega

end TruthMines.SubcubicSynchronization
