module

public import TruthMines.Results.BroadcastPotential.Game

/-!
# Simultaneously repairing one scale

Fix all the direct links above level k. If any level-k source group is
missing its own link, move every such group to its link followed by the
old parent route. This sheds an entire group load on every local edge
visited by these groups, with at most the lower levels left behind. The
variation estimate counts the resulting savings even for overlapping paths.
-/

@[expose] public section

namespace TruthMines.Results.BroadcastPotential

open Finset TruthMines.Core.GameTheory.ShapleyNetworkGame

local notation "H" => harmonicSum

variable {m k a : ℕ} {P : Routes m}

def Aligned (P : Routes m) (k : ℕ) : Prop :=
  ∀ x : V m, 2 ^ k ∣ x.val → ∀ e ∈ marked P x, OnGrid k e

def missing (P : Routes m) (k : ℕ) : Finset (V m) :=
  univ.filter fun x => AtLevel k x ∧ link x ∉ marked P x

lemma mem_missing {x : V m} :
    x ∈ missing P k ↔ AtLevel k x ∧ link x ∉ marked P x := by simp [missing]

def repair (P : Routes m) (k : ℕ) : Routes m :=
  fun x => if x ∈ missing P k then via P x else P x

lemma repair_edges {x : V m} (h : x ∈ missing P k) :
    marked (repair P k) x ⊆ insert (link x) (marked P (parent x)) := by
  unfold marked repair
  rw [ite_eq_left h]
  exact via_edges P (mem_missing.mp h).1.1

noncomputable def shed (P : Routes m) (k : ℕ) : Finset (Edge m) := by
  classical
  exact univ.filter fun e => LocalEdge k e ∧ ∃ x ∈ missing P k, e ∈ marked P x

lemma mem_shed {e : Edge m} :
    e ∈ shed P k ↔ LocalEdge k e ∧ ∃ x ∈ missing P k, e ∈ marked P x := by
  classical
  simp [shed]

lemma shed_length (P : Routes m) (k : ℕ) :
    (missing P k).card * 2 ^ k ≤ ∑ e ∈ shed P k, span e := by
  have hx (x) (h : x ∈ missing P k) :
      2 ^ k ≤ ∑ e ∈ shed P k, variation k x e := by
    obtain ⟨hl, hm⟩ := mem_missing.mp h
    apply (variation_path hl (P x)).trans
    change ∑ e ∈ marked P x, variation k x e ≤ _
    let B := marked P x ∩ shed P k
    have heq : ∑ e ∈ B, variation k x e = ∑ e ∈ marked P x, variation k x e := by
      refine sum_subset inter_subset_left ?_
      intro e he hb
      exact variation_zero hl (by rintro rfl; exact hm he)
        (fun hloc => hb (mem_inter.mpr ⟨he, mem_shed.mpr ⟨hloc, x, h, he⟩⟩))
    rw [← heq]
    exact sum_le_sum_of_subset inter_subset_right
  calc
    _ = ∑ _x ∈ missing P k, 2 ^ k := by simp
    _ ≤ ∑ x ∈ missing P k, ∑ e ∈ shed P k, variation k x e := sum_le_sum hx
    _ = _ := sum_comm
    _ ≤ _ := sum_le_sum fun e _ => variation_sum _ (fun _ h => (mem_missing.mp h).1) e

lemma shed_price (P : Routes m) (hk : k < m) :
    ((missing P k).card : ℝ) * ((unit m k + 1) * 2 ^ k) ≤ ∑ e ∈ shed P k, price e := by
  have h : ((missing P k).card : ℝ) * 2 ^ k ≤ ∑ e ∈ shed P k, (span e : ℝ) := by
    exact_mod_cast shed_length P k
  calc
    _ = (unit m k + 1) * ((missing P k).card * (2 : ℝ) ^ k) := by ring
    _ ≤ (unit m k + 1) * ∑ e ∈ shed P k, (span e : ℝ) :=
      mul_le_mul_of_nonneg_left h (by linarith [unit_lower hk, Nat.cast_nonneg (α := ℝ) m])
    _ ≤ _ := by
      rw [mul_sum]
      exact sum_le_sum (fun e he => (mem_shed.mp he).1.2)

lemma shed_old (a : ℕ) {e : Edge m} (h : e ∈ shed P k) :
    copies m a k ≤ load a P e := by
  obtain ⟨x, hx, he⟩ := (mem_shed.mp h).2
  exact ((mem_missing.mp hx).1.mass_eq a).symm.le.trans (load_ge a he)

lemma shed_new (hk : k < m) (hs : Minimum (game m a) (profile a P))
    (hzero : marked P 0 = ∅) (hg : Aligned P (k + 1)) {e : Edge m} (h : e ∈ shed P k) :
    load a (repair P k) e ≤ small m k := by
  have hloc := (mem_shed.mp h).1
  have hlow (x : V m) (hx : x ≠ 0) (he : e ∈ marked (repair P k) x) :
      level x < k := by
    by_contra! hle
    by_cases hmk : x ∈ missing P k
    · have hlev := (mem_missing.mp hmk).1
      rcases mem_insert.mp (repair_edges hmk he) with rfl | hp
      · exact not_local_link hlev hloc
      exact hloc.1 (hg _ hlev.parent_grid _ hp)
    have he' : e ∈ marked P x := by simpa [marked, repair, hmk] using he
    rcases hle.eq_or_lt with heq | hgt
    · have hlev : AtLevel k x := ⟨hx, heq.symm⟩
      have hlink : link x ∈ marked P x := by
        by_contra hn
        exact hmk (mem_missing.mpr ⟨hlev, hn⟩)
      rcases mem_insert.mp (follow hs hzero hx hlink he') with rfl | hp
      · exact not_local_link hlev hloc
      exact hloc.1 (hg _ hlev.parent_grid _ hp)
    exact hloc.1 (hg _ ((grid_iff hx).mpr hgt) _ he')
  unfold load
  apply le_trans (b := ∑ _x : V m, 2 ^ height m k) _ (by simp [V, small])
  refine sum_le_sum fun x _ => ?_
  split
  · rename_i he
    by_cases hx : x = 0
    · simp [hx, mass]
    rw [mass, ite_eq_right hx]
    exact copies_lt_level a (hlow x hx he) hk
  · exact Nat.zero_le _

/-- If the suffix uses an edge, at least one group of the current
size is already paying for it. -/
lemma old_suffix (a : ℕ) (hzero : marked P 0 = ∅) {e : Edge m} {x : V m}
    (hx : x ∈ missing P k) (he : e ∈ marked P (parent x)) :
    copies m a k ≤ load a P e := by
  have hp : parent x ≠ 0 := by
    intro hz
    rw [hz, hzero] at he
    exact notMem_empty _ he
  apply le_trans _ (load_ge a he)
  rw [mass, ite_eq_right hp]
  exact copies_mono a ((grid_iff hp).mp (mem_missing.mp hx).1.parent_grid) (level_lt hp)

lemma load_repair (a : ℕ) (hzero : marked P 0 = ∅) (k : ℕ) (e : Edge m) :
    load a (repair P k) e ≤ load a P e +
      (if copies m a k ≤ load a P e then (missing P k).card * copies m a k else 0) +
      (if e ∈ (missing P k).image link then copies m a k else 0) := by
  let A := missing P k
  let C := copies m a k
  let tail := fun x => if x ∈ A ∧ C ≤ load a P e then C else 0
  let first := fun x => if x ∈ A ∧ link x = e then C else 0
  have ht : ∑ x, tail x = if C ≤ load a P e then A.card * C else 0 := by
    by_cases h : C ≤ load a P e
    · simp [tail, h]
    · simp [tail, h]
  have hf : ∑ x, first x = if e ∈ A.image link then C else 0 := by
    by_cases h : e ∈ A.image link
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp h
      rw [sum_eq_single_of_mem x (mem_univ _), ite_eq_left h]
      · simp [first, hx]
      · intro y _ hne
        exact ite_eq_right fun hy => hne (link_inj hy.2)
    rw [ite_eq_right h]
    exact sum_eq_zero fun x _ => ite_eq_right fun hx => h (mem_image.mpr ⟨x, hx.1, hx.2⟩)
  change _ ≤ load a P e + (if C ≤ load a P e then A.card * C else 0) +
    (if e ∈ A.image link then C else 0)
  rw [← ht, ← hf]
  unfold load
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  by_cases hx : x ∈ A
  · split
    · rename_i he
      rw [(mem_missing.mp hx).1.mass_eq a]
      rcases mem_insert.mp (repair_edges hx he) with heq | hp
      · have : first x = C := ite_eq_left ⟨hx, heq.symm⟩
        rw [this]
        exact Nat.le_add_left _ _
      · have : tail x = C := ite_eq_left ⟨hx, old_suffix a hzero hx hp⟩
        rw [this]
        exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
    · exact Nat.zero_le _
  · have heq : marked (repair P k) x = marked P x := by
      change x ∉ missing P k at hx
      simp [marked, repair, hx]
    rw [heq]
    exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)

lemma repair_charge (a : ℕ) (hzero : marked P 0 = ∅) (k : ℕ) (e : Edge m) :
    H (load a (repair P k) e) ≤ H (load a P e) + (missing P k).card +
      (if e ∈ (missing P k).image link then H (copies m a k) else 0) := by
  apply (H_mono (load_repair a hzero k e)).trans
  apply (H_add _ _).trans
  apply add_le_add
  · split
    · exact H_batch _ _ _ ‹_›
    simp
  · split <;> simp [harmonicSum]

lemma balance (hk : k < m) (hs : Minimum (game m a) (profile a P))
    (hzero : marked P 0 = ∅) (hg : Aligned P (k + 1)) :
    (∑ e ∈ shed P k, price e) * (H (copies m a k) - H (small m k)) ≤
      (∑ e : Edge m, price e) * (missing P k).card +
      (∑ e ∈ (missing P k).image link, price e) * H (copies m a k) := by
  have hedge (e : Edge m) :
      price e * H (load a (repair P k) e) +
        (if e ∈ shed P k then price e * (H (copies m a k) - H (small m k)) else 0) ≤
      price e * H (load a P e) + price e * (missing P k).card +
        (if e ∈ (missing P k).image link then price e * H (copies m a k) else 0) := by
    have hc := price_nonneg e
    by_cases h : e ∈ shed P k
    · rw [ite_eq_left h]
      have hsave := mul_le_mul_of_nonneg_left (H_mono (shed_old a h)) hc
      have hrest := mul_le_mul_of_nonneg_left (H_mono (shed_new hk hs hzero hg h)) hc
      have hadd : 0 ≤ price e * (missing P k).card := by positivity
      have hp := mul_nonneg hc (H_nonneg (copies m a k))
      split <;> linarith
    have hh := mul_le_mul_of_nonneg_left (repair_charge a hzero k e) hc
    rw [ite_eq_right h, add_zero]
    simpa only [mul_add, mul_ite, mul_zero] using hh
  have hsum := sum_le_sum (s := univ) (fun e _ => hedge e)
  simp only [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter,
    ← sum_mul] at hsum
  have hmin := hs (profile a (repair P k))
  rw [potential_eq, potential_eq] at hmin
  unfold potential at hmin
  linarith

lemma no_missing (hk : k < m) (hs : Minimum (game m a) (profile a P))
    (hzero : marked P 0 = ∅) (hg : Aligned P (k + 1)) : missing P k = ∅ := by
  by_contra hn
  have hpos : (0 : ℝ) < (missing P k).card :=
    Nat.cast_pos.mpr (card_pos.mpr (nonempty_iff_ne_empty.mpr hn))
  have hsum : ∑ e ∈ (missing P k).image link, price e =
      (missing P k).card * (unit m k * (2 : ℝ) ^ k) := by
    rw [sum_image link_inj.injOn]
    simpa using sum_congr (s₁ := missing P k) (s₂ := missing P k) rfl
      (fun x hx => price_link (mem_missing.mp hx).1)
  have hg₀ := strict_saving a hk
  have hcost : 0 ≤ ∑ e : Edge m, price e := sum_nonneg (fun _ _ => price_nonneg _)
  have hu : 0 ≤ unit m k := by linarith [unit_lower hk, Nat.cast_nonneg (α := ℝ) m]
  have hgap : 0 ≤ H (copies m a k) - H (small m k) := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos
      (by positivity : 0 ≤ (unit m k + 1) * 2 ^ k) h.le
    linarith [mul_nonneg (show 0 ≤ unit m k * 2 ^ k by positivity) (H_nonneg (copies m a k))]
  have hlow := mul_le_mul_of_nonneg_right (shed_price P hk) hgap
  have hhigh := hlow.trans (balance hk hs hzero hg)
  rw [hsum] at hhigh
  linarith [mul_lt_mul_of_pos_left hg₀ hpos]

lemma link_forced (hk : k < m) (hs : Minimum (game m a) (profile a P))
    (hzero : marked P 0 = ∅) (hg : Aligned P (k + 1)) {x : V m} (hx : AtLevel k x) :
    link x ∈ marked P x := by
  by_contra h
  have hm := mem_missing.mpr ⟨hx, h⟩
  rw [no_missing hk hs hzero hg] at hm
  exact notMem_empty _ hm

lemma aligned_all (hs : Minimum (game m a) (profile a P)) (hzero : marked P 0 = ∅)
    (k : ℕ) : Aligned P k := by
  suffices hh : ∀ i j : ℕ, m ≤ i + j → Aligned P j from hh m k (Nat.le_add_right _ _)
  intro i
  induction i with
  | zero =>
    intro j hj x hdiv e he
    by_cases hx : x = 0
    · simp [hx, hzero] at he
    have := (grid_iff hx).mp hdiv
    have := level_lt hx
    omega
  | succ i ih =>
    intro j hj x hdiv e he
    have hg := ih (j+1) (by omega)
    by_cases hx : x = 0
    · simp [hx, hzero] at he
    rcases ((grid_iff hx).mp hdiv).eq_or_lt with heq | hlt
    · have hlev : AtLevel j x := ⟨hx, heq.symm⟩
      have hf := link_forced (heq.trans_lt (level_lt hx)) hs hzero hg hlev
      rcases mem_insert.mp (follow hs hzero hx hf he) with rfl | hp
      · exact hlev.link_grid
      exact (hg _ hlev.parent_grid _ hp).mono (Nat.le_succ j)
    exact (hg x ((grid_iff hx).mpr hlt) _ he).mono (Nat.le_succ j)

theorem all_links (hs : Minimum (game m a) (profile a P)) (hzero : marked P 0 = ∅)
    {x : V m} (hx : x ≠ 0) : link x ∈ marked P x :=
  link_forced (level_lt hx) hs hzero (aligned_all hs hzero _) ⟨hx, rfl⟩

end TruthMines.Results.BroadcastPotential
