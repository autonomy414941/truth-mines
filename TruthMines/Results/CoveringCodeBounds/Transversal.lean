module

public import TruthMines.Results.CoveringCodeBounds.CoveringCodeFoundations
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Disjoint representatives of partitions

A column `i` partitions the row set by the values of `f i`. A transversal
uses a single symbol in each requested column with disjoint fibres. We
permit a different list of available symbols in each column.

Give a fibre of size `m` weight `max (2a+1-m) 0`. Taking a smallest
available fibre costs at most `a(a+1)` in each remaining column, with
strict inequality outside the two sizes `a` and `a+1`. This yields a
completion criterion which also handles ties in the weight estimate.
-/

@[expose] public section

open Finset

namespace TruthMines.Results.CoveringCodeBounds.Partitions

variable {ι Ω α : Type*} [Fintype Ω] [DecidableEq α]
  {f : ι → Ω → α} {I : Finset ι} {S : ι → Finset α} {a : ℕ}

def cell (f : ι → Ω → α) (i : ι) (x : α) : Finset Ω :=
  univ.filter fun w => f i w = x

@[simp] theorem mem_cell {w : Ω} {i : ι} {x : α} : w ∈ cell f i x ↔ f i w = x := by
  simp [cell]

/-- The selected symbols match each row in at most one requested column. -/
def Transversal (f : ι → Ω → α) (I : Finset ι) (S : ι → Finset α) : Prop :=
  ∃ y : ι → α, (∀ i ∈ I, y i ∈ S i) ∧
    ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ w, f i w = y i → f j w ≠ y j

def hits (f : ι → Ω → α) (i : ι) (x : α) (j : ι) : Finset α :=
  (cell f i x).image (f j)

def remaining (f : ι → Ω → α) (S : ι → Finset α) (i : ι) (x : α) (j : ι) :=
  S j \ hits f i x j

theorem mem_hits {i j : ι} {x y : α} :
    y ∈ hits f i x j ↔ ∃ w, f i w = x ∧ f j w = y := by
  simp [hits]

theorem hits_le (f : ι → Ω → α) (i : ι) (x : α) (j : ι) :
    #(hits f i x j) ≤ #(cell f i x) := card_image_le

theorem remaining_le (f : ι → Ω → α) (S : ι → Finset α) (i : ι) (x : α) (j : ι) :
    #(S j) ≤ #(remaining f S i x j) + #(cell f i x) :=
  card_le_card_sdiff_add_card.trans (Nat.add_le_add_left (hits_le f i x j) _)

theorem Transversal.insert [DecidableEq ι] {i : ι} {x : α} (hi : i ∉ I) (hx : x ∈ S i)
    (ht : Transversal f I (remaining f S i x)) : Transversal f (insert i I) S := by
  obtain ⟨y, hy, sep⟩ := ht
  let z := Function.update y i x
  have zi : z i = x := Function.update_self ..
  have rest (j) (hj : j ∈ I) : z j = y j :=
    Function.update_of_ne (show j ≠ i by rintro rfl; contradiction) ..
  have miss (j) (hj : j ∈ I) (w) (h : f i w = z i) : f j w ≠ z j := by
    rw [rest j hj]
    exact fun e => (mem_sdiff.mp (hy j hj)).2 (mem_hits.mpr ⟨w, h.trans zi, e⟩)
  refine ⟨z, ?_, ?_⟩
  · intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · rwa [zi]
    · rw [rest j hj]
      exact (mem_sdiff.mp (hy j hj)).1
  · intro j hj k hk ne w h e
    rcases mem_insert.mp hj with rfl | hj' <;> rcases mem_insert.mp hk with rfl | hk'
    · exact ne rfl
    · exact miss _ hk' w h e
    · exact miss _ hj' w e h
    · rw [rest _ hj'] at h
      rw [rest _ hk'] at e
      exact sep _ hj' _ hk' ne w h e

def weight (a : ℕ) (f : ι → Ω → α) (S : ι → Finset α) (i : ι) :=
  ∑ x ∈ S i, (2*a+1 - #(cell f i x))

private theorem loss_bound (a m : ℕ) (ha : 0 < a) :
    m * (2*a+1-m) ≤ a*(a+1) ∧ (m * (2*a+1-m) = a*(a+1) → a ≤ m ∧ m ≤ a+1) := by
  by_cases h : m ≤ 2*a+1
  · have eq := Nat.sub_add_cancel h
    rcases lt_trichotomy m a with hlt | rfl | hgt
    · have hpos := Nat.mul_pos (show 0 < a-m by omega) (show 0 < a+1-m by omega)
      have : m * (2*a+1-m) < a*(a+1) := by
        nlinarith [Nat.sub_add_cancel hlt.le, Nat.sub_add_cancel (show m ≤ a+1 by omega)]
      exact ⟨this.le, fun he => (this.ne he).elim⟩
    · rw [show 2*m+1-m = m+1 by omega]
      exact ⟨le_rfl, fun _ => ⟨le_rfl, Nat.le_succ _⟩⟩
    · by_cases he : m = a+1
      · subst m
        rw [show 2*a+1-(a+1) = a by omega, Nat.mul_comm]
        exact ⟨le_rfl, fun _ => by omega⟩
      have hpos := Nat.mul_pos (show 0 < m-a by omega) (show 0 < m-(a+1) by omega)
      have : m * (2*a+1-m) < a*(a+1) := by
        nlinarith [Nat.sub_add_cancel hgt.le, Nat.sub_add_cancel (show a+1 ≤ m by omega)]
      exact ⟨this.le, fun h' => (this.ne h').elim⟩
  · rw [Nat.sub_eq_zero_of_le (by omega : 2*a+1 ≤ m), mul_zero]
    exact ⟨Nat.zero_le _, fun he => ((Nat.mul_pos ha (Nat.succ_pos a)).ne he).elim⟩

theorem weight_le_after {i j : ι} {x : α} (hmin : ∀ y ∈ S j, #(cell f i x) ≤ #(cell f j y)) :
    weight a f S j ≤ weight a f (remaining f S i x) j +
      #(cell f i x) * (2*a+1 - #(cell f i x)) := by
  let D := S j ∩ hits f i x j
  have hc : #D ≤ #(cell f i x) :=
    (card_le_card inter_subset_right).trans (hits_le f i x j)
  have he : remaining f S i x j = S j \ D := by
    ext y
    simp [remaining, D]
  unfold weight
  rw [he, ← sum_sdiff (show D ⊆ S j from inter_subset_left)]
  apply Nat.add_le_add_left
  refine (sum_le_card_nsmul _ _ (2*a+1 - #(cell f i x)) ?_).trans ?_
  · exact fun y hy => Nat.sub_le_sub_left (hmin y (mem_inter.mp hy).1) _
  · rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ hc

private theorem smallest (f : ι → Ω → α) {k : ι} (hk : k ∈ I) {y : α} (hy : y ∈ S k) :
    ∃ i ∈ I, ∃ x ∈ S i, ∀ j ∈ I, ∀ z ∈ S j, #(cell f i x) ≤ #(cell f j z) := by
  classical
  let L := I.biUnion fun i => (S i).image fun x => (i,x)
  have mem (i : ι) (x : α) : (i,x) ∈ L ↔ i ∈ I ∧ x ∈ S i := by simp [L]
  obtain ⟨⟨i,x⟩, hix, hmin⟩ := L.exists_min_image (fun z => #(cell f z.1 z.2))
    ⟨_, (mem _ _).mpr ⟨hk,hy⟩⟩
  obtain ⟨hi,hx⟩ := (mem _ _).mp hix
  exact ⟨i,hi,x,hx,fun j hj z hz => hmin (j,z) ((mem _ _).mpr ⟨hj,hz⟩)⟩

/-- Either a strict weight surplus everywhere, or a weak surplus and
enough symbols everywhere, allows the greedy algorithm to finish. -/
theorem complete [Nonempty α] (ha : 0 < a)
    (hw : ∀ i ∈ I, a*(a+1)*(#I-1) ≤ weight a f S i)
    (hmore : (∀ i ∈ I, a*(a+1)*(#I-1) < weight a f S i) ∨
      (∀ i ∈ I, (a+1)*(#I-1) < #(S i))) : Transversal f I S := by
  classical
  induction I using Finset.strongInductionOn generalizing S with
  | _ I ih =>
    by_cases hI : I.Nonempty
    · obtain ⟨k, hk⟩ := hI
      have hs : (S k).Nonempty := by
        rw [← card_pos]
        rcases hmore with h | h
        · by_contra! hzero
          have := h k hk
          rw [weight, card_eq_zero.mp (by omega : #(S k) = 0), sum_empty] at this
          omega
        · exact Nat.zero_lt_of_lt (h k hk)
      obtain ⟨x₀, hx₀⟩ := hs
      obtain ⟨i,hi,x,hx,hmin⟩ := smallest f hk hx₀
      have step (j) (hj : j ∈ I.erase i) :=
        weight_le_after (a := a) (f := f) (S := S) (i := i) (x := x) (j := j)
          (hmin j (mem_erase.mp hj).2)
      have count (j) (hj : j ∈ I.erase i) (d : ℕ) :
          d*(#I-1) = d*(#(I.erase i)-1) + d := by
        have := card_pos.mpr (show (I.erase i).Nonempty from ⟨j,hj⟩)
        rw [card_erase_of_mem hi] at this ⊢
        rw [← Nat.mul_succ, show (#I-1-1).succ = #I-1 by omega]
      obtain ⟨cost, eq⟩ := loss_bound a #(cell f i x) ha
      suffices Transversal f (I.erase i) (remaining f S i x) by
        simpa [hi] using Transversal.insert (notMem_erase i I) hx this
      apply ih _ (erase_ssubset hi)
      · intro j hj
        have := step j hj
        have := hw j (mem_erase.mp hj).2
        have := count j hj (a*(a+1))
        omega
      · rcases cost.eq_or_lt with he | hlt
        · rcases hmore with h | h
          · left
            intro j hj
            have := step j hj
            have := h j (mem_erase.mp hj).2
            have := count j hj (a*(a+1))
            omega
          · right
            intro j hj
            have := remaining_le f S i x j
            have := h j (mem_erase.mp hj).2
            have := count j hj (a+1)
            have := (eq he).2
            omega
        · left
          intro j hj
          have := step j hj
          have := hw j (mem_erase.mp hj).2
          have := count j hj (a*(a+1))
          omega
    · rw [not_nonempty_iff_eq_empty.mp hI]
      exact ⟨fun _ => Classical.arbitrary α, by simp, by simp⟩

/-- If the weight threshold is met and no transversal exists, all
available cells have size at least `a`. -/
theorem min_size [Nonempty α] (ha : 0 < a)
    (hw : ∀ i ∈ I, a*(a+1)*(#I-1) ≤ weight a f S i)
    (hbad : ¬ Transversal f I S) {k : ι} (hk : k ∈ I) {y : α} (hy : y ∈ S k) :
    a ≤ #(cell f k y) := by
  classical
  by_contra! hsmall
  obtain ⟨i,hi,x,hx,hmin⟩ := smallest f hk hy
  have hm : #(cell f i x) < a := lt_of_le_of_lt (hmin k hk y hy) hsmall
  obtain ⟨cost, eq⟩ := loss_bound a #(cell f i x) ha
  have strict := lt_of_le_of_ne cost (fun e => hm.not_ge (eq e).1)
  have next (j) (hj : j ∈ I.erase i) :
      a*(a+1)*(#(I.erase i)-1) < weight a f (remaining f S i x) j := by
    have := weight_le_after (a := a) (f := f) (S := S) (i := i) (x := x) (j := j)
      (hmin j (mem_erase.mp hj).2)
    have step := hw j (mem_erase.mp hj).2
    have hcard := card_pos.mpr (show (I.erase i).Nonempty from ⟨j,hj⟩)
    rw [card_erase_of_mem hi] at hcard ⊢
    rw [show #I-1 = (#I-1-1)+1 by omega, Nat.mul_succ] at step
    omega
  have ht := complete ha (fun i hi => (next i hi).le) (.inl next)
  exact hbad (by simpa [hi] using Transversal.insert (notMem_erase i I) hx ht)

/-- Keep a chosen collection of small cells and complete from the
remaining columns when the number of symbols allows it. -/
theorem extend_small [Nonempty α] [DecidableEq ι] (ha : 0 < a)
    (hw : ∀ i ∈ I, a*(a+1)*(#I-1) ≤ weight a f S i)
    {T : Finset ι} (hT : T ⊆ I)
    (hc : ∀ j ∈ I \ T, (a+1)*(#(I \ T)-1) + a * #T < #(S j))
    (hmin : ∀ i ∈ I, ∀ x ∈ S i, a ≤ #(cell f i x))
    (ht : Transversal f T (fun i => (S i).filter fun x => #(cell f i x) = a)) :
    Transversal f I S := by
  classical
  obtain ⟨y, hy, sep⟩ := ht
  let U := T.biUnion fun i => cell f i (y i)
  have hu : #U ≤ a * #T := by
    apply card_biUnion_le.trans
    rw [Nat.mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun i hi => (mem_filter.mp (hy i hi)).2.le
  let R (j) := S j \ U.image (f j)
  have hsize (j) (hj : j ∈ I \ T) : (a+1)*(#(I \ T)-1) < #(R j) := by
    have := hc j hj
    have : #(S j) ≤ #(R j) + a * #T :=
      card_le_card_sdiff_add_card.trans (Nat.add_le_add_left (card_image_le.trans hu) _)
    omega
  have hw' (j) (hj : j ∈ I \ T) : a*(a+1)*(#(I \ T)-1) ≤ weight a f R j := by
    have hji := (mem_sdiff.mp hj).1
    let D := S j ∩ U.image (f j)
    have hd : #D ≤ a * #T :=
      (card_le_card inter_subset_right).trans (card_image_le.trans hu)
    have eq : R j = S j \ D := by ext; simp [R,D]
    have hsum : weight a f S j ≤ weight a f R j + a*(a+1)*#T := by
      unfold weight
      rw [eq, ← sum_sdiff (show D ⊆ S j from inter_subset_left)]
      apply Nat.add_le_add_left
      refine (sum_le_card_nsmul _ _ (a+1) ?_).trans ?_
      · intro x hx
        have := hmin j hji x (mem_inter.mp hx).1
        omega
      · rw [smul_eq_mul, mul_right_comm a (a+1)]
        exact Nat.mul_le_mul_right _ hd
    have hcard := card_pos.mpr (show (I \ T).Nonempty from ⟨j,hj⟩)
    have eq' := card_sdiff_of_subset hT
    have h := hw j hji
    rw [show #I-1 = (#(I \ T)-1) + #T by omega, Nat.mul_add] at h
    omega
  obtain ⟨z, hz, sep'⟩ := complete ha hw' (.inr hsize)
  have mixed (i) (hi : i ∈ T) (j) (hj : j ∈ I \ T) (w)
      (h : f i w = y i) : f j w ≠ z j :=
    fun e => (mem_sdiff.mp (hz j hj)).2
      (mem_image.mpr ⟨w, mem_biUnion.mpr ⟨i,hi,mem_cell.mpr h⟩,e⟩)
  refine ⟨fun i => if i ∈ T then y i else z i, ?_, ?_⟩
  · intro i hi
    dsimp only
    split
    · exact (mem_filter.mp (hy i ‹_›)).1
    · exact (mem_sdiff.mp (hz i (mem_sdiff.mpr ⟨hi,‹_›⟩))).1
  · intro i hi j hj ne w
    by_cases h : i ∈ T <;> by_cases k : j ∈ T <;> simp only [h, k, ↓reduceIte]
    · exact sep i h j k ne w
    · exact mixed i h j (mem_sdiff.mpr ⟨hj,k⟩) w
    · exact fun e d => mixed j k i (mem_sdiff.mpr ⟨hi,h⟩) w d e
    · exact sep' i (mem_sdiff.mpr ⟨hi,h⟩) j (mem_sdiff.mpr ⟨hj,k⟩) ne w

end TruthMines.Results.CoveringCodeBounds.Partitions
