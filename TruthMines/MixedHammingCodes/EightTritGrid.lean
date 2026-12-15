module

public import TruthMines.MixedHammingCodes.SectionOptima

/-!
# Four binary coordinates, eight ternary coordinates and distance seven

The five finite obstructions in `GridTests` are checked independently by
`certificates/mixed-eight-trits`. In particular the nine-row check is
replayed without requiring any external classification of codes.
-/

@[expose] public section

namespace TruthMines.MixedHammingCodes.BinarySections.EightTritGrid

open Finset

abbrev Rows (n : ℕ) := Fin n → Word 2 8

variable {m n p q r s : ℕ}

/-- Two sections whose deleted bit pairs differ in `cost` places. -/
def Apart (cost : ℕ) (x : Rows p) (y : Rows q) : Prop :=
  ∀ i j, 7 ≤ cost + distance (x i) (y j)

/-- Each symbol in each surviving bit occurs at most seven times in the union. -/
def Balanced (x : Rows p) (y : Rows q) : Prop :=
  ∀ k a, size x k a + size y k a ≤ 7

/-- Order the four sections as 00, 01, 10, 11. The optional balance test
only applies in the case of two incident sides of size fourteen. -/
def NoGrid (p q r s : ℕ) (balanced : Bool) : Prop :=
  ¬ ∃ (A : Rows p) (B : Rows q) (C : Rows r) (D : Rows s),
    Separated 7 A ∧ Separated 7 B ∧ Separated 7 C ∧ Separated 7 D ∧
    Apart 1 A B ∧ Apart 1 A C ∧ Apart 1 B D ∧ Apart 1 C D ∧
    Apart 2 A D ∧ Apart 2 B C ∧
    (balanced = true → Balanced A B ∧ Balanced A C)

structure GridTests : Prop where
  nine : NoExtension 2 8 7 9 7
  fifteen : NoExtension 3 8 7 15 10
  nineCorner : NoGrid 9 5 4 8 false
  eightCorner : NoGrid 8 6 5 7 false
  sevenCorner : NoGrid 7 7 7 6 true

abbrev Code (m : ℕ) := Fin m → Word 4 8

def cell (w : Code m) (i : Fin 4) (a : Fin 2) (j : Fin 4) (b : Fin 2) : ℕ :=
  (univ.filter fun t => (w t).1 i = a ∧ (w t).1 j = b).card

private theorem comm (w : Code m) (i a j b) : cell w i a j b = cell w j b i a := by
  simp only [cell, and_comm]

private theorem split (w : Code m) (i a j) {b b' : Fin 2} (hb : b ≠ b') :
    cell w i a j b + cell w i a j b' = size w i a := by
  have h : cell w i a j 0 + cell w i a j 1 = size w i a := by
    simpa [size, cell, Fin.sum_univ_two, filter_filter] using
      sum_fiberwise (univ.filter fun t => (w t).1 i = a) (fun t => (w t).1 j)
        (fun _ => (1 : ℕ))
  rcases (show (b = 0 ∧ b' = 1) ∨ (b = 1 ∧ b' = 0) by omega) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h
  · exact (Nat.add_comm _ _).trans h

private def rest (i : Fin 4) (j : Fin 3) (k : Fin 2) := i.succAbove (j.succAbove k)

private def drop (i : Fin 4) (j : Fin 3) (x : Word 4 8) : Word 2 8 :=
  (x.1 ∘ rest i j, x.2)

private theorem dist (i : Fin 4) (j : Fin 3) (x y : Word 4 8) :
    distance x y = ((if x.1 i = y.1 i then 0 else 1) +
      (if x.1 (i.succAbove j) = y.1 (i.succAbove j) then 0 else 1)) +
      distance (drop i j x) (drop i j y) := by
  unfold distance hamming
  rw [Fin.sum_univ_succAbove _ i, Fin.sum_univ_succAbove _ j]
  simp only [drop, Function.comp_apply, rest, Nat.add_assoc]
  rfl

/-- Row indices in one cell, before puncturing. We can retain a subset
when only lower bounds on the cell sizes are known. -/
private structure Selection (w : Code m) (i : Fin 4) (a : Fin 2)
    (j : Fin 4) (b : Fin 2) (p : ℕ) where
  f : Fin p → Fin m
  inj : Function.Injective f
  first : ∀ t, (w (f t)).1 i = a
  second : ∀ t, (w (f t)).1 j = b

variable {w : Code m} {i : Fin 4} {j : Fin 3} {a b a' b' : Fin 2}

private theorem choose {l : Fin 4} (h : p ≤ cell w i a l b) :
    Nonempty (Selection w i a l b p) := by
  obtain ⟨u, sub, hu⟩ := exists_subset_card_eq h
  let e := (Fintype.equivFinOfCardEq ((Fintype.card_coe u).trans hu)).symm
  exact ⟨⟨fun t => (e t).val, Subtype.val_injective.comp e.injective,
    fun t => (mem_filter.mp (sub (e t).property)).2.1,
    fun t => (mem_filter.mp (sub (e t).property)).2.2⟩⟩

private def rows (x : Selection w i a (i.succAbove j) b p) : Rows p :=
  fun t => drop i j (w (x.f t))

private theorem within (hw : Separated 7 w)
    (x : Selection w i a (i.succAbove j) b p) : Separated 7 (rows x) := by
  intro u v huv
  have h := hw _ _ (x.inj.ne huv)
  rw [dist i j, x.first, x.first, x.second, x.second] at h
  simp only [ite_true, Nat.zero_add] at h
  exact h

private theorem between (hw : Separated 7 w)
    (x : Selection w i a (i.succAbove j) b p)
    (y : Selection w i a' (i.succAbove j) b' q)
    (h : a ≠ a' ∨ b ≠ b') :
    Apart ((if a = a' then 0 else 1) + (if b = b' then 0 else 1)) (rows x) (rows y) := by
  intro u v
  have ne : x.f u ≠ y.f v := by
    intro e
    rcases h with ha | hb
    · exact ha ((x.first u).symm.trans (e ▸ y.first v))
    · exact hb ((x.second u).symm.trans (e ▸ y.second v))
  have hd := hw _ _ ne
  rw [dist i j, x.first, y.first, x.second, y.second] at hd
  exact hd

private theorem balance {l : Fin 4} {c : Fin 2}
    (x : Selection w i a (i.succAbove j) b p)
    (y : Selection w i a' (i.succAbove j) b' q)
    (h : a ≠ a' ∨ b ≠ b')
    (hx : ∀ t, (w (x.f t)).1 l = c) (hy : ∀ t, (w (y.f t)).1 l = c)
    (hs : ∀ k d, cell w l c (rest i j k) d ≤ 7) :
    Balanced (rows x) (rows y) := by
  intro k d
  let X := univ.filter fun t => (rows x t).1 k = d
  let Y := univ.filter fun t => (rows y t).1 k = d
  have hxy : Disjoint (X.image x.f) (Y.image y.f) := by
    rw [disjoint_left]
    intro t ht ht'
    obtain ⟨u, _, rfl⟩ := mem_image.mp ht
    obtain ⟨v, _, e⟩ := mem_image.mp ht'
    rcases h with ha | hb
    · exact ha ((x.first u).symm.trans (e ▸ y.first v))
    · exact hb ((x.second u).symm.trans (e ▸ y.second v))
  refine le_trans ?_ (hs k d)
  change X.card + Y.card ≤ _
  rw [← card_image_of_injective X x.inj, ← card_image_of_injective Y y.inj,
    ← card_union_of_disjoint hxy]
  apply card_le_card
  intro t ht
  rcases mem_union.mp ht with h₁ | h₂
  · obtain ⟨u, hu, rfl⟩ := mem_image.mp h₁
    exact mem_filter.mpr ⟨mem_univ _, hx u, (mem_filter.mp hu).2⟩
  · obtain ⟨v, hv, rfl⟩ := mem_image.mp h₂
    exact mem_filter.mpr ⟨mem_univ _, hy v, (mem_filter.mp hv).2⟩

private theorem exclude (hw : Separated 7 w) {l : Fin 4} (ne : i ≠ l)
    (ha : a ≠ a') (hb : b ≠ b') {flag : Bool} (ex : NoGrid p q r s flag)
    (na : p ≤ cell w i a l b) (nb : q ≤ cell w i a l b')
    (nc : r ≤ cell w i a' l b) (nd : s ≤ cell w i a' l b')
    (bal : flag = true →
      (∀ k d, i ≠ k → cell w i a k d ≤ 7) ∧ (∀ k d, l ≠ k → cell w l b k d ≤ 7)) :
    False := by
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq ne.symm
  obtain ⟨A⟩ := choose na
  obtain ⟨B⟩ := choose nb
  obtain ⟨C⟩ := choose nc
  obtain ⟨D⟩ := choose nd
  refine ex ⟨rows A, rows B, rows C, rows D, within hw A, within hw B, within hw C,
    within hw D, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [hb] using between hw A B (Or.inr hb)
  · simpa [ha] using between hw A C (Or.inl ha)
  · simpa [ha] using between hw B D (Or.inl ha)
  · simpa [hb] using between hw C D (Or.inr hb)
  · simpa [ha, hb] using between hw A D (Or.inl ha)
  · simpa [ha, Ne.symm hb] using between hw B C (Or.inl ha)
  · intro h
    obtain ⟨h₁, h₂⟩ := bal h
    refine ⟨balance A B (Or.inr hb) A.first B.first (fun k d =>
        h₁ _ d (Fin.ne_succAbove _ _)),
      balance A C (Or.inl ha) A.second C.second (fun k d => h₂ _ d ?_)⟩
    exact fun e => Fin.ne_succAbove j k (Fin.succAbove_right_inj.mp e)

private theorem cell_cap (hw : Separated 7 w) (i a l b) (ne : i ≠ l) :
    cell w i a l b ≤ 9 := by
  by_contra! h
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq ne.symm
  obtain ⟨x⟩ := choose (show 10 ≤ cell w i a (i.succAbove j) b from h)
  exact (by decide : ¬ 10 * ((10 - 1) * 7) ≤ 2 * cap 2 10 + 8 * cap 3 10)
    (plotkin (within hw x))

private theorem side_cap (tests : GridTests) {w : Code 27} (hw : Separated 7 w)
    (i : Fin 4) (a : Fin 2) : size w i a ≤ 14 := by
  have bound (z : Fin 2) : size w i z ≤ 16 := by
    let u := univ.filter fun t => (w t).1 i = z
    let e : Fin (size w i z) ≃ u :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe u)).symm
    let v (k : Fin (size w i z)) := w (e k).val
    apply (bits3Trits8_optimal tests.nine).2
    refine ⟨fun k => (fun j => (v k).1 (i.succAbove j), (v k).2), ?_⟩
    intro k l hkl
    have h : 7 ≤ distance (v k) (v l) :=
      hw _ _ ((Subtype.val_injective.comp e.injective).ne hkl)
    have bit (k) : (v k).1 i = z := (mem_filter.mp (e k).property).2
    unfold distance hamming at h
    rw [Fin.sum_univ_succAbove _ i, bit, bit, ite_eq_left rfl, zero_add] at h
    exact h
  exact limit hw tests.fifteen i bound (by decide) a

/-- A fourteen-word side cannot put eight or nine rows in a single corner.
The opposite side has thirteen rows, so one unused row is allowed in
applying the two unbalanced grid tests. -/
theorem equal_split (tests : GridTests) {w : Code 27} (hw : Separated 7 w)
    (i a) (h : size w i a = 14) (l b) (ne : i ≠ l) : cell w i a l b ≤ 7 := by
  obtain ⟨a', ha⟩ : ∃ a', a ≠ a' := ⟨1 - a, by omega⟩
  obtain ⟨b', hb⟩ : ∃ b', b ≠ b' := ⟨1 - b, by omega⟩
  have h₁ := split w i a l hb
  have h₂ := split w l b i ha
  have h₃ := split w l b' i ha
  rw [comm w l b i a, comm w l b i a'] at h₂
  rw [comm w l b' i a, comm w l b' i a'] at h₃
  have h₄ : size w l b + size w l b' = 27 := by
    have hs := split_size w l
    rcases (show (b = 0 ∧ b' = 1) ∨ (b = 1 ∧ b' = 0) by omega) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have h₅ := side_cap tests hw l b
  have h₆ := side_cap tests hw l b'
  have hc := cell_cap hw i a l b ne
  by_contra! he
  by_cases hn : cell w i a l b = 9
  · exact exclude hw ne ha hb tests.nineCorner (by omega) (by omega)
      (by omega) (by omega) (by simp)
  · exact exclude hw ne ha hb tests.eightCorner (by omega) (by omega)
      (by omega) (by omega) (by simp)

private theorem impossible (tests : GridTests) {w : Code 27} (hw : Separated 7 w) : False := by
  have side (i : Fin 4) : ∃ a a', a ≠ a' ∧ size w i a = 14 ∧ size w i a' = 13 := by
    have hs := split_size w i
    have h₁ := side_cap tests hw i 0
    have h₂ := side_cap tests hw i 1
    by_cases h : size w i 0 = 14
    · exact ⟨0, 1, by decide, h, by omega⟩
    · exact ⟨1, 0, by decide, by omega, by omega⟩
  obtain ⟨a, a', ha, a₁, a₂⟩ := side 0
  obtain ⟨b, b', hb, b₁, _⟩ := side 1
  have x := equal_split tests hw 0 a a₁
  have y := equal_split tests hw 1 b b₁
  have A := x 1 b (by decide)
  have B := x 1 b' (by decide)
  have C := y 0 a' (by decide)
  rw [comm w 1 b 0 a'] at C
  have h₁ := split w 0 a 1 hb
  have h₂ := split w 1 b 0 ha
  rw [comm w 1 b 0 a, comm w 1 b 0 a'] at h₂
  have h₃ := split w 0 a' 1 hb
  exact exclude hw (by decide : (0 : Fin 4) ≠ 1) ha hb tests.sevenCorner
    (by omega) (by omega) (by omega) (by omega) (fun _ => ⟨x, y⟩)

/-- The bounds apply to arbitrary codes, without linearity or symmetry assumptions. -/
theorem bounds (tests : GridTests) :
    (∀ m, HasCode 4 8 7 m → m ≤ 26) ∧ (∀ m, HasCode 5 8 7 m → m ≤ 52) ∧
    (∀ m, HasCode 6 8 7 m → m ≤ 104) := by
  have h : ∀ m, HasCode 4 8 7 m → m ≤ 26 := by
    rintro k ⟨w, hw⟩
    by_contra! hk
    let f : Fin 27 → Fin k := Fin.castLE hk
    exact impossible tests (w := w ∘ f)
      (fun i j ne => hw _ _ (fun e => ne (Fin.ext (congrArg (fun t : Fin k => t.val) e))))
  exact ⟨h, shorten h, shorten (shorten h)⟩

end TruthMines.MixedHammingCodes.BinarySections.EightTritGrid
